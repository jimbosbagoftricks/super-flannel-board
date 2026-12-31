import { verts, copies, ops, overlaps, contains, same, snap, snapGroup, mod, SHAPES, guides, shapeOf, isRect, rectId, rectSize, cutOf, centerCut, cutCenter, scatter, trade, isPoly, sized } from "./geom.js";
import { polyId, polyOf, mirrored, form, simple, convex, centroid, clean, area, meet } from "./poly.js";
import { reflow } from "./reflow.js";
import { asPiece, slice, pen, nudge, gridLines, lineCopies, readInches, pointCopy } from "./draw.js";
import { SETS, TURNS, PLAIN, newSet, setKind, layout, inCell, triSquares, blockFacts } from "./blocks.js";
import { keepProject, readProject, allProjects, dropProject, settle, tidy, claim, openIds, inTurn, readOld } from "./projects.js";
import { STOCK, cutList, backing, bindingStrips, frac, cutText } from "./cutlist.js";
import { FABRICS, RENAMED, PLAINS } from "./fabrics.js";
const VERSION = "0.36.0", KEY = "super-flannel-board-v1", STEPS = [0, 5, 15, 22.5, 30, 45, 60, 90];
const $ = (id) => document.getElementById(id), cv = $("board"), g = cv.getContext("2d");
const CENTER = { cx: 0, cy: 0 };
const uid = () => Math.random().toString(36).slice(2, 9);
const blank = () => ({ v: 1, pid: uid(), name: "First quilt", side: 2, pieces: [], groups: {}, bg: "#efe4cf", outline: { on: true, w: 24, h: 24 }, widths: {}, blocks: [], block: { w: 12, h: 12 }, set: null, binding: null, cuts: {} });

let doc = blank(), undo = [], redo = [], bad = new Set();
let hand = null, ghosts = [], land = null, hover = null, menuFor = null, menuWhole = true;
let sym = { n: 8, mode: "radial", ...CENTER }, match = true, localPivot = false, step = 45, parentG = null;
const overrides = new Map();
const cam = { x: 0, y: 0, z: 30 }, mouse = { x: 0, y: 0, in: false }, mods = { alt: false, ctrl: false, shift: false };
let current = "dragons-red", shape = "d45", drag = null, trash = false; // trash: the delete tool is on

/* ---------- document ---------- */
const snapDoc = () => JSON.stringify(doc);
let file = null;
let lastText = "", stored = false, pristine = ""; // lastText: the design as last autosaved, never with a piece in midair; pristine: a new project nobody has touched is not kept
const record = () => ({ id: doc.pid, name: doc.name, n: allCount(), at: Date.now(), text: lastText, file: linkOf(file) });
function store() {
  lastText = snapDoc(); if (!stored && lastText === pristine) return; stored = true;
  if (!keepProject(record())) toast("Could not autosave. Use Save to keep a file."); queueFile();
}
function after() {
  bad = new Set(); const P = doc.pieces;
  for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) if (overlaps(P[i], P[j])) { bad.add(P[i].id); bad.add(P[j].id); }
  for (const id of Object.keys(doc.groups)) if (!P.some((p) => p.g === id)) delete doc.groups[id];
  if (!hand?.from) { store(); if (sel.size) sel = new Set(selected().map((p) => p.id)); }
  panel(); refresh();
}
function commit(fn) { if (hand?.from) cancelHand(); undo.push(snapDoc()); if (undo.length > 200) undo.shift(); redo = []; fn(); after(); }
function travel(from, to, word) {
  turnedAt = 0; if (tool && word === "undo" && penBack()) return;
  if (hand?.from) return cancelHand();
  const step = tool === "edit" && word === "undo" && edit.past.length; if (step) { if (!editBack()) { panel(); return refresh(); } } else if (tool === "edit") setTool(null);
  if (!from.length) return toast("Nothing to " + word);
  to.push(snapDoc()); const was = doc.open, big = JSON.stringify(doc.outline); const { pid, cuts } = doc; doc = JSON.parse(from.pop()); doc.pid = pid; doc.cuts = cuts; /* cutting cannot be undone */ closePops(); if (was !== doc.open) { hand = null; reset(); if (doc.open) $("blocks").hidden = false; } after(); if (!step) followBoard(); if (was !== doc.open || big !== JSON.stringify(doc.outline) && doc.set) fit();
}
const MOSTCUT = 99999;
let swapped = false; // the last design read had fabrics this copy of the app does not
let lost = 0; // pieces the last design read had to leave out
function validate(d) { // repairs what it can: one bad piece must never cost the whole design
  lost = 0; swapped = false;
  const num = Number.isFinite;
  if (!d || d.v !== 1 || !Array.isArray(d.pieces) || typeof d.groups !== "object" || !d.groups) throw 0;
  const out = { ...blank(), side: num(d.side) && d.side > 0 ? d.side : 2, name: String(d.name || "Untitled").slice(0, 60) };
  const pick = (f) => (Object.hasOwn(RENAMED, f) ? RENAMED[f] : FABRICS.some((x) => x.id === f) || /^#[0-9a-f]{6}$/i.test(f) ? f : "#999999");
  const fab = (f) => { const to = pick(f); if (typeof f === "string" && f[0] !== "#" && to[0] === "#") swapped = true; return to; };
  const known = new Map(), clampSize = (v, or) => (num(v) ? Math.min(MOST, Math.max(1, v)) : or); // block id -> size; designs from 0.12 had one size for all
  if (Array.isArray(d.blocks)) for (const b of d.blocks) if (/^\w{1,12}$/.test(b.id) && b.id !== PLAIN) known.set(b.id, { w: clampSize(b.w ?? d.block?.w, 12), h: clampSize(b.h ?? d.block?.h, 12) });
  const scene = (d) => { // the pieces, sets and background of the quilt or of one block
    if (!d || !Array.isArray(d.pieces) || typeof d.groups !== "object" || !d.groups) throw 0;
    const out = { pieces: [], groups: {}, bg: fab(d.bg) }; if (num(d.bgWidth) && d.bgWidth >= 0.5 && d.bgWidth <= 200) out.bgWidth = d.bgWidth;
    for (const [id, q] of Object.entries(d.groups)) if (q.n >= 1 && q.n <= 8) out.groups[id] = { n: q.n | 0, mode: q.mode === "mirror" ? "mirror" : "radial", cx: +q.cx || 0, cy: +q.cy || 0, removed: Array.isArray(q.removed) ? q.removed.filter(num) : [] };
    for (const p of d.pieces) { if (![p.x, p.y, p.rot, p.side].every(num) || p.side <= 0 || !shapeOf(p.shape)) { lost++; continue; } if (!out.groups[p.g]) out.groups[p.g] = { n: 1, mode: "radial", ...CENTER, removed: [] }; const b = known.get(p.block); const gone = out.groups[p.g].removed; if (gone.includes(p.slot | 0)) out.groups[p.g].removed = gone.filter((k) => k !== (p.slot | 0)); out.pieces.push({ id: uid(), g: p.g, slot: p.slot | 0, shape: p.shape || "d45", x: p.x, y: p.y, rot: p.rot, side: p.side, fabric: fab(p.fabric), u: +p.u || 0, v: +p.v || 0, a: +p.a || 0, ...(b && { block: p.block, flip: !!p.flip, shape: rectId(b.w, b.h), side: 1 }) }); }
    return out;
  };
  const edges = (o = {}) => ({ on: o.on !== false, w: num(o.w) ? Math.min(120, Math.max(4, o.w)) : 24, h: num(o.h) ? Math.min(120, Math.max(4, o.h)) : 24, a: num(o.a) ? mod(o.a, 360) : 0 });
  Object.assign(out, scene(d)); out.outline = edges(d.outline);
  for (const f of FABRICS) if (num(d.widths?.[f.id]) && d.widths[f.id] >= 0.5) out.widths[f.id] = d.widths[f.id];
  const clamp = (v, lo, hi, or) => (num(v) ? Math.min(hi, Math.max(lo, v)) : or), has = (id) => out.blocks.some((b) => b.id === id);
  if (Array.isArray(d.blocks)) for (const b of d.blocks) if (known.has(b.id) && !has(b.id)) out.blocks.push({ id: b.id, name: String(b.name || "Block").slice(0, 40), ...known.get(b.id), ...(b.named === false && { named: false }), ...scene(b) });
  out.block = { w: clampSize(d.block?.w, 12), h: clampSize(d.block?.h, 12) };
  const q = d.set; if (q && out.blocks.length) {
    const t = newSet(has(q.main) ? q.main : out.blocks[0].id, clamp(q.cols, 1, 20, 2) | 0, clamp(q.rows, 1, 20, 2) | 0);
    t.on = q.on !== false; if (Object.hasOwn(SETS, q.set)) t.set = q.set; if (Object.hasOwn(TURNS, q.turn)) t.turn = q.turn; if (q.other === PLAIN || has(q.other)) t.other = q.other;
    for (const k of ["fab", "sashFab", "postFab", "borderFab"]) if (q[k]) t[k] = fab(q[k]);
    t.sash = q.sash > 0 ? clamp(q.sash, 0.5, 12, 0) : 0; t.border = q.border > 0 ? clamp(q.border, 0.5, 12, 0) : 0;
    for (const [k, c] of Object.entries(q.cells || {})) if (/^\d+,\d+(,i)?$/.test(k)) { const e = {}; if (c.b === PLAIN || has(c.b)) e.b = c.b; if ([90, 180, 270].includes(c.rot)) e.rot = c.rot; if (c.flip) e.flip = true; if (Object.keys(e).length) t.cells[k] = e; }
    const m = known.get(t.main); cleanSet(t, out.blocks); if (fits(layout(t, m.w, m.h))) out.set = t;
  }
  if (has(d.open) && d.home) { out.open = d.open; out.home = { ...scene(d.home), outline: edges(d.home.outline) }; out.outline = { on: true, ...known.get(d.open), a: 0 }; }
  const inside = (id, seen) => { if (seen.includes(id)) throw 0; for (const p of (id === out.open ? out : out.blocks.find((b) => b.id === id)).pieces) if (p.block) inside(p.block, [...seen, id]); };
  for (const b of out.blocks) inside(b.id, []); // a block can never hold itself
  out.pid = okId(d.pid) || out.pid;
  if (d.auto === true) out.auto = true;
  if (d.cuts && typeof d.cuts === "object") for (const [k, n] of Object.entries(d.cuts)) if (Number.isInteger(n) && n > 0 && n <= MOSTCUT && k.length < 2000 && k.split("|").length === 5) { const [f, ...rest] = k.split("|"), key = [fab(f), ...rest].join("|"); out.cuts[key] = Math.min(MOSTCUT, (out.cuts[key] || 0) + n); }
  if (d.binding) out.binding = { show: clamp(d.binding.show, 0.125, 1, 0.25), cut: clamp(d.binding.cut, 1, 4, 2.5), fabric: fab(d.binding.fabric) };
  return out;
}
const groupOf = (p) => doc.pieces.filter((q) => q.g === p.g);

/* ---------- symmetry ---------- */
const symOf = (q) => ({ n: q.n, mode: q.mode, cx: q.cx, cy: q.cy });
function setSym(patch) {
  sym = { ...sym, ...patch };
  if (match && parentG && !localPivot && !hand?.from && !hand?.keep) overrides.set(parentG, sym);
  panel(); refresh();
}
const cycleSym = (d) => setSym({ n: mod(sym.n - 1 + d, 8) + 1 });
const flipMode = () => setSym({ mode: sym.mode === "radial" ? "mirror" : "radial" });
function togglePivot() {
  if (localPivot || sym.cx || sym.cy) { localPivot = false; setSym(CENTER); return toast("Symmetry around the quilt center"); }
  let best = null; const [mx, my] = world(mouse.x, mouse.y);
  for (const p of doc.pieces) for (const [x, y] of [...verts(p), [p.x, p.y]]) { const d = Math.hypot(x - mx, y - my); if (d < doc.side * 1.2 && (!best || d < best.d)) best = { d, x, y }; }
  if (!best) return toast("Point at a corner or the middle of a piece, then press F");
  localPivot = true; setSym({ cx: best.x, cy: best.y }); toast("Symmetry around this spot. F returns to the quilt center");
}
function turnStep(d) { step = STEPS[mod(STEPS.indexOf(step) + d, STEPS.length)]; panel(); refresh(); }

/* ---------- rectangles ---------- */
const RECT = "super-flannel-board-rectangle"; let rect = [18, 32]; // width, height for the next one
try { const d = rectSize(rectId(...JSON.parse(localStorage.getItem(RECT)))); if (d) rect = d; } catch {}
function sizeRect(w, h) { const d = rectSize(rectId(w, h)); if (!d) return false; rect = d; try { localStorage.setItem(RECT, JSON.stringify(d)); } catch {} return true; }
/* ---------- paper piece size ---------- */
// Sizes follow the papers sold in shops: the length of the side a shape has most of. A kite goes by the hexagon six of them make.
const SIDE = "super-flannel-board-side", SIDES = [0.5, 0.75, 1, 1.5, 2, 3, 4], okSide = (n) => n >= 0.25 && n <= 12; let paperSide = 2;
try { const n = +localStorage.getItem(SIDE); if (okSide(n)) paperSide = n; } catch {}
function setSide(n) { paperSide = n; try { localStorage.setItem(SIDE, n); } catch {} }
function chooseSide(n) { if (!okSide(n)) { toast("Paper pieces can be 1/4 to 12 inches"); return panel(); } setSide(n); if (hand?.from) cancelHand(); if (hand && !hand.block && !hand.crew && !sized(hand.shape)) hand.side = n; panel(); refresh(); }
/** What a size means for a shape, in words. */
function sidesText(id, side) {
  const v = shapeOf(id).v, all = v.map((a, i) => { const b = v[(i + 1) % v.length]; return Math.hypot(a[0] - b[0], a[1] - b[1]) * side; }).sort((a, b) => a - b), lo = all[0], hi = all.at(-1), n = all.filter((l) => l - lo < 1e-6).length;
  return id === "kite" ? `Six make a ${long(side)} in hexagon. Sides ${long(lo)} and ${long(hi)} in` : hi - lo < 1e-6 ? `Every side ${long(side)} in` : `${["", "", "Two", "Three"][n]} sides ${long(lo)} in, long side ${long(hi)} in`;
}
/** Make paper pieces another size. A whole set grows or shrinks around its center, a single piece around its middle. */
function resizePaper(list, side) {
  if (!okSide(side)) return toast("Paper pieces can be 1/4 to 12 inches"); const ids = new Set(list.filter((p) => !p.block && !sized(p.shape)).map((p) => p.id));
  commit(() => { for (const p of doc.pieces) if (ids.has(p.id)) {
    const q = doc.groups[p.g], k = side / p.side, print = p.fabric[0] !== "#", at = print && cutCenter(p, ...photoOf(p)); if (ops(q).length > 1 && doc.pieces.every((o) => o.g !== p.g || ids.has(o.id))) { p.x = q.cx + (p.x - q.cx) * k; p.y = q.cy + (p.y - q.cy) * k; }
    p.side = side; if (print) centerCut(p, ...photoOf(p), ...at);
  } });
}
const sideOf = (id) => (sized(id) ? 1 : paperSide), tabOf = (id) => (isRect(id) ? "blocks" : isPoly(id) ? "shapes" : "paper");

/* ---------- blocks ---------- */
// While a block is open, its pieces are doc.pieces and the quilt waits in doc.home,
// so every tool works the same inside a block.
const MOST = 120, fits = (L) => L.W <= MOST + 0.01 && L.H <= MOST + 0.01;
const sceneOf = (d) => ({ pieces: d.pieces, groups: d.groups, bg: d.bg, ...(d.bgWidth && { bgWidth: d.bgWidth }) });
const blockOf = (id) => { const b = doc.blocks.find((q) => q.id === id); return b && b.id === doc.open ? { id: b.id, name: b.name, w: b.w, h: b.h, ...sceneOf(doc) } : b; };
/** True when block `id` is, or has somewhere inside it, block `other`. */
const holds = (id, other) => id === other || blockOf(id).pieces.some((p) => p.block && holds(p.block, other));
const canPlace = (id) => !doc.open || !holds(id, doc.open);
/** Size of one spot in the repeat: that of its main block. */
const cell = (t = doc.set) => doc.blocks.find((b) => b.id === t?.main) || doc.block;
/** Drop anything from a repeat that is gone or no longer the size of its main block. */
function cleanSet(t, blocks) {
  const m = blocks.find((b) => b.id === t.main), good = (id) => { const b = blocks.find((q) => q.id === id); return id === PLAIN || (!!b && b.w === m.w && b.h === m.h); }; let lost = 0;
  if (t.other && !good(t.other)) { t.other = ""; lost++; } for (const [k, c] of Object.entries(t.cells)) if (c.b && !good(c.b)) { delete t.cells[k]; lost++; } return lost;
}
const show = (scene) => { delete doc.bgWidth; Object.assign(doc, scene); };
const setOn = () => !doc.open && !!doc.set?.on;
let laid = { key: "", L: null };
function quiltLayout() { const key = JSON.stringify([doc.set, cell().w, cell().h]); if (laid.key !== key) laid = { key, L: layout(doc.set, cell().w, cell().h) }; return laid.L; }
const cellAt = (x, y) => (setOn() ? quiltLayout().cells.find((q) => inCell(q, cell().w, cell().h, x, y)) : null);
const tooBig = (L) => toast(`That would be ${Math.ceil(L.W)} × ${Math.ceil(L.H)} in. Quilts here can be up to ${MOST} in`);
function fitOutline() { if (doc.set?.on) { const L = quiltLayout(), o = doc.open ? doc.home : doc; o.outline = { on: true, w: L.W, h: L.H, a: 0 }; } }
function stow() { Object.assign(doc.blocks.find((b) => b.id === doc.open), { bgWidth: undefined }, sceneOf(doc)); show(doc.home); delete doc.home; delete doc.open; }
function unhand() { if (hand?.from) cancelHand(); hand = null; sel = new Set(); dropTool(); trash = false; hover = null; closePops(); }
/** A new block needs a name before you leave it, so it can be found in the Blocks tab. Returns true when it asked. */
let afterName = null;
function askName(then) {
  const b = doc.blocks.find((q) => q.id === doc.open); if (b?.named !== false) return false;
  unhand(); afterName = then; $("nameInput").value = ""; $("nameNote").textContent = ""; $("nameBox").hidden = false; $("nameInput").focus(); return true;
}
function setName(id, text) {
  const name = text.trim().slice(0, 40); if (!name) return "Type a name first";
  if (doc.blocks.some((b) => b.id !== id && b.name.toLowerCase() === name.toLowerCase())) return `There is already a block called ${name}`;
  commit(() => { const b = doc.blocks.find((q) => q.id === id); b.name = name; delete b.named; }); return "";
}
$("nameForm").addEventListener("submit", (e) => {
  e.preventDefault(); const wrong = setName(doc.open, $("nameInput").value); if (wrong) { $("nameNote").textContent = wrong; return $("nameInput").focus(); }
  const next = afterName, { name } = doc.blocks.find((b) => b.id === doc.open); closeName(); next(); toast(`${name} is in the Blocks tab`);
});
const closeName = () => { $("nameBox").hidden = true; afterName = null; document.activeElement?.blur(); };
$("nameBack").onclick = closeName;
function openBlock(id) {
  unhand(); if (doc.open === id || askName(() => openBlock(id))) return; if (doc.open) stow(); else repeats = setOn();
  const b = doc.blocks.find((q) => q.id === id); doc.home = { ...sceneOf(doc), outline: doc.outline }; doc.open = id; show(JSON.parse(JSON.stringify(sceneOf(b)))); /* a copy: edits must not reach into the stored block */ doc.outline = { on: true, w: b.w, h: b.h, a: 0 };
  reset(); $("blocks").hidden = false; $("keys").classList.add("shut"); after(); fit();
}
function closeBlock() { unhand(); if (!doc.open || askName(closeBlock)) return; stow(); fitOutline(); setTab("blocks"); reset(); $("blocks").hidden = !setOn(); after(); fit(); }
const nextName = () => { for (let i = 0; ; i++) { const n = "Block " + (i < 26 ? String.fromCharCode(65 + i) : i + 1); if (!doc.blocks.some((b) => b.name === n)) return n; } };
function addBlock(scene, size = doc.block, name) { const id = uid(); doc.blocks.push({ id, name: name || nextName(), ...(!name && { named: false }), w: size.w, h: size.h, pieces: [], groups: {}, bg: "#efe4cf", ...JSON.parse(JSON.stringify(scene || {})) }); return id; }
/** Settings for repeating a block to about fill the quilt. */
function startSet(main) { const o = doc.outline, b = doc.blocks.find((q) => q.id === main), n = (a, d) => Math.max(1, Math.min(20, Math.floor(MOST / d), Math.round(a / d))); return newSet(main, n(o.w, b.w), n(o.h, b.h)); }
function repeatBlocks() { if (hand?.from) cancelHand(); if (doc.set) return patchSet({ on: !doc.set.on }); commit(() => { doc.set = startSet(doc.blocks.at(-1).id); fitOutline(); }); panel(); fit(); }
/** Rectangles on the board become one new block of the same size, opened for piecing. */
function buildFrom(list) {
  if (askName(() => buildFrom(doc.pieces.filter((p) => list.some((q) => q.id === p.id))))) return;
  const [w, h] = rectSize(list[0].shape), ids = list.map((p) => p.id); let id;
  commit(() => { const f = list[0].fabric; id = addBlock({ bg: f, ...(f[0] !== "#" && { bgWidth: bigWidth(f) }) }, { w, h }); doc.block = { w, h }; for (const p of doc.pieces) if (ids.includes(p.id)) { const q = doc.groups[p.g]; Object.assign(p, { block: id, flip: twin(q, p.slot), fabric: HOLD }); } });
  setTab("blocks"); openBlock(id); toast(`${blockOf(id).name}: piece it here, then go back to the quilt`);
}
/* ---------- auto-adjust ---------- */
const shapesOf = (d) => new Map(d.pieces.map((p) => [p.id, p.shape]));
/** After a size change on the quilt itself: neighbors slide to keep touching and the quilt's size follows. */
function autoAdjust(was) {
  const q = doc.open ? doc.home : doc; if (!doc.auto || doc.set?.on) return ""; const r = reflow(q, was, q.outline, uid); if (!r) return "";
  return r.capped ? "The pieces are now wider than the largest quilt, 120 inches" : `Quilt is now ${long(q.outline.w)} × ${long(q.outline.h)} in`;
}
function flipAuto() { commit(() => { if (doc.auto) delete doc.auto; else doc.auto = true; }); toast(!doc.auto ? "Auto-adjust off: other pieces stay put" : doc.set?.on ? "Auto-adjust on. It waits while Repeat blocks is on" : "Auto-adjust on: when a block changes size, its neighbors and the quilt follow"); }
function sizeBlock(id, w, h) { // every placed copy follows
  if (doc.set && doc.set.main === id) { const L = layout(doc.set, w, h); if (doc.set.on && !fits(L)) { tooBig(L); return false; } }
  let lost = 0, said = ""; commit(() => {
    const was = shapesOf(doc.home || doc); Object.assign(doc.blocks.find((b) => b.id === id), { w, h }); doc.block = { w, h }; Object.assign(doc.outline, { w, h });
    for (const scene of [doc, doc.home, ...doc.blocks]) for (const p of scene?.pieces || []) if (p.block === id) p.shape = rectId(w, h);
    if (doc.set) { lost = cleanSet(doc.set, doc.blocks); fitOutline(); } said = autoAdjust(was);
  }); fit(); if (said) toast(said); if (lost) toast("Blocks of another size were taken out of the repeat"); return true;
}
function newBlock() { unhand(); if (askName(newBlock)) return; let id; commit(() => (id = addBlock())); setTab("blocks"); openBlock(id); toast("New block. Set its size at the top right"); }
function copyBlock() { unhand(); if (askName(copyBlock)) return; let id; commit(() => (id = addBlock(sceneOf(doc), { w: doc.outline.w, h: doc.outline.h }, (doc.blocks.find((b) => b.id === doc.open).name + " copy").slice(0, 40)))); openBlock(id); toast("This is the copy. The first one is unchanged"); }
/** The quilt on the board becomes the first block. */
function blockFromQuilt() {
  const o = doc.outline; if (o.w > MOST / 2 || o.h > MOST / 2) return toast(`Repeating 2 × 2 would pass ${MOST} in. Make the outline smaller first`);
  unhand(); let id; commit(() => { doc.block = { w: o.w, h: o.h }; const scene = sceneOf(doc); doc.pieces = []; doc.groups = {}; id = addBlock(scene, doc.block, doc.blocks.some((b) => b.name === doc.name) ? undefined : doc.name.slice(0, 40)); doc.set = newSet(id, 2, 2); fitOutline(); });
  setTab("blocks"); $("blocks").hidden = false; $("keys").classList.add("shut"); panel(); fit(); toast("Your design is now a block, repeated 2 × 2");
}
function deleteBlock() {
  unhand(); const id = doc.open, name = doc.blocks.find((b) => b.id === id).name;
  commit(() => {
    stow(); doc.blocks = doc.blocks.filter((b) => b.id !== id); for (const scene of [doc, ...doc.blocks]) scene.pieces = scene.pieces.filter((p) => p.block !== id);
    const t = doc.set; if (!t) return; if (t.main === id) { if (t.on || !doc.blocks.length) { doc.set = null; return; } t.main = doc.blocks[0].id; } cleanSet(t, doc.blocks); fitOutline();
  }); reset(); $("blocks").hidden = !setOn(); panel(); fit(); toast(`${name} deleted, along with its copies. Undo brings it back`);
}
function patchSet(patch) {
  const next = { ...doc.set, ...patch, cells: { ...(patch.cells || doc.set.cells) } }, lost = cleanSet(next, doc.blocks), L = layout(next, cell(next).w, cell(next).h); if (!fits(L)) { tooBig(L); return panel(); }
  const before = JSON.stringify(doc.outline); commit(() => { doc.set = next; fitOutline(); }); if (before !== JSON.stringify(doc.outline)) fit(); if (lost) toast("Blocks of another size were taken out of the repeat");
}
function patchCell(key, patch) { const c = { ...doc.set.cells[key], ...patch }; for (const k of Object.keys(c)) if (!c[k]) delete c[k]; const cells = { ...doc.set.cells, [key]: c }; if (!Object.keys(c).length) delete cells[key]; patchSet({ cells }); }
const turnCell = (key, d) => patchCell(key, { rot: mod((doc.set.cells[key]?.rot || 0) + d * (cell().w === cell().h ? 90 : 180), 360) });
/** Pieces of fabric, counting what is inside every block. */
const countIn = (list) => list.reduce((n, p) => n + (p.block ? countIn(blockOf(p.block).pieces) : 1), 0);
const allCount = () => countIn(doc.pieces) + (setOn() ? quiltLayout().cells.reduce((n, q) => n + (q.b === PLAIN ? 0 : countIn(blockOf(q.b).pieces)), 0) : 0);
const HOLD = "#999999"; // a placed block has no fabric of its own
/** Is this slot of a set one of the reflected ones? */
const twin = (q, slot) => q.mode === "mirror" && slot >= q.n;

/* ---------- tabs ---------- */
let tab = "paper", paper = "d45", drawn = null, holding = null; // holding: the block last picked, or null for plain rectangles
const firstSym = (t) => ({ n: t === "paper" ? 8 : 1, mode: "radial", ...CENTER }); let tabSym = {}; // each tab keeps its own symmetry
function setTab(t) {
  if (t === tab) return; tabSym[tab] = sym; if (tab === "paper") paper = shape; if (isPoly(shape)) drawn = shape; tab = t; picking = false; sym = tabSym[t] || firstSym(t); localPivot = !!(sym.cx || sym.cy); parentG = null; shape = t === "paper" ? paper : t === "blocks" ? rectId(...rect) : drawn || mine[0]?.id || paper;
}
function chooseBlock(id) { if (!canPlace(id)) return toast("A block cannot go inside itself"); if (hand?.from) cancelHand(); setTab("blocks"); holding = id; takeBlock(id); panel(); }
function takeBlock(id, extra) { const b = blockOf(id), rot = hand && isRect(hand.shape) ? hand.rot : 90; take(HOLD, { shape: rectId(b.w, b.h), side: 1, block: id, flip: false, rot, ...extra }); }

/* ---------- several pieces at once ---------- */
let sel = new Set(), marquee = null; // ids of the selected pieces; the box being dragged out, in screen pixels
const selected = () => doc.pieces.filter((p) => sel.has(p.id));
function unselect() { if (sel.size) { sel = new Set(); panel(); refresh(); } }
/** Ctrl+click: add these pieces, or take them out when all are in already. */
function toggleSel(list) { const out = list.every((p) => sel.has(p.id)); for (const p of list) out ? sel.delete(p.id) : sel.add(p.id); panel(); refresh(); }
/** Pieces that lie completely inside the dragged box. */
function inArea([x0, y0, x1, y1]) { const [a, b] = world(Math.min(x0, x1), Math.min(y0, y1)), [c, d] = world(Math.max(x0, x1), Math.max(y0, y1)); return doc.pieces.filter((p) => verts(p).every(([x, y]) => x >= a && x <= c && y >= b && y <= d)); }
/** Pick up the whole selection by one of its pieces, keeping its arrangement; with `copy` the originals stay. */
function carry(lead, copy) {
  const list = selected().map((p) => ({ ...p })), before = snapDoc(), sets = {}; if (list.length < 2) return copy ? duplicate(lead, false) : pickUp(lead, false);
  for (const p of list) sets[p.g] ??= { ...doc.groups[p.g], removed: [...doc.groups[p.g].removed], whole: groupOf(p).every((q) => sel.has(q.id)) };
  if (hand?.from) cancelHand(); dropTool(); trash = false;
  hand = { shape: lead.shape, fabric: lead.fabric, rot: lead.rot, side: lead.side, u: lead.u, v: lead.v, a: lead.a, slot: 0, keep: true, crew: { list, lead: { ...lead }, sets }, ...(!copy && { from: { before, fabrics: {}, removed: [], n: 1, mode: "radial" } }) };
  sym = { n: 1, mode: "radial", ...CENTER }; localPivot = false; parentG = null; hover = null; closePops();
  if (!copy) { for (const p of list) doc.groups[p.g].removed.push(p.slot); doc.pieces = doc.pieces.filter((p) => !sel.has(p.id)); }
  after();
}
/** Where a point of the carried pieces goes when the lead piece lands at `to`. */
const carried = (lead, to) => { const t = ((to.rot - lead.rot) * Math.PI) / 180, c = Math.cos(t), s = Math.sin(t); return (x, y) => [to.x + c * (x - lead.x) - s * (y - lead.y), to.y + s * (x - lead.x) + c * (y - lead.y)]; };
function crewGhosts() {
  const { list, lead } = hand.crew, go = carried(lead, land), turn = land.rot - lead.rot;
  return list.flatMap((p, i) => { const [x, y] = go(p.x, p.y); return copies({ ...p, x, y, rot: mod(p.rot + turn, 360) }, sym).map((q) => ({ ...q, src: i, ...(p.block && { flip: !!p.flip !== twin(sym, q.slot) }) })); });
}
function placeCrew() {
  const { list, lead, sets } = hand.crew, fresh = ghosts.filter((q) => !q.dup), f = hand.from, go = carried(lead, land), turned = Math.abs(mod(land.rot - lead.rot + 180, 360) - 180) > 1e-6, alone = sym.n === 1 && sym.mode === "radial", ids = {};
  if (!fresh.length) return toast("There are already pieces here"); undo.push(f ? f.before : snapDoc()); redo = []; const now = new Set();
  for (const q of fresh) {
    const p = list[q.src], old = sets[p.g], stay = alone && old.whole && (old.mode === "radial" || !turned), key = stay ? p.g : q.src; // a set that moves as a whole stays a set
    if (!ids[key]) { const id = (ids[key] = uid()), [cx, cy] = go(old.cx, old.cy); doc.groups[id] = stay ? { n: old.n, mode: old.mode, cx, cy, removed: [...old.removed, ...ghosts.filter((o) => o.dup && list[o.src].g === p.g).map((o) => list[o.src].slot)] } : { ...symOf(sym), removed: ghosts.filter((o) => o.dup && o.src === q.src).map((o) => o.slot) }; }
    const id = uid(); now.add(id); doc.pieces.push({ id, g: ids[key], slot: stay ? p.slot : q.slot, shape: q.shape, x: q.x, y: q.y, rot: q.rot, side: q.side, fabric: q.fabric, u: q.u, v: q.v, a: q.a || 0, ...(q.block && { block: q.block, flip: q.flip }) });
  }
  if (f) { hand = null; sel = now; } else hand.rot = land.rot; after();
}

/* ---------- hand ---------- */
function take(fabric, extra = {}) { trash = false; sel = new Set(); if (hand?.crew && !hand.from) hand = null; dropTool(); if (hand?.from) cancelHand(); hand = { shape, fabric, rot: hand?.rot ?? 90, side: sideOf(shape), u: Math.random(), v: Math.random(), a: turn0(shape), slot: 0, ...extra }; closePops(); refresh(); }
function pickUp(p, whole) {
  const before = snapDoc(), q = doc.groups[p.g], set = whole ? groupOf(p) : [p];
  const fabrics = {}; set.forEach((s) => (fabrics[s.slot] = s));
  hand = { shape: p.shape, fabric: p.fabric, rot: p.rot, side: p.side, u: p.u, v: p.v, a: p.a, block: p.block, flip: p.flip, slot: whole ? p.slot : 0, from: { before, fabrics: whole ? fabrics : {}, removed: whole ? q.removed : [], n: whole ? q.n : 1, mode: q.mode } };
  sym = whole ? symOf(q) : { n: 1, mode: "radial", ...CENTER };
  localPivot = !!(sym.cx || sym.cy); parentG = null;
  if (!whole) q.removed.push(p.slot);
  doc.pieces = doc.pieces.filter((s) => !set.includes(s)); hover = null; closePops(); after();
}
/** Hold a copy of a piece, cut from the same spot; with `whole` it brings its set's symmetry. */
function duplicate(p, whole) {
  const q = doc.groups[p.g]; if (hand?.from) cancelHand(); setTab(tabOf(p.shape)); if (p.block) holding = p.block; else { current = p.fabric; shape = p.shape; holding = null; if (isRect(shape)) sizeRect(...rectSize(shape)); else if (!sized(shape)) setSide(p.side); }
  sym = whole ? symOf(q) : { n: 1, mode: "radial", ...CENTER }; localPivot = !!(sym.cx || sym.cy); parentG = null;
  take(p.fabric, { rot: p.rot, u: p.u, v: p.v, a: p.a, side: p.side, shape: p.shape, block: p.block, flip: p.flip, keep: true }); panel();
}
function toggleTrash(on = !trash) {
  if (hand?.from) cancelHand();
  dropTool(); sel = new Set(); trash = on; hand = null; tap = null; closePops(); hover = mouse.in ? at(mouse.x, mouse.y) : null; pointer(); panel(); refresh();
}
function cancelHand() { const f = hand?.from; hand = null; if (f) doc = JSON.parse(f.before); after(); }
function rotate(dir, amount = step || 1) {
  if (!hand) return;
  const joined = land && land.kind !== "free" && land.parent;
  let r = joined ? land.rot : hand.rot;
  if (step && !joined && Math.abs(r / step - Math.round(r / step)) > 1e-6) r = (dir > 0 ? Math.floor(r / step) : Math.ceil(r / step)) * step;
  if (land && mouse.in && !hand.turned) { const [x, y] = world(mouse.x, mouse.y); hand.turned = { mx: mouse.x, my: mouse.y, dx: land.x - x, dy: land.y - y }; }
  hand.rot = mod(r + dir * amount, 360); refresh();
}
const level = () => (mods.alt ? (mods.ctrl ? "none" : "edge") : "full");
function aim() {
  ghosts = []; land = null; if (!hand || !mouse.in) return;
  // a turned piece stays where it sat, with the symmetry it had, until the cursor moves on
  if (hand.turned && Math.hypot(mouse.x - hand.turned.mx, mouse.y - hand.turned.my) > 40) hand.turned = null;
  const { dx = 0, dy = 0 } = hand.turned || {}, [wx, wy] = world(mouse.x, mouse.y), x = wx + dx, y = wy + dy, L = setOn() && quiltLayout(), o = doc.outline, edges = L ? [{ shape: rectId(L.W, L.H), x: 0, y: 0, rot: 90, side: 1 }] : o.on ? guides(o.w, o.h, o.a || 0) : [];
  const solve = () => (hand.crew ? snapGroup : snap)({ ...(hand.crew && { list: hand.crew.list, lead: hand.crew.lead }), shape: hand.shape, x, y, rot: hand.rot, side: hand.side, pieces: [...doc.pieces, ...edges], pivot: sym, step, level: level(), grid: snapGrid() });
  land = solve();
  const pg = land.parent?.g ?? null;
  if (pg && pg !== parentG) { parentG = pg; if (match && !hand.turned && !localPivot && !hand.from && !hand.keep && doc.groups[pg]) { sym = overrides.get(pg) || symOf(doc.groups[pg]); panel(); } }
  if (hand.crew) ghosts = crewGhosts();
  const f = hand.from, kept = f && f.n === sym.n && f.mode === sym.mode;
  if (!hand.crew) ghosts = copies({ shape: hand.shape, x: land.x, y: land.y, rot: land.rot, side: hand.side }, sym, kept ? hand.slot : 0)
    .filter((q) => !kept || !f.removed.includes(q.slot))
    .map((q) => { const own = kept && f.fabrics[q.slot], o = own || hand; return { ...q, fabric: o.fabric, u: o.u, v: o.v, a: o.a || 0, ...(hand.block && { block: hand.block, flip: own ? !!own.flip : !!hand.flip !== (twin(sym, q.slot) !== (kept && twin(sym, hand.slot))) }) }; });
  ghosts.forEach((q, i) => { q.dup = doc.pieces.some((p) => same(p, q)); q.bad = !q.dup && (doc.pieces.some((p) => overlaps(p, q)) || (hand.crew && sym.n === 1 && sym.mode === "radial" ? false : ghosts.some((o, j) => j !== i && overlaps(o, q)))); });
}
function place() {
  aim(); if (hand.crew) return placeCrew(); const fresh = ghosts.filter((q) => !q.dup);
  if (!fresh.length) return toast("There is already a piece here");
  const f = hand.from, id = uid(), before = f ? f.before : snapDoc(), kept = f && f.n === sym.n && f.mode === sym.mode;
  undo.push(before); redo = [];
  doc.groups[id] = { ...symOf(sym), removed: [...(kept ? f.removed : []), ...ghosts.filter((q) => q.dup).map((q) => q.slot)] };
  for (const q of fresh) doc.pieces.push({ id: uid(), g: id, slot: q.slot, shape: q.shape, x: q.x, y: q.y, rot: q.rot, side: q.side, fabric: q.fabric, u: q.u, v: q.v, a: q.a, ...(q.block && { block: q.block, flip: q.flip }) });
  if (isPoly(hand.shape)) usedFabric(hand.shape, hand.fabric);
  if (f) hand = null; else { hand.rot = land.rot; if (!hand.keep) { hand.u = Math.random(); hand.v = Math.random(); } }
  after();
}
/** Cut these pieces from new, well spread spots on their fabrics. Nothing on the board moves. */
/** Trades the fabrics of the chosen pieces among themselves. Blocks have fabrics of their own inside and are left alone. */
function shuffleFabrics(list) {
  const set = list.filter((p) => !p.block), dealt = trade(set); if (!dealt) return toast("Select pieces in at least two fabrics to shuffle them");
  const ids = set.map((p) => p.id); commit(() => { const by = new Map(doc.pieces.map((p) => [p.id, p])); dealt.forEach((c, i) => Object.assign(by.get(ids[i]), c)); });
}
function shuffle(list = doc.pieces) {
  if (hand?.from) { cancelHand(); if (list !== doc.pieces) list = doc.pieces; }
  const ids = new Set(list.filter((p) => p.fabric[0] !== "#" && !isRect(p.shape) && images[p.fabric].naturalWidth && onPhoto(p)).map((p) => p.id));
  if (!ids.size) return toast(doc.pieces.some((p) => p.block) ? "Open a block to shuffle the pieces inside it" : "No pieces here are cut from a print");
  commit(() => { const mine = doc.pieces.filter((p) => ids.has(p.id)); for (const f of new Set(mine.map((p) => p.fabric))) for (const kind of new Set(mine.map((p) => isPoly(p.shape) + "|" + p.side))) { const set = mine.filter((p) => p.fabric === f && isPoly(p.shape) + "|" + p.side === kind); if (set.length) scatter(set, ...photoOf(set[0])).forEach((c, i) => Object.assign(set[i], c)); } });
  toast(`Shuffled ${ids.size === 1 ? "1 cutout" : ids.size + " cutouts"}. Undo brings them back`);
}
// Jobs for the whole board, done once in a while: no keys, just this menu.
const TOOLS = {
  list: ["Cut list", "What to cut and how much fabric to buy, with seams.", () => openList()],
  shuffle: ["Shuffle cutouts", "Cuts every piece from a new spot on its fabric. Nothing moves.", () => shuffle()],
};
$("toolsBtn").onclick = () => {
  if (!$("toolsPop").hidden) return closePops(); const r = $("toolsBtn").getBoundingClientRect(); closePops();
  $("toolsPop").innerHTML = `<h3>${doc.open ? "Block" : "Quilt"} tools</h3><p>For ${doc.open ? "everything in this block" : "the whole quilt at once"}</p>${Object.entries(TOOLS).map(([k, [name, what]]) => `<button data-tool="${k}" class="tool"><b>${name}</b><span>${what}</span></button>`).join("")}`;
  openAt($("toolsPop"), r.left - 246, r.top - 20);
};
$("toolsPop").addEventListener("click", (e) => { const b = e.target.closest("[data-tool]"); if (b) { closePops(); TOOLS[b.dataset.tool][2](); } });
/* Mirroring is always as seen on screen: "x" swaps left and right, "y" swaps top and bottom. */
/** One piece mirrored across the line through cx, cy. Its print is never reversed, and stays the same way up on rectangles and drawn shapes. */
function mirrorPiece(p, axis, cx, cy) {
  const q = { ...p, x: axis === "x" ? 2 * cx - p.x : p.x, y: axis === "y" ? 2 * cy - p.y : p.y, rot: mod(axis === "x" ? 180 - p.rot : -p.rot, 360) };
  if (p.block) q.flip = !p.flip; else if (isPoly(p.shape)) { q.shape = mirrored(p.shape); q.a = mod(q.rot - p.rot + (p.a || 0), 360); } else if (isRect(p.shape) && Math.abs(mod(q.rot - p.rot + 180, 360) - 180) > 90) q.rot = mod(q.rot + 180, 360);
  return q;
}
/** A whole set mirrored, still a set: { set, list }, or null when its copies no longer follow its symmetry. */
function mirrorSet(q, list, axis, cx, cy) {
  const out = list.map((p) => mirrorPiece(p, axis, cx, cy)), set = { ...q, cx: axis === "x" ? 2 * cx - q.cx : q.cx, cy: axis === "y" ? 2 * cy - q.cy : q.cy }; if (q.n === 1 && q.mode === "radial") return { set, list: out };
  const all = copies(out[0], set); for (const p of out) { const c = all.find((c) => same(c, p)); if (!c) return null; p.slot = c.slot; }
  return { set: { ...set, removed: all.map((c) => c.slot).filter((k) => !out.some((p) => p.slot === k)) }, list: out };
}
function mirrorBoard(list, axis) {
  if (!list.length) return toast("Point at a piece or select some to mirror"); const ids = new Set(list.map((p) => p.id)), g0 = doc.groups[list[0].g], round = list.every((p) => p.g === list[0].g) && groupOf(list[0]).length === list.length && ops(g0).length > 1;
  const V = list.flatMap(verts), mid = (i) => (Math.min(...V.map((v) => v[i])) + Math.max(...V.map((v) => v[i]))) / 2, [cx, cy] = round ? [g0.cx, g0.cy] : [mid(0), mid(1)], was = list.map((p) => ({ ...p })); // a set turns over about its own center
  commit(() => {
    for (const g of new Set(list.map((p) => p.g))) {
      const own = doc.pieces.filter((p) => p.g === g), part = own.filter((p) => ids.has(p.id)), done = part.length === own.length && mirrorSet(doc.groups[g], own, axis, cx, cy);
      if (done) { doc.groups[g] = done.set; done.list.forEach((q, i) => Object.assign(own[i], q)); } else { detach(part); for (const p of part) Object.assign(p, mirrorPiece(p, axis, cx, cy)); }
    }
  });
  if (!list.some((p) => p.block) && was.every((p) => doc.pieces.some((q) => ids.has(q.id) && q.fabric === p.fabric && same(p, q)))) toast(`${list.length > 1 ? "These look" : "This looks"} the same mirrored that way`);
}
function mirrorHand(axis) {
  const f = hand.from, joined = land && land.kind !== "free" && land.parent, rot = joined ? land.rot : hand.rot;
  if (hand.crew) {
    const { list, lead, sets } = hand.crew, turn = rot - lead.rot, next = mirrorPiece(lead, axis, lead.x, lead.y), out = [], q2 = {};
    for (const g of new Set(list.map((p) => p.g))) { const own = list.filter((p) => p.g === g), done = sets[g].whole && mirrorSet(sets[g], own, axis, lead.x, lead.y); q2[g] = done ? done.set : { ...sets[g], whole: false }; out.push(...(done ? done.list : own.map((p) => mirrorPiece(p, axis, lead.x, lead.y)))); }
    hand.crew = { list: out, lead: next, sets: q2 }; Object.assign(hand, { shape: next.shape, rot: mod(next.rot - turn, 360), a: next.a || 0 });
  } else {
    const p = mirrorPiece({ ...hand, x: 0, y: 0, rot }, axis, 0, 0), da = (p.a || 0) - (hand.a || 0); Object.assign(hand, { shape: p.shape, rot: p.rot, a: p.a || 0, flip: p.flip });
    if (f) for (const [k, o] of Object.entries(f.fabrics)) f.fabrics[k] = { ...o, flip: hand.block ? !o.flip : o.flip, a: mod((o.a || 0) + da, 360) };
  }
  refresh();
}
/** What A and W act on: what is in hand, else the selection, else the set under the cursor (Shift: just that piece). */
function mirrorKey(axis, one) { if (tool || trash) return; if (hand) return mirrorHand(axis); mirrorBoard(sel.size ? selected() : hover ? (one ? [hover] : groupOf(hover)) : [], axis); hover = mouse.in ? at(mouse.x, mouse.y) : null; refresh(); }
const MIRRORS = `<button data-m="mx" title="Swap left and right (A)">Mirror ↔</button><button data-m="my" title="Swap top and bottom (W)">Mirror ↕</button>`;
function removePieces(list) {
  commit(() => { for (const p of list) doc.groups[p.g]?.removed.push(p.slot); doc.pieces = doc.pieces.filter((p) => !list.includes(p)); });
  hover = null; closePops();
}
/** Turn pieces into independent single pieces. */
function detach(list) { for (const p of list) { doc.groups[p.g].removed.push(p.slot); const id = uid(); doc.groups[id] = { n: 1, mode: "radial", ...CENTER, removed: [] }; p.g = id; p.slot = 0; } }

/* ---------- drawing ---------- */
let loaded = 0; const images = {}; for (const f of FABRICS) { const im = new Image(); im.onload = () => { loaded++; tiles.clear(); refresh(); drawLook(); }; // a print drawn before its photo finished loading is drawn again
  im.src = `./fabrics/${f.id}.jpg`; images[f.id] = im; }
const actual = (id) => FABRICS.find((f) => f.id === id).inches;
// With no width chosen, a photo shrinks until each piece's outline only just
// fits on it: cutOf never lets a piece run off, so any tiny width does that.
const LARGEST = 0.01, inches = (id) => doc.widths[id] || LARGEST;
/** Real size of a fabric photo in inches. */
const photo = (f, W = inches(f)) => [W, (W * (images[f].naturalHeight || 1)) / (images[f].naturalWidth || 1)];
/** Drawn shapes show prints at real size, like rectangles; paper pieces use the largest outline a photo supports. */
/** Paper pieces under 2 inches show a print at the scale a 2 inch piece does, so small and large ones of one fabric match. */
const photoOf = (p, W = doc.widths[p.fabric]) => photo(p.fabric, W || (isPoly(p.shape) ? actual(p.fabric) : p.side < 2 && !sized(p.shape) ? cutOf({ shape: p.shape, side: 2, x: 0, y: 0, a: p.a }, ...photo(p.fabric, LARGEST)).W : LARGEST));
/** False for a drawn shape too big for its photo: the print repeats across it, so there is no spot to choose. */
const onPhoto = (p) => { if (!isPoly(p.shape)) return true; const [W] = photoOf(p); return cutOf(p, ...photoOf(p)).W <= W + 1e-6; };
const turn0 = (id) => (isPoly(id) ? 90 : 0); // keeps a print upright on a drawn shape
/** Change a print's scale (0 for largest) without moving what each piece shows. */
function rescale(f, W, centers) {
  const all = doc.pieces.filter((p) => p.fabric === f); centers ??= new Map(all.map((p) => [p.id, cutCenter(p, ...photoOf(p))]));
  if (W) doc.widths[f] = W; else delete doc.widths[f];
  for (const p of all) centerCut(p, ...photoOf(p), ...centers.get(p.id));
}
const world = (sx, sy) => [(sx - innerWidth / 2) / cam.z + cam.x, (sy - innerHeight / 2) / cam.z + cam.y];
function path(c, p) { const v = verts(p); c.beginPath(); c.moveTo(...v[0]); for (let i = 1; i < v.length; i++) c.lineTo(...v[i]); c.closePath(); }
function drawPiece(c, p, alpha = 1) {
  if (p.block) {
    const b = blockOf(p.block), m = c.getTransform(); c.save(); c.globalAlpha = alpha; c.translate(p.x, p.y); c.rotate(((p.rot - 90) * Math.PI) / 180); if (p.flip) c.scale(-1, 1);
    c.imageSmoothingQuality = "high"; c.drawImage(blockPicture(b, Math.hypot(m.a, m.b)), -b.w / 2, -b.h / 2, b.w, b.h); return c.restore();
  }
  c.save(); c.globalAlpha = alpha; path(c, p);
  if (p.fabric[0] === "#") { c.fillStyle = p.fabric; c.fill(); }
  else {
    const im = images[p.fabric]; c.fillStyle = "#777"; if (isRect(p.shape) && im.naturalWidth) {
      c.translate(p.x, p.y); c.rotate(((p.rot - 90) * Math.PI) / 180); c.fillStyle = tiled(c, p.fabric, bigWidth(p.fabric)); c.fill(shapePath(p));
    } else if (!im.complete || !im.naturalWidth) c.fill();
    else if (!onPhoto(p)) { c.translate(p.x, p.y); c.rotate(((p.rot - (p.a || 0)) * Math.PI) / 180); c.fillStyle = tiled(c, p.fabric, bigWidth(p.fabric)); c.fill(); }
    else {
      c.clip(); c.translate(p.x, p.y); c.rotate((p.rot * Math.PI) / 180);
      const c1 = cutOf(p, ...photoOf(p));
      c.rotate((-(p.a || 0) * Math.PI) / 180); c.drawImage(im, -c1.ox - c1.x, -c1.oy - c1.y, c1.W, c1.H);
    }
  }
  c.restore();
}
/** Rectangles, sashing, borders and binding show prints at real size unless Photo shows says otherwise. */
const bigWidth = (f) => doc.widths[f] || actual(f);
/** Backgrounds start as zoomed out as a 45° diamond's largest cutout, so one fabric matches everywhere. */
const leastWidth = (f) => cutOf({ shape: "d45", side: doc.side }, ...photo(f, LARGEST)).W, bgLeast = (s = doc) => leastWidth(s.bg), bgWidth = (s = doc) => s.bgWidth || bgLeast(s);
/** A rectangle in its own upright frame, centred on 0,0. */
const shapePath = (p) => { const [w, h] = rectSize(p.shape), q = new Path2D(); q.rect(-w / 2, -h / 2, w, h); return q; };
const tiles = new Map(); // 2 x 2 mirrored photos (hides the edges), drawn once per fabric and zoom level
function tiled(c, id, width) {
  const im = images[id], [W, H] = photo(id, width), m = c.getTransform(), pw = Math.max(8, Math.min(im.naturalWidth, 1000, Math.round(W * Math.hypot(m.a, m.b)))), ph = Math.max(8, Math.round((pw * H) / W)), key = id + pw;
  let t = tiles.get(key); const part = FABRICS.find((f) => f.id === id).tile;
  if (!t && part) { t = document.createElement("canvas"); t.width = Math.round(pw * part[0]); t.height = Math.round(ph * part[1]); const q = t.getContext("2d"); q.imageSmoothingQuality = "high"; q.drawImage(im, 0, 0, t.width / part[0], t.height / part[1]); if (tiles.size > 24) tiles.delete(tiles.keys().next().value); tiles.set(key, t); }
  if (!t) {
    t = document.createElement("canvas"); t.width = pw * 2; t.height = ph * 2; const q = t.getContext("2d"); q.imageSmoothingQuality = "high";
    for (const i of [0, 1]) for (const j of [0, 1]) { q.setTransform(i ? -1 : 1, 0, 0, j ? -1 : 1, i * pw * 2, j * ph * 2); q.drawImage(im, 0, 0, pw, ph); }
    if (tiles.size > 24) tiles.delete(tiles.keys().next().value); tiles.set(key, t);
  }
  const p = c.createPattern(t, "repeat"); p.setTransform(part ? new DOMMatrix().scale((W * part[0]) / t.width, (H * part[1]) / t.height) : new DOMMatrix().scale(W / pw, H / ph)); return p;
}
const cloth = (c, f, width) => (f[0] === "#" ? f : images[f]?.naturalWidth ? tiled(c, f, width || bigWidth(f)) : "#999");
function drawBg(c, x, y, w, h, s = doc) { c.fillStyle = cloth(c, s.bg, s.bg[0] !== "#" && images[s.bg]?.naturalWidth ? bgWidth(s) : 0); c.fillRect(x, y, w, h); }
const prints = new Map(); // finished pictures of blocks, redrawn only when a block or the zoom changes
const lookOf = (b) => [b.w, b.h, sceneOf(b), b.pieces.filter((p) => p.block).map((p) => lookOf(blockOf(p.block)))];
function blockPicture(b, scale) {
  const { w, h } = b, k = Math.min(1600 / Math.max(w, h), 2 ** (Math.ceil(Math.log2(Math.max(2, scale)) * 2) / 2)), key = b.id + "@" + Math.round(k * 100), look = JSON.stringify([k, loaded, doc.side, doc.widths, lookOf(b)]);
  const old = prints.get(key); if (old?.look === look) return old.t;
  const t = document.createElement("canvas"); t.width = Math.round(w * k); t.height = Math.round(h * k); const c = t.getContext("2d"); c.scale(t.width / w, t.height / h); c.translate(w / 2, h / 2); c.lineJoin = "round";
  drawBg(c, -w / 2, -h / 2, w, h, b); for (const p of b.pieces) { drawPiece(c, p); c.lineWidth = Math.max(1 / k, 0.02); c.strokeStyle = "rgba(0,0,0,.35)"; path(c, p); c.stroke(); }
  prints.delete(key); if (prints.size > 24) prints.delete(prints.keys().next().value); prints.set(key, { look, t }); return t;
}
function drawLayout(c, L, fab, skip, { w, h } = cell()) {
  const m = c.getTransform(), scale = Math.hypot(m.a, m.b), e = 0.4 / scale; // a hair of overlap hides joins between copies
  const box = (x, y, a, b, rot, f) => { c.save(); c.translate(x, y); c.rotate((rot * Math.PI) / 180); c.fillStyle = cloth(c, f); c.fillRect(-a / 2 - e, -b / 2 - e, a + 2 * e, b + 2 * e); c.restore(); };
  for (const t of L.tris) { c.save(); c.beginPath(); t.pts.forEach((p) => c.lineTo(...p)); c.closePath(); c.fillStyle = cloth(c, t.fabric); c.fill(); c.restore(); }
  for (const q of L.cells) {
    if (q.key === skip) continue; const b = q.b === PLAIN ? null : blockOf(q.b); if (!b) { box(q.x, q.y, w, h, q.rot, fab); continue; }
    c.save(); c.translate(q.x, q.y); c.rotate((q.rot * Math.PI) / 180); if (q.flip) c.scale(-1, 1); c.imageSmoothingQuality = "high"; c.drawImage(blockPicture(b, scale), -w / 2 - e, -h / 2 - e, w + 2 * e, h + 2 * e); c.restore();
  }
  for (const q of L.rects) box(q.x, q.y, q.w, q.h, 0, q.fabric);
}
/** Around an open block: the same quilt setting, with this block in the middle the right way up. */
function drawNeighbors() {
  const { w, h } = blockOf(doc.open), t = { ...(doc.set || newSet(doc.open)), cells: {} }; if (t.main !== doc.open && t.other !== doc.open) t.other = ""; else if (t.other === doc.open) t.other = t.main; t.main = doc.open; cleanSet(t, doc.blocks);
  const on = setKind(t, w, h) === "point", size = on ? 3 : 5, L = layout({ ...t, cols: size, rows: size, border: 0 }, w, h);
  g.save(); g.globalAlpha = 0.5; if (on) g.rotate(-Math.PI / 4); drawLayout(g, { ...L, tris: [], rects: L.rects.filter((q) => q.label !== "End filler") }, t.fab, on ? "1,1" : "2,2", { w, h }); g.restore();
}
function drawBinding(c) {
  const b = doc.binding, o = doc.outline; if (!b || doc.open || !o.on) return; const t = b.show;
  turned(c, () => { c.beginPath(); c.rect(-o.w / 2 - t, -o.h / 2 - t, o.w + 2 * t, o.h + 2 * t); c.rect(-o.w / 2, -o.h / 2, o.w, o.h); c.fillStyle = cloth(c, b.fabric); c.fill("evenodd"); });
}
/** Run fn with the canvas turned to match the outline. */
const turned = (c, fn) => { c.save(); c.rotate(((doc.outline.a || 0) * Math.PI) / 180); fn(); c.restore(); };
/** Upright size of the box around the turned outline. */
const outlineBox = () => { const e = doc.binding && !doc.open ? 2 * doc.binding.show : 0, { a = 0 } = doc.outline, w = doc.outline.w + e, h = doc.outline.h + e, t = (a * Math.PI) / 180, c = Math.abs(Math.cos(t)), s = Math.abs(Math.sin(t)); return [w * c + h * s, w * s + h * c]; };
const felt = (() => { const t = document.createElement("canvas"); t.width = t.height = 160; const c = t.getContext("2d"); c.fillStyle = "#33433f"; c.fillRect(0, 0, 160, 160); for (let i = 0; i < 1500; i++) { c.strokeStyle = i % 2 ? "rgba(255,255,255,.035)" : "rgba(0,0,0,.07)"; const x = Math.random() * 160, y = Math.random() * 160, a = Math.random() * 6.3; c.beginPath(); c.moveTo(x, y); c.lineTo(x + Math.cos(a) * 7, y + Math.sin(a) * 7); c.stroke(); } return t; })();
let queued = false;
function refresh() { if (!queued) { queued = true; requestAnimationFrame(() => { queued = false; aim(); draw(); }); } }
function draw() {
  const r = devicePixelRatio || 1, W = innerWidth, H = innerHeight;
  if (cv.width !== Math.round(W * r) || cv.height !== Math.round(H * r)) { cv.width = Math.round(W * r); cv.height = Math.round(H * r); }
  g.setTransform(r, 0, 0, r, 0, 0); g.fillStyle = g.createPattern(felt, "repeat"); g.fillRect(0, 0, W, H);
  g.translate(W / 2, H / 2); g.scale(cam.z, cam.z); g.translate(-cam.x, -cam.y);
  const px = 1 / cam.z, o = doc.outline, [x0, y0] = world(0, 0);
  if (doc.open && repeats) drawNeighbors();
  if (o.on) turned(g, () => drawBg(g, -o.w / 2, -o.h / 2, o.w, o.h)); else drawBg(g, x0, y0, W * px, H * px);
  g.lineJoin = "round"; if (setOn()) drawLayout(g, quiltLayout(), doc.set.fab);
  let board = doc.pieces, red = bad; editPlan = null;
  if (tool === "edit") { // the pieces being changed, as they will be
    findNib(); if (nib) { editPlan = planOf(moved()); if (editPlan) { board = board.map((p) => (edit.who.has(p.id) ? recast(p, editPlan) : p)); red = new Set(); board.forEach((p, i) => board.forEach((q, j) => { if (i !== j && edit.who.has(p.id) && overlaps(p, q)) { red.add(p.id); red.add(q.id); } })); for (const p of board) if (bad.has(p.id) && !edit.who.has(p.id) && doc.pieces.some((q) => q.id !== p.id && !edit.who.has(q.id) && overlaps(p, q))) red.add(p.id); } }
    if (!edit.pid) { const f = lastFabric(edit.id) || lastFabric(edit.past[0]?.id) || current, lone = { shape: edit.id, side: 1, ...edit.base, id: "", fabric: f, u: 0.5, v: 0.5, a: turn0(edit.id) }; board = [...board, editPlan ? recast(lone, editPlan) : lone]; }
  }
  for (const p of board) { drawPiece(g, p); g.lineWidth = px; g.strokeStyle = "rgba(0,0,0,.45)"; path(g, p); g.stroke(); }
  const flag = (p) => { path(g, p); g.fillStyle = "rgba(255,40,30,.45)"; g.fill(); g.lineWidth = 2.5 * px; g.strokeStyle = "#ff3b2e"; g.stroke(); };
  for (const p of board) if (red.has(p.id)) flag(p);
  drawBinding(g);
  if (o.on) { g.setLineDash([8 * px, 5 * px]); for (const [c, w] of [["rgba(0,0,0,.7)", 4], ["#f0b445", 2]]) { g.strokeStyle = c; g.lineWidth = w * px; turned(g, () => g.strokeRect(-o.w / 2, -o.h / 2, o.w, o.h)); } g.setLineDash([]); }
  const glow = (list) => { for (const [c, w] of [["rgba(0,0,0,.8)", 5], [trash && !menuFor ? "#ff3b2e" : "#f0b445", 2.5]]) for (const p of list) { path(g, p); g.strokeStyle = c; g.lineWidth = w * px; g.stroke(); } };
  if (sel.size && !hand) for (const [c, w] of [["rgba(0,0,0,.8)", 5], ["#7fd0ff", 3]]) for (const p of selected()) { path(g, p); g.strokeStyle = c; g.lineWidth = w * px; g.stroke(); }
  if (menuFor) { if (menuWhole !== "sel") glow(targets()); }
  else if (!hand && hover && !marquee) { const list = mods.shift ? [hover] : groupOf(hover); if (trash) for (const p of list) { path(g, p); g.fillStyle = "rgba(255,40,30,.45)"; g.fill(); } glow(list); }
  if (setOn()) { const { w, h } = cell(), key = cellFor || (!hand && !hover && !trash && mouse.in ? cellAt(...world(mouse.x, mouse.y))?.key : null), q = key && quiltLayout().cells.find((c) => c.key === key);
    if (q) { g.save(); g.translate(q.x, q.y); g.rotate((q.rot * Math.PI) / 180); for (const [c, l] of [["rgba(0,0,0,.8)", 5], ["#f0b445", 2.5]]) { g.strokeStyle = c; g.lineWidth = l * px; g.strokeRect(-w / 2, -h / 2, w, h); } g.restore(); } }
  if (tool || hand || pens.always) drawGrid(px);
  if (tool) drawTool(px);
  for (const q of ghosts) { if (q.dup) continue; drawPiece(g, q, 0.82); if (q.bad) flag(q); else { path(g, q); g.lineWidth = 2 * px; g.strokeStyle = "#fff"; g.stroke(); } }
  if (land?.edge) { g.beginPath(); g.moveTo(...land.edge[0]); g.lineTo(...land.edge[1]); g.strokeStyle = "#3dffc0"; g.lineWidth = 4 * px; g.stroke(); }
  if (hand) { // symmetry center and spokes
    g.strokeStyle = "rgba(240,180,69,.9)"; g.lineWidth = 1.5 * px; g.beginPath(); g.arc(sym.cx, sym.cy, 6 * px, 0, 7); g.moveTo(sym.cx - 11 * px, sym.cy); g.lineTo(sym.cx + 11 * px, sym.cy); g.moveTo(sym.cx, sym.cy - 11 * px); g.lineTo(sym.cx, sym.cy + 11 * px); g.stroke();
  }
  if (marquee) { const [a, b, c, d] = marquee; g.setTransform(r, 0, 0, r, 0, 0); g.fillStyle = "rgba(127,208,255,.15)"; g.fillRect(a, b, c - a, d - b); g.strokeStyle = "#7fd0ff"; g.lineWidth = 1.5; g.strokeRect(a, b, c - a, d - b); }
  if (tool) toolLabel(r);
  const n = ghosts.filter((q) => q.bad).length;
  if (n !== draw.n) { draw.n = n; warn(); }
}

/* ---------- drawing and slicing ---------- */
const MINE = "super-flannel-board-shapes", PENS = "super-flannel-board-drawing", LENGTHS = [0, 0.5, 1, 1.5, 2, 3, 4, 6];
const isFab = (f) => FABRICS.some((x) => x.id === f) || /^#[0-9a-f]{6}$/i.test(f || "");
let picking = false, boxNew = false; // picking: the fabric picker is open in the My shapes tab
let mine = []; // My shapes, kept on this computer: [{ id, name, fabric }], fabric being the last one it was cut from
const readMine = () => { try { mine = JSON.parse(localStorage.getItem(MINE)).filter((q) => isPoly(q.id) && shapeOf(q.id)).map((q) => ({ id: q.id, name: String(q.name || "Shape").slice(0, 40), ...(isFab(q.fabric) && { fabric: q.fabric }) })); } catch {} };
readMine(); addEventListener("storage", (e) => { if (e.key === MINE) { readMine(); panel(); } }); // another window changed them
let pens = { on: { paper: false, blocks: false, shapes: true }, snap: true, kind: "size", size: 1, across: 3, down: 10, len: "pick", pick: 0 };
const okPens = (q) => ({ always: q.always === true, on: { paper: !!q.on?.paper, blocks: !!q.on?.blocks, shapes: q.on?.shapes !== false }, snap: q.snap !== false, kind: q.kind === "even" ? "even" : "size", size: Math.min(24, Math.max(0.25, +q.size || 1)), across: Math.min(60, Math.max(1, Math.round(+q.across) || 3)), down: Math.min(60, Math.max(1, Math.round(+q.down) || 10)), len: q.len === "type" ? "type" : "pick", pick: LENGTHS.includes(+q.pick) ? +q.pick : 0 });
try { pens = okPens({ ...pens, ...JSON.parse(localStorage.getItem(PENS)) }); } catch {}
let tool = null, draft = [], nib = null, typed = "", edit = null, editPlan = null; // edit: the drawn shape being changed, with its corners in draft; editPlan: how it looks with the held corner here
const keep = (key, v) => { try { localStorage.setItem(key, JSON.stringify(v)); } catch { toast("Could not save that on this computer"); } };
const saved = (id) => { if (!isPoly(id)) return null; const f = form(id), m = form(mirrored(id)); return mine.find((q) => [f, m].includes(form(q.id))); };
const titleOf = (id) => saved(id)?.name || shapeOf(id).name;
const lastFabric = (id) => saved(id)?.fabric || doc.pieces.find((p) => alike(p, { shape: id }))?.fabric;
function usedFabric(id, f) { const q = saved(id); if (q && q.fabric !== f && isFab(f)) { q.fabric = f; keep(MINE, mine); } }
/** The little window in My shapes: the chosen shape in its fabric, or just the fabric while drawing. */
function drawLook() {
  if (tab !== "shapes" || picking) return; const c = $("lookPic"), x = c.getContext("2d"), one = !tool && isPoly(shape), f = (one && hand?.shape === shape && hand.fabric) || current; x.setTransform(1, 0, 0, 1, 0, 0); x.clearRect(0, 0, 144, 144); x.translate(72, 72);
  const p = one ? { shape, rot: 90, side: 1, u: hand?.u ?? 0.5, v: hand?.v ?? 0.5, a: hand?.a ?? 90 } : { shape: "rect:4x4", rot: 90, side: 1 }, b = shapeOf(p.shape).box, k = 136 / Math.max(b.w, b.h); x.scale(k, k); x.lineJoin = "round";
  const q = { ...p, x: b.y + b.h / 2, y: -(b.x + b.w / 2), fabric: f }; drawPiece(x, q); path(x, q); x.lineWidth = 2 / k; x.strokeStyle = "rgba(243,236,221,.7)"; x.stroke();
  $("lookName").textContent = fabName(f); $("lookFor").textContent = one ? titleOf(shape) : "Next shape you draw";
}
function keepShape(id) { let i = 1; while (mine.some((q) => q.name === "Shape " + i)) i++; mine.push({ id, name: "Shape " + i, fabric: lastFabric(id) || current }); keep(MINE, mine); panel(); toast(`Shape ${i} is in My shapes`); }
function dropTool() { tool = null; draft = []; nib = null; typed = ""; edit = null; }
function setTool(t, ready) {
  if (hand?.from) cancelHand(); const off = !t || t === tool; hand = null; sel = new Set(); hover = null; trash = false; closePops(); dropTool();
  if (!off) { tool = t; setTab("shapes"); ready?.(); } pointer(); panel(); refresh();
}
function setPen(patch) { pens = okPens({ ...pens, ...patch }); keep(PENS, pens); panel(); refresh(); }
/** Undo one step of a drawing. Returns false when there is nothing to take back. */
function penBack() {
  if (tool === "edit") { if (edit.held < 0) return false; draft = edit.was; edit.held = -1; } else { if (!draft.length) return false; draft.pop(); }
  typed = ""; panel(); refresh(); return true;
}
const spinTurn = ([x, y]) => { const t = ((doc.outline.a || 0) * Math.PI) / 180; return [x * Math.cos(t) - y * Math.sin(t), x * Math.sin(t) + y * Math.cos(t)]; };
const outlineCorners = () => { const { w, h } = doc.outline; return [[-w / 2, -h / 2], [w / 2, -h / 2], [w / 2, h / 2], [-w / 2, h / 2]].map(spinTurn); };
const ring = (v) => v.map((a, i) => [a, v[(i + 1) % v.length]]);
/** The grid is for drawing, slicing and placing. Each tab remembers whether it is on. */
const gridOn = () => pens.always || pens.on[tab]; // always: on in every tab, and drawn with an empty hand too
const gridNow = () => (gridOn() ? { ...gridLines(pens, doc.outline.w, doc.outline.h), turn: doc.outline.a || 0 } : null);
/** Snapping only works on a grid you can see, so turning it on shows the grid. */
const snapGrid = () => (pens.snap ? gridNow() : null);
function toggleSnap() { setPen(gridOn() ? { snap: !pens.snap } : { on: { ...pens.on, [tab]: true }, snap: true }); toast(pens.snap ? "Snapping to the grid" : "Not snapping to the grid"); }
function setGrid(on, always = false) { setPen({ always, on: { ...pens.on, [tab]: on } }); if (!tool && !hand || always) toast(always ? "Grid always showing, in every tab" : on ? "Grid on. It shows while you draw, slice or place" : "Grid off"); }
const toggleGrid = () => (pens.always ? setGrid(false) : pens.on[tab] ? setGrid(true, true) : setGrid(true)); // off, on, always
function drawGrid(px) { const L = gridEdges(gridNow()); for (const [c, w] of [["rgba(255,255,255,.35)", 2], ["rgba(20,40,60,.55)", 0.8]]) { g.beginPath(); for (const [a, b] of L) { g.moveTo(...a); g.lineTo(...b); } g.strokeStyle = c; g.lineWidth = w * px; g.stroke(); } }
const gridEdges = (q) => (q ? [...q.x.map((x) => [[x, -doc.outline.h / 2], [x, doc.outline.h / 2]]), ...q.y.map((y) => [[-doc.outline.w / 2, y], [doc.outline.w / 2, y]])].map((l) => l.map(spinTurn)) : []);
const lineLength = () => (tool !== "draw" ? 0 : pens.len === "type" ? readInches(typed) : pens.pick);
function findNib() {
  const held = tool === "edit" ? edit.held : -1; if (!mouse.in || (tool === "edit" && held < 0)) return (nib = null);
  const [x, y] = world(mouse.x, mouse.y), own = tool === "edit" ? draft.filter((_, i) => i !== held) : draft, from = tool === "edit" ? draft.at(held - 1) : draft.at(-1) || null, grid = snapGrid(), corners = [[sym.cx, sym.cy], ...own], edges = [];
  for (const p of doc.pieces) { if (edit && p.id === edit.pid) continue; const v = verts(p); corners.push(...v); edges.push(...ring(v)); }
  if (doc.outline.on) { corners.push(...outlineCorners()); edges.push(...ring(outlineCorners())); }
  if (tool !== "edit") for (const p of draft) corners.push(...lineCopies(p, [p[0] + 1, p[1]], sym).map((l) => l[0]));
  if (sym.mode === "mirror") for (let k = 0; k < sym.n; k++) { const t = (Math.PI * k) / sym.n + Math.PI / 2, c = Math.cos(t) * 200, s = Math.sin(t) * 200; edges.push([[sym.cx - c, sym.cy - s], [sym.cx + c, sym.cy + s]]); }
  if (held >= 0) { corners.length = 1; for (const [a] of edges) corners.push(a); return (nib = nudge({ x, y, was: edit.from, prev: draft.at(held - 1), next: draft[(held + 1) % draft.length], corners, edges, grid, gridEdges: gridEdges(grid), turn: doc.outline.a || 0, level: level(), reach: 11 / cam.z })); }
  return (nib = pen({ x, y, from, corners, edges, grid, gridEdges: gridEdges(grid), turn: doc.outline.a || 0, step, level: level(), length: lineLength(), reach: 11 / cam.z, close: tool === "draw" && draft.length > 2 ? draft[0] : null }));
}
function penClick() {
  if (tool === "edit") return editClick(); findNib(); if (!nib) return; const p = [nib.x, nib.y], last = draft.at(-1), apart = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  if (tool === "slice") { if (!last) draft = [p]; else if (apart(last, p) < 0.05) return; else { draft = []; sliceAlong(last, p); } panel(); return refresh(); }
  if (draft.length > 2 && apart(p, draft[0]) < 1e-3) return finishDraw(); if (last && apart(last, p) < 0.05) return;
  if (draft.length > 1 && ring(draft).slice(0, -2).some(([a, b]) => meet(last, p, a, b))) return toast("Lines in a shape cannot cross");
  if (draft.length >= 60) return toast("That is as many corners as a shape can have"); draft.push(p); typed = ""; panel(); refresh();
}
function finishDraw() {
  if (draft.length < 3) return toast("A shape needs at least three corners");
  const lead = simple(draft) && asPiece(draft); if (!lead) return toast(simple(draft) ? "That shape is too small" : "Closing here would cross a line");
  const all = copies({ ...lead, fabric: current, u: Math.random(), v: Math.random(), a: turn0(lead.shape) }, sym), fresh = all.filter((q) => !doc.pieces.some((p) => same(p, q))); if (!fresh.length) return toast("There is already a piece here");
  draft = []; typed = ""; addSets([{ sym: symOf(sym), removed: all.filter((q) => !fresh.includes(q)).map((q) => q.slot), pieces: fresh }]);
  const poly = isPoly(lead.shape), inward = poly && !convex(polyOf(lead.shape)); if (poly) { drawn = shape = lead.shape; if (saved(lead.shape)) usedFabric(lead.shape, current); else keepShape(lead.shape); }
  if (inward) toast(`${titleOf(lead.shape)} has an inward corner, which is harder to sew`); else if (!poly) toast(`Placed as a ${rectSize(lead.shape).map(long).join(" × ")} in rectangle`); panel();
}
const addSets = (sets, gone = []) => commit(() => {
  for (const p of doc.pieces) if (gone.includes(p.id)) doc.groups[p.g].removed.push(p.slot); doc.pieces = doc.pieces.filter((p) => !gone.includes(p.id));
  for (const s of sets) { const id = uid(); doc.groups[id] = { ...s.sym, removed: s.removed }; for (const { shape, x, y, rot, side, fabric, u, v, a, slot } of s.pieces) doc.pieces.push({ id: uid(), g: id, slot, shape, x, y, rot, side, fabric, u, v, a: a || 0 }); }
});
function sliceAlong(a, b) {
  const { cut: gone, sets } = slice(doc.pieces, doc.groups, a, b, sym);
  if (!gone.length) return toast(doc.pieces.some((p) => p.block) ? "Nothing to slice there. To slice inside a block, open it first" : "Draw the line across a piece to slice it");
  addSets(sets, gone); toast(`${gone.length === 1 ? "1 piece" : gone.length + " pieces"} sliced into ${sets.reduce((n, s) => n + s.pieces.length, 0)}`);
}
/** Change the corners of a drawn shape. Pieces change at once, every copy with them, and each corner is one undo step. */
function startEdit(id, p) {
  const base = p ? { x: p.x, y: p.y, rot: p.rot } : { x: Math.round(cam.x), y: Math.round(cam.y), rot: 90 }, back = mirrored(id), who = new Map();
  for (const scene of scenes()) for (const q of scene.pieces) if (q.shape === id || q.shape === back) who.set(q.id, id !== back ? q.shape === back : !!p && q.g === p.g && twin(scene.groups[q.g], q.slot) !== twin(scene.groups[q.g], p.slot)); // piece: is it the mirror image?
  const kept = mine.filter((q) => q.id === id || q.id === back).map((q) => ({ q, flip: q.id !== id, ids: [q.id] })); lineage.push(...kept);
  setTool(null); setTool("edit", () => { edit = { id, base, pid: p?.id, who, kept, held: -1, was: null, past: [] }; draft = verts({ shape: id, side: 1, ...base }); });
}
const scenes = () => [doc, doc.home, ...doc.blocks].filter(Boolean), lineage = []; // every form a saved shape has had, so Undo can take it back too
/** The new outline as a shape, and how far its middle moved; null when it cannot be cut out. */
function planOf(corners) {
  const v = clean(corners), { base } = edit, t = (base.rot * Math.PI) / 180, c = Math.cos(t), s = Math.sin(t); if (v.length < 3 || !simple(v) || area(v) < 0.02) return null;
  const l = v.map(([x, y]) => [c * (x - base.x) + s * (y - base.y), -s * (x - base.x) + c * (y - base.y)]), [mx, my] = centroid(l), next = polyId(l); return shapeOf(next) && { v, next, back: mirrored(next), mx, my };
}
/** A piece with the new outline. Its other corners, and the print on it, stay where they are. */
function recast(p, plan) {
  const flip = edit.who.get(p.id), my = flip ? -plan.my : plan.my, { mx } = plan, t = (p.rot * Math.PI) / 180, q = { ...p, shape: flip ? plan.back : plan.next, x: p.x + Math.cos(t) * mx - Math.sin(t) * my, y: p.y + Math.sin(t) * mx + Math.cos(t) * my };
  if (p.fabric[0] !== "#" && images[p.fabric]?.naturalWidth && onPhoto(p) && onPhoto(q)) { const w = cutOf(p, ...photoOf(p)), a = ((p.a || 0) * Math.PI) / 180, W = photoOf(q); Object.assign(q, centerCut(q, ...W, (w.x + w.ox + Math.cos(a) * mx - Math.sin(a) * my) / W[0], (w.y + w.oy + Math.sin(a) * mx + Math.cos(a) * my) / W[1])); }
  return q;
}
function applyEdit(corners) {
  const plan = planOf(corners); if (!plan) { toast(simple(corners) ? "That is not a shape that can be cut out" : "Lines in a shape cannot cross"); return false; }
  const old = { id: edit.id, base: edit.base, draft: edit.held >= 0 ? edit.was : draft, board: edit.who.size > 0 }, t = (edit.base.rot * Math.PI) / 180;
  edit.held = -1; nib = null; draft = plan.v; if (plan.next === edit.id) { panel(); refresh(); return true; }
  edit.past.push(old); edit.id = plan.next; edit.base = { ...old.base, x: old.base.x + Math.cos(t) * plan.mx - Math.sin(t) * plan.my, y: old.base.y + Math.sin(t) * plan.mx + Math.cos(t) * plan.my };
  if (shape === old.id || shape === mirrored(old.id)) shape = plan.next; drawn = plan.next; for (const k of edit.kept) { k.q.id = k.flip ? plan.back : plan.next; k.ids.push(k.q.id); } keep(MINE, mine);
  if (old.board) commit(() => { for (const scene of scenes()) scene.pieces = scene.pieces.map((p) => (edit.who.has(p.id) ? recast(p, plan) : p)); }); else { panel(); refresh(); } return true;
}
/** Undo while editing: the last corner goes back. Returns false when the board has nothing to undo for it. */
function editBack() {
  const q = edit.past.pop(), now = edit.id; edit.id = q.id; edit.base = q.base; draft = q.draft; if (shape === now) shape = q.id; drawn = q.id;
  for (const k of edit.kept) k.q.id = k.flip ? mirrored(q.id) : q.id; keep(MINE, mine); return q.board;
}
/** After Undo or Redo, saved shapes take the form that is on the board again. */
function followBoard() {
  const on = new Set(scenes().flatMap((q) => q.pieces.map((p) => p.shape))), has = (id) => on.has(id) || on.has(mirrored(id)); let n = 0;
  for (const k of lineage) if (mine.includes(k.q) && !has(k.q.id)) { const id = k.ids.findLast(has); if (id) { if (shape === k.q.id) shape = drawn = id; k.q.id = id; n++; } } if (n) { keep(MINE, mine); panel(); }
}
const mids = () => draft.map((a, i) => { const b = draft[(i + 1) % draft.length]; return [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]; });
const grab = (list, r) => { const [x, y] = world(mouse.x, mouse.y); let best = -1, d = r / cam.z; list.forEach((p, i) => { const k = Math.hypot(p[0] - x, p[1] - y); if (k < d) { d = k; best = i; } }); return best; };
const moved = () => draft.map((p, i) => (i === edit.held ? [nib.x, nib.y] : p));
function editClick() {
  if (edit.held >= 0) { findNib(); if (nib) applyEdit(moved()); return; }
  let i = grab(draft, 13); const was = [...draft]; if (i < 0) { const m = grab(mids(), 13); if (m < 0) { if (!contains({ shape: edit.id, side: 1, ...edit.base }, ...world(mouse.x, mouse.y))) setTool(null); return; } draft.splice(m + 1, 0, mids()[m]); i = m + 1; }
  edit.was = was; edit.held = i; edit.from = draft[i]; panel(); refresh();
}
function toolKey(e) {
  if (e.target.matches?.("input,select")) { if (e.key === "Escape" || (e.key === "Enter" && e.target.id === "lenType")) { e.target.blur(); return true; } return false; }
  if (e.ctrlKey || e.altKey) return false; const typing = tool === "draw" && pens.len === "type" && draft.length;
  if (typing && (/^[\d./-]$/.test(e.key) || (e.key === " " && typed))) { typed = (typed + e.key).slice(0, 10); panel(); refresh(); return true; }
  if (e.key === "Backspace" || e.key === "Delete") {
    if (typed) { typed = typed.slice(0, -1); panel(); refresh(); } else if (tool === "edit") { const i = edit.held >= 0 ? edit.held : grab(draft, 13); if (i >= 0) { if (draft.length < 4) toast("A shape needs at least three corners"); else applyEdit(draft.filter((_, k) => k !== i)); refresh(); } } else penBack();
    return true;
  }
  if (e.key === "Enter") { if (e.repeat) return true; if (tool === "edit") { if (edit.held >= 0) editClick(); if (edit.held < 0) setTool(null); } else if (typed) penClick(); else if (tool === "draw" && draft.length) finishDraw(); return true; }
  if (e.key === "Escape") { if (popped()) return false; if (tool === "edit" && penBack()) return true; if (tool !== "edit" && draft.length) { draft = []; typed = ""; panel(); refresh(); } else setTool(null); return true; }
  return false;
}
function drawTool(px) {
  const line = (pts, color, w, close) => { g.beginPath(); pts.forEach((p) => g.lineTo(...p)); if (close) g.closePath(); g.strokeStyle = color; g.lineWidth = w * px; g.stroke(); }, dot = ([x, y], r, fill) => { g.beginPath(); g.arc(x, y, r * px, 0, 7); g.fillStyle = fill; g.fill(); g.strokeStyle = "#0e1514"; g.lineWidth = 1.5 * px; g.stroke(); };
  if (tool !== "edit") findNib(); const tip = nib && [nib.x, nib.y];
  if (nib?.edge) line(nib.edge, "#3dffc0", 3);
  if (tool === "edit") {
    const v = draft.map((p, i) => (i === edit.held && tip ? tip : p)); if (tip && !editPlan) line(v, "#ff3b2e", 2.5, true); // cannot be put down here
    if (edit.held >= 0) { // the two lines that met here, carried on past the corner
      [draft.at(edit.held - 1), draft[(edit.held + 1) % draft.length]].forEach((a, i) => { const b = edit.from, l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, on = nib?.rail === i, far = [a[0] + ((b[0] - a[0]) / l) * 200, a[1] + ((b[1] - a[1]) / l) * 200]; g.setLineDash([7 * px, 6 * px]); line([a, far], "rgba(14,21,20,.75)", on ? 4.5 : 3); line([a, far], on ? "#3dffc0" : "#f3ecdd", on ? 2.5 : 1.2); g.setLineDash([]); });
    }
    if (edit.held < 0) for (const p of mids()) dot(p, 4, "#a9b5ab"); v.forEach((p, i) => dot(p, i === edit.held ? 8 : 6.5, i === edit.held ? "#3dffc0" : "#f3ecdd")); return;
  }
  const pts = tip && draft.length ? [...draft, tip] : draft;
  if (pts.length > 1) for (const op of opsNow().reverse()) { const v = pts.map((p) => op(p)), first = op.first; if (tool === "draw" && v.length > 2) { g.beginPath(); v.forEach((p) => g.lineTo(...p)); g.closePath(); g.fillStyle = first ? "rgba(240,180,69,.3)" : "rgba(255,255,255,.18)"; g.fill(); } line(v, "#0e1514", first ? 5 : 4); line(v, first ? (tool === "slice" ? "#ff8a5c" : "#f0b445") : "#fff", first ? 2.5 : 1.5); }
  draft.forEach((p, i) => dot(p, i === 0 && nib?.kind === "corner" && draft.length > 2 && Math.hypot(tip[0] - p[0], tip[1] - p[1]) < 1e-3 ? 9 : 5, i ? "#f3ecdd" : "#3dffc0"));
  if (tip) dot(tip, 4.5, { corner: "#3dffc0", grid: "#9fd0ff", edge: "#3dffc0" }[nib.kind] || "#f3ecdd");
  g.strokeStyle = "rgba(240,180,69,.9)"; g.lineWidth = 1.5 * px; g.beginPath(); g.arc(sym.cx, sym.cy, 6 * px, 0, 7); g.moveTo(sym.cx - 11 * px, sym.cy); g.lineTo(sym.cx + 11 * px, sym.cy); g.moveTo(sym.cx, sym.cy - 11 * px); g.lineTo(sym.cx, sym.cy + 11 * px); g.stroke();
}
/** One function per symmetry copy, taking a point to its place in that copy. */
const opsNow = () => ops(sym).map((op, i) => Object.assign((p) => pointCopy(op, p, sym), { first: !i }));
/** The length and angle of the line being drawn, beside the pen. */
function toolLabel(r) {
  const from = tool === "edit" ? edit.held >= 0 && (nib?.rail === 1 ? draft[(edit.held + 1) % draft.length] : draft.at(edit.held - 1)) : draft.at(-1); if (!nib || !from) return; const dx = nib.x - from[0], dy = nib.y - from[1], n = Math.hypot(dx, dy); if (n < 0.05) return;
  const text = `${long(n)} in   ${+mod((-Math.atan2(dy, dx) * 180) / Math.PI, 360).toFixed(1) % 360}°`, x = (nib.x - cam.x) * cam.z + innerWidth / 2 + 16, y = (nib.y - cam.y) * cam.z + innerHeight / 2 - 18;
  g.setTransform(r, 0, 0, r, 0, 0); g.font = '600 14px "Barlow","Inter","Noto Sans",system-ui,sans-serif'; const w = g.measureText(text).width; g.fillStyle = "rgba(14,21,20,.92)"; g.beginPath(); g.roundRect(x - 7, y - 16, w + 14, 23, 6); g.fill(); g.fillStyle = "#f3ecdd"; g.fillText(text, x, y);
}
const toolKeys = () => (tool === "edit" ? [["Click", edit.held < 0 ? "Pick up a corner, or add one" : "Put the corner down"], ["Del", "Remove a corner"], ...(edit.held < 0 ? [["Click away", "Done"], ["Ctrl Z", "Take back a corner"]] : [["Esc", "Put it back"]])] : tool === "slice" ? [["Click", draft.length ? "End the cut" : "Start a cut"], ["Backspace", "Start again"]] : [["Click", draft.length ? "Next corner" : "First corner"], ["Enter", "Close the shape"], ["Backspace", "Take back a corner"]])
  .concat([["G", "Grid"], ["N", "Snap to grid"], ...(tool === "edit" ? [] : [["C", "Angle snap"], ["X", "More copies, Shift for fewer"], ["R", "Rotated or mirrored copies"], ["F", "Center on spot at cursor"]]), ["Alt", tool === "edit" ? "Follow lines only" : "Edges only"], ["Ctrl Alt", "No snapping"], ...(tool === "edit" ? [] : [["Esc", draft.length ? "Drop this line" : "Put the tool away"]])]);
const toolStatus = () => (tool === "edit" ? (edit.held < 0 ? "Click a corner to move it, or a small dot to add one. Click away when done" : "Follow a dashed line to keep that side straight") : tool === "slice" ? (draft.length ? "Click where the cut ends" : "Slice: click where the cut starts") : !draft.length ? "Draw: click the first corner" : draft.length < 3 ? "Click the next corner" : "Click the first corner again to close the shape");
function drawMine(made) {
  const count = (id) => (made[id] || 0) + (mirrored(id) === id ? 0 : made[mirrored(id)] || 0), seen = new Set(), loose = []; // shapes on the board, from slicing or another computer, that are not saved
  for (const id of Object.keys(made)) if (isPoly(id) && !saved(id) && !seen.has(form(id))) { seen.add(form(id)); seen.add(form(mirrored(id))); loose.push(id); }
  $("mine").innerHTML = `<div class="row"><button data-pen="draw" class="${tool === "draw" ? "on" : ""}"><kbd>P</kbd> Draw</button><button data-pen="slice" class="${tool === "slice" ? "on" : ""}"><kbd>S</kbd> Slice</button></div>${mine.length ? `<div class="thumbs">${mine.map((q, i) => { const n = count(q.id), name = esc(q.name); return `<div class="thumb ${shape === q.id && !tool ? "on" : ""}"><button data-shape="${q.id}" title="Place ${name}" aria-label="Place ${name}">${shapeIcon(q.id)}${n ? `<em>${n}</em>` : ""}</button><button class="edit" data-mine="${i}" title="Change ${name}" aria-label="Change ${name}">✎</button><span>${name}</span></div>`; }).join("")}</div>` : `<p>Shapes you draw are kept here, for every quilt on this computer.</p>`}${loose.length ? `<h3>In this ${doc.open ? "block" : "quilt"}</h3><div class="thumbs">${loose.map((id) => `<div class="thumb ${shape === id && !tool ? "on" : ""}"><button data-shape="${id}" title="Place this shape" aria-label="Place this shape">${shapeIcon(id)}<em>${count(id)}</em></button><button class="edit" data-keep="${id}" title="Save to My shapes" aria-label="Save to My shapes">+</button></div>`).join("")}</div>` : ""}`;
  $("gridVal").textContent = pens.always ? "Always" : pens.on[tab] ? "On" : "Off"; $("snapVal").textContent = gridOn() && pens.snap ? "On" : "Off"; const box = $("drawBox"), was = box.hidden; box.hidden = !tool && !(hand && gridOn()); boxNew = was && !box.hidden; if (box.hidden) return; const editing = tool === "edit";
  $("drawTitle").textContent = editing ? `Edit ${titleOf(edit?.id || shape)}` : !tool ? "Grid" : tool === "slice" ? "Slice" : "Draw"; $("drawShut").title = tool ? "Put the tool away" : "Turn the grid off"; const grid = gridOn(); $("gridOff").hidden = grid; $("gridKind").parentElement.hidden = !grid; $("gridKind").value = pens.kind; $("gridBySize").hidden = !grid || pens.kind !== "size"; $("gridByCount").hidden = !grid || pens.kind !== "even";
  for (const [id, k] of [["gridSize", "size"], ["gridAcross", "across"], ["gridDown", "down"]]) if (document.activeElement !== $(id)) $(id).value = pens[k];
  $("lenBox").hidden = tool !== "draw"; $("lenKind").value = pens.len; $("lenPicks").hidden = pens.len !== "pick"; $("lenField").hidden = pens.len !== "type"; if (document.activeElement !== $("lenType")) $("lenType").value = typed;
  $("lenPicks").innerHTML = LENGTHS.map((n) => `<button data-len="${n}" class="${n === pens.pick ? "on" : ""}">${n ? frac(n) : "Any"}</button>`).join(""); $("editRow").hidden = !editing;
}
function shapeMenu(i, b) {
  const q = mine[i], r = b.getBoundingClientRect(); closePops(); $("shapePop").innerHTML = `<h3>${esc(q.name)}</h3><p>Kept on this computer</p><input id="shapeNameIn" maxlength="40" aria-label="Shape name" spellcheck="false" value="${esc(q.name)}"><div class="acts"><button data-s="edit" class="main">Edit corners</button><button data-s="del" class="danger">Delete</button></div>`; $("shapePop").dataset.i = i; openAt($("shapePop"), r.right + 10, r.top - 10);
}
$("shapePop").addEventListener("change", (e) => { const q = mine[+$("shapePop").dataset.i], name = e.target.value.trim().slice(0, 40); if (!name) return (e.target.value = q.name); if (mine.some((o) => o !== q && o.name.toLowerCase() === name.toLowerCase())) { e.target.value = q.name; return toast(`There is already a shape called ${name}`); } q.name = name; keep(MINE, mine); $("shapePop").querySelector("h3").textContent = name; panel(); });
$("shapePop").addEventListener("click", (e) => {
  const b = e.target.closest("[data-s]"), i = +$("shapePop").dataset.i, q = mine[i]; if (!b || !q) return; closePops();
  if (b.dataset.s === "edit") return startEdit(q.id, doc.pieces.find((p) => p.shape === q.id)); if (hand && hand.shape === q.id) hand = null; mine.splice(i, 1); keep(MINE, mine); if (shape === q.id) { drawn = null; shape = mine[0]?.id || paper; } panel(); refresh(); toast(`${q.name} removed from My shapes. Pieces already cut from it stay`);
});
$("autoBtn").onclick = flipAuto; $("gridBtn").onclick = toggleGrid; $("snapBtn").onclick = toggleSnap; $("drawShut").onclick = () => (tool ? setTool(null) : setGrid(false)); $("editDone").onclick = () => setTool(null);
for (const [id, k] of [["gridKind", "kind"], ["gridSize", "size"], ["gridAcross", "across"], ["gridDown", "down"], ["lenKind", "len"]]) $(id).addEventListener("change", (e) => { typed = ""; const v = e.target.value; e.target.blur(); setPen({ [k]: v }); });
$("lenType").addEventListener("input", (e) => { typed = e.target.value; refresh(); }); $("lenPicks").addEventListener("click", (e) => { const b = e.target.closest("[data-len]"); if (b) setPen({ pick: +b.dataset.len }); });

/* ---------- panels ---------- */
const chip = (f) => (f[0] === "#" ? `background:${f}` : `background-image:url(./fabrics/${f}.jpg)`);
const fabName = (f) => (f[0] === "#" ? PLAINS.find((x) => x.id === f)?.name || { "#000000": "Plain black", "#ffffff": "Plain white" }[f.toLowerCase()] || "Plain " + f : FABRICS.find((x) => x.id === f).name);
const swatch = (f, on, extra = "") => `<button class="sw ${on ? "on" : ""}" data-fab="${f}" style="${chip(f)}" title="${fabName(f)}" aria-label="${fabName(f)}">${extra}</button>`;
function warn() {
  const n = bad.size, m = draw.n || 0; $("warn").hidden = !n && !m;
  $("warn").textContent = n ? `${n} overlapping pieces, shown in red` : `This spot overlaps. You can still place it.`;
}
const shapeIcon = (id) => { const q = shapeOf(id), k = 15 / q.r; return `<svg viewBox="-17 -17 34 34"><polygon points="${verts({ shape: id, x: 0, y: 0, rot: 90, side: k }).map((v) => v.map((n) => n.toFixed(1)).join()).join(" ")}"/></svg>`; };
function panel() {
  const made = {}; for (const p of doc.pieces) if (!p.block) { const k = isRect(p.shape) ? "rect" : p.shape; made[k] = (made[k] || 0) + 1; }
  if (holding && !doc.blocks.some((b) => b.id === holding)) holding = null;
  const shapeBtn = (id, real, name, on) => `<button class="shape ${on ? "on" : ""}" data-shape="${id}" title="${name}" aria-label="${name}">${shapeIcon(real)}${made[id] ? `<em>${made[id]}</em>` : ""}</button>`;
  $("shapes").innerHTML = Object.entries(SHAPES).map(([id, q]) => shapeBtn(id, id, q.name, id === shape)).join("");
  $("built").innerHTML = `<div class="thumb ${isRect(shape) && !holding ? "on" : ""}">${shapeBtn("rect", rectId(...rect), "Rectangle, any size", false)}<span>Rectangle</span></div>${doc.blocks.map((b) => { const n = doc.pieces.filter((p) => p.block === b.id).length, name = esc(b.name); return `<div class="thumb ${holding === b.id ? "on" : ""}"><button data-block="${b.id}" title="Place ${name}, ${b.w} × ${b.h} in" ${canPlace(b.id) ? "" : "disabled"}><canvas width="112" height="112"></canvas>${n ? `<em>${n}</em>` : ""}</button>${b.id === doc.open ? "" : `<button class="edit" data-open="${b.id}" title="Edit ${name}" aria-label="Edit ${name}">✎</button>`}<span>${name}</span></div>`; }).join("")}<div class="thumb"><button data-b="new" title="New block"><i>+</i></button><span>New block</span></div>`;
  for (const q of $("built").querySelectorAll("[data-block]")) { const b = blockOf(q.dataset.block), k = 112 / Math.max(b.w, b.h); q.firstChild.getContext("2d").drawImage(blockPicture(b, k), (112 - b.w * k) / 2, (112 - b.h * k) / 2, b.w * k, b.h * k); }
  drawMine(made); const shapesOnly = tab === "shapes" && !picking; $("mine").hidden = !shapesOnly; $("look").hidden = !shapesOnly; $("pickBack").hidden = !picking; for (const id of ["fabTitle", "swatches", "plainField"]) $(id).hidden = shapesOnly; $("shapes").hidden = tab !== "paper"; $("built").hidden = tab !== "blocks"; for (const b of $("tabs").children) { b.classList.toggle("on", b.dataset.tab === tab); b.setAttribute("aria-selected", b.dataset.tab === tab); }
  const heldBlock = tab === "blocks" && holding && blockOf(holding);
  $("shapeName").textContent = heldBlock ? `${heldBlock.name}, ${+heldBlock.w.toFixed(2)} × ${+heldBlock.h.toFixed(2)} in` : isRect(shape) ? "Rectangle" : tab === "shapes" && !isPoly(shape) ? "My shapes" : titleOf(shape);
  $("sizeField").hidden = tab !== "paper"; if (tab === "paper") { $("sizePicks").innerHTML = SIDES.map((n) => `<button data-side="${n}" class="${n === paperSide ? "on" : ""}" aria-label="${frac(n)} inch">${{ 0.5: "½", 0.75: "¾", 1.5: "1½" }[n] || n}</button>`).join(""); if (document.activeElement !== $("sizeType")) $("sizeType").value = long(paperSide); $("sizeNote").textContent = sized(shape) ? "" : sidesText(shape, paperSide); }
  $("rectField").hidden = tab !== "blocks" || !!holding; if (document.activeElement !== $("rectW")) $("rectW").value = rect[0]; if (document.activeElement !== $("rectH")) $("rectH").value = rect[1];
  const used = {}; for (const p of doc.pieces) if (!p.block) used[p.fabric] = (used[p.fabric] || 0) + 1;
  const plains = [...new Set([...PLAINS.map((f) => f.id), ...Object.keys(used), current].filter((f) => f[0] === "#"))];
  const sw = (f) => swatch(f, f === current, used[f] ? `<em>${used[f]}</em>` : ""), top = $("parts").scrollTop;
  $("swatches").innerHTML = [...new Set(FABRICS.map((f) => f.group))].map((n) => `<h3>${n}</h3>${FABRICS.filter((f) => f.group === n).map((f) => sw(f.id)).join("")}`).join("") + (plains.length ? `<h3>Plain</h3>${plains.map(sw).join("")}` : ""); $("parts").scrollTop = top;
  $("scaleField").hidden = current[0] === "#" || shapesOnly; drawLook(); if (current[0] !== "#" && document.activeElement !== $("printWidth")) $("printWidth").value = doc.widths[current] ? +doc.widths[current].toFixed(1) : "";
  if (document.activeElement !== $("name")) $("name").value = doc.name;
  $("symN").textContent = sym.n;
  let s = ""; const pt = verts({ x: 0, y: -23, rot: 90, side: 23 }).map((v) => v.map((q) => q.toFixed(1)).join()).join(" ");
  for (let i = 0; i < sym.n; i++) s += `<polygon points="${pt}" transform="rotate(${(360 * i) / sym.n})" fill="#f0b445" fill-opacity="${sym.mode === "mirror" ? 0.45 : 0.75}" stroke="#221a08" stroke-width="1"/>`;
  if (sym.mode === "mirror") for (let i = 0; i < sym.n; i++) s += `<line y1="-47" y2="0" transform="rotate(${(360 * i) / sym.n})" stroke="#f3ecdd" stroke-dasharray="3 2"/>`;
  $("symIcon").innerHTML = s;
  $("modeVal").textContent = sym.mode === "mirror" ? "Mirrored" : "Rotated";
  $("pivotVal").textContent = sym.cx || sym.cy ? "This spot" : "Center";
  $("matchVal").textContent = match ? "On" : "Off"; $("stepVal").textContent = step ? step + "°" : "Off";
  $("trashBtn").classList.toggle("on", trash); $("trashVal").textContent = trash ? "On" : "Off";
  drawBlocks(); $("quilt").classList.toggle("inBlock", !!doc.open); $("quiltTitle").textContent = doc.open ? "Block" : "Quilt"; $("toolsName").textContent = doc.open ? "Block tools" : "Quilt tools"; $("bindChip").style = doc.binding ? chip(doc.binding.fabric) : ""; $("bindVal").textContent = doc.binding ? "Change" : "None";
  $("autoVal").textContent = doc.auto ? "On" : "Off"; $("outlineVal").textContent = doc.outline.on ? "On" : "Off";
  for (const [i, k] of [["outW", "w"], ["outH", "h"], ["outA", "a"]]) if (document.activeElement !== $(i)) $(i).value = +(doc.outline[k] || 0).toFixed(2);
  $("bgChip").style = chip(doc.bg); $("count").textContent = allCount(); savedLine(); warn(); keys();
  if (boxNew && $("keys").getBoundingClientRect().top < $("drawBox").getBoundingClientRect().bottom + 6) $("keys").classList.add("shut"); boxNew = false;
}
function keys() {
  const K = (s) => s.split(" ").map((k) => `<kbd class="${(k === "Alt" && mods.alt) || (k === "Ctrl" && mods.ctrl) || (k === "Shift" && mods.shift) ? "on" : ""}">${k}</kbd>`).join(" ");
  const L = tool
    ? toolKeys()
    : trash
    ? [["Click", "Delete the set"], ["Shift Click", "Delete one piece"], ["Ctrl Z", "Undo"], ["T", "Put the delete tool away"]]
    : !hand && sel.size
    ? [["Click", "Move them all"], ["Ctrl Click", "Add or take out"], ["Ctrl Drag", "Add an area"], ["Alt Click", "Copy them all"], ["J", "Shuffle fabrics"], ["A", "Mirror left-right"], ["W", "Mirror top-bottom"], ["Right-click", "Menu for all of them"], ["Del", "Delete them"], ["Esc", "Unselect"]]
    : hand
    ? [["Click", hand.from ? "Put the set down" : "Place"], ["Q E", step ? `Turn ${step}°` : "Turn smoothly (hold)"], ["X", "More copies, Shift for fewer"], ["R", "Rotated or mirrored copies"], ["F", "Center on spot at cursor"], ["C", "Angle snap"], ["V", "Next shape"], ["G", "Grid"], ["N", "Snap to grid"], ["A", "Mirror left-right"], ["W", "Mirror top-bottom"], ["Alt", "Slide along edges"], ["Ctrl Alt", "No snapping"], ["Esc", hand.from ? "Put it back" : "Empty hand"], ["Del", "Discard"]]
    : [["Click", "Pick up the set"], ["Shift Click", "Pick up one piece"], ["Ctrl Click", "Select several"], ["Ctrl Drag", "Select an area"], ["Alt Click", "Pick up a duplicate"], ["A", "Mirror left-right"], ["W", "Mirror top-bottom"], ["Double-click", "Choose cutout"], ["Right-click", "Piece menu"], ["D", "New piece"], ["V", "Next shape"], ["P", "Draw a shape"], ["S", "Slice pieces"], ["T", "Delete tool"], ["Del", "Delete set, Shift for one"], ["Ctrl Z", "Undo"], ["Ctrl S", "Save"], ["B", doc.open ? "Back to the quilt" : "Repeat blocks"], ...(setOn() ? [["Q E", "Turn the block at cursor"], ["Double-click", "Edit that block"]] : [])];
  L.push(...(doc.open ? [] : [["Shift Q E", "Turn the outline"]]), ["Wheel", "Zoom"], ["Drag", "Pan, even over pieces"], ["0", "Fit quilt"]);
  $("keyList").innerHTML = L.map(([k, t]) => `<dt>${K(k)}</dt><dd>${t}</dd>`).join("");
  const lv = level(), st = $("status"); st.className = "hud " + (trash ? "trash" : lv);
  st.textContent = tool ? toolStatus() : trash ? "Delete tool: click a set to remove it" : !hand && sel.size ? `${many(sel.size, "piece")} selected. Click one of them to move them all` : !hand ? (setOn() ? "Double-click a block to edit it, right-click to change that spot" : "Hand empty. Pick a shape or fabric, or press D") : { full: "Snapping to corners and edges", edge: "Edges only: slide along the line", none: "Snapping off" }[lv];
}
let tt; function toast(m) { $("toast").textContent = m; $("toast").classList.add("show"); clearTimeout(tt); tt = setTimeout(() => $("toast").classList.remove("show"), Math.max(2200, m.length * 60)); }
const pops = ["menu", "shapePop", "toolsPop", "bgPop", "rolePop", "cellPop", "recentPop"], popped = () => pops.some((p) => !$(p).hidden);
function closePops() { menuFor = cellFor = role = null; for (const p of pops) $(p).hidden = true; }
function openAt(el, x, y) { el.hidden = false; const r = el.getBoundingClientRect(); el.style.left = Math.max(8, Math.min(x, innerWidth - r.width - 8)) + "px"; el.style.top = Math.max(8, Math.min(y, innerHeight - r.height - 8)) + "px"; }
const palette = (sel) => `<div class="grid">${[...FABRICS, ...PLAINS].map((f) => swatch(f.id, f.id === sel)).join("")}<input type="color" value="${sel[0] === "#" ? sel : "#d8a13a"}" aria-label="Plain color" title="Plain color" style="width:100%;height:auto;aspect-ratio:1"></div>`;

function pieceMenu(p, x, y) {
  const set = groupOf(p), q = doc.groups[p.g], all = menuWhole === "sel" ? selected() : null, many = !all && set.length > 1; menuFor = p; if (!many && !all) menuWhole = false; const one = !all || all.every((o) => o.fabric === p.fabric);
  const b = p.block && blockOf(p.block);
  if (all) { const prints = all.some((o) => o.fabric[0] !== "#" && !o.block); $("menu").innerHTML = `<h3>${all.length} pieces selected</h3>${all.some((o) => !o.block) ? palette(one ? p.fabric : "") : ""}<div class="acts"><button data-m="pick">Pick up</button><button data-m="copy">Copy</button>${MIRRORS}${new Set(all.filter((o) => !o.block).map((o) => o.fabric)).size > 1 ? `<button data-m="trade" title="Trades the selected pieces' fabrics among them (J)">Shuffle fabrics</button>` : ""}${prints ? `<button data-m="shuffle">Shuffle cutouts</button>` : ""}<button data-m="split">Break up sets</button><button data-m="none">Unselect</button><button data-m="del" class="danger">Delete</button></div>`; openAt($("menu"), x, y); return refresh(); }
  $("menu").innerHTML = `<h3>${b ? esc(b.name) : esc(titleOf(p.shape))}</h3><p>${b ? `Block, ${+b.w.toFixed(2)} × ${+b.h.toFixed(2)} in` : fabName(p.fabric)}<br>${many ? `Set of ${set.length}, ${q.n}-way ${q.mode === "mirror" ? "mirrored" : "rotated"}` : "Single piece"}</p>
  ${many ? `<div class="seg"><button data-m="whole" class="${menuWhole ? "on" : ""}">Whole set</button><button data-m="one" class="${menuWhole ? "" : "on"}">Just this one</button></div>` : ""}
  ${isRect(p.shape) && !b ? `<div class="field">Size <span>${rectSize(p.shape).map((n, i) => `<input type="number" data-size="${i}" min="0.5" max="120" step="0.5" value="${n}" aria-label="${i ? "Height" : "Width"} in inches">`).join(" × ")} in</span></div>` : ""}
  ${!b && !sized(p.shape) ? `<label class="field">Size <span><input data-paper value="${long(p.side)}" maxlength="8" autocomplete="off" aria-label="Size in inches"> in</span></label>` : ""}
  ${b ? "" : palette(p.fabric)}<div class="acts">${b ? `<button data-m="edit" class="main full">Edit block</button>` : isRect(p.shape) ? `<button data-m="build" class="main full">Build as a block</button>` : isPoly(p.shape) ? `<button data-m="corners">Edit shape</button>${saved(p.shape) ? "" : `<button data-m="keep">Save shape</button>`}` : ""}<button data-m="pick">Pick up</button><button data-m="copy">Copy</button>${MIRRORS}${p.fabric[0] === "#" || isRect(p.shape) || !onPhoto(p) ? "" : `<button data-m="cut">Cutout</button><button data-m="shuffle">Shuffle cutout${menuWhole ? "s" : ""}</button>`}${many ? `<button data-m="split">${menuWhole ? "Break up set" : "Take out of set"}</button>` : ""}<button data-m="del" class="danger">Delete</button></div>`;
  openAt($("menu"), x, y); refresh();
}
const menuPos = () => [parseFloat($("menu").style.left), parseFloat($("menu").style.top)];
const targets = () => (menuWhole === "sel" ? selected() : menuWhole ? groupOf(menuFor) : [menuFor]);
function paint(f) { const ids = targets().map((p) => p.id), keep = menuFor.id; commit(() => doc.pieces.forEach((p) => { if (ids.includes(p.id) && !p.block) p.fabric = f; })); pieceMenu(doc.pieces.find((p) => p.id === keep), ...menuPos()); }
$("menu").addEventListener("click", (e) => {
  const b = e.target.closest("button"); if (!b || !menuFor) return; const p = menuFor;
  if (b.dataset.fab) return paint(b.dataset.fab);
  switch (b.dataset.m) {
    case "whole": case "one": menuWhole = b.dataset.m === "whole"; return pieceMenu(p, ...menuPos());
    case "none": closePops(); return unselect();
    case "pick": return menuWhole === "sel" ? carry(p) : pickUp(p, menuWhole);
    case "copy": return menuWhole === "sel" ? carry(p, true) : duplicate(p, menuWhole);
    case "cut": return openCut(p, menuWhole);
    case "trade": shuffleFabrics(targets()); return pieceMenu(doc.pieces.find((q) => q.id === p.id), ...menuPos());
    case "shuffle": shuffle(targets()); return pieceMenu(doc.pieces.find((q) => q.id === p.id), ...menuPos());
    case "edit": return openBlock(p.block);
    case "build": return buildFrom(targets());
    case "corners": return startEdit(p.shape, p);
    case "keep": keepShape(p.shape); return pieceMenu(p, ...menuPos());
    case "mx": case "my": mirrorBoard(targets(), b.dataset.m[1]); return pieceMenu(doc.pieces.find((q) => q.id === p.id), ...menuPos());
    case "split": { const l = targets(); commit(() => detach(l)); closePops(); return refresh(); }
    case "del": return removePieces(targets());
  }
});
$("menu").addEventListener("change", (e) => {
  if (e.target.dataset.paper !== undefined) { const id = menuFor.id; resizePaper(targets(), readInches(e.target.value)); return pieceMenu(doc.pieces.find((p) => p.id === id), ...menuPos()); }
  if (e.target.dataset.size) {
    const id = rectId(...[...$("menu").querySelectorAll("[data-size]")].map((q) => +q.value)), keep = menuFor.id, ids = targets().filter((p) => isRect(p.shape)).map((p) => p.id);
    if (!rectSize(id)) toast("Rectangles can be 0.5 to 120 inches"); else { let said = ""; commit(() => { const was = shapesOf(doc); doc.pieces.forEach((p) => { if (ids.includes(p.id)) p.shape = id; }); if (!doc.open) said = autoAdjust(was); }); if (said) toast(said); }
    return pieceMenu(doc.pieces.find((p) => p.id === keep), ...menuPos());
  }
  if (e.target.type === "color") paint(e.target.value); });
function bgMenu() {
  const r = $("bgBtn").getBoundingClientRect(), print = doc.bg[0] !== "#", least = print && bgLeast(); closePops();
  const [, h1] = print ? photo(doc.bg, 1) : [], most = print && Math.max(least * 2, doc.outline.w, doc.outline.h / h1); // one photo covers the quilt
  $("bgPop").innerHTML = `<h3>Background</h3>${palette(doc.bg)}${print ? `<label class="field">Zoom <input type="range" id="bgZoom" min="${least}" max="${most}" step="any" value="${bgWidth()}" aria-label="Background zoom"></label>` : ""}`;
  openAt($("bgPop"), r.right - 236, r.bottom + 8);
}
const setBg = (f) => { commit(() => { doc.bg = f; delete doc.bgWidth; }); bgMenu(); };
let bgBefore = null; // one undo step per slider drag
$("bgPop").addEventListener("input", (e) => { if (e.target.id !== "bgZoom") return; bgBefore ??= snapDoc(); if (+e.target.value <= +e.target.min * 1.001) delete doc.bgWidth; else doc.bgWidth = +e.target.value; refresh(); });
$("bgBtn").onclick = () => ($("bgPop").hidden ? bgMenu() : closePops());
$("bgPop").addEventListener("click", (e) => { const b = e.target.closest("[data-fab]"); if (b) setBg(b.dataset.fab); });
$("bgPop").addEventListener("change", (e) => {
  if (e.target.id !== "bgZoom") return setBg(e.target.value);
  if (bgBefore && bgBefore !== snapDoc()) { undo.push(bgBefore); redo = []; } bgBefore = null; after(); e.target.blur();
});

/* ---------- blocks panel ---------- */
let repeats = false, cellFor = null, role = null;
const esc = (t) => t.replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`);
const options = (list, sel) => list.map(([v, t, off]) => `<option value="${v}" ${v === sel ? "selected" : ""} ${off ? "disabled" : ""}>${esc(t)}</option>`).join("");
const blockNames = () => doc.blocks.map((b) => [b.id, b.name]);
const roleBtn = (k, name) => `<button data-role="${k}" class="role" title="${name} fabric: ${fabName(doc.set[k])}" aria-label="${name} fabric" style="${chip(doc.set[k])}"></button>`;
function drawBlocks() {
  if ($("blocks").contains(document.activeElement)) document.activeElement.blur();
  $("blocksBtn").classList.toggle("on", !$("blocks").hidden); $("blocksVal").textContent = doc.set?.on ? "On" : "Off"; $("blocksTitle").textContent = doc.open ? "Edit block" : "Repeat blocks"; if ($("blocks").hidden) return;
  const t = doc.set, { w, h: tall } = cell(), kind = t && setKind(t, w, tall), square = w === tall, fit = doc.blocks.filter((b) => b.w === w && b.h === tall), top = $("blockBody").scrollTop;
  const field = (name, inner) => `<label class="field">${name} <span>${inner}</span></label>`, group = (name, inner) => `<div class="field">${name} <span>${inner}</span></div>`, num = (k, max, step = 1, name = "") => `<input type="number" data-set="${k}" min="${step === 1 ? 1 : 0}" max="${max}" step="${step}" value="${t[k]}" aria-label="${name}">`;
  let h;
  if (doc.open) h = `<input id="blockName" aria-label="Block name" maxlength="40" spellcheck="false" value="${esc(doc.blocks.find((b) => b.id === doc.open).name)}">
    <button data-b="repeats" class="wide"><span>Show repeats around it</span><b>${repeats ? "On" : "Off"}</b></button>
    <div class="row"><button data-b="copy">Duplicate</button><button data-b="delete" class="danger">Delete</button><button data-b="done" class="main">Back to quilt</button></div>`;
  else if (!doc.blocks.length) h = `<p>Build a block, then repeat it across the quilt. Change the block and every copy changes.</p><div class="row"><button data-b="new" class="main">New block</button>${doc.pieces.length && doc.outline.on && !doc.outline.a ? `<button data-b="from">Use this design as a block</button>` : ""}</div>`;
  else h = `<button data-b="on" class="wide"><span>Repeat across the quilt</span><b>${t?.on ? "On" : "Off"}</b></button>${!t?.on ? "<p>Fills the quilt with one block. To place blocks by hand, pick them in the Blocks tab instead.</p>" : `
    ${group("Grid", `${num("cols", 20, 1, "Blocks across")} × ${num("rows", 20, 1, "Blocks down")}`)}
    ${field("Setting", `<select data-set="set">${options(Object.entries(SETS).map(([k, n]) => [k, n, k === "point" && !square]), kind)}</select>`)}
    ${field("Turning", `<select data-set="turn">${options(Object.entries(TURNS).map(([k, n]) => [k, n, k === "pinwheel" && !square]), t.turn)}</select>`)}
    ${doc.blocks.length > 1 ? field("Block", `<select data-set="main">${options(blockNames(), t.main)}</select>`) : ""}
    ${field("Every other", `<select data-set="other">${options([["", "Same block"], ...fit.filter((b) => b.id !== t.main).map((b) => [b.id, b.name]), [PLAIN, "Plain fabric"]], t.other)}</select>`)}
    ${kind !== "straight" || quiltLayout().cells.some((q) => q.b === PLAIN) ? group(kind === "point" ? "Edge triangles" : kind === "brick" ? "End fillers" : "Plain squares", roleBtn("fab", "Plain")) : ""}
    ${kind === "straight" ? group("Sashing", `${num("sash", 12, 0.5, "Sashing width in inches")} in ${roleBtn("sashFab", "Sashing")}`) + (t.sash ? group("Cornerstones", roleBtn("postFab", "Cornerstone")) : "") : ""}
    ${group("Border", `${num("border", 12, 0.5, "Border width in inches")} in ${roleBtn("borderFab", "Border")}`)}
    ${Object.keys(t.cells).length ? `<button data-b="reset" class="wide"><span>Undo single-block changes</span></button>` : ""}`}`;
  $("blockBody").innerHTML = h; $("blockBody").scrollTop = top;
}
function toggleBlocks() { if (doc.open) return closeBlock(); closePops(); $("blocks").hidden = !$("blocks").hidden; if (!$("blocks").hidden) $("keys").classList.add("shut"); panel(); fit(); }
$("blocksBtn").onclick = toggleBlocks; $("blocksShut").onclick = () => { $("blocks").hidden = true; panel(); fit(); };
$("blocks").addEventListener("click", (e) => {
  const b = e.target.closest("button"); if (!b) return; 
  if (b.dataset.role) return roleMenu(b.dataset.role, b);
  switch (b.dataset.b) {
    case "new": return newBlock(); case "from": return blockFromQuilt(); case "copy": return copyBlock(); case "delete": return deleteBlock(); case "done": return closeBlock();
    case "repeats": repeats = !repeats; panel(); return fit();
    case "on": return repeatBlocks(); case "reset": return patchSet({ cells: {} });
  }
});
$("blocks").addEventListener("change", (e) => {
  if (e.target.id === "blockName") { const wrong = setName(doc.open, e.target.value); if (wrong) { toast(wrong); panel(); } return; }
  const k = e.target.dataset.set; if (!k) return; let v = e.target.value;
  if (k === "cols" || k === "rows") v = Math.min(20, Math.max(1, Math.round(+v) || 1)); if (k === "sash" || k === "border") v = +v > 0 ? Math.min(12, Math.max(0.5, +v)) : 0;
  patchSet({ [k]: v, ...(k === "main" && v === doc.set.other ? { other: "" } : {}) });
});
/** Pick the fabric for one part of the quilt: a key of doc.set, or the binding. */
function roleMenu(k, at) {
  const same = role?.k === k, r = same ? null : at.getBoundingClientRect(), pos = same ? [parseFloat($("rolePop").style.left), parseFloat($("rolePop").style.top)] : [r.left - 246, r.top - 20], b = doc.binding; closePops(); role = { k };
  $("rolePop").innerHTML = k === "binding" ? `<h3>Binding</h3>${palette(b?.fabric || "")}${b ? `<label class="field">Shows on the front <span><select data-bind="show">${options([["0.25", "1/4 in"], ["0.375", "3/8 in"], ["0.5", "1/2 in"]], String(b.show))}</select></span></label><label class="field">Cut strips <span><select data-bind="cut">${options([["2", "2 in"], ["2.25", "2 1/4 in"], ["2.5", "2 1/2 in"], ["3", "3 in"]], String(b.cut))}</select></span></label><div class="acts"><button data-bind="none">No binding</button></div>` : ""}`
    : `<h3>${{ fab: "Plain fabric", sashFab: "Sashing", postFab: "Cornerstones", borderFab: "Border" }[k]}</h3>${palette(doc.set[k])}`;
  openAt($("rolePop"), ...pos); refresh();
}
function setRole(f) {
  const k = role.k; if (k !== "binding") patchSet({ [k]: f }); else commit(() => { doc.binding = { show: 0.25, cut: 2.5, ...doc.binding, fabric: f }; doc.outline.on = true; }); roleMenu(k);
}
$("bindBtn").onclick = () => ($("rolePop").hidden ? roleMenu("binding", $("bindBtn")) : closePops());
$("rolePop").addEventListener("click", (e) => { const b = e.target.closest("button"); if (b?.dataset.fab) setRole(b.dataset.fab); if (b?.dataset.bind === "none") { commit(() => (doc.binding = null)); closePops(); } });
$("rolePop").addEventListener("change", (e) => { if (e.target.type === "color") return setRole(e.target.value); const k = e.target.dataset.bind; if (k) { commit(() => (doc.binding[k] = +e.target.value)); roleMenu("binding"); } });
function cellMenu(key, x, y) {
  closePops(); cellFor = key; const q = quiltLayout().cells.find((c) => c.key === key), c = doc.set.cells[key] || {};
  $("cellPop").innerHTML = `<h3>${q.b === PLAIN ? "Plain fabric" : esc(blockOf(q.b).name)}</h3><p>Changes only this spot in the quilt</p><label class="field">Use <span><select id="cellBlock">${options([["", "As the pattern"], ...doc.blocks.filter((b) => b.w === cell().w && b.h === cell().h).map((b) => [b.id, b.name]), [PLAIN, "Plain fabric"]], c.b || "")}</select></span></label>
    <div class="acts"><button data-c="turn">Turn</button><button data-c="flip">Flip</button>${q.b === PLAIN ? "" : `<button data-c="edit">Edit block</button>`}${Object.keys(c).length ? `<button data-c="reset">Reset</button>` : ""}</div>`;
  openAt($("cellPop"), x, y); refresh();
}
const cellAgain = (key) => cellMenu(key, parseFloat($("cellPop").style.left), parseFloat($("cellPop").style.top));
$("cellPop").addEventListener("click", (e) => {
  const b = e.target.closest("button"), key = cellFor; if (!b || !key) return;
  switch (b.dataset.c) {
    case "turn": turnCell(key, 1); return cellAgain(key); case "flip": patchCell(key, { flip: !doc.set.cells[key]?.flip }); return cellAgain(key);
    case "edit": return openBlock(quiltLayout().cells.find((c) => c.key === key).b); case "reset": { const cells = { ...doc.set.cells }; delete cells[key]; patchSet({ cells }); return cellAgain(key); }
  }
});
$("cellPop").addEventListener("change", (e) => { const key = cellFor; if (key && e.target.id === "cellBlock") { patchCell(key, { b: e.target.value }); cellAgain(key); } });

function choose(f) { current = f; picking = false; if (!hand && sel.size) { const list = selected().filter((p) => !p.block); commit(() => { for (const p of list) p.fabric = f; }); return toast(`${many(list.length, "piece")} changed to ${fabName(f)}`); } if (tool || (tab === "shapes" && !isPoly(shape))) { panel(); return refresh(); } holding = null; if (tab === "shapes" && !hand?.from) usedFabric(shape, f); if (hand && !hand.from && !hand.block && !hand.crew) hand.fabric = f; else take(f); panel(); refresh(); }
function chooseShape(id) { if (hand?.from) cancelHand(); setTab(id === "rect" ? "blocks" : tabOf(id)); holding = null; if (isPoly(id)) { current = lastFabric(id) || current; if (hand && !hand.crew) hand.fabric = current; } shape = id === "rect" ? rectId(...rect) : id; if (hand && !hand.block && !hand.crew) { hand.shape = shape; hand.side = sideOf(shape); hand.a = turn0(shape); } else take(current); panel(); refresh(); }
$("parts").addEventListener("click", (e) => {
  const b = e.target.closest("button"); if (!b) return; const { shape: s, block, open, b: act, tab: t, mine: my, pen: mode } = b.dataset;
  if (b.id === "pickBack") { picking = false; return panel(); } if (b.dataset.keep) return keepShape(b.dataset.keep);
  if (mode) return setTool(mode); if (my) return shapeMenu(+my, b);
  if (s) chooseShape(s); else if (block) chooseBlock(block); else if (open) openBlock(open); else if (act === "new") newBlock();
  else if (t && t !== tab) { unhand(); setTab(t); panel(); refresh(); }
});
$("sizePicks").addEventListener("click", (e) => { const b = e.target.closest("[data-side]"); if (b) chooseSide(+b.dataset.side); });
$("sizeType").addEventListener("change", (e) => { const n = readInches(e.target.value); e.target.blur(); chooseSide(n); });
$("sizeType").addEventListener("keydown", (e) => { if (e.key === "Enter") e.target.blur(); });
for (const id of ["rectW", "rectH"]) $(id).addEventListener("change", (e) => {
  if (sizeRect(+$("rectW").value, +$("rectH").value)) chooseShape("rect"); else toast("Rectangles can be 0.5 to 120 inches"); [$("rectW").value, $("rectH").value] = rect; e.target.blur();
});
$("look").onclick = () => { picking = true; closePops(); panel(); $("parts").scrollTop = 0; $("swatches").querySelector(".on")?.scrollIntoView({ block: "nearest" }); };
$("swatches").addEventListener("click", (e) => { const b = e.target.closest("[data-fab]"); if (b) choose(b.dataset.fab); });
$("plain").addEventListener("change", (e) => choose(e.target.value));
$("printWidth").addEventListener("change", (e) => { const v = +e.target.value; if (!v || (v >= 0.5 && v <= 60)) commit(() => rescale(current, v)); e.target.blur(); panel(); });
$("name").addEventListener("change", (e) => { if (hand?.from) cancelHand(); commit(() => (doc.name = e.target.value.trim() || "Untitled")); });
for (const [i, k] of [["outW", "w"], ["outH", "h"]]) $(i).addEventListener("change", (e) => {
  const v = Math.min(MOST, Math.max(doc.open ? 1 : 4, +e.target.value || (doc.open ? 12 : 24)));
  if (doc.open) { if (!sizeBlock(doc.open, k === "w" ? v : doc.outline.w, k === "h" ? v : doc.outline.h)) { e.target.value = doc.outline[k]; return; } }
  else commit(() => (doc.outline[k] = v));
  e.target.value = v;
});
const outline = () => doc.open || commit(() => (doc.outline.on = !doc.outline.on));
let turnedAt = 0; // quick repeats of a turn share one undo step
function turnOutline(dir, exact) {
  if (doc.open) return;
  const s = step || 1, old = doc.outline.a || 0, n = old / s, off = Math.abs(n - Math.round(n)) > 1e-6;
  const a = mod(exact ?? (off ? (dir > 0 ? Math.floor(n) : Math.ceil(n)) * s : old) + dir * s, 360), fn = () => { doc.outline.a = a; doc.outline.on = true; };
  if (exact === undefined && Date.now() - turnedAt < 600 && !hand?.from) { fn(); after(); } else commit(fn);
  turnedAt = Date.now();
}
$("outlineLeft").onclick = () => turnOutline(-1); $("outlineRight").onclick = () => turnOutline(1);
$("outA").addEventListener("change", (e) => { const v = +e.target.value; if (Number.isFinite(v)) turnOutline(0, v); e.target.value = doc.outline.a || 0; });
$("outlineBtn").onclick = outline; $("trashBtn").onclick = () => toggleTrash();
const both = (id, fn) => { $(id).onclick = () => fn(1); $(id).oncontextmenu = (e) => { e.preventDefault(); fn(-1); }; };
const flipMatch = () => { match = !match; panel(); toast(match ? "New pieces copy their neighbor's symmetry" : "Symmetry stays as you set it"); };
both("symBtn", cycleSym); both("stepBtn", turnStep); both("modeBtn", flipMode); both("matchBtn", flipMatch);
$("pivotBtn").onclick = () => (sym.cx || sym.cy ? togglePivot() : toast("Point at a corner or the middle of a piece and press F"));
$("keys").querySelector("h2").onclick = () => $("keys").classList.toggle("shut");

/* ---------- cutout: where on the print a piece is cut ---------- */
let cut = null; // { before, id, fabric, whole, centers, scale, drag }
const cc = $("cutPhoto"), cg = cc.getContext("2d");
const cutPiece = () => doc.pieces.find((p) => p.id === cut.id);
const cutSet = () => { const p = cutPiece(); return cut.whole ? groupOf(p).filter((q) => q.fabric === p.fabric && alike(q, p)) : [p]; };
const alike = (p, q) => p.shape === q.shape || (isPoly(p.shape) && mirrored(p.shape) === q.shape);
function openCut(p, whole) {
  closePops(); if (p.block) return openBlock(p.block);
  if (isRect(p.shape) || (p.fabric[0] !== "#" && !onPhoto(p))) { menuWhole = whole; hand = null; return pieceMenu(p, mouse.x + 14, mouse.y - 20); } // big pieces repeat the print, so there is no spot to choose
  if (p.fabric[0] === "#") return toast("Plain colors have no print to position");
  if (!images[p.fabric].naturalWidth) return toast("That fabric photo is still loading");
  hand = null; hover = null;
  cut = { before: snapDoc(), id: p.id, fabric: p.fabric, whole };
  cut.centers = new Map(doc.pieces.filter((q) => q.fabric === p.fabric).map((q) => [q.id, cutCenter(q, ...photoOf(q))]));
  $("toast").classList.remove("show"); $("cut").hidden = false; panel(); drawCut(); refresh(); cc.focus();
}
function closeCut(keep) {
  if (!cut) return; const before = cut.before; cut = null; $("cut").hidden = true;
  if (!keep) doc = JSON.parse(before); else if (snapDoc() !== before) { undo.push(before); redo = []; }
  after();
}
function moveCut(fx, fy) { const a = cutPiece().a || 0; for (const p of cutSet()) { p.a = a; centerCut(p, ...photoOf(p), fx, fy); cut.centers.set(p.id, cutCenter(p, ...photoOf(p))); } drawCut(); refresh(); }
const shown = () => cutOf(cutPiece(), ...photoOf(cutPiece())).W; // inches of fabric the photo stands for, for this piece
function scaleCut(W) { // 0 is the default, largest outline
  const least = cutOf(cutPiece(), ...photo(cut.fabric, LARGEST)).W;
  rescale(cut.fabric, W && Math.min(60, Math.max(least, W)), cut.centers); drawCut(); refresh();
}
function turnCut(a, center = cutCenter(cutPiece(), ...photoOf(cutPiece()))) { cutPiece().a = mod(Math.round(a * 10) / 10, 360); moveCut(...center); }
function turnCutKey(dir) { // same rule as turning a piece on the board
  const own = turn0(cutPiece().shape); let a = (cutPiece().a || 0) - own; const s = step || 1;
  if (step && Math.abs(a / s - Math.round(a / s)) > 1e-6) a = (dir > 0 ? Math.floor(a / s) : Math.ceil(a / s)) * s;
  turnCut(a + dir * s + own);
}
/** The turning handle sits past the piece's point, or past the other end near an edge of the photo. */
function knob(p, c, z) {
  const t = ((p.a || 0) * Math.PI) / 180, b = shapeOf(p.shape).box, mx = (c.x + c.ox) * z, my = (c.y + c.oy) * z, W = c.W * z, H = c.H * z;
  const spot = (d) => [mx + Math.cos(t) * d, my + Math.sin(t) * d], ok = ([x, y]) => x > 9 && y > 9 && x < W - 9 && y < H - 9;
  const far = (b.x + b.w) * p.side * z + 28, back = b.x * p.side * z - 28, one = spot(far), two = spot(back);
  const flip = !ok(one) && ok(two), q = flip ? two : one;
  return { x: Math.min(W - 9, Math.max(9, q[0])), y: Math.min(H - 9, Math.max(9, q[1])), mx, my, flip };
}
function drawCut() {
  if (!cut) return; const p = cutPiece(), im = images[cut.fabric], r = devicePixelRatio || 1, set = groupOf(p).filter((q) => q.fabric === p.fabric && alike(q, p));
  const c = cutOf(p, ...photoOf(p)), room = [Math.min(innerWidth - 60, 700), innerHeight - 340];
  const z = (cut.scale = Math.min(room[0] / c.W, room[1] / c.H)), W = c.W * z, H = c.H * z;
  cc.style.width = W + "px"; cc.style.height = H + "px"; cc.width = W * r; cc.height = H * r;
  cg.setTransform(r, 0, 0, r, 0, 0); cg.drawImage(im, 0, 0, W, H);
  const v = verts({ shape: p.shape, side: p.side, x: c.ox + c.x, y: c.oy + c.y, rot: p.a || 0 }).map((q) => q.map((n) => n * z));
  const outline = () => { cg.moveTo(...v[0]); v.slice(1).forEach((q) => cg.lineTo(...q)); cg.closePath(); };
  cg.fillStyle = "rgba(10,16,15,.6)"; cg.beginPath(); cg.rect(0, 0, W, H); outline(); cg.fill("evenodd");
  for (const [col, w] of [["#000", 4], ["#f0b445", 2]]) { cg.beginPath(); outline(); cg.strokeStyle = col; cg.lineWidth = w; cg.lineJoin = "round"; cg.stroke(); }
  for (const [x, y] of handles(c, z)) { cg.fillStyle = "#f0b445"; cg.strokeStyle = "#000"; cg.lineWidth = 1.5; cg.fillRect(x - 6, y - 6, 12, 12); cg.strokeRect(x - 6, y - 6, 12, 12); }
  const q = knob(p, c, z); cg.strokeStyle = "#f0b445"; cg.lineWidth = 1.5; cg.setLineDash([4, 3]); cg.beginPath(); cg.moveTo(q.mx, q.my); cg.lineTo(q.x, q.y); cg.stroke(); cg.setLineDash([]);
  cg.beginPath(); cg.arc(q.x, q.y, 8, 0, 7); cg.fillStyle = "#f3ecdd"; cg.fill(); cg.strokeStyle = "#000"; cg.stroke();
  const pv = $("cutPreview"), g2 = pv.getContext("2d"), show = cutSet(), pts = show.flatMap(verts), xs = pts.map((q) => q[0]), ys = pts.map((q) => q[1]);
  const x0 = Math.min(...xs), y0 = Math.min(...ys), bw = Math.max(...xs) - x0, bh = Math.max(...ys) - y0, k = 122 / Math.max(bw, bh);
  pv.width = pv.height = 130 * r; g2.setTransform(r, 0, 0, r, 0, 0); g2.translate(65, 65); g2.scale(k, k); g2.translate(-x0 - bw / 2, -y0 - bh / 2); for (const q of show) drawPiece(g2, q);
  $("cutTitle").textContent = `${titleOf(p.shape)} from ${fabName(cut.fabric)}`; $("cutSize").hidden = isPoly(p.shape);
  $("cutWho").hidden = set.length < 2; $("cutWhole").textContent = `Whole set (${set.length})`; $("cutWhole").classList.toggle("on", cut.whole); $("cutOne").classList.toggle("on", !cut.whole);
  if (document.activeElement !== $("cutWidth")) $("cutWidth").value = +c.W.toFixed(1);
  $("cutLargest").classList.toggle("on", !doc.widths[cut.fabric]); $("cutActual").title = `About ${actual(cut.fabric)} in across`;
  if (document.activeElement !== $("cutAngle")) $("cutAngle").value = mod((p.a || 0) - turn0(p.shape), 360);
  $("cutStep").textContent = step ? `${step}°` : "smoothly";
}
const handles = (c, z) => [[c.x, c.y], [c.x + c.w, c.y], [c.x + c.w, c.y + c.h], [c.x, c.y + c.h]].map(([x, y]) => [Math.min(c.W * z - 7, Math.max(7, x * z)), Math.min(c.H * z - 7, Math.max(7, y * z))]);
const cutAt = (e) => { const b = cc.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top, b.width, b.height]; };
cc.addEventListener("pointerdown", (e) => {
  if (e.button) return; cc.setPointerCapture(e.pointerId); const [x, y, w, h] = cutAt(e), p = cutPiece(), c = cutOf(p, ...photoOf(p)), [fx, fy] = cutCenter(p, ...photoOf(p));
  const kn = knob(p, c, cut.scale), aim = (Math.atan2(y - kn.my, x - kn.mx) * 180) / Math.PI;
  if (Math.hypot(kn.x - x, kn.y - y) < 14) cut.drag = { turn: (p.a || 0) - aim, center: [fx, fy], x: kn.mx, y: kn.my };
  else if (handles(c, cut.scale).some(([X, Y]) => Math.hypot(X - x, Y - y) < 14)) cut.drag = { W: shown(), d: Math.hypot(x - fx * w, y - fy * h), x: fx * w, y: fy * h };
  else { const inside = x > c.x * cut.scale && x < (c.x + c.w) * cut.scale && y > c.y * cut.scale && y < (c.y + c.h) * cut.scale; cut.drag = inside ? { dx: fx * w - x, dy: fy * h - y } : { dx: 0, dy: 0 }; if (!inside) moveCut(x / w, y / h); }
});
cc.addEventListener("pointermove", (e) => {
  const [x, y, w, h] = cutAt(e), d = cut?.drag; if (!cut) return;
  if (!d) { const c = cutOf(cutPiece(), ...photoOf(cutPiece())), kn = knob(cutPiece(), c, cut.scale); if (Math.hypot(kn.x - x, kn.y - y) < 14) { cc.style.cursor = "grab"; return; } const i = handles(c, cut.scale).findIndex(([X, Y]) => Math.hypot(X - x, Y - y) < 14); cc.style.cursor = i < 0 ? "move" : i % 2 ? "nesw-resize" : "nwse-resize"; return; }
  if (d.center) turnCut(Math.round((Math.atan2(y - d.y, x - d.x) * 180) / Math.PI + d.turn), d.center);
  else if (d.W) scaleCut((d.W * d.d) / Math.max(4, Math.hypot(x - d.x, y - d.y))); else moveCut((x + d.dx) / w, (y + d.dy) / h);
});
for (const t of ["pointerup", "pointercancel"]) cc.addEventListener(t, () => { if (cut) cut.drag = null; });
cc.addEventListener("wheel", (e) => { e.preventDefault(); scaleCut(shown() * Math.exp(e.deltaY * 0.0008)); }, { passive: false });
$("cutWidth").addEventListener("change", (e) => { const v = +e.target.value; if (cut && v > 0) scaleCut(v); if (cut) e.target.value = +shown().toFixed(1); });
$("cutLargest").onclick = () => scaleCut(0); $("cutActual").onclick = () => scaleCut(actual(cut.fabric));
$("cutAngle").addEventListener("change", (e) => { if (cut && Number.isFinite(+e.target.value)) turnCut(+e.target.value + turn0(cutPiece().shape)); if (cut) e.target.value = mod((cutPiece().a || 0) - turn0(cutPiece().shape), 360); });
$("cutWhole").onclick = () => { cut.whole = true; moveCut(...cutCenter(cutPiece(), ...photoOf(cutPiece()))); };
$("cutOne").onclick = () => { // the others go back to where they were when this opened
  const old = JSON.parse(cut.before).pieces; cut.whole = false;
  for (const p of groupOf(cutPiece())) if (p.id !== cut.id && p.fabric === cut.fabric) { const o = old.find((q) => q.id === p.id), W = JSON.parse(cut.before).widths[cut.fabric]; p.a = o.a || 0; const f = cutCenter(o, ...photoOf(o, W || 0)); centerCut(p, ...photoOf(p), ...f); cut.centers.set(p.id, f); }
  drawCut(); refresh();
};
$("cutDone").onclick = () => closeCut(true); $("cutCancel").onclick = () => closeCut(false);
function cutKeys(e) {
  if (e.key === "Escape") return closeCut(false);
  if (e.target.matches?.("input") || e.ctrlKey) return;
  if (e.code === "KeyQ" || e.code === "KeyE") return turnCutKey(e.code === "KeyE" ? 1 : -1);
  if (e.code === "KeyC") { if (!e.repeat) { turnStep(e.shiftKey ? -1 : 1); drawCut(); } return; }
  if (e.target.matches?.("button")) return;
  if (e.key === "Enter") return closeCut(true);
  const d = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key]; if (!d) return;
  e.preventDefault(); const [W, H] = photoOf(cutPiece()), [fx, fy] = cutCenter(cutPiece(), W, H), s = e.shiftKey ? 0.25 : 0.05; moveCut(fx + (d[0] * s) / W, fy + (d[1] * s) / H);
}

/* ---------- cut list ---------- */
const PREFS = "super-flannel-board-cutlist", prefs = { seam: 0.25, stock: "yard" };
try { const p = JSON.parse(localStorage.getItem(PREFS)); if ([0.125, 0.25, 0.375, 0.5].includes(p.seam)) prefs.seam = p.seam; if (Object.hasOwn(STOCK, p.stock)) prefs.stock = p.stock; } catch {}
const many = (n, one, more = one + "s") => `${n} ${n === 1 ? one : more}`;
function listData() {
  const o = doc.outline, t = (-(o.a || 0) * Math.PI) / 180, c = Math.cos(t), s = Math.sin(t), { w, h } = cell(), L = setOn() ? quiltLayout() : null;
  const over = o.on ? doc.pieces.filter((p) => verts(p).some(([x, y]) => Math.abs(x * c - y * s) > o.w / 2 + 0.01 || Math.abs(x * s + y * c) > o.h / 2 + 0.01)).length : 0;
  const part = (label, a, b, fabric, raw) => ({ shape: rectId(Math.min(a, b), Math.max(a, b)), side: 1, fabric, label, raw }), all = [], blockNotes = [], tally = new Map(), facts = new Map(); let plain = 0;
  const use = (id) => {
    const b = blockOf(id); tally.set(id, (tally.get(id) || 0) + 1); if (!facts.has(id)) facts.set(id, blockFacts(b.pieces, b.w, b.h));
    gather(b.pieces); if (!facts.get(id).covered) all.push(part("Block background", b.w, b.h, b.bg));
  }, gather = (list) => { for (const p of list) p.block ? use(p.block) : all.push(p); };
  gather(doc.pieces); if (L) for (const q of L.cells) if (q.b !== PLAIN) use(q.b);
  for (const [id, f] of facts) {
    const { name, pieces } = blockOf(id); if (!f.covered && pieces.length) blockNotes.push(`${esc(name)} has background showing, so it is listed as one full panel with the pieces sewn on top. To sew pieces edge to edge instead, fill the gaps with pieces.`);
    if (f.bad) blockNotes.push(`${esc(name)} has ${many(f.bad, "overlapping piece")}, still counted.`);
    if (f.past) blockNotes.push(`${esc(name)} has ${many(f.past, "piece")} reaching past its edge. They are counted whole, to be trimmed after sewing.`);
  }
  const counts = doc.blocks.filter((b) => tally.has(b.id)).map((b) => [b.name, tally.get(b.id)]);
  if (L) {
    plain = L.cells.filter((q) => q.b === PLAIN).length; for (let i = 0; i < plain; i++) all.push(part("Plain square", w, h, doc.set.fab));
    for (const q of L.rects) all.push(part(q.label, q.w, q.h, q.fabric));
    for (const q of triSquares(L.tris, w, prefs.seam)) for (let i = 0; i < q.n; i++) all.push(part(q.label, q.size, q.size, doc.set.fab, true));
  }
  const l = cutList(all, prefs.seam, prefs.stock, doc.open ? {} : doc.cuts), hidden = L ? o.w <= L.W + 0.01 && o.h <= L.H + 0.01 : !o.a && blockFacts(doc.pieces, o.w, o.h).covered;
  const notes = [];
  if (bad.size) notes.push(`${many(bad.size, "overlapping piece")} still counted. Fix the red ones first.`);
  if (over) notes.push(`${many(over, "piece")} reach past the outline. They are counted whole, to be trimmed after sewing.`);
  notes.push(...blockNotes);
  if (l.fabrics.some((f) => f.rows.some((q) => cutText(q).includes("°")))) notes.push("Cut intervals: trim the end of the strip to the angle first, then measure along the strip's long edge. Take every mark from that same end so small errors don't add up.");
  if (doc.open) notes.push("Already-cut counts belong to the whole quilt. Close the block to see them.");
  notes.push("Amounts have nothing extra for mistakes, and cutting around chosen motifs takes more fabric than strips.");
  const bind = doc.binding && !doc.open && o.on ? bindingStrips(o.w, o.h, doc.binding.cut) : null;
  return { ...l, notes, counts, bind, total: allCount(), any: all.length > 0, hidden, title: doc.open ? `${blockOf(doc.open).name}, one block` : doc.name, back: o.on && !hidden ? backing(o.w, o.h, prefs.seam) : null };
}
const buy = (f) => !f.left ? "All cut" : [f.quarters && many(f.quarters, "fat quarter"), f.yards && `${frac(f.yards)} yd`].filter(Boolean).join(" + ") || "See cut";
const partName = (q, l) => q.label || (isPoly(q.shape) ? templateName(q.shape, l) : shapeOf(q.shape).name + (sized(q.shape) ? "" : `, ${long(q.side)} in`)) + (q.back ? ` (${q.n - q.back} as drawn, ${q.back} reversed)` : "");
const templateName = (id, l) => saved(id)?.name || "Shape " + String.fromCharCode(65 + (l.templates.findIndex((t) => t.shape === id) % 26));
/** 4.5 -> 4 1/2, but 2.83 stays a decimal because no eighth is close enough. */
const long = (n) => (Math.abs(n * 8 - Math.round(n * 8)) < 0.04 ? frac(n) : n.toFixed(2));
function templatePicture(t) {
  const up = (v) => v.map(([x, y]) => [-y, x]), seam = up(shapeOf(t.shape).v), edge = up(t.cut), xs = edge.map((p) => p[0]), ys = edge.map((p) => p[1]), w = Math.max(...xs) - Math.min(...xs), h = Math.max(...ys) - Math.min(...ys), k = Math.min(210 / w, 170 / h), pts = (v) => v.map((p) => p.map((n) => (n * k).toFixed(1)).join()).join(" ");
  const labels = seam.map((a, i) => { const b = seam[(i + 1) % seam.length], l = Math.hypot(b[0] - a[0], b[1] - a[1]), out = prefs.seam * k + 9; return `<text x="${(((a[0] + b[0]) / 2) * k + ((b[1] - a[1]) / l) * (out + 6)).toFixed(1)}" y="${(((a[1] + b[1]) / 2) * k - ((b[0] - a[0]) / l) * out + 4).toFixed(1)}">${long(l)}</text>`; }).join("");
  return `<svg class="template" viewBox="${(Math.min(...xs) * k - 32).toFixed(1)} ${(Math.min(...ys) * k - 22).toFixed(1)} ${(w * k + 64).toFixed(1)} ${(h * k + 44).toFixed(1)}" width="${Math.round(w * k + 64)}"><polygon points="${pts(edge)}"/><polygon class="seam" points="${pts(seam)}"/>${labels}</svg>`;
}
const bindText = (b) => `${fabName(doc.binding.fabric)}: ${many(b.count, "strip")}, ${frac(b.cut)} in wide, joined to ${b.length} in, from ${frac(b.yards)} yd`;
const cutSoFar = (q) => q.tally.reduce((a, t) => a + t.done, 0);
const leftText = (q) => { const extra = q.tally.reduce((a, t) => a + Math.max(0, t.done - t.n), 0); return [q.left ? `${q.left} left` : "All cut", extra && `${extra} extra`].filter(Boolean).join(", "); };
const tallyBox = (key, done, name) => `<input class="tally" data-tally="${esc(key)}" value="${done || ""}" placeholder="0" inputmode="numeric" maxlength="7" autocomplete="off" aria-label="${esc(name)}, already cut">`;
const unusedName = (q) => q.label || (isPoly(q.shape) ? mine.find((m) => form(m.id) === q.shape)?.name || "Drawn shape" : shapeOf(q.shape) ? partName(q) : "Piece");
/** "12" is the count so far; "+6" adds six to it. */
function setTally(box) {
  const s = box.value.trim(), was = doc.cuts[box.dataset.tally] || 0, n = !s ? 0 : /^\d+$/.test(s) ? +s : /^[+-]\s*\d+$/.test(s) ? was + +s.replace(/\s/g, "") : NaN;
  if (!(n >= 0 && n <= MOSTCUT)) toast("Type how many are cut so far, or +6 to add six");
  else if (n !== was) { if (n) doc.cuts = { ...doc.cuts, [box.dataset.tally]: n }; else { const { [box.dataset.tally]: _, ...rest } = doc.cuts; doc.cuts = rest; } store(); savedLine(); }
  box.value = doc.cuts[box.dataset.tally] || "";
}
/** Take in a count that is still being typed. */
const endTally = () => { const box = document.activeElement; if (box?.dataset?.tally) { setTally(box); box.blur(); } };
const how = (q) => (!q.left ? "all cut" : q.join ? `${many(q.count, "strip")}, ${frac(q.height)} in wide, joined end to end` : q.big ? "Wider than 42 in fabric: join panels" : `${many(q.count, "strip")}, ${frac(q.height)} in wide, ${q.per} per strip`);
function openList() { if (hand?.from) cancelHand(); hand = null; trash = false; closePops(); $("list").hidden = false; panel(); refresh(); drawList(); $("listClose").focus(); }
function closeList() { endTally(); $("list").hidden = true; refresh(); }
function drawList() {
  const l = listData(), b = l.back, started = l.fabrics.some((f) => f.left < f.n), top = $("listBody").scrollTop; $("listTally").hidden = !!doc.open || !l.any && !l.unused.length;
  $("listSeam").value = prefs.seam; $("listStock").value = prefs.stock;
  $("listTitle").textContent = `${l.title} cut list`;
  $("listSub").textContent = `${many(l.total, "piece")}, cut in strips across the fabric. Every size here includes the ${frac(prefs.seam)} in seam allowance on all sides.${started ? " Strips and amounts are for what is left to cut." : ""}`;
  $("listBody").innerHTML = `${!l.any ? "<p>Nothing on the board yet.</p>" : `
    <table><thead><tr><th colspan="2">Fabric</th><th>Pieces</th><th>Cut</th>${doc.open ? "" : "<th>Already cut</th>"}<th>You need</th></tr></thead><tbody>${l.fabrics.map((f) => f.rows.map((q, i) => `<tr class="${i ? "" : "first"}">${i ? "" : `<td rowspan="${f.rows.length}"><i class="chip" style="${chip(f.fabric)}"></i></td><td rowspan="${f.rows.length}">${fabName(f.fabric)}</td>`}
      <td><span class="cell">${shapeIcon(q.shape)}<span><b>${q.n}</b> ${esc(partName(q, l))}</span></span></td><td>${!q.left && !q.cut ? "All cut" : q.cut ? `<b>${q.cut.map(frac).join(" × ")} in</b> each<br><small>${how(q)}${q.raw ? "" : ", seams included"}</small>` : `${many(q.count, "strip")}, <b>${frac(q.height)} in</b> wide<br><small>${q.per} per strip, seams included</small>`}${cutText(q) ? `<div class="every"><b>Cut interval:</b> ${cutText(q)}</div>` : ""}</td>${doc.open ? "" : `<td class="tallies">${q.tally.map((t) => `<label>${tallyBox(t.key, t.done, `${fabName(f.fabric)}, ${partName(q, l)}${t.reversed ? ", reversed" : ""}`)}${q.tally.length > 1 ? ` <small>${t.reversed ? "reversed" : "as drawn"}</small>` : ""}</label>`).join("")}${cutSoFar(q) ? `<small>${leftText(q)}</small>` : ""}</td>`}${i ? "" : `<td rowspan="${f.rows.length}"><b>${buy(f)}</b></td>`}</tr>`).join("")).join("")}</tbody></table>`}
    ${l.unused.length ? `<h4>Cut, but not in the design now</h4><p>These counts stay with the project in case the design changes back. Set one to 0 to drop it.</p>${l.unused.map((q) => `<p class="tallies">${tallyBox(q.key, q.done, unusedName(q))} ${fabName(q.fabric)}, ${esc(unusedName(q))}</p>`).join("")}` : ""}${!l.any ? "" : `
    ${b ? `<h4>Background</h4><p><i class="chip" style="${chip(doc.bg)}"></i> ${fabName(doc.bg)}: cut ${b.panels > 1 ? `${b.panels} joined panels to make ` : ""}<b>${frac(b.w)} × ${frac(b.h)} in</b>, from ${frac(b.yards)} yd of 42 in fabric${l.fabrics.some((f) => f.fabric === doc.bg) ? ", on top of the pieces above" : ""}.</p>` : l.hidden ? "" : "<h4>Background</h4><p>Turn the outline on to size the background.</p>"}
    ${l.bind ? `<h4>Binding</h4><p><i class="chip" style="${chip(doc.binding.fabric)}"></i> ${bindText(l.bind)}. Not included in the amounts above.</p>` : ""}
    ${l.counts.length ? `<h4>Blocks to make</h4><p>${l.counts.map(([n, k]) => `<b>${k}</b> ${esc(n)}`).join("<br>")}</p>` : ""}
    ${l.templates.length ? `<h4>Templates for drawn shapes</h4><p>Cut on the solid line, sew on the dashed line. Lengths are finished inches along the dashed line. These pictures are not full size.</p><div class="templates">${l.templates.map((t) => `<figure>${templatePicture(t)}<figcaption><b>${esc(templateName(t.shape, l))}</b>: ${t.back ? `cut ${t.left - t.leftBack}, and ${t.leftBack} reversed` : `cut ${t.left}`}${t.left < t.n ? ` more, of ${t.n}` : ""}<br>${frac(t.w)} × ${frac(t.h)} in with seams</figcaption></figure>`).join("")}</div>` : ""}
    ${l.papers.length ? `<h4>Paper templates</h4><p>Finished size, no seam allowance.<br>${l.papers.map((p) => `<b>${p.n}</b> ${shapeOf(p.shape).name}, ${long(p.side)} in${p.shape === "kite" ? " (six make a hexagon)" : ""}`).join("<br>")}</p>` : ""}
    <h4>Notes</h4><ul>${l.notes.map((n) => `<li>${n}</li>`).join("")}</ul>`}`; $("listBody").scrollTop = top;
}
function listText() {
  const l = listData(), b = l.back;
  return [`${l.title} cut list`, `${l.total} pieces. Cut sizes include ${frac(prefs.seam)} in seam allowance on all sides.`, "", ...l.fabrics.flatMap((f) => [`${fabName(f.fabric)}: ${buy(f)}`, ...f.rows.map((q) => `  ${q.n} ${partName(q, l)}${cutSoFar(q) ? ` (${cutSoFar(q)} already cut, ${q.left} left)` : ""}: ${q.cut && q.left ? `cut ${q.cut.map(frac).join(" x ")} in each. ` : ""}${how(q)}${cutText(q) ? `. Cut interval: ${cutText(q)}` : ""}`)]),
    ...(b ? ["", `Background, ${fabName(doc.bg)}: ${frac(b.w)} x ${frac(b.h)} in${b.panels > 1 ? ` from ${b.panels} joined panels` : ""}, ${frac(b.yards)} yd`] : []), ...(l.bind ? ["", `Binding, ${bindText(l.bind)}`] : []), ...(l.counts.length ? ["", "Blocks to make:", ...l.counts.map(([n, k]) => `  ${k} ${n}`)] : []), ...(l.templates.length ? ["", "Templates for drawn shapes (size with seams):", ...l.templates.map((t) => `  ${templateName(t.shape, l)}: ${frac(t.w)} x ${frac(t.h)} in, cut ${t.left - t.leftBack}${t.back ? `, and ${t.leftBack} reversed` : ""}`)] : []), ...(l.papers.length ? ["", "Paper templates (finished size, no seam allowance):"] : []), ...l.papers.map((p) => `  ${p.n} ${shapeOf(p.shape).name}, ${long(p.side)} in`), "", ...l.notes].join("\n");
}
$("listClose").onclick = closeList;
$("listBody").addEventListener("change", (e) => { if (e.target.dataset.tally) setTally(e.target); });
$("listBody").addEventListener("keydown", (e) => { if (e.key === "Enter" && e.target.dataset.tally) refreshList(); });
$("listTally").onclick = () => refreshList();
function refreshList() { endTally(); drawList(); toast("Cut list refreshed. Counts are saved with this project"); }
addEventListener("beforeprint", () => { if (!$("list").hidden) { endTally(); drawList(); } });
document.addEventListener("visibilitychange", () => { if (document.hidden) { const box = document.activeElement; if (box?.dataset?.tally) setTally(box); else if (box === $("name")) box.blur(); syncFile(); } }); // nothing half typed is lost when the window goes away
for (const [id, k] of [["listSeam", "seam"], ["listStock", "stock"]]) $(id).addEventListener("change", (e) => { prefs[k] = k === "seam" ? +e.target.value : e.target.value; try { localStorage.setItem(PREFS, JSON.stringify(prefs)); } catch {} drawList(); });
$("listPrint").onclick = () => { endTally(); drawList(); print(); };
$("listCopy").onclick = async () => { endTally(); drawList(); try { await navigator.clipboard.writeText(listText()); toast("Cut list copied"); } catch { toast("Could not copy"); } };

/* ---------- files ---------- */
function download(blob, name) { const a = document.createElement("a"); a.href = URL.createObjectURL(blob); a.download = name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 5000); }
const slug = () => doc.name.replace(/[^\w-]+/g, "-").toLowerCase() || "quilt";
/*
 * file: the file this project is linked to, { handle, name, text, at, mtime, state }. text is the design as last written there, mtime what
 * the disk said then. state is why autosave cannot write: "ask" needs permission, "changed" something else wrote to it, "gone", "failed".
 */
const linkOf = (l) => l && { handle: l.handle, name: l.name, text: l.text, at: l.at, mtime: l.mtime };
/** The link of a stored project. Loading gives pieces new ids, so a file that was up to date is marked to take the new text (undefined). */
const relink = (r) => (r?.file?.handle ? { ...linkOf(r.file), text: r.file.text === r.text ? undefined : r.file.text } : null);
const pretty = (text) => JSON.stringify(JSON.parse(text), null, 1), okId = (id) => (/^\w{4,24}$/.test(id) ? id : null);
const sameFile = async (a, b) => { try { return !!a && !!b && (a === b || (await a.isSameEntry(b))); } catch { return false; } };
/** Ask where to put a file. Resolves to a handle, null if cancelled, or undefined if this browser cannot ask. */
async function choosePlace(id, name, description, accept) {
  if (!window.showSaveFilePicker) return undefined;
  try { return await window.showSaveFilePicker({ id, suggestedName: name, types: [{ description, accept }] }); }
  catch (e) { if (e.name === "AbortError") return null; throw e; }
}
async function writeTo(handle, data) { const w = await handle.createWritable(); await w.write(data); await w.close(); }
async function mayWrite(l, ask) { const o = { mode: "readwrite" }; try { let s = l.handle.queryPermission ? await l.handle.queryPermission(o) : "granted"; if (s !== "granted" && ask) s = await l.handle.requestPermission(o); return s === "granted"; } catch { return false; } }
/** Write a design to its file, one write at a time, and never over something this project did not put there unless forced. */
function writeLink(l, text, { ask = false, force = false } = {}) {
  const go = async () => {
    if (!(await mayWrite(l, ask))) { l.state = "ask"; return false; }
    try {
      if (l.mtime && !force) { const f = await l.handle.getFile(); if (f.lastModified !== l.mtime) { const now = await f.text(); if (now !== pretty(l.text) && now !== pretty(text)) { l.state = "changed"; return false; } } }
      await writeTo(l.handle, pretty(text)); l.mtime = (await l.handle.getFile()).lastModified; l.text = text; l.at = Date.now(); l.state = null; l.warned = false; return true;
    } catch (e) { l.state = e.name === "NotFoundError" ? "gone" : "failed"; return false; }
  };
  return (l.turn = (l.turn || Promise.resolve()).then(go));
}
let fileTimer = 0;
function queueFile() { if (file && !fileTimer && file.text !== lastText) fileTimer = setTimeout(syncFile, 1200); }
/** Bring the linked file up to date with the autosave. */
async function syncFile() {
  clearTimeout(fileTimer); fileTimer = 0; const l = file, id = doc.pid; if (!l || l.text === lastText) return;
  const done = await writeLink(l, lastText); if (file !== l || doc.pid !== id) return;
  if (done) { keepProject(record()); queueFile(); } savedLine();
}
async function save(elsewhere = false) {
  endTally(); if (hand?.from) cancelHand(); if (cut) closeCut(true);
  const name = slug() + ".quilt.json"; lastText = snapDoc();
  try {
    if (!elsewhere && file && file.state !== "gone") {
      const l = file;
      if (await writeLink(l, lastText, { ask: true, force: l.state === "changed" && l.warned })) toast("Saved " + l.name);
      else if (l.state === "changed") { l.warned = true; toast(`${l.name} was changed by something else. Press Save again to replace it, or use Save as`); }
      else toast(l.state === "ask" ? "Not saved to the file: the browser needs your permission" : l.state === "gone" ? `${l.name} is not where it was. Press Save to choose a place` : "Could not write that file. Try Save as");
    } else {
      const handle = await choosePlace("quilt", name, "Super Flannel Board design", { "application/json": [".json"] });
      if (handle === null) return toast("Not saved");
      if (!handle) { download(new Blob([pretty(lastText)], { type: "application/json" }), name); return toast("Sent to your Downloads folder"); }
      const open = await openIds();
      for (const r of await allProjects()) if (r.id !== doc.pid && (await sameFile(r.file?.handle, handle))) { if (open.has(r.id)) return toast(`${handle.name} is open in another window. Choose another name`); keepProject({ ...r, file: null }); await settle(r.id); }
      if (file && file.state !== "gone" && !(await sameFile(file.handle, handle))) { leave(); doc.pid = uid(); own(claim(doc.pid)); } // Save as starts a project of its own; the first stays in Recent with its file
      lastText = snapDoc(); const l = { handle, name: handle.name, text: "", at: 0, mtime: 0 };
      if (!(await writeLink(l, lastText, { ask: true }))) throw 0; file = l; toast("Saved " + handle.name);
    }
    stored = true; keepProject(record()); queueFile();
  } catch { toast("Could not write that file. Try Save as"); }
  savedLine();
}
const clock = (at) => new Date(at).toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
function savedLine() {
  $("saved").textContent = !file ? "Autosaved here, no file yet" : { ask: `Autosaved here. Press Save to update ${file.name} too`, changed: `Autosaved here. ${file.name} was changed by something else`, gone: `Autosaved here. ${file.name} was moved or deleted`, failed: `Autosaved here. Could not write ${file.name}` }[file.state] || (file.text === (lastText || snapDoc()) ? `Saved ${clock(file.at)}` : "Saving…");
  $("saved").title = file ? file.name : "";
}

/* ---------- projects: one window each ---------- */
const WINDOW = KEY + "-window"; let hold = null; // hold: resolves to the function that lets this window's project go
function own(held) { hold = Promise.resolve(held); try { sessionStorage.setItem(WINDOW, doc.pid); } catch {} }
/** Finish writing this window's project, then let other windows have it. */
function leave() {
  const held = hold, l = file, text = lastText, rec = record(), kept = stored; clearTimeout(fileTimer); fileTimer = 0; hold = null;
  (async () => { if (kept) { if (l && l.text !== text && (await writeLink(l, text))) keepProject({ ...rec, file: linkOf(l) }); await settle(rec.id); } (await held)?.(); })();
}
/** Put a project on the board in place of the one that was there. */
function putUp(d, { link = null, held, known = false } = {}) {
  const n = lost, same = d.pid === doc.pid; if (hand?.from) cancelHand(); if (!same) leave();
  doc = d; file = link; undo = []; redo = []; hand = null; if (!same) own(held); stored = known; lastText = pristine = snapDoc();
  if (link && link.text === undefined) link.text = lastText;
  setTab("paper"); reset(); $("blocks").hidden = !doc.open; closePops(); after(); fit(); savedLine(); lost = n; leftOut();
}
const taken = (name) => toast(`${name} is already open in another window`);
async function openProject(id) {
  if (id === doc.pid) return closePops();
  const held = await claim(id, 2000), r = held && (await readProject(id)); if (!held) { closePops(); return taken((await readProject(id))?.name || "That project"); }
  try { const d = validate(JSON.parse(r.text)); if (lost) localStorage.setItem(ASIDE, r.text); d.pid = id; putUp(d, { link: relink(r), held, known: true }); syncFile(); } catch { held(); toast("That project could not be read"); }
}
async function openText(raw, handle, mtime) {
  let d, flat, id; try { const q = JSON.parse(raw); d = validate(q); flat = JSON.stringify(q); id = okId(q.pid); } catch { return toast("That file is not a Super Flannel Board design"); }
  const n = lost, altered = !!lost || swapped, all = await allProjects(); // altered: writing it back would spoil the file
  if (handle) { let own = null; for (const r of all) if (await sameFile(r.file?.handle, handle)) own = r.id; if (own) id = own; else if (all.find((r) => r.id === id)?.file) id = null; } // a copy of a linked file is a project of its own
  id ||= uid(); const here = id === doc.pid, held = here ? null : await claim(id, 500); if (!here && !held) return taken(d.name);
  const r = here ? (stored ? record() : null) : await readProject(id);
  if (r && r.text !== flat && r.text !== r.file?.text) { const c = { ...JSON.parse(r.text), pid: uid(), name: `${r.name.slice(0, 48)} (autosaved)` }; keepProject({ ...r, id: c.pid, name: c.name, text: JSON.stringify(c), file: null }); settle(c.pid); } // the autosave had work the file does not
  d.pid = id; lost = n; const link = handle && !altered ? { handle, name: handle.name, at: mtime, mtime } : null;
  putUp(d, { link, held, known: true }); if (handle && altered) toast("Opened as a copy. Some fabrics or pieces are not in this version, so the file is left alone");
  if (link) { if (!(await mayWrite(link, true))) link.state = "ask"; savedLine(); }
}
async function openDesign() {
  if (!window.showOpenFilePicker) return $("openFile").click(); let handle;
  try { [handle] = await window.showOpenFilePicker({ id: "quilt", types: [{ description: "Super Flannel Board design", accept: { "application/json": [".json"] } }] }); } catch (e) { return e.name === "AbortError" ? undefined : $("openFile").click(); }
  try { const f = await handle.getFile(); await openText(await f.text(), handle, f.lastModified); } catch { toast("Could not read that file"); }
}
const dayOf = (at) => { const d = new Date(at), days = Math.round((new Date().setHours(0, 0, 0, 0) - new Date(at).setHours(0, 0, 0, 0)) / 864e5); return `${days <= 0 ? "Today" : days === 1 ? "Yesterday" : d.toLocaleDateString([], { month: "short", day: "numeric", ...(d.getFullYear() !== new Date().getFullYear() && { year: "numeric" }) })} ${clock(at)}`; };
async function recent(sure) {
  const [all, open] = await Promise.all([allProjects(), openIds()]), r = $("recentBtn").getBoundingClientRect(); closePops();
  $("recentPop").innerHTML = `<h3>Recent projects</h3><p>Kept in this browser, with or without a file</p>${all.map((q) => { const here = q.id === doc.pid, away = !here && open.has(q.id); return `<div class="project"><button data-project="${q.id}" ${here || away ? "disabled" : ""}><b>${esc(String(q.name))}</b><span>${here ? "Open here" : away ? "Open in another window" : `${many(q.n | 0, "piece")}, ${dayOf(q.at)}`}${q.file ? `<br>${esc(String(q.file.name))}` : ""}</span></button>${here || away ? "" : `<button data-drop="${q.id}" class="${sure === q.id ? "danger" : ""}" aria-label="Remove ${esc(String(q.name))}" title="Remove from this list. A saved file stays where it is">${sure === q.id ? "Remove?" : "×"}</button>`}</div>`; }).join("") || "<p>Nothing yet. A project appears here as soon as you change it.</p>"}`;
  openAt($("recentPop"), r.left, r.bottom + 8);
}
$("recentPop").addEventListener("click", async (e) => {
  const b = e.target.closest("button"); if (!b) return; if (b.dataset.project) return openProject(b.dataset.project); const id = b.dataset.drop; if (!b.classList.contains("danger")) return recent(id);
  const held = await claim(id); if (!held) return recent(); try { await dropProject(id); } catch { toast("Could not remove that project"); } held(); recent();
});
async function picture() {
  const o = doc.outline, [bw, bh] = outlineBox(); let b = { x: -bw / 2, y: -bh / 2, w: bw, h: bh };
  const e = doc.binding && !doc.open ? doc.binding.show : 0;
  if (!doc.outline.on && doc.pieces.length) { const v = doc.pieces.flatMap(verts), xs = v.map((p) => p[0]), ys = v.map((p) => p[1]); b = { x: Math.min(...xs) - 1, y: Math.min(...ys) - 1 }; b.w = Math.max(...xs) + 1 - b.x; b.h = Math.max(...ys) + 1 - b.y; }
  const k = Math.min(100, 4000 / Math.max(b.w, b.h)), c = document.createElement("canvas"); c.width = b.w * k; c.height = b.h * k;
  const x = c.getContext("2d"); x.scale(k, k); x.translate(-b.x, -b.y); 
  if (o.on) { turned(x, () => { x.beginPath(); x.rect(-o.w / 2 - e, -o.h / 2 - e, o.w + 2 * e, o.h + 2 * e); }); x.clip(); turned(x, () => drawBg(x, -o.w / 2, -o.h / 2, o.w, o.h)); } // outside a turned outline stays transparent
  else drawBg(x, b.x, b.y, b.w, b.h);
  if (setOn()) drawLayout(x, quiltLayout(), doc.set.fab);
  for (const p of doc.pieces) drawPiece(x, p);
  drawBinding(x);
  try {
    const handle = await choosePlace("picture", slug() + ".png", "Picture", { "image/png": [".png"] }); if (handle === null) return;
    const blob = await new Promise((ok) => c.toBlob(ok, "image/png"));
    if (handle) { await writeTo(handle, blob); toast("Saved " + handle.name); } else { download(blob, slug() + ".png"); toast("Sent to your Downloads folder"); }
  } catch { toast("Could not write that picture"); }
}
const reset = () => { dropTool(); sel = new Set(); tabSym = {}; sym = firstSym(tab); localPivot = false; parentG = null; overrides.clear(); };
document.querySelectorAll("[data-act]").forEach((b) => (b.onclick = () => {
  const a = b.dataset.act; if (hand?.from && a !== "undo") cancelHand();
  if (a === "new") { const d = blank(), kept = stored; putUp(d, { held: claim(d.pid) }); toast(kept ? "New project. The last one is under Recent" : "New project"); }
  if (a === "open") openDesign(); if (a === "recent") $("recentPop").hidden ? recent() : closePops();
  if (a === "save") save(); if (a === "saveas") save(true);
  if (a === "image") picture();
  if (a === "undo") travel(undo, redo, "undo"); if (a === "redo") travel(redo, undo, "redo");
}));
$("openFile").onchange = async (e) => { const f = e.target.files[0]; e.target.value = ""; if (f) openText(await f.text()); };

/* ---------- pointer and keyboard ---------- */
function fit() { // keep the quilt clear of the panels; narrow windows put it below the Quilt panel
  const wide = innerWidth > 1000, side = wide || !$("blocks").hidden, L = 248, R = side ? 234 : 0, [bw, bh] = outlineBox(), T = side ? 0 : 242, B = wide ? 60 : 190, pad = 20;
  cam.z = Math.max(2, (doc.open && repeats ? 0.72 : 1) * Math.min((innerWidth - L - R - pad * 2) / bw, (innerHeight - T - B - pad * 2) / bh));
  cam.x = -(L - R) / 2 / cam.z; cam.y = -(T - B) / 2 / cam.z; refresh();
}
function setMods(e) { const s = mods.alt + "" + mods.ctrl + mods.shift; mods.alt = e.altKey; mods.ctrl = e.ctrlKey; mods.shift = e.shiftKey; if (s !== mods.alt + "" + mods.ctrl + mods.shift) { keys(); refresh(); } }
const at = (x, y) => { const w = world(x, y); return doc.pieces.findLast((p) => contains(p, ...w)); };
const pointer = () => (cv.style.cursor = marquee ? "crosshair" : drag?.moved ? "grabbing" : hand || trash || tool ? "crosshair" : hover ? (mods.alt ? "copy" : mods.ctrl ? "pointer" : "grab") : "default");
function move(e) {
  setMods(e); mouse.x = e.clientX; mouse.y = e.clientY; mouse.in = true;
  if (tap && Math.hypot(e.clientX - tap.x, e.clientY - tap.y) > 6) tap = null;
  if (drag) { // press and drag pans over anything, even with a piece in hand; less than 6 px is still a click
    if (Math.hypot(e.clientX - drag.x, e.clientY - drag.y) > 6) drag.moved = true;
    if (drag.moved && drag.area) marquee = [...drag.area, e.clientX, e.clientY];
    else if (drag.moved) { cam.x -= (e.clientX - drag.x) / cam.z; cam.y -= (e.clientY - drag.y) / cam.z; drag.x = e.clientX; drag.y = e.clientY; }
  }
  if (!hand) hover = tool ? null : at(e.clientX, e.clientY);
  pointer();
  refresh();
}
let tapCell = null, tap = null; // the last click on a piece, in case it becomes a double-click
cv.addEventListener("pointermove", move);
cv.addEventListener("pointerleave", () => { if (!drag) { mouse.in = false; hover = null; refresh(); } });
cv.addEventListener("pointerdown", (e) => {
  document.activeElement?.blur(); move(e); const open = popped(); if (e.button !== 2) closePops();
  if (e.button === 2) return; e.preventDefault(); cv.setPointerCapture(e.pointerId);
  drag = { x: e.clientX, y: e.clientY, left: e.button === 0, eat: open && !hand, area: e.button === 0 && e.ctrlKey && !e.altKey && !hand && !tool && !trash && [e.clientX, e.clientY] };
});
cv.addEventListener("pointerup", (e) => { const d = drag, box = marquee; drag = marquee = null; pointer(); if (box) { const list = inArea(box); for (const p of list) sel.add(p.id); panel(); if (!list.length) toast("Only pieces completely inside the box are selected"); return refresh(); } if (!d || !d.left || d.eat || d.moved) return refresh(); if (tool) return penClick(); const p = at(e.clientX, e.clientY), t = tap;
  tap = null;
  if (trash) { if (p) { removePieces(e.shiftKey ? [p] : groupOf(p)); hover = at(e.clientX, e.clientY); } return refresh(); }
  if (!hand && e.ctrlKey && !e.altKey) { if (p) toggleSel(e.shiftKey ? [p] : groupOf(p)); return; }
  if (!hand && p && e.altKey && !e.ctrlKey) { if (sel.has(p.id)) return carry(p, true); return duplicate(p, !e.shiftKey); }
  if (p && e.ctrlKey && !e.altKey && hand && !hand.from) return duplicate(p, !e.shiftKey);
  if (t && e.timeStamp - t.time < 400 && Math.hypot(e.clientX - t.x, e.clientY - t.y) < 6) { // second click: take back what the first one did
    doc = JSON.parse(t.doc); undo = t.undo; redo = t.redo; hand = null; ({ sym, localPivot, parentG } = t); after();
    return openCut(doc.pieces.find((q) => q.id === t.id), !e.shiftKey);
  }
  if (p && !hand?.from) tap = { time: e.timeStamp, x: e.clientX, y: e.clientY, id: p.id, doc: snapDoc(), undo: [...undo], redo: [...redo], sym, localPivot, parentG };
  if (!hand && !p) { const q = cellAt(...world(e.clientX, e.clientY)), c = tapCell; tapCell = q && { key: q.key, time: e.timeStamp }; if (q && q.b !== PLAIN && c?.key === q.key && e.timeStamp - c.time < 400) { tapCell = null; return openBlock(q.b); } }
  if (hand) place(); else if (p && sel.size > 1 && sel.has(p.id) && !e.shiftKey) carry(p); else { unselect(); if (p) pickUp(p, !e.shiftKey); }
});
cv.addEventListener("pointercancel", () => { drag = marquee = null; refresh(); pointer(); });
cv.addEventListener("contextmenu", (e) => { e.preventDefault(); if (hand?.from) return; if (tool) { if (!penBack()) setTool(null); return; } const p = at(e.clientX, e.clientY); closePops(); if (p) { hand = null; if (sel.size > 1 && sel.has(p.id)) menuWhole = "sel"; else { sel = new Set(); menuWhole = !e.shiftKey; } pieceMenu(p, e.clientX + 14, e.clientY - 20); panel(); } else { const q = cellAt(...world(e.clientX, e.clientY)); if (q) { hand = null; cellMenu(q.key, e.clientX + 14, e.clientY - 20); panel(); } } refresh(); });
cv.addEventListener("wheel", (e) => { e.preventDefault(); const [x, y] = world(e.clientX, e.clientY); cam.z = Math.min(400, Math.max(2, cam.z * Math.exp(-e.deltaY * 0.0015))); cam.x = x - (e.clientX - innerWidth / 2) / cam.z; cam.y = y - (e.clientY - innerHeight / 2) / cam.z; refresh(); }, { passive: false });
addEventListener("keydown", (e) => {
  setMods(e); if (e.key === "Alt") e.preventDefault();
  if (e.ctrlKey && !e.altKey && e.code === "KeyS") { e.preventDefault(); if (!e.repeat) save(e.shiftKey); return; }
  if (!$("nameBox").hidden) { if (e.key === "Escape") closeName(); return; }
  if (!$("list").hidden) { if (e.key === "Escape") closeList(); return; }
  tap = null; if (cut) return cutKeys(e);
  if (tool && !(picking && e.key === "Escape") && toolKey(e)) return e.preventDefault();
  if (e.key === "Escape" && picking && !e.target.matches?.("input")) { picking = false; return panel(); }
  if (e.key === "Escape") { document.activeElement?.blur(); if (popped()) { closePops(); return refresh(); } if (trash) return toggleTrash(false); if (hand) { cancelHand(); panel(); } else unselect(); return; }
  if (e.target.matches?.("input,select")) return;
  const k = e.key.toLowerCase();
  if (e.ctrlKey && !e.altKey) { if (k === "z") { e.preventDefault(); e.shiftKey ? travel(redo, undo, "redo") : travel(undo, redo, "undo"); } if (k === "y") { e.preventDefault(); travel(redo, undo, "redo"); } if (k === "a" && !hand && !tool && !trash) { e.preventDefault(); sel = new Set(doc.pieces.map((p) => p.id)); panel(); refresh(); } return; }
  const c = e.code;
  if (c === "KeyJ") { if (e.repeat || hand || tool || trash) return; if (sel.size < 2) return toast("Select several pieces first, then J shuffles their fabrics"); closePops(); return shuffleFabrics(selected()); }
  if ((c === "KeyA" || c === "KeyW") && !e.repeat) return closePops(), mirrorKey(c === "KeyA" ? "x" : "y", e.shiftKey);
  if (c === "KeyQ" || c === "KeyE") { const d = c === "KeyE" ? 1 : -1; if (e.shiftKey) return turnOutline(d); if (hand || hover || e.repeat || !mouse.in) return rotate(d); const q = cellAt(...world(mouse.x, mouse.y)); if (q) turnCell(q.key, d); return; }
  if (e.repeat) return;
  if (c === "KeyX") cycleSym(e.shiftKey ? -1 : 1);
  else if (c === "KeyV") { const ids = [...Object.keys(SHAPES), "rect"]; chooseShape(ids[mod(ids.indexOf(isRect(shape) ? "rect" : shape) + (e.shiftKey ? -1 : 1), ids.length)]); }
  else if (c === "KeyC") turnStep(e.shiftKey ? -1 : 1);
  else if (c === "KeyR") flipMode(); else if (c === "KeyF") togglePivot(); else if (c === "KeyM") flipMatch();
  else if (c === "KeyP") setTool("draw"); else if (c === "KeyS") setTool("slice"); else if (c === "KeyG") toggleGrid(); else if (c === "KeyN") toggleSnap();
  else if (c === "KeyT") toggleTrash(); else if (c === "KeyB") toggleBlocks(); else if (c === "KeyO") outline(); else if (c === "KeyH") $("keys").classList.toggle("shut");
  else if (c === "KeyD") { if (tab === "blocks" && holding && canPlace(holding)) takeBlock(holding); else if (tab === "shapes" && !isPoly(shape)) return toast("Draw a shape first: press P"); else take(current); panel(); } else if (c === "Digit0") fit();
  else if (k === "delete" || k === "backspace") {
    if (hand?.from) { undo.push(hand.from.before); redo = []; hand = null; after(); }
    else if (hand) { hand = null; panel(); refresh(); }
    else if (sel.size && (!menuFor || menuWhole === "sel")) { const list = selected(); removePieces(list); toast(`${many(list.length, "piece")} deleted`); }
    else { const p = menuFor || hover; if (p) removePieces(menuFor ? targets() : e.shiftKey ? [p] : groupOf(p)); }
  }
});
addEventListener("keyup", setMods);
addEventListener("blur", () => setMods({ altKey: false, ctrlKey: false, shiftKey: false }));
addEventListener("resize", () => { refresh(); drawCut(); });

/* ---------- start ---------- */
const ASIDE = KEY + "-unreadable", untouched = (d) => !d.pieces.length && !d.blocks.length && !d.open, leftOut = () => lost && toast(`${many(lost, "piece")} could not be read and ${lost === 1 ? "was" : "were"} left out`);
let startNote = "";
await inTurn(async () => {
  await tidy(); let mine = null; try { mine = okId(sessionStorage.getItem(WINDOW)); } catch {}
  const begin = (d, held) => { doc = d; own(held); };
  let old = localStorage.getItem(KEY); const safe = old !== null && (await readOld()); // up to 0.35 there was one autosave for everything: it becomes a project
  if (old !== null) {
    if (safe?.text && safe.at > (+localStorage.getItem(KEY + "-at") || Infinity)) try { validate(JSON.parse(safe.text)); old = safe.text; } catch {}
    let d = blank(); try { d = validate(JSON.parse(old)); if (lost) localStorage.setItem(ASIDE, old); leftOut(); } catch { localStorage.setItem(ASIDE, old); toast("The last design could not be read. A copy was kept."); }
    // a design an earlier version set aside comes back, unless something newer is on the board
    if (untouched(d)) try { const s = localStorage.getItem(ASIDE), q = s && validate(JSON.parse(s)); if (q && !untouched(q)) { d = q; localStorage.removeItem(ASIDE); toast(`${d.name} is back`); } } catch {}
    let held = await claim(d.pid, 1500); if (!held) { d.pid = uid(); held = claim(d.pid); }
    begin(d, held); stored = !untouched(d); if (stored) { lastText = snapDoc(); const r = await readProject(d.pid); file = relink(r); keepProject(record()); }
    localStorage.removeItem(KEY); localStorage.removeItem(KEY + "-at"); return;
  }
  const last = (await allProjects())[0], id = mine || last?.id; // a reload keeps its project; a new window opens the latest one, unless another window has it
  const held = id && (await claim(id, mine ? 1500 : 0)), r = held && (await readProject(id));
  if (r) try { const d = validate(JSON.parse(r.text)); if (lost) localStorage.setItem(ASIDE, r.text); leftOut(); d.pid = id; begin(d, held); file = relink(r); stored = true; return; } catch { localStorage.setItem(ASIDE, r.text); toast("The last design could not be read. A copy was kept."); }
  held?.(); if (id && !held) startNote = (await readProject(id))?.name || ""; const d = blank(); begin(d, claim(d.pid));
});
lastText = snapDoc(); if (!stored) pristine = lastText; if (file && file.text === undefined) file.text = lastText;
$("file").title = "Version " + VERSION;
if (innerWidth <= 1000) $("keys").classList.add("shut");
if (doc.open) { repeats = !!doc.set?.on; $("blocks").hidden = false; $("keys").classList.add("shut"); }
after(); fit(); if (!allCount() && !doc.blocks.length) { take(current); panel(); }
if (startNote) { toast(`${startNote} is already open in another window. Pick another project, or start a new one`); recent(); }

if ("serviceWorker" in navigator) {
  let had = !!navigator.serviceWorker.controller;
  navigator.serviceWorker.register("./service-worker.js", { updateViaCache: "none" }).then((reg) => {
    const prompt = (w) => { $("updateBar").hidden = false; $("updateNow").onclick = () => { if (hand?.from) cancelHand(); closeCut(true); store(); w.postMessage({ type: "SKIP_WAITING" }); }; $("updateLater").onclick = () => ($("updateBar").hidden = true); };
    if (reg.waiting && navigator.serviceWorker.controller) prompt(reg.waiting);
    reg.addEventListener("updatefound", () => { const w = reg.installing; w.addEventListener("statechange", () => { if (w.state === "installed" && navigator.serviceWorker.controller) prompt(w); }); });
    let last = Date.now(); const check = () => { last = Date.now(); reg.update().catch(() => {}); };
    for (const e of ["focus", "online", "pageshow"]) addEventListener(e, check); document.addEventListener("visibilitychange", () => { if (!document.hidden) check(); });
    setInterval(() => { if (!document.hidden && Date.now() - last >= 55000) check(); }, 5000); // every minute while in view, and within seconds of waking from sleep
  }).catch(() => {});
  let reloaded = false; navigator.serviceWorker.addEventListener("controllerchange", () => { if (!had) { had = true; return; } if (!reloaded) { reloaded = true; location.reload(); } });
}

// Read-only view for tests/browser-check.mjs
window.flannel = { get doc() { return doc; }, get autosave() { return JSON.parse(localStorage.getItem(KEY + "/" + doc.pid))?.text; }, get file() { return file; }, projects: allProjects, get sym() { return sym; }, get step() { return step; }, get hand() { return hand; }, get land() { return land; }, get ghosts() { return ghosts; }, get bad() { return bad.size; }, get layout() { return doc.set && quiltLayout(); }, get sel() { return [...sel]; }, outline: (p) => verts(p), get tool() { return tool; }, get draft() { return draft; }, get nib() { return nib; }, get mine() { return mine; }, get count() { return allCount(); }, screen: (x, y) => [(x - cam.x) * cam.z + innerWidth / 2, (y - cam.y) * cam.z + innerHeight / 2] };
