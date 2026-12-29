import { verts, copies, overlaps, contains, same, snap, mod, SHAPES, shapeOf, isRect, rectId, rectSize, cutOf, centerCut, cutCenter } from "./geom.js";
import { SETS, TURNS, PLAIN, newSet, setKind, layout, inCell, triSquares, blockFacts } from "./blocks.js";
import { STOCK, cutList, backing, bindingStrips, frac } from "./cutlist.js";
import { FABRICS, RENAMED, PLAINS } from "./fabrics.js";
const VERSION = "0.12.1", KEY = "super-flannel-board-v1", STEPS = [0, 5, 15, 22.5, 30, 45, 60, 90];
const $ = (id) => document.getElementById(id), cv = $("board"), g = cv.getContext("2d");
const CENTER = { cx: 0, cy: 0 };
const uid = () => Math.random().toString(36).slice(2, 9);
const blank = () => ({ v: 1, name: "First quilt", side: 2, pieces: [], groups: {}, bg: "#efe4cf", outline: { on: true, w: 24, h: 24 }, widths: {}, blocks: [], block: { w: 12, h: 12 }, set: null, binding: null });

let doc = blank(), undo = [], redo = [], bad = new Set();
let hand = null, ghosts = [], land = null, hover = null, menuFor = null, menuWhole = true;
let sym = { n: 8, mode: "radial", ...CENTER }, match = true, localPivot = false, step = 45, parentG = null;
const overrides = new Map();
const cam = { x: 0, y: 0, z: 30 }, mouse = { x: 0, y: 0, in: false }, mods = { alt: false, ctrl: false, shift: false };
let current = "dragons-red", shape = "d45", drag = null, trash = false; // trash: the delete tool is on

/* ---------- document ---------- */
const snapDoc = () => JSON.stringify(doc);
function store() { try { localStorage.setItem(KEY, snapDoc()); } catch { toast("Could not autosave. Use Save to keep a file."); } }
function after() {
  bad = new Set(); const P = doc.pieces;
  for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) if (overlaps(P[i], P[j])) { bad.add(P[i].id); bad.add(P[j].id); }
  for (const id of Object.keys(doc.groups)) if (!P.some((p) => p.g === id)) delete doc.groups[id];
  if (!hand?.from) store();
  panel(); refresh();
}
function commit(fn) { if (hand?.from) cancelHand(); undo.push(snapDoc()); if (undo.length > 200) undo.shift(); redo = []; fn(); after(); }
function travel(from, to, word) {
  turnedAt = 0;
  if (hand?.from) return cancelHand();
  if (!from.length) return toast("Nothing to " + word);
  to.push(snapDoc()); const was = doc.open, big = JSON.stringify(doc.outline); doc = JSON.parse(from.pop()); closePops(); if (was !== doc.open) { hand = null; reset(); } after(); if (was !== doc.open || big !== JSON.stringify(doc.outline) && doc.set) fit();
}
function validate(d) {
  const num = Number.isFinite;
  if (!d || d.v !== 1 || !Array.isArray(d.pieces) || typeof d.groups !== "object" || !d.groups) throw 0;
  const out = { ...blank(), side: num(d.side) && d.side > 0 ? d.side : 2, name: String(d.name || "Untitled").slice(0, 60) };
  const fab = (f) => (Object.hasOwn(RENAMED, f) ? RENAMED[f] : FABRICS.some((x) => x.id === f) || /^#[0-9a-f]{6}$/i.test(f) ? f : "#999999");
  const scene = (d) => { // the pieces, sets and background of the quilt or of one block
    if (!d || !Array.isArray(d.pieces) || typeof d.groups !== "object" || !d.groups) throw 0;
    const out = { pieces: [], groups: {}, bg: fab(d.bg) }; if (num(d.bgWidth) && d.bgWidth >= 0.5 && d.bgWidth <= 200) out.bgWidth = d.bgWidth;
    for (const [id, q] of Object.entries(d.groups)) if (q.n >= 1 && q.n <= 8) out.groups[id] = { n: q.n | 0, mode: q.mode === "mirror" ? "mirror" : "radial", cx: +q.cx || 0, cy: +q.cy || 0, removed: Array.isArray(q.removed) ? q.removed.filter(num) : [] };
    for (const p of d.pieces) { if (![p.x, p.y, p.rot, p.side].every(num) || p.side <= 0 || !shapeOf(p.shape) || !out.groups[p.g]) throw 0; out.pieces.push({ id: uid(), g: p.g, slot: p.slot | 0, shape: p.shape || "d45", x: p.x, y: p.y, rot: p.rot, side: p.side, fabric: fab(p.fabric), u: +p.u || 0, v: +p.v || 0, a: +p.a || 0 }); }
    return out;
  };
  const edges = (o = {}) => ({ on: o.on !== false, w: num(o.w) ? Math.min(120, Math.max(4, o.w)) : 24, h: num(o.h) ? Math.min(120, Math.max(4, o.h)) : 24, a: num(o.a) ? mod(o.a, 360) : 0 });
  Object.assign(out, scene(d)); out.outline = edges(d.outline);
  for (const f of FABRICS) if (num(d.widths?.[f.id]) && d.widths[f.id] >= 0.5) out.widths[f.id] = d.widths[f.id];
  const clamp = (v, lo, hi, or) => (num(v) ? Math.min(hi, Math.max(lo, v)) : or), has = (id) => out.blocks.some((b) => b.id === id);
  if (Array.isArray(d.blocks)) for (const b of d.blocks) if (/^\w{1,12}$/.test(b.id) && b.id !== PLAIN && !has(b.id)) out.blocks.push({ id: b.id, name: String(b.name || "Block").slice(0, 40), ...scene(b) });
  out.block = { w: clamp(d.block?.w, 4, 60, 12), h: clamp(d.block?.h, 4, 60, 12) };
  const q = d.set; if (q && out.blocks.length) {
    const t = newSet(has(q.main) ? q.main : out.blocks[0].id, clamp(q.cols, 1, 20, 2) | 0, clamp(q.rows, 1, 20, 2) | 0);
    t.on = q.on !== false; if (Object.hasOwn(SETS, q.set)) t.set = q.set; if (Object.hasOwn(TURNS, q.turn)) t.turn = q.turn; if (q.other === PLAIN || has(q.other)) t.other = q.other;
    for (const k of ["fab", "sashFab", "postFab", "borderFab"]) if (q[k]) t[k] = fab(q[k]);
    t.sash = q.sash > 0 ? clamp(q.sash, 0.5, 12, 0) : 0; t.border = q.border > 0 ? clamp(q.border, 0.5, 12, 0) : 0;
    for (const [k, c] of Object.entries(q.cells || {})) if (/^\d+,\d+(,i)?$/.test(k)) { const e = {}; if (c.b === PLAIN || has(c.b)) e.b = c.b; if ([90, 180, 270].includes(c.rot)) e.rot = c.rot; if (c.flip) e.flip = true; if (Object.keys(e).length) t.cells[k] = e; }
    if (fits(layout(t, out.block.w, out.block.h))) out.set = t;
  }
  if (has(d.open) && d.home) { out.open = d.open; out.home = { ...scene(d.home), outline: edges(d.home.outline) }; out.outline = { on: true, ...out.block, a: 0 }; }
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
const sideOf = (id) => (isRect(id) ? 1 : doc.side);

/* ---------- blocks ---------- */
// While a block is open, its pieces are doc.pieces and the quilt waits in doc.home,
// so every tool works the same inside a block.
const MOST = 120, fits = (L) => L.W <= MOST + 0.01 && L.H <= MOST + 0.01;
const sceneOf = (d) => ({ pieces: d.pieces, groups: d.groups, bg: d.bg, ...(d.bgWidth && { bgWidth: d.bgWidth }) });
const blockOf = (id) => { const b = doc.blocks.find((q) => q.id === id); return b && b.id === doc.open ? { id: b.id, name: b.name, ...sceneOf(doc) } : b; };
const show = (scene) => { delete doc.bgWidth; Object.assign(doc, scene); };
const setOn = () => !doc.open && !!doc.set?.on;
let laid = { key: "", L: null };
function quiltLayout() { const key = JSON.stringify([doc.set, doc.block]); if (laid.key !== key) laid = { key, L: layout(doc.set, doc.block.w, doc.block.h) }; return laid.L; }
const cellAt = (x, y) => (setOn() ? quiltLayout().cells.find((q) => inCell(q, doc.block.w, doc.block.h, x, y)) : null);
const tooBig = (L) => toast(`That would be ${Math.ceil(L.W)} × ${Math.ceil(L.H)} in. Quilts here can be up to ${MOST} in`);
function fitOutline() { if (doc.set?.on) { const L = quiltLayout(), o = doc.open ? doc.home : doc; o.outline = { on: true, w: L.W, h: L.H, a: 0 }; } }
function stow() { Object.assign(doc.blocks.find((b) => b.id === doc.open), { bgWidth: undefined }, sceneOf(doc)); show(doc.home); delete doc.home; delete doc.open; }
function unhand() { if (hand?.from) cancelHand(); hand = null; trash = false; hover = null; closePops(); }
function openBlock(id) {
  unhand(); if (doc.open === id) return; if (doc.open) stow();
  const b = doc.blocks.find((q) => q.id === id); doc.home = { ...sceneOf(doc), outline: doc.outline }; doc.open = id; show(sceneOf(b)); doc.outline = { on: true, ...doc.block, a: 0 };
  reset(); $("blocks").hidden = false; $("keys").classList.add("shut"); after(); fit(); if (!doc.pieces.length) { take(current); panel(); }
}
function closeBlock() { unhand(); if (!doc.open) return; stow(); fitOutline(); reset(); after(); fit(); }
const nextName = () => { for (let i = 0; ; i++) { const n = "Block " + (i < 26 ? String.fromCharCode(65 + i) : i + 1); if (!doc.blocks.some((b) => b.name === n)) return n; } };
/** Add a block. The first one also lays out the quilt, unless there are loose pieces it would sit under. */
function addBlock(scene, name = nextName()) {
  const id = uid();
  doc.blocks.push({ id, name, pieces: [], groups: {}, bg: "#efe4cf", ...JSON.parse(JSON.stringify(scene || {})) });
  if (!doc.set) { const o = (doc.home || doc).outline, n = (a, b) => Math.max(1, Math.min(20, Math.floor(MOST / b), Math.round(a / b))); doc.set = { ...newSet(id, n(o.w, doc.block.w), n(o.h, doc.block.h)), on: !(doc.home || doc).pieces.length }; fitOutline(); }
  return id;
}
function newBlock() { unhand(); let id; commit(() => (id = addBlock())); openBlock(id); }
function copyBlock() { unhand(); let id; commit(() => (id = addBlock(sceneOf(doc), (doc.blocks.find((b) => b.id === doc.open).name + " copy").slice(0, 40)))); openBlock(id); toast("This is the copy. The first one is unchanged"); }
/** The quilt on the board becomes the first block. */
function blockFromQuilt() {
  const o = doc.outline; if (o.w > 60 || o.h > 60) return toast("Blocks can be up to 60 in. Make the outline smaller first");
  unhand(); let id; commit(() => { doc.block = { w: o.w, h: o.h }; const scene = sceneOf(doc); doc.pieces = []; doc.groups = {}; id = addBlock(scene); doc.set.cols = doc.set.rows = 2; fitOutline(); });
  $("blocks").hidden = false; $("keys").classList.add("shut"); panel(); fit(); toast("Your design is now a block, repeated 2 × 2");
}
function deleteBlock() {
  unhand(); const id = doc.open, name = doc.blocks.find((b) => b.id === id).name;
  commit(() => {
    stow(); doc.blocks = doc.blocks.filter((b) => b.id !== id); const t = doc.set; if (!doc.blocks.length) { doc.set = null; return; }
    if (t.main === id) t.main = doc.blocks[0].id; if (t.other === id) t.other = ""; for (const [k, c] of Object.entries(t.cells)) if (c.b === id) delete t.cells[k]; fitOutline();
  }); reset(); fit(); toast(`${name} deleted. Undo brings it back`);
}
function patchSet(patch) {
  const next = { ...doc.set, ...patch }, L = layout(next, doc.block.w, doc.block.h); if (!fits(L)) { tooBig(L); return panel(); }
  const before = JSON.stringify(doc.outline); commit(() => { doc.set = next; fitOutline(); }); if (before !== JSON.stringify(doc.outline)) fit();
}
function patchCell(key, patch) { const c = { ...doc.set.cells[key], ...patch }; for (const k of Object.keys(c)) if (!c[k]) delete c[k]; const cells = { ...doc.set.cells, [key]: c }; if (!Object.keys(c).length) delete cells[key]; patchSet({ cells }); }
const turnCell = (key, d) => patchCell(key, { rot: mod((doc.set.cells[key]?.rot || 0) + d * (doc.block.w === doc.block.h ? 90 : 180), 360) });
/** Every loose piece plus every piece in every block copy. */
const allCount = () => doc.pieces.length + (setOn() ? quiltLayout().cells.reduce((n, q) => n + (blockOf(q.b)?.pieces.length || 0), 0) : 0);

/* ---------- hand ---------- */
function take(fabric, extra = {}) { trash = false; if (hand?.from) cancelHand(); hand = { shape, fabric, rot: hand?.rot ?? 90, side: sideOf(shape), u: Math.random(), v: Math.random(), slot: 0, ...extra }; closePops(); refresh(); }
function pickUp(p, whole) {
  const before = snapDoc(), q = doc.groups[p.g], set = whole ? groupOf(p) : [p];
  const fabrics = {}; set.forEach((s) => (fabrics[s.slot] = s));
  hand = { shape: p.shape, fabric: p.fabric, rot: p.rot, side: p.side, u: p.u, v: p.v, a: p.a, slot: whole ? p.slot : 0, from: { before, fabrics: whole ? fabrics : {}, removed: whole ? q.removed : [], n: whole ? q.n : 1, mode: q.mode } };
  sym = whole ? symOf(q) : { n: 1, mode: "radial", ...CENTER };
  localPivot = !!(sym.cx || sym.cy); parentG = null;
  if (!whole) q.removed.push(p.slot);
  doc.pieces = doc.pieces.filter((s) => !set.includes(s)); hover = null; closePops(); after();
}
/** Hold a copy of a piece, cut from the same spot; with `whole` it brings its set's symmetry. */
function duplicate(p, whole) {
  const q = doc.groups[p.g]; current = p.fabric; shape = p.shape; if (isRect(shape)) sizeRect(...rectSize(shape));
  sym = whole ? symOf(q) : { n: 1, mode: "radial", ...CENTER }; localPivot = !!(sym.cx || sym.cy); parentG = null;
  take(p.fabric, { rot: p.rot, u: p.u, v: p.v, a: p.a, side: p.side, keep: true }); panel();
}
function toggleTrash(on = !trash) {
  if (hand?.from) cancelHand();
  trash = on; hand = null; tap = null; closePops(); hover = mouse.in ? at(mouse.x, mouse.y) : null; pointer(); panel(); refresh();
}
function cancelHand() { const f = hand?.from; hand = null; if (f) doc = JSON.parse(f.before); after(); }
function rotate(dir, amount = step || 1) {
  if (!hand) return;
  const joined = land && land.kind !== "free" && land.parent;
  let r = joined ? land.rot : hand.rot;
  if (step && !joined && Math.abs(r / step - Math.round(r / step)) > 1e-6) r = (dir > 0 ? Math.floor(r / step) : Math.ceil(r / step)) * step;
  hand.rot = mod(r + dir * amount, 360); refresh();
}
const level = () => (mods.alt ? (mods.ctrl ? "none" : "edge") : "full");
function aim() {
  ghosts = []; land = null; if (!hand || !mouse.in) return;
  const [x, y] = world(mouse.x, mouse.y), L = setOn() && quiltLayout(), edge = L && { shape: rectId(L.W, L.H), x: 0, y: 0, rot: 90, side: 1 };
  const solve = () => snap({ shape: hand.shape, x, y, rot: hand.rot, side: hand.side, pieces: edge ? [...doc.pieces, edge] : doc.pieces, pivot: sym, step, level: level() });
  land = solve();
  const pg = land.parent?.g ?? null;
  if (pg && pg !== parentG) { parentG = pg; if (match && !localPivot && !hand.from && !hand.keep && doc.groups[pg]) { sym = overrides.get(pg) || symOf(doc.groups[pg]); panel(); } }
  const f = hand.from, kept = f && f.n === sym.n && f.mode === sym.mode;
  ghosts = copies({ shape: hand.shape, x: land.x, y: land.y, rot: land.rot, side: hand.side }, sym, kept ? hand.slot : 0)
    .filter((q) => !kept || !f.removed.includes(q.slot))
    .map((q) => { const o = (kept && f.fabrics[q.slot]) || hand; return { ...q, fabric: o.fabric, u: o.u, v: o.v, a: o.a || 0 }; });
  ghosts.forEach((q, i) => { q.dup = doc.pieces.some((p) => same(p, q)); q.bad = !q.dup && (doc.pieces.some((p) => overlaps(p, q)) || ghosts.some((o, j) => j !== i && overlaps(o, q))); });
}
function place() {
  aim(); const fresh = ghosts.filter((q) => !q.dup);
  if (!fresh.length) return toast("There is already a piece here");
  const f = hand.from, id = uid(), before = f ? f.before : snapDoc(), kept = f && f.n === sym.n && f.mode === sym.mode;
  undo.push(before); redo = [];
  doc.groups[id] = { ...symOf(sym), removed: [...(kept ? f.removed : []), ...ghosts.filter((q) => q.dup).map((q) => q.slot)] };
  for (const q of fresh) doc.pieces.push({ id: uid(), g: id, slot: q.slot, shape: q.shape, x: q.x, y: q.y, rot: q.rot, side: q.side, fabric: q.fabric, u: q.u, v: q.v, a: q.a });
  if (f) hand = null; else { hand.rot = land.rot; if (!hand.keep) { hand.u = Math.random(); hand.v = Math.random(); } }
  after();
}
function removePieces(list) {
  commit(() => { for (const p of list) doc.groups[p.g]?.removed.push(p.slot); doc.pieces = doc.pieces.filter((p) => !list.includes(p)); });
  hover = null; closePops();
}
/** Turn pieces into independent single pieces. */
function detach(list) { for (const p of list) { doc.groups[p.g].removed.push(p.slot); const id = uid(); doc.groups[id] = { n: 1, mode: "radial", ...CENTER, removed: [] }; p.g = id; p.slot = 0; } }

/* ---------- drawing ---------- */
let loaded = 0; const images = {}; for (const f of FABRICS) { const im = new Image(); im.onload = () => { loaded++; refresh(); }; im.src = `./fabrics/${f.id}.jpg`; images[f.id] = im; }
const actual = (id) => FABRICS.find((f) => f.id === id).inches;
// With no width chosen, a photo shrinks until each piece's outline only just
// fits on it: cutOf never lets a piece run off, so any tiny width does that.
const LARGEST = 0.01, inches = (id) => doc.widths[id] || LARGEST;
/** Real size of a fabric photo in inches. */
const photo = (f, W = inches(f)) => [W, (W * (images[f].naturalHeight || 1)) / (images[f].naturalWidth || 1)];
/** Change a print's scale (0 for largest) without moving what each piece shows. */
function rescale(f, W, centers) {
  const all = doc.pieces.filter((p) => p.fabric === f); centers ??= new Map(all.map((p) => [p.id, cutCenter(p, ...photo(f))]));
  if (W) doc.widths[f] = W; else delete doc.widths[f];
  for (const p of all) centerCut(p, ...photo(f), ...centers.get(p.id));
}
const world = (sx, sy) => [(sx - innerWidth / 2) / cam.z + cam.x, (sy - innerHeight / 2) / cam.z + cam.y];
function path(c, p) { const v = verts(p); c.beginPath(); c.moveTo(...v[0]); for (let i = 1; i < v.length; i++) c.lineTo(...v[i]); c.closePath(); }
function drawPiece(c, p, alpha = 1) {
  c.save(); c.globalAlpha = alpha; path(c, p);
  if (p.fabric[0] === "#") { c.fillStyle = p.fabric; c.fill(); }
  else {
    const im = images[p.fabric]; c.fillStyle = "#777"; if (isRect(p.shape) && im.naturalWidth) {
      c.translate(p.x, p.y); c.rotate(((p.rot - 90) * Math.PI) / 180); c.fillStyle = tiled(c, p.fabric, doc.widths[p.fabric] || leastWidth(p.fabric)); c.fill(shapePath(p));
    } else if (!im.complete || !im.naturalWidth) c.fill();
    else {
      c.clip(); c.translate(p.x, p.y); c.rotate((p.rot * Math.PI) / 180);
      const c1 = cutOf(p, ...photo(p.fabric));
      c.rotate((-(p.a || 0) * Math.PI) / 180); c.drawImage(im, -c1.ox - c1.x, -c1.oy - c1.y, c1.W, c1.H);
    }
  }
  c.restore();
}
/** Repeating prints start as zoomed out as a 45° diamond's largest cutout, so one fabric matches everywhere. */
const leastWidth = (f) => cutOf({ shape: "d45", side: doc.side }, ...photo(f, LARGEST)).W, bgLeast = (s = doc) => leastWidth(s.bg), bgWidth = (s = doc) => s.bgWidth || bgLeast(s);
/** A rectangle in its own upright frame, centred on 0,0. */
const shapePath = (p) => { const [w, h] = rectSize(p.shape), q = new Path2D(); q.rect(-w / 2, -h / 2, w, h); return q; };
const tiles = new Map(); // 2 x 2 mirrored photos (hides the edges), drawn once per fabric and zoom level
function tiled(c, id, width) {
  const im = images[id], [W, H] = photo(id, width), m = c.getTransform(), pw = Math.max(8, Math.min(im.naturalWidth, 1000, Math.round(W * Math.hypot(m.a, m.b)))), ph = Math.max(8, Math.round((pw * H) / W)), key = id + pw;
  let t = tiles.get(key);
  if (!t) {
    t = document.createElement("canvas"); t.width = pw * 2; t.height = ph * 2; const q = t.getContext("2d"); q.imageSmoothingQuality = "high";
    for (const i of [0, 1]) for (const j of [0, 1]) { q.setTransform(i ? -1 : 1, 0, 0, j ? -1 : 1, i * pw * 2, j * ph * 2); q.drawImage(im, 0, 0, pw, ph); }
    if (tiles.size > 12) tiles.delete(tiles.keys().next().value); tiles.set(key, t);
  }
  const p = c.createPattern(t, "repeat"); p.setTransform(new DOMMatrix().scale(W / pw, H / ph)); return p;
}
const cloth = (c, f, width) => (f[0] === "#" ? f : images[f]?.naturalWidth ? tiled(c, f, width || doc.widths[f] || leastWidth(f)) : "#999");
function drawBg(c, x, y, w, h, s = doc) { c.fillStyle = cloth(c, s.bg, s.bg[0] !== "#" && images[s.bg]?.naturalWidth ? bgWidth(s) : 0); c.fillRect(x, y, w, h); }
const prints = new Map(); // finished pictures of blocks, redrawn only when a block or the zoom changes
function blockPicture(b, scale) {
  const { w, h } = doc.block, k = Math.min(1600 / Math.max(w, h), 2 ** (Math.ceil(Math.log2(Math.max(2, scale)) * 2) / 2)), key = b.id + "@" + Math.round(k * 100), look = JSON.stringify([w, h, k, loaded, doc.side, doc.widths, sceneOf(b)]);
  const old = prints.get(key); if (old?.look === look) return old.t;
  const t = document.createElement("canvas"); t.width = Math.round(w * k); t.height = Math.round(h * k); const c = t.getContext("2d"); c.scale(t.width / w, t.height / h); c.translate(w / 2, h / 2); c.lineJoin = "round";
  drawBg(c, -w / 2, -h / 2, w, h, b); for (const p of b.pieces) { drawPiece(c, p); c.lineWidth = Math.max(1 / k, 0.02); c.strokeStyle = "rgba(0,0,0,.35)"; path(c, p); c.stroke(); }
  prints.delete(key); if (prints.size > 24) prints.delete(prints.keys().next().value); prints.set(key, { look, t }); return t;
}
function drawLayout(c, L, fab, skip) {
  const { w, h } = doc.block, m = c.getTransform(), scale = Math.hypot(m.a, m.b), e = 0.4 / scale; // a hair of overlap hides joins between copies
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
  const t = doc.set, on = setKind(t, doc.block.w, doc.block.h) === "point", size = on ? 3 : 5, L = layout({ ...t, cols: size, rows: size, main: doc.open, other: t.other === doc.open ? t.main : t.other, border: 0, cells: {} }, doc.block.w, doc.block.h);
  g.save(); g.globalAlpha = 0.5; if (on) g.rotate(-Math.PI / 4); drawLayout(g, { ...L, tris: [], rects: L.rects.filter((q) => q.label !== "End filler") }, t.fab, on ? "1,1" : "2,2"); g.restore();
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
  if (doc.open && repeats && doc.set) drawNeighbors();
  if (o.on) turned(g, () => drawBg(g, -o.w / 2, -o.h / 2, o.w, o.h)); else drawBg(g, x0, y0, W * px, H * px);
  g.lineJoin = "round"; if (setOn()) drawLayout(g, quiltLayout(), doc.set.fab);
  for (const p of doc.pieces) { drawPiece(g, p); g.lineWidth = px; g.strokeStyle = "rgba(0,0,0,.45)"; path(g, p); g.stroke(); }
  const flag = (p) => { path(g, p); g.fillStyle = "rgba(255,40,30,.45)"; g.fill(); g.lineWidth = 2.5 * px; g.strokeStyle = "#ff3b2e"; g.stroke(); };
  for (const p of doc.pieces) if (bad.has(p.id)) flag(p);
  drawBinding(g);
  if (o.on) { g.setLineDash([8 * px, 5 * px]); for (const [c, w] of [["rgba(0,0,0,.7)", 4], ["#f0b445", 2]]) { g.strokeStyle = c; g.lineWidth = w * px; turned(g, () => g.strokeRect(-o.w / 2, -o.h / 2, o.w, o.h)); } g.setLineDash([]); }
  const glow = (list) => { for (const [c, w] of [["rgba(0,0,0,.8)", 5], [trash && !menuFor ? "#ff3b2e" : "#f0b445", 2.5]]) for (const p of list) { path(g, p); g.strokeStyle = c; g.lineWidth = w * px; g.stroke(); } };
  if (menuFor) glow(menuWhole ? groupOf(menuFor) : [menuFor]);
  else if (!hand && hover) { const list = mods.shift ? [hover] : groupOf(hover); if (trash) for (const p of list) { path(g, p); g.fillStyle = "rgba(255,40,30,.45)"; g.fill(); } glow(list); }
  if (setOn()) { const { w, h } = doc.block, key = cellFor || (!hand && !hover && !trash && mouse.in ? cellAt(...world(mouse.x, mouse.y))?.key : null), q = key && quiltLayout().cells.find((c) => c.key === key);
    if (q) { g.save(); g.translate(q.x, q.y); g.rotate((q.rot * Math.PI) / 180); for (const [c, l] of [["rgba(0,0,0,.8)", 5], ["#f0b445", 2.5]]) { g.strokeStyle = c; g.lineWidth = l * px; g.strokeRect(-w / 2, -h / 2, w, h); } g.restore(); } }
  for (const q of ghosts) { if (q.dup) continue; drawPiece(g, q, 0.82); if (q.bad) flag(q); else { path(g, q); g.lineWidth = 2 * px; g.strokeStyle = "#fff"; g.stroke(); } }
  if (land?.edge) { g.beginPath(); g.moveTo(...land.edge[0]); g.lineTo(...land.edge[1]); g.strokeStyle = "#3dffc0"; g.lineWidth = 4 * px; g.stroke(); }
  if (hand) { // symmetry center and spokes
    g.strokeStyle = "rgba(240,180,69,.9)"; g.lineWidth = 1.5 * px; g.beginPath(); g.arc(sym.cx, sym.cy, 6 * px, 0, 7); g.moveTo(sym.cx - 11 * px, sym.cy); g.lineTo(sym.cx + 11 * px, sym.cy); g.moveTo(sym.cx, sym.cy - 11 * px); g.lineTo(sym.cx, sym.cy + 11 * px); g.stroke();
  }
  const n = ghosts.filter((q) => q.bad).length;
  if (n !== draw.n) { draw.n = n; warn(); }
}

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
  const made = {}; for (const p of doc.pieces) { const k = isRect(p.shape) ? "rect" : p.shape; made[k] = (made[k] || 0) + 1; }
  $("shapes").innerHTML = [...Object.entries(SHAPES).map(([id, q]) => [id, id, q.name]), ["rect", rectId(...rect), "Rectangle, any size"]].map(([id, real, name]) => `<button class="shape ${id === (isRect(shape) ? "rect" : shape) ? "on" : ""}" data-shape="${id}" title="${name}" aria-label="${name}">${shapeIcon(real)}${made[id] ? `<em>${made[id]}</em>` : ""}</button>`).join("");
  $("shapeName").textContent = isRect(shape) ? "Rectangle" : shapeOf(shape).name;
  $("rectField").hidden = !isRect(shape); if (document.activeElement !== $("rectW")) $("rectW").value = rect[0]; if (document.activeElement !== $("rectH")) $("rectH").value = rect[1];
  const used = {}; for (const p of doc.pieces) used[p.fabric] = (used[p.fabric] || 0) + 1;
  const plains = [...new Set([...PLAINS.map((f) => f.id), ...Object.keys(used), current].filter((f) => f[0] === "#"))];
  $("swatches").innerHTML = [...FABRICS.map((f) => f.id), ...plains].map((f) => swatch(f, f === current, used[f] ? `<em>${used[f]}</em>` : "")).join("");
  $("scaleField").hidden = current[0] === "#"; if (current[0] !== "#" && document.activeElement !== $("printWidth")) $("printWidth").value = doc.widths[current] ? +doc.widths[current].toFixed(1) : "";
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
  drawBlocks(); $("quilt").classList.toggle("inBlock", !!doc.open); $("quiltTitle").textContent = doc.open ? "Block" : "Quilt"; $("bindChip").style = doc.binding ? chip(doc.binding.fabric) : ""; $("bindVal").textContent = doc.binding ? "Change" : "None";
  $("outlineVal").textContent = doc.outline.on ? "On" : "Off";
  for (const [i, k] of [["outW", "w"], ["outH", "h"], ["outA", "a"]]) if (document.activeElement !== $(i)) $(i).value = +(doc.outline[k] || 0).toFixed(2);
  $("bgChip").style = chip(doc.bg); $("count").textContent = allCount(); savedLine(); warn(); keys();
}
function keys() {
  const K = (s) => s.split(" ").map((k) => `<kbd class="${(k === "Alt" && mods.alt) || (k === "Ctrl" && mods.ctrl) || (k === "Shift" && mods.shift) ? "on" : ""}">${k}</kbd>`).join(" ");
  const L = trash
    ? [["Click", "Delete the set"], ["Shift Click", "Delete one piece"], ["Ctrl Z", "Undo"], ["T", "Put the delete tool away"]]
    : hand
    ? [["Click", hand.from ? "Put the set down" : "Place"], ["Q E", step ? `Turn ${step}°` : "Turn smoothly (hold)"], ["X", "More copies, Shift for fewer"], ["R", "Rotated or mirrored copies"], ["F", "Center on spot at cursor"], ["C", "Angle snap"], ["V", "Next shape"], ["Alt", "Slide along edges"], ["Ctrl Alt", "No snapping"], ["Esc", hand.from ? "Put it back" : "Empty hand"], ["Del", "Discard"]]
    : [["Click", "Pick up the set"], ["Shift Click", "Pick up one piece"], ["Ctrl Click", "Pick up a duplicate"], ["Double-click", "Choose cutout"], ["Right-click", "Piece menu"], ["D", "New piece"], ["V", "Next shape"], ["T", "Delete tool"], ["Del", "Delete set, Shift for one"], ["Ctrl Z", "Undo"], ["Ctrl S", "Save"], ["L", "Cut list"], ["B", doc.open ? "Back to the quilt" : "Blocks"], ...(setOn() ? [["Q E", "Turn the block at cursor"], ["Double-click", "Edit that block"]] : [])];
  L.push(...(doc.open ? [] : [["Shift Q E", "Turn the outline"]]), ["Wheel", "Zoom"], ["Middle", "Drag to pan"], ["0", "Fit quilt"]);
  $("keyList").innerHTML = L.map(([k, t]) => `<dt>${K(k)}</dt><dd>${t}</dd>`).join("");
  const lv = level(), st = $("status"); st.className = "hud " + (trash ? "trash" : lv);
  st.textContent = trash ? "Delete tool: click a set to remove it" : !hand ? (setOn() ? "Double-click a block to edit it, right-click to change that spot" : "Hand empty. Pick a shape or fabric, or press D") : { full: "Snapping to corners and edges", edge: "Edges only: slide along the line", none: "Snapping off" }[lv];
}
let tt; function toast(m) { $("toast").textContent = m; $("toast").classList.add("show"); clearTimeout(tt); tt = setTimeout(() => $("toast").classList.remove("show"), 2200); }
const pops = ["menu", "bgPop", "rolePop", "cellPop"], popped = () => pops.some((p) => !$(p).hidden);
function closePops() { menuFor = cellFor = role = null; for (const p of pops) $(p).hidden = true; }
function openAt(el, x, y) { el.hidden = false; const r = el.getBoundingClientRect(); el.style.left = Math.max(8, Math.min(x, innerWidth - r.width - 8)) + "px"; el.style.top = Math.max(8, Math.min(y, innerHeight - r.height - 8)) + "px"; }
const palette = (sel) => `<div class="grid">${[...FABRICS, ...PLAINS].map((f) => swatch(f.id, f.id === sel)).join("")}<input type="color" value="${sel[0] === "#" ? sel : "#d8a13a"}" aria-label="Plain color" title="Plain color" style="width:100%;height:auto;aspect-ratio:1"></div>`;

function pieceMenu(p, x, y) {
  const set = groupOf(p), q = doc.groups[p.g], many = set.length > 1; menuFor = p; if (!many) menuWhole = false;
  $("menu").innerHTML = `<h3>${shapeOf(p.shape).name}</h3><p>${fabName(p.fabric)}<br>${many ? `Set of ${set.length}, ${q.n}-way ${q.mode === "mirror" ? "mirrored" : "rotated"}` : "Single piece"}</p>
  ${many ? `<div class="seg"><button data-m="whole" class="${menuWhole ? "on" : ""}">Whole set</button><button data-m="one" class="${menuWhole ? "" : "on"}">Just this one</button></div>` : ""}
  ${isRect(p.shape) ? `<div class="field">Size <span>${rectSize(p.shape).map((n, i) => `<input type="number" data-size="${i}" min="0.5" max="120" step="0.5" value="${n}" aria-label="${i ? "Height" : "Width"} in inches">`).join(" × ")} in</span></div>` : ""}
  ${palette(p.fabric)}<div class="acts"><button data-m="pick">Pick up</button><button data-m="copy">Copy</button>${p.fabric[0] === "#" || isRect(p.shape) ? "" : `<button data-m="cut">Cutout</button>`}${many ? `<button data-m="split">${menuWhole ? "Break up set" : "Take out of set"}</button>` : ""}<button data-m="del" class="danger">Delete</button></div>`;
  openAt($("menu"), x, y); refresh();
}
const menuPos = () => [parseFloat($("menu").style.left), parseFloat($("menu").style.top)];
const targets = () => (menuWhole ? groupOf(menuFor) : [menuFor]);
function paint(f) { const ids = targets().map((p) => p.id), keep = menuFor.id; commit(() => doc.pieces.forEach((p) => { if (ids.includes(p.id)) p.fabric = f; })); pieceMenu(doc.pieces.find((p) => p.id === keep), ...menuPos()); }
$("menu").addEventListener("click", (e) => {
  const b = e.target.closest("button"); if (!b || !menuFor) return; const p = menuFor;
  if (b.dataset.fab) return paint(b.dataset.fab);
  switch (b.dataset.m) {
    case "whole": case "one": menuWhole = b.dataset.m === "whole"; return pieceMenu(p, ...menuPos());
    case "pick": return pickUp(p, menuWhole);
    case "copy": return duplicate(p, menuWhole);
    case "cut": return openCut(p, menuWhole);
    case "split": { const l = targets(); commit(() => detach(l)); closePops(); return refresh(); }
    case "del": return removePieces(targets());
  }
});
$("menu").addEventListener("change", (e) => {
  if (e.target.dataset.size) {
    const id = rectId(...[...$("menu").querySelectorAll("[data-size]")].map((q) => +q.value)), keep = menuFor.id, ids = targets().filter((p) => isRect(p.shape)).map((p) => p.id);
    if (!rectSize(id)) toast("Rectangles can be 0.5 to 120 inches"); else commit(() => doc.pieces.forEach((p) => { if (ids.includes(p.id)) p.shape = id; }));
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
let repeats = true, cellFor = null, role = null;
const esc = (t) => t.replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`);
const options = (list, sel) => list.map(([v, t, off]) => `<option value="${v}" ${v === sel ? "selected" : ""} ${off ? "disabled" : ""}>${esc(t)}</option>`).join("");
const blockNames = () => doc.blocks.map((b) => [b.id, b.name]);
const roleBtn = (k, name) => `<button data-role="${k}" class="role" title="${name} fabric: ${fabName(doc.set[k])}" aria-label="${name} fabric" style="${chip(doc.set[k])}"></button>`;
function drawBlocks() {
  if ($("blocks").contains(document.activeElement)) document.activeElement.blur();
  $("blocksBtn").classList.toggle("on", !$("blocks").hidden); $("blocksVal").textContent = doc.blocks.length || "None"; if ($("blocks").hidden) return;
  const t = doc.set, kind = t && setKind(t, doc.block.w, doc.block.h), square = doc.block.w === doc.block.h, top = $("blockBody").scrollTop;
  const field = (name, inner) => `<label class="field">${name} <span>${inner}</span></label>`, group = (name, inner) => `<div class="field">${name} <span>${inner}</span></div>`, num = (k, max, step = 1, name = "") => `<input type="number" data-set="${k}" min="${step === 1 ? 1 : 0}" max="${max}" step="${step}" value="${t[k]}" aria-label="${name}">`;
  const thumbs = `<div id="thumbs">${doc.blocks.map((b) => `<button data-open="${b.id}" class="${doc.open === b.id ? "on" : ""}" title="Edit ${esc(b.name)}"><canvas width="112" height="112"></canvas><span>${esc(b.name)}</span></button>`).join("")}<button data-b="new" title="New block"><i>+</i><span>New block</span></button></div>`;
  let h;
  if (doc.open) h = `<input id="blockName" aria-label="Block name" maxlength="40" spellcheck="false" value="${esc(doc.blocks.find((b) => b.id === doc.open).name)}">
    <button data-b="repeats" class="wide"><span>Show repeats around it</span><b>${repeats ? "On" : "Off"}</b></button>
    <div class="row"><button data-b="copy">Duplicate</button><button data-b="delete" class="danger">Delete</button><button data-b="done" class="main">Back to quilt</button></div>${thumbs}`;
  else if (!t) h = `<p>Build one block, then repeat it across the quilt. Change the block and every copy changes.</p><div class="row"><button data-b="new" class="main">New block</button>${doc.pieces.length && doc.outline.on && !doc.outline.a ? `<button data-b="from">Use this design as a block</button>` : ""}</div>`;
  else h = `${thumbs}<button data-b="on" class="wide"><span>Blocks in quilt</span><b>${t.on ? "On" : "Off"}</b></button>${!t.on ? "" : `
    ${group("Grid", `${num("cols", 20, 1, "Blocks across")} × ${num("rows", 20, 1, "Blocks down")}`)}
    ${field("Setting", `<select data-set="set">${options(Object.entries(SETS).map(([k, n]) => [k, n, k === "point" && !square]), kind)}</select>`)}
    ${field("Turning", `<select data-set="turn">${options(Object.entries(TURNS).map(([k, n]) => [k, n, k === "pinwheel" && !square]), t.turn)}</select>`)}
    ${doc.blocks.length > 1 ? field("Main block", `<select data-set="main">${options(blockNames(), t.main)}</select>`) : ""}
    ${field("Every other", `<select data-set="other">${options([["", "Same block"], ...blockNames().filter(([id]) => id !== t.main), [PLAIN, "Plain fabric"]], t.other)}</select>`)}
    ${kind !== "straight" || quiltLayout().cells.some((q) => q.b === PLAIN) ? group(kind === "point" ? "Edge triangles" : kind === "brick" ? "End fillers" : "Plain squares", roleBtn("fab", "Plain")) : ""}
    ${kind === "straight" ? group("Sashing", `${num("sash", 12, 0.5, "Sashing width in inches")} in ${roleBtn("sashFab", "Sashing")}`) + (t.sash ? group("Cornerstones", roleBtn("postFab", "Cornerstone")) : "") : ""}
    ${group("Border", `${num("border", 12, 0.5, "Border width in inches")} in ${roleBtn("borderFab", "Border")}`)}
    ${Object.keys(t.cells).length ? `<button data-b="reset" class="wide"><span>Undo single-block changes</span></button>` : ""}`}`;
  $("blockBody").innerHTML = h; $("blockBody").scrollTop = top;
  for (const b of $("blockBody").querySelectorAll("[data-open]")) { const c = b.querySelector("canvas"), { w, h } = doc.block, k = 112 / Math.max(w, h); c.getContext("2d").drawImage(blockPicture(blockOf(b.dataset.open), k), (112 - w * k) / 2, (112 - h * k) / 2, w * k, h * k); }
}
function toggleBlocks() { if (doc.open) return closeBlock(); closePops(); $("blocks").hidden = !$("blocks").hidden; if (!$("blocks").hidden) $("keys").classList.add("shut"); panel(); fit(); }
$("blocksBtn").onclick = toggleBlocks; $("blocksShut").onclick = () => { $("blocks").hidden = true; panel(); fit(); };
$("blocks").addEventListener("click", (e) => {
  const b = e.target.closest("button"); if (!b) return; if (b.dataset.open) return openBlock(b.dataset.open);
  if (b.dataset.role) return roleMenu(b.dataset.role, b);
  switch (b.dataset.b) {
    case "new": return newBlock(); case "from": return blockFromQuilt(); case "copy": return copyBlock(); case "delete": return deleteBlock(); case "done": return closeBlock();
    case "repeats": repeats = !repeats; panel(); return refresh();
    case "on": return patchSet({ on: !doc.set.on }); case "reset": return patchSet({ cells: {} });
  }
});
$("blocks").addEventListener("change", (e) => {
  if (e.target.id === "blockName") { const name = e.target.value.trim() || "Block"; return commit(() => (doc.blocks.find((b) => b.id === doc.open).name = name)); }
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
  $("cellPop").innerHTML = `<h3>${q.b === PLAIN ? "Plain fabric" : esc(blockOf(q.b).name)}</h3><p>Changes only this spot in the quilt</p><label class="field">Use <span><select id="cellBlock">${options([["", "As the pattern"], ...blockNames(), [PLAIN, "Plain fabric"]], c.b || "")}</select></span></label>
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

function choose(f) { current = f; if (hand && !hand.from) hand.fabric = f; else take(f); panel(); refresh(); }
function chooseShape(id) { shape = id === "rect" ? rectId(...rect) : id; if (hand && !hand.from) { hand.shape = shape; hand.side = sideOf(shape); } else take(current); panel(); refresh(); }
$("shapes").addEventListener("click", (e) => { const b = e.target.closest("[data-shape]"); if (b) chooseShape(b.dataset.shape); });
for (const id of ["rectW", "rectH"]) $(id).addEventListener("change", (e) => {
  if (sizeRect(+$("rectW").value, +$("rectH").value)) chooseShape("rect"); else toast("Rectangles can be 0.5 to 120 inches"); [$("rectW").value, $("rectH").value] = rect; e.target.blur();
});
$("swatches").addEventListener("click", (e) => { const b = e.target.closest("[data-fab]"); if (b) choose(b.dataset.fab); });
$("plain").addEventListener("change", (e) => choose(e.target.value));
$("printWidth").addEventListener("change", (e) => { const v = +e.target.value; if (!v || (v >= 0.5 && v <= 60)) commit(() => rescale(current, v)); e.target.blur(); panel(); });
$("name").addEventListener("change", (e) => { if (hand?.from) cancelHand(); commit(() => (doc.name = e.target.value.trim() || "Untitled")); });
for (const [i, k] of [["outW", "w"], ["outH", "h"]]) $(i).addEventListener("change", (e) => {
  const v = Math.min(doc.open ? 60 : MOST, Math.max(4, +e.target.value || (doc.open ? 12 : 24)));
  if (doc.open) { const size = { ...doc.block, [k]: v }, L = layout(doc.set, size.w, size.h); if (!fits(L)) { tooBig(L); e.target.value = doc.block[k]; return; } commit(() => { doc.block = size; doc.outline[k] = v; fitOutline(); }); fit(); }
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
const cutSet = () => { const p = cutPiece(); return cut.whole ? groupOf(p).filter((q) => q.fabric === p.fabric && q.shape === p.shape) : [p]; };
function openCut(p, whole) {
  closePops();
  if (isRect(p.shape)) { menuWhole = whole; hand = null; return pieceMenu(p, mouse.x + 14, mouse.y - 20); } // big pieces repeat the print, so there is no spot to choose
  if (p.fabric[0] === "#") return toast("Plain colors have no print to position");
  if (!images[p.fabric].naturalWidth) return toast("That fabric photo is still loading");
  hand = null; hover = null;
  cut = { before: snapDoc(), id: p.id, fabric: p.fabric, whole };
  cut.centers = new Map(doc.pieces.filter((q) => q.fabric === p.fabric).map((q) => [q.id, cutCenter(q, ...photo(p.fabric))]));
  $("toast").classList.remove("show"); $("cut").hidden = false; panel(); drawCut(); refresh(); cc.focus();
}
function closeCut(keep) {
  if (!cut) return; const before = cut.before; cut = null; $("cut").hidden = true;
  if (!keep) doc = JSON.parse(before); else if (snapDoc() !== before) { undo.push(before); redo = []; }
  after();
}
function moveCut(fx, fy) { const a = cutPiece().a || 0; for (const p of cutSet()) { p.a = a; centerCut(p, ...photo(cut.fabric), fx, fy); cut.centers.set(p.id, cutCenter(p, ...photo(cut.fabric))); } drawCut(); refresh(); }
const shown = () => cutOf(cutPiece(), ...photo(cut.fabric)).W; // inches of fabric the photo stands for, for this piece
function scaleCut(W) { // 0 is the default, largest outline
  const least = cutOf(cutPiece(), ...photo(cut.fabric, LARGEST)).W;
  rescale(cut.fabric, W && Math.min(60, Math.max(least, W)), cut.centers); drawCut(); refresh();
}
function turnCut(a, center = cutCenter(cutPiece(), ...photo(cut.fabric))) { cutPiece().a = mod(Math.round(a * 10) / 10, 360); moveCut(...center); }
function turnCutKey(dir) { // same rule as turning a piece on the board
  let a = cutPiece().a || 0; const s = step || 1;
  if (step && Math.abs(a / s - Math.round(a / s)) > 1e-6) a = (dir > 0 ? Math.floor(a / s) : Math.ceil(a / s)) * s;
  turnCut(a + dir * s);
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
  if (!cut) return; const p = cutPiece(), im = images[cut.fabric], r = devicePixelRatio || 1, set = groupOf(p).filter((q) => q.fabric === p.fabric && q.shape === p.shape);
  const c = cutOf(p, ...photo(cut.fabric)), room = [Math.min(innerWidth - 60, 700), innerHeight - 290];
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
  $("cutTitle").textContent = `${shapeOf(p.shape).name} from ${fabName(cut.fabric)}`;
  $("cutWho").hidden = set.length < 2; $("cutWhole").textContent = `Whole set (${set.length})`; $("cutWhole").classList.toggle("on", cut.whole); $("cutOne").classList.toggle("on", !cut.whole);
  if (document.activeElement !== $("cutWidth")) $("cutWidth").value = +c.W.toFixed(1);
  $("cutLargest").classList.toggle("on", !doc.widths[cut.fabric]); $("cutActual").title = `About ${actual(cut.fabric)} in across`;
  if (document.activeElement !== $("cutAngle")) $("cutAngle").value = p.a || 0;
  $("cutStep").textContent = step ? `${step}°` : "smoothly";
}
const handles = (c, z) => [[c.x, c.y], [c.x + c.w, c.y], [c.x + c.w, c.y + c.h], [c.x, c.y + c.h]].map(([x, y]) => [Math.min(c.W * z - 7, Math.max(7, x * z)), Math.min(c.H * z - 7, Math.max(7, y * z))]);
const cutAt = (e) => { const b = cc.getBoundingClientRect(); return [e.clientX - b.left, e.clientY - b.top, b.width, b.height]; };
cc.addEventListener("pointerdown", (e) => {
  if (e.button) return; cc.setPointerCapture(e.pointerId); const [x, y, w, h] = cutAt(e), p = cutPiece(), c = cutOf(p, ...photo(cut.fabric)), [fx, fy] = cutCenter(p, ...photo(cut.fabric));
  const kn = knob(p, c, cut.scale), aim = (Math.atan2(y - kn.my, x - kn.mx) * 180) / Math.PI;
  if (Math.hypot(kn.x - x, kn.y - y) < 14) cut.drag = { turn: (p.a || 0) - aim, center: [fx, fy], x: kn.mx, y: kn.my };
  else if (handles(c, cut.scale).some(([X, Y]) => Math.hypot(X - x, Y - y) < 14)) cut.drag = { W: shown(), d: Math.hypot(x - fx * w, y - fy * h), x: fx * w, y: fy * h };
  else { const inside = x > c.x * cut.scale && x < (c.x + c.w) * cut.scale && y > c.y * cut.scale && y < (c.y + c.h) * cut.scale; cut.drag = inside ? { dx: fx * w - x, dy: fy * h - y } : { dx: 0, dy: 0 }; if (!inside) moveCut(x / w, y / h); }
});
cc.addEventListener("pointermove", (e) => {
  const [x, y, w, h] = cutAt(e), d = cut?.drag; if (!cut) return;
  if (!d) { const c = cutOf(cutPiece(), ...photo(cut.fabric)), kn = knob(cutPiece(), c, cut.scale); if (Math.hypot(kn.x - x, kn.y - y) < 14) { cc.style.cursor = "grab"; return; } const i = handles(c, cut.scale).findIndex(([X, Y]) => Math.hypot(X - x, Y - y) < 14); cc.style.cursor = i < 0 ? "move" : i % 2 ? "nesw-resize" : "nwse-resize"; return; }
  if (d.center) turnCut(Math.round((Math.atan2(y - d.y, x - d.x) * 180) / Math.PI + d.turn), d.center);
  else if (d.W) scaleCut((d.W * d.d) / Math.max(4, Math.hypot(x - d.x, y - d.y))); else moveCut((x + d.dx) / w, (y + d.dy) / h);
});
for (const t of ["pointerup", "pointercancel"]) cc.addEventListener(t, () => { if (cut) cut.drag = null; });
cc.addEventListener("wheel", (e) => { e.preventDefault(); scaleCut(shown() * Math.exp(e.deltaY * 0.0008)); }, { passive: false });
$("cutWidth").addEventListener("change", (e) => { const v = +e.target.value; if (cut && v > 0) scaleCut(v); if (cut) e.target.value = +shown().toFixed(1); });
$("cutLargest").onclick = () => scaleCut(0); $("cutActual").onclick = () => scaleCut(actual(cut.fabric));
$("cutAngle").addEventListener("change", (e) => { if (cut && Number.isFinite(+e.target.value)) turnCut(+e.target.value); if (cut) e.target.value = cutPiece().a || 0; });
$("cutWhole").onclick = () => { cut.whole = true; moveCut(...cutCenter(cutPiece(), ...photo(cut.fabric))); };
$("cutOne").onclick = () => { // the others go back to where they were when this opened
  const old = JSON.parse(cut.before).pieces; cut.whole = false;
  for (const p of groupOf(cutPiece())) if (p.id !== cut.id && p.fabric === cut.fabric) { const o = old.find((q) => q.id === p.id), W = JSON.parse(cut.before).widths[cut.fabric]; p.a = o.a || 0; const f = cutCenter(o, ...photo(cut.fabric, W || LARGEST)); centerCut(p, ...photo(cut.fabric), ...f); cut.centers.set(p.id, f); }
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
  e.preventDefault(); const [W, H] = photo(cut.fabric), [fx, fy] = cutCenter(cutPiece(), W, H), s = e.shiftKey ? 0.25 : 0.05; moveCut(fx + (d[0] * s) / W, fy + (d[1] * s) / H);
}

/* ---------- cut list ---------- */
const PREFS = "super-flannel-board-cutlist", prefs = { seam: 0.25, stock: "yard" };
try { const p = JSON.parse(localStorage.getItem(PREFS)); if ([0.125, 0.25, 0.375, 0.5].includes(p.seam)) prefs.seam = p.seam; if (Object.hasOwn(STOCK, p.stock)) prefs.stock = p.stock; } catch {}
const many = (n, one, more = one + "s") => `${n} ${n === 1 ? one : more}`;
function listData() {
  const o = doc.outline, t = (-(o.a || 0) * Math.PI) / 180, c = Math.cos(t), s = Math.sin(t), { w, h } = doc.block, L = setOn() ? quiltLayout() : null;
  const over = o.on ? doc.pieces.filter((p) => verts(p).some(([x, y]) => Math.abs(x * c - y * s) > o.w / 2 + 0.01 || Math.abs(x * s + y * c) > o.h / 2 + 0.01)).length : 0;
  const part = (label, a, b, fabric, raw) => ({ shape: rectId(Math.min(a, b), Math.max(a, b)), side: 1, fabric, label, raw }), all = [...doc.pieces], blockNotes = [], counts = []; let plain = 0;
  if (L) {
    for (const b of doc.blocks) {
      const n = L.cells.filter((q) => q.b === b.id).length; if (!n) continue; const f = blockFacts(b.pieces, w, h); counts.push([b.name, n]);
      for (let i = 0; i < n; i++) { all.push(...b.pieces); if (!f.covered) all.push(part("Block background", w, h, b.bg)); }
      if (f.bad) blockNotes.push(`${b.name} has ${many(f.bad, "overlapping piece")}, still counted.`);
      if (f.past) blockNotes.push(`${b.name} has ${many(f.past, "piece")} reaching past its edge. They are counted whole, to be trimmed after sewing.`);
    }
    plain = L.cells.filter((q) => q.b === PLAIN).length; for (let i = 0; i < plain; i++) all.push(part("Plain square", w, h, doc.set.fab));
    for (const q of L.rects) all.push(part(q.label, q.w, q.h, q.fabric));
    for (const q of triSquares(L.tris, w, prefs.seam)) for (let i = 0; i < q.n; i++) all.push(part(q.label, q.size, q.size, doc.set.fab, true));
  }
  const l = cutList(all, prefs.seam, prefs.stock), hidden = L ? o.w <= L.W + 0.01 && o.h <= L.H + 0.01 : doc.open && blockFacts(doc.pieces, w, h).covered;
  const notes = [];
  if (bad.size) notes.push(`${many(bad.size, "overlapping piece")} still counted. Fix the red ones first.`);
  if (over) notes.push(`${many(over, "piece")} reach past the outline. They are counted whole, to be trimmed after sewing.`);
  notes.push(...blockNotes);
  notes.push("Amounts have nothing extra for mistakes, and cutting around chosen motifs takes more fabric than strips.");
  const bind = doc.binding && !doc.open && o.on ? bindingStrips(o.w, o.h, doc.binding.cut) : null;
  return { ...l, notes, counts, bind, total: allCount(), any: all.length > 0, hidden, title: doc.open ? `${blockOf(doc.open).name}, one block` : doc.name, back: o.on && !hidden ? backing(o.w, o.h, prefs.seam) : null };
}
const buy = (f) => [f.quarters && many(f.quarters, "fat quarter"), f.yards && `${frac(f.yards)} yd`].filter(Boolean).join(" + ") || "See cut";
const partName = (q) => q.label || shapeOf(q.shape).name;
const bindText = (b) => `${fabName(doc.binding.fabric)}: ${many(b.count, "strip")}, ${frac(b.cut)} in wide, joined to ${b.length} in, from ${frac(b.yards)} yd`;
const how = (q) => (q.join ? `${many(q.count, "strip")}, ${frac(q.height)} in wide, joined end to end` : q.big ? "Wider than 42 in fabric: join panels" : `${many(q.count, "strip")}, ${frac(q.height)} in wide, ${q.per} per strip`);
function openList() { if (hand?.from) cancelHand(); hand = null; trash = false; closePops(); $("list").hidden = false; panel(); refresh(); drawList(); $("listClose").focus(); }
function closeList() { $("list").hidden = true; refresh(); }
function drawList() {
  const l = listData(), b = l.back;
  $("listSeam").value = prefs.seam; $("listStock").value = prefs.stock;
  $("listTitle").textContent = `${l.title} cut list`;
  $("listSub").textContent = `${many(l.total, "piece")}, cut in strips across the fabric. Every size here includes the ${frac(prefs.seam)} in seam allowance on all sides.`;
  $("listBody").innerHTML = !l.any ? "<p>Nothing on the board yet.</p>" : `
    <table><thead><tr><th colspan="2">Fabric</th><th>Pieces</th><th>Cut</th><th>You need</th></tr></thead><tbody>${l.fabrics.map((f) => f.rows.map((q, i) => `<tr class="${i ? "" : "first"}">${i ? "" : `<td rowspan="${f.rows.length}"><i class="chip" style="${chip(f.fabric)}"></i></td><td rowspan="${f.rows.length}">${fabName(f.fabric)}</td>`}
      <td><span class="cell">${shapeIcon(q.shape)}<span><b>${q.n}</b> ${partName(q)}</span></span></td><td>${q.cut ? `<b>${q.cut.map(frac).join(" × ")} in</b> each<br><small>${how(q)}${q.raw ? "" : ", seams included"}</small>` : `${many(q.count, "strip")}, <b>${frac(q.height)} in</b> wide<br><small>${q.per} per strip, seams included</small>`}</td>${i ? "" : `<td rowspan="${f.rows.length}"><b>${buy(f)}</b></td>`}</tr>`).join("")).join("")}</tbody></table>
    ${b ? `<h4>Background</h4><p><i class="chip" style="${chip(doc.bg)}"></i> ${fabName(doc.bg)}: cut ${b.panels > 1 ? `${b.panels} joined panels to make ` : ""}<b>${frac(b.w)} × ${frac(b.h)} in</b>, from ${frac(b.yards)} yd of 42 in fabric${l.fabrics.some((f) => f.fabric === doc.bg) ? ", on top of the pieces above" : ""}.</p>` : l.hidden ? "" : "<h4>Background</h4><p>Turn the outline on to size the background.</p>"}
    ${l.bind ? `<h4>Binding</h4><p><i class="chip" style="${chip(doc.binding.fabric)}"></i> ${bindText(l.bind)}. Not included in the amounts above.</p>` : ""}
    ${l.counts.length ? `<h4>Blocks to make</h4><p>${l.counts.map(([n, k]) => `<b>${k}</b> ${esc(n)}`).join("<br>")}</p>` : ""}
    ${l.papers.length ? `<h4>Paper templates</h4><p>Finished size, no seam allowance.<br>${l.papers.map((p) => `<b>${p.n}</b> ${shapeOf(p.shape).name}, ${p.side} in${p.shape === "kite" ? " (six make a hexagon)" : ""}`).join("<br>")}</p>` : ""}
    <h4>Notes</h4><ul>${l.notes.map((n) => `<li>${n}</li>`).join("")}</ul>`;
}
function listText() {
  const l = listData(), b = l.back;
  return [`${l.title} cut list`, `${l.total} pieces. Cut sizes include ${frac(prefs.seam)} in seam allowance on all sides.`, "", ...l.fabrics.flatMap((f) => [`${fabName(f.fabric)}: ${buy(f)}`, ...f.rows.map((q) => `  ${q.n} ${partName(q)}: ${q.cut ? `cut ${q.cut.map(frac).join(" x ")} in each. ` : ""}${how(q)}`)]),
    ...(b ? ["", `Background, ${fabName(doc.bg)}: ${frac(b.w)} x ${frac(b.h)} in${b.panels > 1 ? ` from ${b.panels} joined panels` : ""}, ${frac(b.yards)} yd`] : []), ...(l.bind ? ["", `Binding, ${bindText(l.bind)}`] : []), ...(l.counts.length ? ["", "Blocks to make:", ...l.counts.map(([n, k]) => `  ${k} ${n}`)] : []), ...(l.papers.length ? ["", "Paper templates (finished size, no seam allowance):"] : []), ...l.papers.map((p) => `  ${p.n} ${shapeOf(p.shape).name}, ${p.side} in`), "", ...l.notes].join("\n");
}
$("listBtn").onclick = openList; $("listClose").onclick = closeList;
for (const [id, k] of [["listSeam", "seam"], ["listStock", "stock"]]) $(id).addEventListener("change", (e) => { prefs[k] = k === "seam" ? +e.target.value : e.target.value; try { localStorage.setItem(PREFS, JSON.stringify(prefs)); } catch {} drawList(); });
$("listPrint").onclick = () => print();
$("listCopy").onclick = async () => { try { await navigator.clipboard.writeText(listText()); toast("Cut list copied"); } catch { toast("Could not copy"); } };

/* ---------- files ---------- */
function download(blob, name) { const a = document.createElement("a"); a.href = URL.createObjectURL(blob); a.download = name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 5000); }
const slug = () => doc.name.replace(/[^\w-]+/g, "-").toLowerCase() || "quilt";
const fileText = () => JSON.stringify(doc, null, 1);
let file = null; // { handle, name, text, at }: where Save writes, for this window
/** Ask where to put a file. Resolves to a handle, null if cancelled, or undefined if this browser cannot ask. */
async function choosePlace(id, name, description, accept) {
  if (!window.showSaveFilePicker) return undefined;
  try { return await window.showSaveFilePicker({ id, suggestedName: name, types: [{ description, accept }] }); }
  catch (e) { if (e.name === "AbortError") return null; throw e; }
}
async function writeTo(handle, data) { const w = await handle.createWritable(); await w.write(data); await w.close(); }
async function save(elsewhere = false) {
  if (hand?.from) cancelHand(); if (cut) closeCut(true);
  const text = fileText(), name = slug() + ".quilt.json";
  try {
    const handle = (!elsewhere && file?.handle) || (await choosePlace("quilt", name, "Super Flannel Board design", { "application/json": [".json"] }));
    if (handle === null) return toast("Not saved");
    if (!handle) { download(new Blob([text], { type: "application/json" }), name); return toast("Sent to your Downloads folder"); }
    await writeTo(handle, text); file = { handle, name: handle.name, text, at: new Date() }; toast("Saved " + handle.name);
  } catch { toast("Could not write that file. Try Save as"); }
  savedLine();
}
function savedLine() {
  const when = file?.at.toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
  $("saved").textContent = !file ? "Autosaved here, no file yet" : file.text === fileText() ? `Saved ${when}` : `Changed since ${when}`;
  $("saved").title = file ? file.name : "";
}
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
const reset = () => { sym = { n: 8, mode: "radial", ...CENTER }; localPivot = false; parentG = null; overrides.clear(); };
document.querySelectorAll("[data-act]").forEach((b) => (b.onclick = () => {
  const a = b.dataset.act; if (hand?.from && a !== "undo") cancelHand();
  if (a === "new") { file = null; commit(() => (doc = blank())); hand = null; reset(); closePops(); panel(); fit(); toast("New design. Undo brings the last one back"); }
  if (a === "open") $("openFile").click();
  if (a === "save") save(); if (a === "saveas") save(true);
  if (a === "image") picture();
  if (a === "undo") travel(undo, redo, "undo"); if (a === "redo") travel(redo, undo, "redo");
}));
$("openFile").onchange = async (e) => { const f = e.target.files[0]; e.target.value = ""; if (!f) return; try { const d = validate(JSON.parse(await f.text())); file = null; commit(() => (doc = d)); hand = null; reset(); panel(); fit(); } catch { toast("That file is not a Super Flannel Board design"); } };

/* ---------- pointer and keyboard ---------- */
function fit() { // keep the quilt clear of the panels; narrow windows put it below the Quilt panel
  const wide = innerWidth > 1000, side = wide || !$("blocks").hidden, L = 248, R = side ? 234 : 0, [bw, bh] = outlineBox(), T = side ? 0 : 242, B = wide ? 60 : 190, pad = 20;
  cam.z = Math.max(2, (doc.open && repeats ? 0.72 : 1) * Math.min((innerWidth - L - R - pad * 2) / bw, (innerHeight - T - B - pad * 2) / bh));
  cam.x = -(L - R) / 2 / cam.z; cam.y = -(T - B) / 2 / cam.z; refresh();
}
function setMods(e) { const s = mods.alt + "" + mods.ctrl + mods.shift; mods.alt = e.altKey; mods.ctrl = e.ctrlKey; mods.shift = e.shiftKey; if (s !== mods.alt + "" + mods.ctrl + mods.shift) { keys(); refresh(); } }
const at = (x, y) => { const w = world(x, y); return doc.pieces.findLast((p) => contains(p, ...w)); };
const pointer = () => (cv.style.cursor = hand || trash ? "crosshair" : hover ? (mods.ctrl ? "copy" : "grab") : "default");
function move(e) {
  setMods(e); mouse.x = e.clientX; mouse.y = e.clientY; mouse.in = true;
  if (tap && Math.hypot(e.clientX - tap.x, e.clientY - tap.y) > 6) tap = null;
  if (drag) { if (Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) > 4) drag.moved = true; if (drag.pan && drag.moved) { cam.x -= (e.clientX - drag.x) / cam.z; cam.y -= (e.clientY - drag.y) / cam.z; } drag.x = e.clientX; drag.y = e.clientY; }
  if (!hand) hover = at(e.clientX, e.clientY);
  pointer();
  refresh();
}
let tapCell = null, tap = null; // the last click on a piece, in case it becomes a double-click
cv.addEventListener("pointermove", move);
cv.addEventListener("pointerleave", () => { if (!drag) { mouse.in = false; hover = null; refresh(); } });
cv.addEventListener("pointerdown", (e) => {
  document.activeElement?.blur(); move(e); const open = popped(); if (e.button !== 2) closePops();
  if (e.button === 2) return; e.preventDefault(); cv.setPointerCapture(e.pointerId);
  drag = { sx: e.clientX, sy: e.clientY, x: e.clientX, y: e.clientY, pan: e.button === 1 || (!hand && !hover), left: e.button === 0, eat: open && !hand };
});
cv.addEventListener("pointerup", (e) => { const d = drag; drag = null; if (!d || !d.left || d.eat || (d.moved && d.pan)) return refresh(); const p = at(e.clientX, e.clientY), t = tap;
  tap = null;
  if (trash) { if (p && !d.moved) { removePieces(e.shiftKey ? [p] : groupOf(p)); hover = at(e.clientX, e.clientY); } return refresh(); }
  if (p && !d.moved && e.ctrlKey && !e.altKey && !hand?.from) return duplicate(p, !e.shiftKey);
  if (t && e.timeStamp - t.time < 400 && Math.hypot(e.clientX - t.x, e.clientY - t.y) < 6) { // second click: take back what the first one did
    doc = JSON.parse(t.doc); undo = t.undo; redo = t.redo; hand = null; ({ sym, localPivot, parentG } = t); after();
    return openCut(doc.pieces.find((q) => q.id === t.id), !e.shiftKey);
  }
  if (p && !d.moved && !hand?.from) tap = { time: e.timeStamp, x: e.clientX, y: e.clientY, id: p.id, doc: snapDoc(), undo: [...undo], redo: [...redo], sym, localPivot, parentG };
  if (!hand && !p && !d.moved) { const q = cellAt(...world(e.clientX, e.clientY)), c = tapCell; tapCell = q && { key: q.key, time: e.timeStamp }; if (q && q.b !== PLAIN && c?.key === q.key && e.timeStamp - c.time < 400) { tapCell = null; return openBlock(q.b); } }
  if (hand) place(); else if (p && !d.moved) pickUp(p, !e.shiftKey);
});
cv.addEventListener("pointercancel", () => (drag = null));
cv.addEventListener("contextmenu", (e) => { e.preventDefault(); if (hand?.from) return; const p = at(e.clientX, e.clientY); closePops(); if (p) { hand = null; menuWhole = !e.shiftKey; pieceMenu(p, e.clientX + 14, e.clientY - 20); panel(); } else { const q = cellAt(...world(e.clientX, e.clientY)); if (q) { hand = null; cellMenu(q.key, e.clientX + 14, e.clientY - 20); panel(); } } refresh(); });
cv.addEventListener("wheel", (e) => { e.preventDefault(); const [x, y] = world(e.clientX, e.clientY); cam.z = Math.min(400, Math.max(2, cam.z * Math.exp(-e.deltaY * 0.0015))); cam.x = x - (e.clientX - innerWidth / 2) / cam.z; cam.y = y - (e.clientY - innerHeight / 2) / cam.z; refresh(); }, { passive: false });
addEventListener("keydown", (e) => {
  setMods(e); if (e.key === "Alt") e.preventDefault();
  if (e.ctrlKey && !e.altKey && e.code === "KeyS") { e.preventDefault(); if (!e.repeat) save(e.shiftKey); return; }
  if (!$("list").hidden) { if (e.key === "Escape") closeList(); return; }
  tap = null; if (cut) return cutKeys(e);
  if (e.key === "Escape") { document.activeElement?.blur(); if (popped()) { closePops(); return refresh(); } if (trash) return toggleTrash(false); if (hand) { cancelHand(); panel(); } return; }
  if (e.target.matches?.("input,select")) return;
  const k = e.key.toLowerCase();
  if (e.ctrlKey && !e.altKey) { if (k === "z") { e.preventDefault(); e.shiftKey ? travel(redo, undo, "redo") : travel(undo, redo, "undo"); } if (k === "y") { e.preventDefault(); travel(redo, undo, "redo"); } return; }
  const c = e.code;
  if (c === "KeyQ" || c === "KeyE") { const d = c === "KeyE" ? 1 : -1; if (e.shiftKey) return turnOutline(d); if (hand || hover || e.repeat || !mouse.in) return rotate(d); const q = cellAt(...world(mouse.x, mouse.y)); if (q) turnCell(q.key, d); return; }
  if (e.repeat) return;
  if (c === "KeyX") cycleSym(e.shiftKey ? -1 : 1);
  else if (c === "KeyV") { const ids = [...Object.keys(SHAPES), "rect"]; chooseShape(ids[mod(ids.indexOf(isRect(shape) ? "rect" : shape) + (e.shiftKey ? -1 : 1), ids.length)]); }
  else if (c === "KeyC") turnStep(e.shiftKey ? -1 : 1);
  else if (c === "KeyR") flipMode(); else if (c === "KeyF") togglePivot(); else if (c === "KeyM") flipMatch();
  else if (c === "KeyT") toggleTrash(); else if (c === "KeyL") openList(); else if (c === "KeyB") toggleBlocks(); else if (c === "KeyO") outline(); else if (c === "KeyH") $("keys").classList.toggle("shut");
  else if (c === "KeyD") { take(current); panel(); } else if (c === "Digit0") fit();
  else if (k === "delete" || k === "backspace") {
    if (hand?.from) { undo.push(hand.from.before); redo = []; hand = null; after(); }
    else if (hand) { hand = null; panel(); refresh(); }
    else { const p = menuFor || hover; if (p) removePieces(menuFor ? targets() : e.shiftKey ? [p] : groupOf(p)); }
  }
});
addEventListener("keyup", setMods);
addEventListener("blur", () => setMods({ altKey: false, ctrlKey: false, shiftKey: false }));
addEventListener("resize", () => { refresh(); drawCut(); });

/* ---------- start ---------- */
try { const s = localStorage.getItem(KEY); if (s) doc = validate(JSON.parse(s)); } catch { localStorage.setItem(KEY + "-unreadable", localStorage.getItem(KEY) || ""); toast("The last design could not be read. A copy was kept."); }
$("file").title = "Version " + VERSION;
if (innerWidth <= 1000) $("keys").classList.add("shut");
if (doc.open) { $("blocks").hidden = false; $("keys").classList.add("shut"); }
after(); fit(); if (!allCount()) { take(current); panel(); }

if ("serviceWorker" in navigator) {
  let had = !!navigator.serviceWorker.controller;
  navigator.serviceWorker.register("./service-worker.js", { updateViaCache: "none" }).then((reg) => {
    const prompt = (w) => { $("updateBar").hidden = false; $("updateNow").onclick = () => { if (hand?.from) cancelHand(); closeCut(true); w.postMessage({ type: "SKIP_WAITING" }); }; $("updateLater").onclick = () => ($("updateBar").hidden = true); };
    if (reg.waiting && navigator.serviceWorker.controller) prompt(reg.waiting);
    reg.addEventListener("updatefound", () => { const w = reg.installing; w.addEventListener("statechange", () => { if (w.state === "installed" && navigator.serviceWorker.controller) prompt(w); }); });
    const check = () => reg.update().catch(() => {}); addEventListener("focus", check); setInterval(check, 600000);
  }).catch(() => {});
  let reloaded = false; navigator.serviceWorker.addEventListener("controllerchange", () => { if (!had) { had = true; return; } if (!reloaded) { reloaded = true; location.reload(); } });
}

// Read-only view for tests/browser-check.mjs
window.flannel = { get doc() { return doc; }, get sym() { return sym; }, get step() { return step; }, get hand() { return hand; }, get land() { return land; }, get ghosts() { return ghosts; }, get bad() { return bad.size; }, get layout() { return doc.set && quiltLayout(); }, get count() { return allCount(); }, screen: (x, y) => [(x - cam.x) * cam.z + innerWidth / 2, (y - cam.y) * cam.z + innerHeight / 2] };
