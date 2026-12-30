import test from "node:test";
import assert from "node:assert/strict";
import { verts, copies, overlaps, same, snap, contains, applyOp, invertOp, ops, adiff } from "../site/geom.js";
const S = 2, HL = S * Math.cos(Math.PI / 8), C = { cx: 0, cy: 0 };
const tip = { x: 0, y: -HL, rot: 90, side: S };
const sym = (n, mode = "radial") => ({ n, mode, ...C });
const anyOverlap = (l) => l.some((p, i) => l.some((q, j) => j > i && overlaps(p, q)));
const star = copies(tip, sym(8));
const args = (o) => ({ side: S, pieces: star, pivot: C, step: 45, level: "full", rot: 90, ...o });

test("diamond: equal 2 inch sides, 45 degree points", () => {
  const v = verts(tip);
  for (let i = 0; i < 4; i++) assert.ok(Math.abs(Math.hypot(v[i][0] - v[(i + 1) % 4][0], v[i][1] - v[(i + 1) % 4][1]) - 2) < 1e-9);
  const a = (p, q) => Math.atan2(q[1] - p[1], q[0] - p[0]) * 180 / Math.PI;
  assert.ok(Math.abs(Math.abs(adiff(a(v[0], v[1]), a(v[0], v[3]), 360)) - 45) < 1e-9);
});
test("points-in stars 1..8 never overlap", () => {
  for (let n = 1; n <= 8; n++) { const c = copies(tip, sym(n)); assert.equal(c.length, n); assert.ok(!anyOverlap(c), "n=" + n); }
});
test("mirror merges twins on the axis and doubles the rest", () => {
  assert.equal(copies(tip, sym(8, "mirror")).length, 8);
  assert.equal(copies({ x: 1, y: -5, rot: 70, side: S }, sym(3, "mirror")).length, 6);
});
test("ops invert, and any slot can lead", () => {
  const p = { x: 1.3, y: -4, rot: 33, side: S };
  for (const o of ops(sym(5, "mirror"))) assert.ok(same(p, invertOp(o, applyOp(o, p, sym(5)), sym(5))));
  const all = copies(p, sym(5, "mirror"));
  for (const q of all) for (const r of copies(q, sym(5, "mirror"), q.slot)) assert.ok(same(r, all.find((o) => o.slot === r.slot)));
});
test("overlap ignores shared edges, catches real overlap", () => {
  assert.ok(!overlaps(star[0], star[1]));
  assert.ok(overlaps(tip, { ...tip, x: 0.3 }));
  assert.ok(contains(tip, 0, -HL) && !contains(tip, 1.5, -HL));
});
test("first piece snaps its sharp point to the centre", () => {
  const r = snap(args({ pieces: [], x: 0.4, y: -1.2 }));
  assert.ok(same(r, tip));
});
test("full snap fills a star notch cleanly, all 16 pieces", () => {
  const a = 67.5 * Math.PI / 180; // a notch direction
  const out = [];
  for (const rot of [0, 45, 90, 135]) {
    const r = snap(args({ rot, x: Math.cos(a) * 3.3 + 0.1, y: -Math.sin(a) * 3.3 }));
    if (r.kind === "corner" && !star.some((q) => overlaps(q, r))) out.push(r);
  }
  assert.ok(out.length >= 1);
  for (const r of out) assert.ok(!anyOverlap([...star, ...copies(r, sym(8))]));
});
test("mirror fills both halves of every notch", () => {
  const a = 67.5 * Math.PI / 180;
  const r = [45, 90].map((rot) => snap(args({ rot, x: Math.cos(a) * 3.4, y: -Math.sin(a) * 3.4 }))).find((q) => q.kind === "corner" && !star.some((s) => overlaps(s, q)));
  const ring = copies(r, sym(8, "mirror"));
  assert.equal(ring.length, 16); assert.ok(!anyOverlap([...star, ...ring]));
});
test("edge snap stays flush while sliding; none leaves the cursor alone", () => {
  const one = [tip]; const v = verts(tip); // slide along a side of a lone diamond
  const perp = (r) => { const [A, B] = r.edge, u = [(B[0] - A[0]) / 2, (B[1] - A[1]) / 2]; return Math.min(...verts(r).map(([x, y]) => Math.abs((x - A[0]) * -u[1] + (y - A[1]) * u[0]))); };
  const seen = new Set();
  for (const dy of [-0.5, -0.2, 0, 0.3, 0.6]) {
    const r = snap(args({ pieces: one, level: "edge", rot: 45, x: 1.7, y: -HL + dy }));
    assert.equal(r.kind, "edge"); assert.ok(perp(r) < 1e-9); assert.ok(!overlaps(r, tip)); seen.add(r.y.toFixed(3));
  }
  assert.equal(seen.size, 5);
  const f = snap(args({ level: "none", x: 0.123, y: 0.456 })); assert.deepEqual([f.x, f.y, f.rot], [0.123, 0.456, 90]);
});
test("odd stars: a 45 degree step still lands flush; a 5 degree step is respected", () => {
  const seven = copies(tip, sym(7)), q = seven[1], out = { x: q.x * 1.4 + 1, y: q.y * 1.4 };
  const r = snap(args({ pieces: seven, rot: 90, ...out }));
  assert.equal(r.kind, "corner");
  const fine = snap(args({ pieces: [tip], step: 5, rot: 60, x: 1.5, y: -HL }));
  assert.ok(Math.abs(adiff(fine.rot, 60)) < 1e-6);
});

import { SHAPES } from "../site/geom.js";
const lens = (v) => v.map(([x, y], i) => Math.hypot(v[(i + 1) % v.length][0] - x, v[(i + 1) % v.length][1] - y));
const angles = (v) => v.map((b, i) => { const a = v.at(i - 1), c = v[(i + 1) % v.length], t = Math.atan2(a[1] - b[1], a[0] - b[0]) - Math.atan2(c[1] - b[1], c[0] - b[0]); return Math.round((((t * 180) / Math.PI + 360) % 360)); });
const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-9, `${a} vs ${b}`);
const at = (shape, o = {}) => ({ shape, x: 0, y: 0, rot: 90, side: S, ...o });
// a piece with corner i on the centre
const pointIn = (shape, i) => { const v = verts(at(shape))[i]; return at(shape, { x: -v[0], y: -v[1] }); };

test("shapes: 2 inch sides and the right corners", () => {
  const want = { d45: [45, 135, 45, 135], d60: [60, 120, 60, 120], d72: [72, 108, 72, 108], d30: [30, 150, 30, 150], hexagon: Array(6).fill(120), halfhex: [60, 60, 120, 120], honeycomb: [90, 135, 135, 90, 135, 135], triangle: [60, 60, 60], square: [90, 90, 90, 90], righttri: [90, 45, 45], kite: [60, 90, 120, 90], pentagon: Array(5).fill(108), octagon: Array(8).fill(135) };
  assert.deepEqual(Object.keys(want).sort(), Object.keys(SHAPES).sort());
  for (const [id, a] of Object.entries(want)) assert.deepEqual(angles(verts(at(id))), a, id);
  for (const id of Object.keys(SHAPES).filter((k) => !["halfhex", "righttri", "kite"].includes(k))) lens(verts(at(id))).forEach((l) => near(l, 2));
  assert.deepEqual(lens(verts(at("halfhex"))).map((l) => +l.toFixed(6)), [4, 2, 2, 2]);
  assert.deepEqual(lens(verts(at("righttri"))).map((l) => +l.toFixed(3)), [2, 2.828, 2]);
});
test("every shape mirrors exactly", () => {
  for (const id of Object.keys(SHAPES)) {
    const p = at(id, { x: 3, y: -1, rot: 25 }), q = applyOp({ a: 0, m: true }, p, C), V = verts(q);
    for (const [x, y] of verts(p)) assert.ok(V.some(([X, Y]) => Math.hypot(X + x, Y - y) < 1e-9), id);
  }
});
test("points-in rings close with no overlap", () => {
  for (const [id, n] of [["d60", 6], ["d72", 5], ["triangle", 6], ["square", 4], ["kite", 6], ["hexagon", 3], ["righttri", 4], ["honeycomb", 4]]) {
    const ring = copies(pointIn(id, 0), sym(n)); assert.equal(ring.length, n, id); assert.ok(!anyOverlap(ring), id);
    assert.ok(anyOverlap(copies(pointIn(id, 0), sym(n + 1))), id + " is full");
  }
});
test("a centered hexagon, then a flower ring", () => {
  const mid = snap(args({ shape: "hexagon", pieces: [], pivot: sym(6), x: 0.2, y: 0.1 }));
  assert.ok(same(mid, at("hexagon"))); assert.equal(copies(mid, sym(6)).length, 1);
  const r = snap(args({ shape: "hexagon", pieces: [mid], pivot: sym(6), x: 3.1, y: 0.2 }));
  assert.equal(r.kind, "corner"); const ring = copies(r, sym(6)); assert.equal(ring.length, 6); assert.ok(!anyOverlap([mid, ...ring]));
});
test("squares and right triangles fill the star's notches", () => {
  const a = (67.5 * Math.PI) / 180;
  for (const [id, d] of [["square", 2.95], ["righttri", 2.5]]) {
    let clean = 0;
    for (let rot = 0; rot < 360; rot += 45) { const r = snap(args({ shape: id, rot, x: Math.cos(a) * d, y: -Math.sin(a) * d })); const ring = copies(r, sym(8)); if (r.kind === "corner" && ring.length === 8 && !anyOverlap([...star, ...ring])) clean++; }
    assert.ok(clean, id);
  }
});
test("every shape snaps flush to every other, and slides under Alt", () => {
  for (const a of Object.keys(SHAPES)) for (const b of Object.keys(SHAPES)) {
    const q = at(a), far = (SHAPES[a].r + SHAPES[b].r) * S; let full = 0, edge = 0;
    for (const reach of [0.5, 0.65, 0.8, 0.95].map((f) => f * far)) for (let k = 0; k < 24; k++) for (const level of ["full", "edge"]) {
      const t = (k * Math.PI) / 12, r = snap(args({ shape: b, level, pieces: [q], pivot: { cx: 99, cy: 99 }, rot: 90 + 45 * (k % 8), x: Math.cos(t) * reach, y: Math.sin(t) * reach }));
      if (r.edge && !overlaps(r, q)) level === "full" ? full++ : edge++;
    }
    assert.ok(full && edge, `${b} to ${a}: ${full} ${edge}`);
  }
});

import { cutOf, centerCut, cutCenter } from "../site/geom.js";
test("cutouts stay on the photo and keep their spot when the print is rescaled", () => {
  for (const id of Object.keys(SHAPES)) {
    const p = at(id); centerCut(p, 10, 12, 0.5, 0.4); cutCenter(p, 10, 12).forEach((f, i) => near(f, [0.5, 0.4][i]));
    centerCut(p, 14, 16.8, 0.5, 0.4); cutCenter(p, 14, 16.8).forEach((f, i) => near(f, [0.5, 0.4][i]));
    for (const f of [-3, 9]) { centerCut(p, 10, 12, f, f); const c = cutOf(p, 10, 12); assert.ok(c.x >= 0 && c.y >= 0 && c.x + c.w <= 10 + 1e-9 && c.y + c.h <= 12 + 1e-9, id); }
  }
});

test("a turned cutout pivots on its middle and stays on the photo", () => {
  for (const id of Object.keys(SHAPES)) for (let a = 0; a < 360; a += 15) {
    const p = at(id, { a }); centerCut(p, 12, 12, 0.5, 0.5); cutCenter(p, 12, 12).forEach((f) => near(f, 0.5));
    centerCut(p, 12, 12, 5, -5); const c = cutOf(p, 12, 12); assert.ok(c.x >= -1e-9 && c.y >= -1e-9 && c.x + c.w <= 12 + 1e-9 && c.y + c.h <= 12 + 1e-9, id + a);
  }
  const f = cutOf(at("d45"), 12, 12), q = cutOf(at("d45", { a: 90 }), 12, 12); near(f.w, q.h); near(f.h, q.w);
});

test("with a tiny photo width every outline just fits, at any angle", () => {
  for (const id of Object.keys(SHAPES)) for (let a = 0; a < 360; a += 15) for (const ratio of [0.5, 1, 1.5]) {
    const c = cutOf(at(id, { a, u: 0.3, v: 0.7 }), 0.01, 0.01 * ratio);
    assert.ok(Math.abs(c.W - c.w) < 1e-6 || Math.abs(c.H - c.h) < 1e-6); assert.ok(c.W >= c.w - 1e-9 && c.H >= c.h - 1e-9); near(c.H / c.W, ratio);
  }
});

import { shapeOf, rectId, rectSize } from "../site/geom.js";
test("rectangles: size, corners, and names that are not shapes", () => {
  const v = verts({ shape: "rect:18x32", x: 0, y: 0, rot: 90, side: 1 }), xs = v.map((p) => p[0]), ys = v.map((p) => p[1]);
  near(Math.max(...xs) - Math.min(...xs), 18); near(Math.max(...ys) - Math.min(...ys), 32); assert.deepEqual(angles(v), [90, 90, 90, 90]);
  assert.deepEqual(rectSize(rectId(2.5, 36)), [2.5, 36]); for (const bad of ["rect:0x5", "rect:5x999", "rect:axb", "nope", "constructor"]) assert.equal(shapeOf(bad), null, bad);
});
test("rectangles meet edge to edge, and small pieces stick anywhere along a long edge", () => {
  const big = { shape: "rect:18x32", x: 0, y: 0, rot: 90, side: 1 }, far = { cx: 99, cy: 99 };
  const r = snap(args({ shape: "rect:18x32", side: 1, pieces: [big], pivot: far, x: 18.7, y: 0.8 })); near(r.x, 18); near(r.y, 0); assert.equal(r.kind, "corner");
  const small = snap(args({ shape: "rect:6x6", side: 1, pieces: [big], pivot: far, x: 12.4, y: 3 })); near(small.x, 12); near(small.y, 3); assert.equal(small.kind, "edge");
  const end = snap(args({ shape: "rect:6x6", side: 1, pieces: [big], pivot: far, x: 12.3, y: -12.6 })); near(end.y, -13); assert.equal(end.kind, "corner");
  const sq = snap(args({ shape: "square", pieces: [big], pivot: far, x: 10.2, y: 4 })); near(sq.x, 10); near(sq.y, 4);
});

import { guides } from "../site/geom.js";
test("pieces line up inside an outline, turned or not, and never outside it", () => {
  const far = { cx: 999, cy: 999 }, base = { shape: "rect:6x40", side: 1, pivot: far };
  const p = snap(args({ ...base, pieces: guides(87, 40), x: -40.1, y: 0.5 })); near(p.x, -40.5); near(p.y, 0); assert.equal(p.kind, "corner");
  const t = snap(args({ ...base, pieces: guides(87, 40, 90), rot: 180, x: 0.4, y: -40.2 })); near(t.x, 0); near(t.y, -40.5);
  const out = snap(args({ ...base, pieces: guides(87, 40), x: -46.6, y: 0 })); assert.equal(out.kind, "free");
});
import { FABRICS } from "../site/fabrics.js";
import { readFileSync, readdirSync } from "node:fs";
test("every listed fabric has its picture, and works offline", () => {
  const dir = new URL("../site/", import.meta.url), ids = FABRICS.map((f) => f.id).sort(); assert.equal(new Set(ids).size, ids.length);
  assert.deepEqual(readdirSync(new URL("fabrics", dir)).map((f) => f.replace(".jpg", "")).sort(), ids);
  assert.deepEqual(JSON.parse(/FABRICS = (\[.*?\])/.exec(readFileSync(new URL("service-worker.js", dir), "utf8"))[1]).sort(), ids);
  for (const f of FABRICS) assert.ok(f.inches > 0 && f.name && f.group && (!f.tile || f.tile.every((n) => n > 0 && n <= 1)), f.id);
});
import { scatter } from "../site/geom.js";
test("shuffled cutouts stay on the photo and spread out better than chance", () => {
  const P = Array.from({ length: 24 }, () => ({ shape: "d45", side: 2, u: 0.5, v: 0.5, a: 30 })), W = 8, H = 8;
  const gap = (list) => { const c = list.map((q) => { const k = cutOf({ ...P[0], ...q }, W, H); assert.ok(k.x >= -1e-9 && k.y >= -1e-9 && k.x + k.w <= k.W + 1e-9 && k.y + k.h <= k.H + 1e-9); return [k.x + k.ox, k.y + k.oy, q.a]; }); return c.reduce((s, a, i) => s + Math.min(...c.filter((_, j) => j !== i).map((b) => Math.hypot(a[0] - b[0], a[1] - b[1]) + (a[2] === b[2] ? 0 : 2))), 0) / c.length; };
  let ours = 0, chance = 0; for (let i = 0; i < 40; i++) { const s = scatter(P, W, H); assert.ok(s.every((q) => q.a === 30 || q.a === 210)); ours += gap(s); chance += gap(P.map(() => ({ u: Math.random(), v: Math.random(), a: Math.random() < 0.5 ? 30 : 210 }))); }
  assert.ok(ours > chance * 1.2, `${ours / chance}`);
});

test("trading fabrics keeps the counts, always changes something, and brings the cutout along", async () => {
  const { trade } = await import("../site/geom.js"), mk = (fabric, i, shape = "d45", side = 2) => ({ fabric, shape, side, u: i / 10, v: i / 20, a: i }), list = ["r", "r", "r", "b", "g"].map((f, i) => mk(f, i)), count = (l) => l.map((p) => p.fabric).sort().join();
  for (let i = 0; i < 300; i++) { const got = trade(list); assert.equal(count(got), count(list)); assert.ok(got.some((c, k) => c.fabric !== list[k].fabric)); for (const c of got) assert.ok(list.some((p) => p.fabric === c.fabric && p.u === c.u && p.v === c.v && p.a === c.a)); }
  for (let i = 0; i < 50; i++) assert.deepEqual(trade([mk("r", 1), mk("b", 2)]).map((c) => c.fabric), ["b", "r"]);
  assert.deepEqual(trade([mk("r", 1), mk("b", 2, "square")]), [{ fabric: "b" }, { fabric: "r" }]); assert.equal(trade([mk("r", 1), mk("r", 2)]), null); assert.equal(trade([]), null);
});
