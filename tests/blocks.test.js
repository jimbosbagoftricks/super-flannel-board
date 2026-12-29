import test from "node:test";
import assert from "node:assert/strict";
import { layout, newSet, facing, inCell, triSquares, blockFacts, SETS, TURNS } from "../site/blocks.js";
import { cutList } from "../site/cutlist.js";
const S = (o) => ({ ...newSet("a", 3, 4), ...o }), near = (a, b) => assert.ok(Math.abs(a - b) < 1e-6, `${a} != ${b}`);
const triArea = (t) => { const [[a, b], [c, d], [e, f]] = t.pts; return Math.abs((c - a) * (f - b) - (e - a) * (d - b)) / 2; };
test("every layout fills its rectangle exactly", () => {
  for (const set of Object.keys(SETS)) for (const [w, h] of [[12, 12], [8, 10]]) for (const sash of [0, 1.5]) for (const border of [0, 4]) for (const [cols, rows] of [[1, 1], [3, 4], [5, 2]]) {
    const L = layout(S({ set, sash, border, cols, rows }), w, h);
    near(L.cells.length * w * h + L.rects.reduce((a, r) => a + r.w * r.h, 0) + L.tris.reduce((a, t) => a + triArea(t), 0), L.W * L.H);
    // and each random spot is in exactly one block, part or triangle at most once
    for (let i = 0; i < 60; i++) { const x = (Math.random() - 0.5) * L.W, y = (Math.random() - 0.5) * L.H, k = L.cells.filter((q) => inCell(q, w, h, x, y)).length + L.rects.filter((r) => Math.abs(x - r.x) < r.w / 2 && Math.abs(y - r.y) < r.h / 2).length; assert.ok(k <= 1 && (k === 1 || L.tris.length), `${set} ${k}`); }
  }
});
test("sizes and counts worked by hand", () => {
  let L = layout(S({ sash: 2, border: 4 }), 12, 12); assert.deepEqual([L.W, L.H], [3 * 12 + 2 * 2 + 8, 4 * 12 + 3 * 2 + 8]);
  assert.equal(L.rects.filter((r) => r.label === "Sashing").length, 2 * 4 + 3 * 3); assert.equal(L.rects.filter((r) => r.label === "Cornerstone").length, 6);
  L = layout(S({ set: "point" }), 12, 12); assert.equal(L.cells.length, 12 + 6); assert.equal(L.tris.filter((t) => t.label === "side").length, 10); near(L.W, 36 * Math.SQRT2);
  assert.equal(layout(S({ set: "point" }), 8, 10).kind, "straight");
  L = layout(S({ set: "brick" }), 12, 12); assert.equal(L.cells.length, 3 + 2 + 3 + 2);
});
test("mirrored blocks match along every shared edge, pinwheels go round", () => {
  const spot = (q, x, y) => { const t = (q.rot * Math.PI) / 180, X = q.flip ? -x : x; return [X * Math.cos(t) - y * Math.sin(t), X * Math.sin(t) + y * Math.cos(t)]; };
  const right = spot(facing("mirror", 0, 1, true), 3, 2); near(right[0], -3); near(right[1], 2);
  const below = spot(facing("mirror", 1, 0, true), 3, 2); near(below[0], 3); near(below[1], -2);
  assert.deepEqual([[0, 0], [0, 1], [1, 1], [1, 0]].map(([r, c]) => facing("pinwheel", r, c, true).rot), [0, 90, 180, 270]);
  for (const t of Object.keys(TURNS)) for (const [r, c] of [[0, 0], [0, 1], [1, 0], [1, 1]]) assert.equal(facing(t, r, c, false).rot % 180, 0, "oblong blocks only turn halfway");
  for (const t of Object.keys(TURNS)) for (const [r, c] of [[0, 0], [2, 2], [0, 2]]) assert.deepEqual(facing(t, r, c, true), { rot: 0, flip: false });
});
test("alternate blocks and one-off changes", () => {
  const L = layout(S({ other: "b", cells: { "0,0": { rot: 90 }, "0,1": { b: "plain", flip: true } } }), 12, 12), at = (k) => L.cells.find((q) => q.key === k);
  assert.equal(at("0,0").rot, 90); assert.deepEqual([at("0,1").b, at("0,1").flip], ["plain", true]); assert.equal(at("1,0").b, "b"); assert.equal(at("1,1").b, "a");
  const P = layout(S({ set: "point", other: "b" }), 12, 12); assert.ok(P.cells.every((q) => q.b === (q.key.endsWith("i") ? "b" : "a") && q.rot === 45));
});
test("on-point squares match the usual quilting numbers", () => { // 12 in block, 1/4 in seams: 18 1/4 and 9 3/8 (9.34 up)
  const L = layout(S({ set: "point" }), 12, 12); assert.deepEqual(triSquares(L.tris, 12, 0.25).map((q) => [q.n, q.size]), [[3, 18.25], [2, 9.375]]);
});
test("what shows of the background", () => {
  const r = (x, shape = "rect:6x12") => ({ shape, x, y: 0, rot: 90, side: 1 });
  assert.deepEqual(blockFacts([r(-3), r(3)], 12, 12), { covered: true, past: 0, bad: 0 }); assert.equal(blockFacts([r(-3)], 12, 12).covered, false);
  assert.deepEqual(blockFacts([r(0), r(1)], 12, 12), { covered: false, past: 0, bad: 2 }); assert.equal(blockFacts([r(5)], 12, 12).past, 1);
  assert.equal(blockFacts([r(0, "rect:20x20")], 12, 12).covered, true);
});
test("long borders are joined from strips; labels keep parts apart", () => {
  const R = (shape, label, raw) => ({ shape, side: 1, fabric: "a", label, raw });
  const rows = cutList([R("rect:4x60", "Border"), R("rect:4x60", "Border"), R("rect:4x4", "Cornerstone"), R("rect:18.25x18.25", "Square", true)], 0.25, "yard").fabrics[0].rows;
  assert.deepEqual([rows[0].join, rows[0].height, rows[0].count, rows[0].n], [true, 4.5, 3, 2]); // 121 in from 41.5 in lengths
  assert.deepEqual([rows[1].label, rows[1].cut[0]], ["Cornerstone", 4.5]); assert.deepEqual(rows[2].cut, [18.25, 18.25]);
});
