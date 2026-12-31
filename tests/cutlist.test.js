import test from "node:test";
import assert from "node:assert/strict";
import { SHAPES } from "../site/geom.js";
import { mirrored } from "../site/poly.js";
import { grow, strips, cutList, tallyKey, backing, frac, up8, STOCK } from "../site/cutlist.js";
const two = (id, seam = 0.25) => grow(SHAPES[id].v.map(([x, y]) => [x * 2, y * 2]), seam);
const area = (v) => v.reduce((a, [x, y], i) => { const [X, Y] = v[(i + 1) % v.length]; return a + x * Y - X * y; }, 0) / 2;
const many = (shape, n, fabric = "a") => Array.from({ length: n }, () => ({ shape, side: 2, fabric }));

test("seam allowance is the same distance from every edge", () => {
  for (const id of Object.keys(SHAPES)) for (const d of [0.125, 0.25, 0.375]) {
    const v = SHAPES[id].v.map(([x, y]) => [x * 2, y * 2]), g = grow(v, d);
    v.forEach(([x, y], i) => { const [X, Y] = v[(i + 1) % v.length], l = Math.hypot(X - x, Y - y), far = (p) => ((p[0] - x) * (Y - y) - (p[1] - y) * (X - x)) / l; assert.ok(Math.abs(far(g[i]) - d) < 1e-9 && Math.abs(far(g[(i + 1) % v.length]) - d) < 1e-9, id); });
  }
});
test("known strips, worked by hand at 1/4 in seams", () => {
  // 45 diamond: 1.414 + 0.5 = 1.914 tall, cut 2; 2.707 apart plus 1.914 of slant: 14 fit in 42
  assert.deepEqual([strips(two("d45"), 252, 42)].map((r) => [r.height, r.per, r.count])[0], [2, 14, 18]);
  // square: 2.5, 16 fit. right triangle, legs 2.854, pairs make squares
  assert.deepEqual([strips(two("square"), 17, 42)].map((r) => [r.height, r.per, r.count])[0], [2.5, 16, 2]);
  // hexagon: 3.964 tall, 4.577 apart: 9
  assert.deepEqual([strips(two("hexagon"), 9, 42)].map((r) => [r.height, r.per, r.count])[0], [4, 9, 1]);
});
test("strips never promise more pieces than the cloth can hold, and fit fat quarters", () => {
  for (const id of Object.keys(SHAPES)) for (const w of [42, 21]) for (const seam of [0.125, 0.25, 0.375, 0.5]) {
    const v = two(id, seam), r = strips(v, 100, w);
    assert.ok(r.per * area(v) <= w * r.height + 1e-6, `${id} ${w}`); assert.ok(r.per * area(v) > w * r.height * 0.45, `${id} wasteful: ${r.per}`); assert.ok(r.count * r.per >= 100 && r.height <= 18);
  }
});
test("counts by fabric and shape, with papers", () => {
  const l = cutList([...many("d45", 252), ...many("d45", 5, "b"), ...many("hexagon", 3, "b")], 0.25, "yard");
  assert.deepEqual(l.fabrics.map((f) => [f.fabric, f.n]), [["a", 252], ["b", 8]]); assert.equal(l.fabrics[0].yards, 1); // 18 x 2 in = 36 in
  assert.deepEqual(l.papers.map((p) => [p.shape, p.n]), [["d45", 257], ["hexagon", 3]]);
  // fat quarter: 21 wide holds 7, 9 strips each
  assert.equal(cutList(many("d45", 63), 0.25, "fat").fabrics[0].quarters, 1); assert.equal(cutList(many("d45", 64), 0.25, "fat").fabrics[0].quarters, 2);
});
test("background and fractions", () => {
  assert.deepEqual(backing(24, 24, 0.25), { w: 24.5, h: 24.5, panels: 1, yards: 0.75 });
  assert.equal(backing(60, 40, 0.25).yards, 1.75); assert.equal(backing(60, 60, 0.25).panels, 2);
  assert.deepEqual([2, 2.5, 2.25, 0.375, 1.875].map(frac), ["2", "2 1/2", "2 1/4", "3/8", "1 7/8"]); assert.equal(up8(1.914), 2); assert.equal(up8(2.5), 2.5);
});

test("rectangles: cut size, strips, no papers, and too big for a fat quarter", () => {
  const R = (id, n) => Array.from({ length: n }, () => ({ shape: id, side: 1, fabric: "a" }));
  let l = cutList([...R("rect:18x32", 1), ...many("d45", 5)], 0.25, "yard"), q = l.fabrics[0].rows[0];
  assert.deepEqual(q.cut, [18.5, 32.5]); assert.deepEqual([q.height, q.per, q.count], [18.5, 1, 1]); assert.deepEqual(l.papers.map((p) => p.n), [5]);
  q = cutList(R("rect:18x32", 2), 0.25, "yard").fabrics[0].rows[0]; assert.deepEqual([q.height, q.per, q.count], [32.5, 2, 1]); // side by side beats two rows
  l = cutList([...R("rect:18x32", 1), ...R("rect:6x6", 4)], 0.25, "fat").fabrics[0]; assert.equal(l.quarters, 1); assert.equal(l.yards, 0.625); assert.ok(l.rows[0].yard);
  assert.ok(cutList(R("rect:50x60", 1), 0.25, "yard").fabrics[0].rows[0].big);
});

import { bindingStrips } from "../site/cutlist.js";
test("binding strips", () => { assert.deepEqual(bindingStrips(24, 24, 2.5), { count: 3, cut: 2.5, length: 106, yards: 0.25 }); });

import { cutText, frac16 } from "../site/cutlist.js";
const say = (shape, seam = 0.25, side = 2, stock = "yard", n = 100) => cutText(cutList(Array.from({ length: n }, () => ({ shape, side, fabric: "a" })), seam, stock).fabrics[0].rows[0]);
test("cut intervals, worked by hand", () => {
  assert.equal(say("d45"), "45° cuts every 2 13/16 in along the edge (2 in straight across)"); // a 2 in strip: 2 / sin 45 = 2.83
  assert.equal(say("d45", 0.375), "45° cuts every 3 1/16 in along the edge (2 3/16 in straight across)"); // 2.164 / sin 45 = 3.06
  assert.equal(say("d60"), "60° cuts every 2 5/8 in along the edge (2 1/4 in straight across)"); // 2.25 / sin 60 = 2.6
  assert.equal(say("square"), "straight cuts every 2 1/2 in"); assert.equal(say("righttri"), "straight cuts every 2 7/8 in, then cut each square corner to corner");
  assert.equal(say("triangle"), "60° cuts in a zigzag, points every 2 7/8 in along each edge"); assert.match(say("halfhex"), /^60° cuts, leaning left then right\. Mark 4 7\/8 in, then 2 5\/16 in/);
  assert.equal(say("hexagon"), "trace one piece every 4 5/8 in"); assert.match(say("kite"), /^trace a pair every/);
  assert.equal(say("rect:4.5x5", 0.25, 1), "straight cuts every 5 in"); assert.equal(say("rect:4.5x5", 0.25, 1, "yard", 20), "straight cuts every 5 1/2 in"); // 5 1/2 in strips, or 5 in strips for fewer assert.equal(say("rect:3x40", 0.25, 1), ""); // one to a strip
  assert.deepEqual([2.8125, 2.5, 3, 0.0625].map(frac16), ["2 13/16", "2 1/2", "3", "1/16"]);
});
test("every interval leaves the seam allowance, to within a ruler's sixteenth", () => {
  for (const id of ["d30", "d45", "d60", "d72"]) for (const seam of [0.125, 0.25, 0.375, 0.5]) for (const side of [0.5, 1, 1.25, 2, 3, 4]) for (const w of [42, 21]) {
    const wide = side * Math.sin((+id.slice(1) * Math.PI) / 180), sine = Math.sin((+id.slice(1) * Math.PI) / 180), v = grow(SHAPES[id].v.map(([x, y]) => [x * side, y * side]), seam), r = strips(v, 100, w), c = r.cuts;
    assert.equal(c.kind, "angle"); assert.equal(c.angle, +id.slice(1)); assert.ok((c.every * sine - wide) / 2 > seam - 0.0167, `${id} ${seam} ${side}`); if (c.across) assert.ok((c.across - wide) / 2 > seam - 0.0167, `across ${id} ${seam} ${side}`);
    assert.ok(c.every * r.per <= w + 1e-6); assert.ok((r.height - wide) / 2 >= seam - 1e-9);
  }
});
test("pieces already cut come off the strips and amounts, never below nothing", () => {
  const all = [...many("d45", 252), ...many("square", 10)], key = (shape, more) => tallyKey("a", { shape, side: 2, ...more });
  const l = cutList(all, 0.25, "yard", { [key("d45")]: 240, [key("square")]: 13, [key("kite")]: 4 }), [d, q] = l.fabrics[0].rows;
  assert.deepEqual([d.n, d.left, d.count, d.tally[0].done], [252, 12, 1, 240]); assert.deepEqual([q.n, q.left, q.count], [10, 0, undefined]);
  assert.equal(l.fabrics[0].n, 262); assert.equal(l.fabrics[0].left, 12); assert.equal(l.fabrics[0].yards, 0.125);
  assert.deepEqual(l.unused.map((u) => [u.fabric, u.shape, u.side, u.done]), [["a", "kite", 2, 4]]);
  assert.equal(cutList(all, 0.25, "fat", { [key("d45")]: 252, [key("square")]: 10 }).fabrics[0].quarters, 0);
  assert.equal(JSON.stringify(cutList(all, 0.25, "yard", {})), JSON.stringify(cutList(all, 0.25, "yard")));
});
test("a drawn shape keeps its count when turned, and its reflection has a count of its own", () => {
  const id = "poly:-1,-1;2,-1;0,2", turned = "poly:1,-1;1,2;-2,0", back = mirrored(id), key = (shape) => tallyKey("a", { shape, side: 1 });
  assert.equal(key(id), key(turned)); assert.notEqual(key(id), key(back));
  const one = (shape) => ({ shape, side: 1, fabric: "a" }), have = { [key(id)]: 2, [key(back)]: 1 };
  for (const order of [[id, id, turned, back, back], [back, back, turned, id, id]]) {
    const l = cutList(order.map(one), 0.25, "yard", have), r = l.fabrics[0].rows[0];
    assert.equal(l.unused.length, 0); assert.equal(r.left, 2); assert.deepEqual(r.tally.map((t) => [t.n, t.done]).sort(), [[2, 1], [3, 2]]); assert.equal(l.templates[0].left, 2); assert.equal(l.templates[0].leftBack, 1);
  }
});
