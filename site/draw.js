// The drawing tools' geometry: where the pen snaps, and what a slice leaves behind.
import { area, clean, simple, carve, isPoly, polyId } from "./poly.js";
import { verts, copies, ops, applyOp, isRect, rectId, rectSize, mod, same, adiff } from "./geom.js";
const rad = (d) => (d * Math.PI) / 180, dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);

export const pointCopy = (op, [x, y], sym) => { const q = applyOp(op, { x, y, rot: 0, shape: "d45" }, sym); return [q.x, q.y]; };
/** A line and its symmetry copies, without repeats. */
export function lineCopies(a, b, sym) {
  const out = []; for (const op of ops(sym)) { const s = [pointCopy(op, a, sym), pointCopy(op, b, sym)]; if (!out.some((o) => (dist(o[0], s[0]) < 0.01 && dist(o[1], s[1]) < 0.01) || (dist(o[0], s[1]) < 0.01 && dist(o[1], s[0]) < 0.01))) out.push(s); }
  return out;
}
/** Corners on the board as a piece: a rectangle when it is one, otherwise a drawn shape. Null when it cannot be a piece. */
export function asPiece(corners, rot = 90) {
  const v = clean(corners); if (v.length < 3 || area(v) < 0.02 || !simple(v)) return null;
  const local = (r) => v.map(([x, y]) => { const c = Math.cos(rad(r)), s = Math.sin(rad(r)); return [c * x + s * y, -s * x + c * y]; });
  if (v.length === 4) {
    const dir = (i) => (Math.atan2(v[(i + 1) % 4][1] - v[i][1], v[(i + 1) % 4][0] - v[i][0]) * 180) / Math.PI;
    if ([0, 1, 2].every((i) => Math.abs(adiff(dir(i + 1), dir(i) + 90, 360)) < 0.02)) {
      const r = mod(rot + adiff(dir(0), rot, 90), 360), l = local(r), xs = l.map((p) => p[0]), ys = l.map((p) => p[1]), id = rectId(Math.max(...ys) - Math.min(...ys), Math.max(...xs) - Math.min(...xs));
      if (rectSize(id)) return { shape: id, x: (v[0][0] + v[2][0]) / 2, y: (v[0][1] + v[2][1]) / 2, rot: r, side: 1 };
    }
  }
  const l = local(rot), shape = polyId(l), [x0, y0] = shape.slice(5).split(";")[0].split(",").map(Number), c = Math.cos(rad(rot)), s = Math.sin(rad(rot));
  return { shape, x: v[0][0] - (c * x0 - s * y0), y: v[0][1] - (s * x0 + c * y0), rot, side: 1 };
}
/**
 * Slice pieces along line ab and its symmetry copies. A piece the line only partly crosses is still cut in two.
 * Returns { cut: ids of the pieces used up, sets: [{ sym, removed, pieces }] } with matching parts kept as sets.
 */
export function slice(pieces, groups, a, b, sym) {
  const lines = lineCopies(a, b, sym), cut = [], pool = [];
  for (const p of pieces) {
    if (p.block) continue; const bits = carve(verts(p), lines);
    if (bits.length < 2) continue; const made = bits.map((v) => asPiece(v, p.rot)); if (made.some((q) => !q)) continue;
    cut.push(p.id); for (const q of made) pool.push({ ...q, fabric: p.fabric, u: p.u, v: p.v, a: isPoly(q.shape) && !isPoly(p.shape) ? 90 : p.a || 0, from: groups[p.g] });
  }
  const sets = [], plain = { n: 1, mode: "radial", cx: 0, cy: 0 };
  while (pool.length) {
    const lead = pool.shift(); let best = { sym: plain, hits: [] };
    for (const s of [sym, lead.from]) if (s) { // as one set with the line's symmetry, or with the set it came from
      const all = copies(lead, s), hits = all.slice(1).map((q) => [q, pool.find((o) => o.fabric === lead.fabric && same(o, q))]).filter((h) => h[1]);
      if (hits.length > best.hits.length && new Set(hits.map((h) => h[1])).size === hits.length) best = { sym: s, hits, all };
    }
    const { from, ...one } = lead, pieces = [{ ...one, slot: 0 }];
    for (const [q, o] of best.hits) { pool.splice(pool.indexOf(o), 1); const { from: _, ...rest } = o; pieces.push({ ...rest, shape: q.shape, x: q.x, y: q.y, rot: q.rot, slot: q.slot }); }
    const { n, mode, cx, cy } = best.sym; sets.push({ sym: { n, mode, cx, cy }, removed: best.all ? best.all.map((q) => q.slot).filter((k) => !pieces.some((p) => p.slot === k)) : [], pieces });
  }
  return { cut, sets };
}
/** Lines of the overlay grid inside a w x h outline, measured from its middle: { x: [], y: [] }. */
export function gridLines(grid, w, h) {
  const even = (n, s) => Array.from({ length: n + 1 }, (_, i) => -s / 2 + (i * s) / n), by = (d, s) => { const k = Math.floor(s / 2 / d + 1e-9); return Array.from({ length: 2 * k + 1 }, (_, i) => (i - k) * d); };
  return grid.kind === "even" ? { x: even(grid.across, w), y: even(grid.down, h) } : { x: by(grid.size, w), y: by(grid.size, h) };
}
/**
 * Where the pen lands. Corners win, then grid points, then the angle setting measured from the last corner, then edges.
 * o: x, y, from (last corner or null), corners [[x, y]], edges [[a, b]], grid {x, y} or null, turn (outline angle),
 * step (degrees, 0 off), level ("full", "edge", "none"), length (0 for any), reach (inches).
 */
export function pen(o) {
  const { x, y, from, reach, step, level } = o, at = [x, y], done = (p, kind, more) => ({ x: p[0], y: p[1], kind, ...more });
  const near = (list, r) => list.reduce((b, p) => { const d = dist(p, at); return d <= r && (!b || d < b.d - 1e-9) ? { p, d } : b; }, null);
  const aim = from && dist(from, at) > 1e-6 ? (Math.atan2(y - from[1], x - from[0]) * 180) / Math.PI : 0;
  const ang = step && level !== "none" ? (o.turn || 0) + Math.round((aim - (o.turn || 0)) / step) * step : aim, ray = from && [Math.cos(rad(ang)), Math.sin(rad(ang))];
  if (from && o.length) {
    const first = level === "full" && o.close && dist(o.close, at) <= reach; if (first) return done(o.close, "corner");
    return done([from[0] + ray[0] * o.length, from[1] + ray[1] * o.length], "length");
  }
  if (level === "none") return done(at, "free");
  if (level === "full") {
    const c = near(o.close ? [o.close, ...o.corners] : o.corners, reach); if (c) return done(c.p, "corner");
    if (o.grid) {
      const t = rad(o.turn || 0), lx = x * Math.cos(t) + y * Math.sin(t), ly = -x * Math.sin(t) + y * Math.cos(t), pick = (l, n) => l.reduce((b, k) => (Math.abs(k - n) < Math.abs(b - n) ? k : b), Infinity), gx = pick(o.grid.x, lx), gy = pick(o.grid.y, ly);
      if (Math.hypot(gx - lx, gy - ly) <= reach * 1.4) return done([gx * Math.cos(t) - gy * Math.sin(t), gx * Math.sin(t) + gy * Math.cos(t)], "grid");
    }
  }
  const slide = o.edges.reduce((b, [p, q]) => { const l = dist(p, q), k = Math.max(0, Math.min(1, ((x - p[0]) * (q[0] - p[0]) + (y - p[1]) * (q[1] - p[1])) / (l * l))), s = [p[0] + (q[0] - p[0]) * k, p[1] + (q[1] - p[1]) * k], d = dist(s, at); return d <= reach && (!b || d < b.d) ? { p: s, d, edge: [p, q] } : b; }, null);
  if (level === "edge" && slide) return done(slide.p, "edge", { edge: slide.edge });
  if (from && step) {
    const t = Math.max(0, (x - from[0]) * ray[0] + (y - from[1]) * ray[1]); let best = null;
    const lines = [...o.edges, ...(o.gridEdges || [])];
    for (const [p, q] of lines) { // stop the line where it meets an edge or a grid line
      const ex = q[0] - p[0], ey = q[1] - p[1], den = ray[0] * ey - ray[1] * ex; if (Math.abs(den) < 1e-9) continue;
      const s = ((p[0] - from[0]) * ey - (p[1] - from[1]) * ex) / den, k = ((p[0] - from[0]) * ray[1] - (p[1] - from[1]) * ray[0]) / den;
      if (s > 1e-3 && k > -1e-6 && k < 1 + 1e-6 && Math.abs(s - t) <= reach && (!best || Math.abs(s - t) < best.d)) best = { d: Math.abs(s - t), s, edge: [p, q] };
    }
    const s = best ? best.s : t; return done([from[0] + ray[0] * s, from[1] + ray[1] * s], best ? "edge" : "angle", best && { edge: best.edge });
  }
  return slide ? done(slide.p, "edge", { edge: slide.edge }) : done(at, "free");
}
/** "4.5", "4 1/2", "4-1/2" or "1/2" in inches; 0 when it is not a length. */
export function readInches(t) {
  const m = /^\s*(?:(\d*\.?\d+)|(?:(\d+)[\s-]+)?(\d+)\s*\/\s*(\d+))\s*(?:"|in)?\s*$/.exec(t || ""); if (!m) return 0;
  const n = m[1] ? +m[1] : (+m[2] || 0) + +m[3] / +m[4]; return Number.isFinite(n) && n > 0 && n <= 170 ? n : 0;
}

/**
 * Where a corner being edited lands. `was` is where it started, between `prev` and `next`.
 * It moves freely, but is drawn to the two lines that met there, so either one can be made
 * longer or shorter without turning it. `rail` in the answer says which: 0 for prev's line, 1 for next's.
 * level "full": also corners, grid points and its old spot. "edge": lines only. "none": the cursor.
 */
export function nudge(o) {
  const { x, y, was, prev, next, reach, level } = o, at = [x, y], full = level === "full"; let best = { x, y, kind: "free", cost: Infinity };
  if (level === "none") return best;
  const offer = (p, kind, cost, more) => { if (cost < best.cost - 1e-9) best = { x: p[0], y: p[1], kind, cost, ...more }; };
  if (full) {
    for (const p of [was, ...o.corners]) if (dist(p, at) <= reach) offer(p, p === was ? "start" : "corner", dist(p, at)); if (best.cost < Infinity) return best;
    if (o.grid) {
      const t = rad(o.turn || 0), c = Math.cos(t), s = Math.sin(t), lx = x * c + y * s, ly = -x * s + y * c, pick = (l, n) => l.reduce((b, k) => (Math.abs(k - n) < Math.abs(b - n) ? k : b), Infinity), gx = pick(o.grid.x, lx), gy = pick(o.grid.y, ly), d = Math.hypot(gx - lx, gy - ly);
      if (d <= reach * 1.4) offer([gx * c - gy * s, gx * s + gy * c], "grid", d);
    }
  }
  const lines = [...o.edges, ...(full ? o.gridEdges || [] : [])];
  [prev, next].forEach((from, rail) => {
    const l = dist(from, was); if (l < 1e-6) return; const ux = (was[0] - from[0]) / l, uy = (was[1] - from[1]) / l, t = (x - from[0]) * ux + (y - from[1]) * uy, off = Math.abs((x - from[0]) * uy - (y - from[1]) * ux);
    if (off > reach * 1.5 || t < 0.05) return; let s = t, near = reach;
    for (const [p, q] of lines) { // sliding along the line, stop where it meets an edge or a grid line
      const ex = q[0] - p[0], ey = q[1] - p[1], den = ux * ey - uy * ex; if (Math.abs(den) < 1e-6 * Math.hypot(ex, ey)) continue;
      const r = ((p[0] - from[0]) * ey - (p[1] - from[1]) * ex) / den, k = ((p[0] - from[0]) * uy - (p[1] - from[1]) * ux) / den;
      if (r > 0.05 && k > -1e-6 && k < 1 + 1e-6 && Math.abs(r - t) < near) { near = Math.abs(r - t); s = r; }
    }
    offer([from[0] + ux * s, from[1] + uy * s], "rail", off * 0.7, { rail });
  });
  for (const [p, q] of o.edges) {
    const l = dist(p, q), k = Math.max(0, Math.min(1, ((x - p[0]) * (q[0] - p[0]) + (y - p[1]) * (q[1] - p[1])) / (l * l))), s = [p[0] + (q[0] - p[0]) * k, p[1] + (q[1] - p[1]) * k], d = dist(s, at);
    if (d <= reach) offer(s, "edge", d, { edge: [p, q] });
  }
  return best;
}
