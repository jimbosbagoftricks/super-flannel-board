// Auto-adjust: when something on the quilt changes size, its neighbors slide so whatever touched still touches, and the quilt follows.
// Each direction is solved by itself. Pieces that overlap (an applique on a column, a star's points) move as one unit.
import { verts, ops, copies, adiff } from "./geom.js";
const EPS = 0.05, TINY = 1e-6;

/** Slides pieces of `scene` in place. `was` maps a piece id to its shape before the change. Returns null when nothing changed size. */
export function reflow(scene, was, outline, uid) {
  const P = scene.pieces, a = ((outline.a || 0) * Math.PI) / 180, c = Math.cos(a), s = Math.sin(a), into = (x, y) => [c * x + s * y, c * y - s * x];
  const box = (p, shape) => { const v = verts({ ...p, shape }).map((q) => into(...q)); return [0, 1].map((k) => [Math.min(...v.map((q) => q[k])), Math.max(...v.map((q) => q[k]))]); };
  const old = P.map((p) => box(p, was.get(p.id) || p.shape)), now = P.map((p) => box(p, p.shape)), over = (i, j, k) => Math.min(old[i][k][1], old[j][k][1]) - Math.max(old[i][k][0], old[j][k][0]);
  const up = P.map((_, i) => i), unit = (i) => { while (up[i] !== i) i = up[i] = up[up[i]]; return i; };
  for (let i = 0; i < P.length; i++) for (let j = 0; j < i; j++) if (over(i, j, 0) > EPS && over(i, j, 1) > EPS) up[unit(i)] = unit(j);
  const moved = P.map(() => [0, 0]), size = [outline.w, outline.h]; let changed = false;
  for (const k of [0, 1]) {
    if (!P.some((_, i) => Math.abs(now[i][k][0] - old[i][k][0]) > TINY || Math.abs(now[i][k][1] - old[i][k][1]) > TINY)) continue;
    changed = true; const d = slide(old, now, unit, over, k), all = P.map((_, i) => i), was0 = span(old, all, k), is = span(now, all, k, d);
    const lead = Math.max(0, was0[0] + size[k] / 2), tail = Math.max(0, size[k] / 2 - was0[1]); // background showing past the pieces stays as wide as it was
    size[k] = is[1] - is[0] + lead + tail; P.forEach((_, i) => { moved[i][k] = d[i] - is[0] - size[k] / 2 + lead; });
  }
  if (!changed) return null;
  const D = moved.map(([x, y]) => [c * x - s * y, s * x + c * y]), sets = new Map(); P.forEach((p, i) => { if (!sets.has(p.g)) sets.set(p.g, []); sets.get(p.g).push(i); });
  const held = (list, g) => { const lead = P[list[0]], want = copies(lead, g, lead.slot); return list.every((i) => want.some((q) => Math.hypot(q.x - P[i].x, q.y - P[i].y) < 0.02 && Math.abs(adiff(q.rot, P[i].rot, 360)) < 0.1)); };
  const whole = new Map([...sets].map(([g, list]) => [g, held(list, scene.groups[g])]));
  P.forEach((p, i) => { p.x += D[i][0]; p.y += D[i][1]; }); let split = 0;
  for (const [id, list] of sets) {
    const g = scene.groups[id], n = list.length, shifted = { ...g, cx: g.cx + list.reduce((t, i) => t + D[i][0], 0) / n, cy: g.cy + list.reduce((t, i) => t + D[i][1], 0) / n };
    if (ops(g).length === 1) { if (g.cx || g.cy) scene.groups[id] = shifted; continue; }
    if (!whole.get(id) || held(list, g) && (n > 1 || !(g.cx || g.cy))) continue;
    if (held(list, shifted)) { scene.groups[id] = shifted; continue; }
    split++; for (const i of list) { P[i].g = uid(); P[i].slot = 0; scene.groups[P[i].g] = { n: 1, mode: "radial", cx: 0, cy: 0, removed: [] }; } delete scene.groups[id]; // no longer a true reflection
  }
  const fit = size.map((n) => Math.min(120, Math.max(4, +n.toFixed(4)))); outline.w = fit[0]; outline.h = fit[1];
  return { split, capped: size.some((n) => n > 120 + TINY) };
}
const span = (box, list, k, d) => { let lo = Infinity, hi = -Infinity; for (const i of list) { const t = d ? d[i] : 0; lo = Math.min(lo, box[i][k][0] + t); hi = Math.max(hi, box[i][k][1] + t); } return [lo, hi]; };

/** How far each piece slides along one direction, before the quilt is centered again. */
function slide(old, now, unit, over, k) {
  const n = old.length, arcs = [], d = Array(n).fill(0), across = 1 - k;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { // j is the next thing after i, touching or across a gap
    if (unit(i) === unit(j) || old[j][k][0] < old[i][k][1] - EPS || over(i, j, across) <= EPS) continue;
    let between = false; for (let m = 0; m < n && !between; m++) between = m !== i && m !== j && old[m][k][0] >= old[i][k][1] - EPS && old[m][k][1] <= old[j][k][0] + EPS && over(i, m, across) > EPS && over(m, j, across) > EPS;
    if (!between) arcs.push({ u: unit(i), v: unit(j), c: now[i][k][1] - old[i][k][1] - (now[j][k][0] - old[j][k][0]) });
  }
  const next = new Map(); for (const e of arcs) for (const [x, y, c] of [[e.u, e.v, e.c], [e.v, e.u, -e.c]]) { if (!next.has(x)) next.set(x, []); next.get(x).push([y, c]); }
  const at = new Map(), rows = [], all = [...Array(n).keys()], whole = span(old, all, k);
  for (let i = 0; i < n; i++) if (!at.has(unit(i))) {
    const row = [unit(i)]; at.set(row[0], 0); for (const u of row) for (const [v, c] of next.get(u) || []) if (!at.has(v)) { at.set(v, at.get(u) + c); row.push(v); }
    const mine = arcs.filter((e) => row.includes(e.u)); if (mine.some((e) => Math.abs(at.get(e.v) - at.get(e.u) - e.c) > TINY)) { const q = settle(row, mine); if (q) for (const u of row) at.set(u, q.get(u)); }
    rows.push(row);
  }
  const placed = rows.map((row) => { const list = all.filter((i) => row.includes(unit(i))); for (const i of list) d[i] = at.get(unit(i)); return { list, was: span(old, list, k), is: span(now, list, k, d) }; });
  const mid = ([lo, hi]) => (lo + hi) / 2, flush = (r) => [Math.abs(r.was[0] - whole[0]) < EPS, Math.abs(r.was[1] - whole[1]) < EPS]; // rows keep their middle, or the one edge they were flush with
  for (const r of placed) { const by = mid(r.was) - mid(r.is); for (const i of r.list) d[i] += by; r.is = r.is.map((x) => x + by); }
  const ends = span(now, all, k, d);
  for (const r of placed) { const [l, h] = flush(r); if (l === h) continue; const by = l ? ends[0] - r.is[0] : ends[1] - r.is[1]; for (const i of r.list) d[i] += by; }
  return d;
}
/** Not everything can keep touching: leave gaps rather than overlaps, shared evenly between the two sides. */
function settle(row, arcs) {
  const run = (arcs, start) => { const d = new Map(row.map((u) => [u, -Infinity])), fed = new Set(arcs.map((e) => e.v)); for (const u of row) if (!fed.has(u)) d.set(u, start ? start.get(u) : 0);
    for (let t = 0; t <= row.length; t++) { let more = false; for (const e of arcs) if (d.get(e.u) + e.c > d.get(e.v) + 1e-9) { d.set(e.v, d.get(e.u) + e.c); more = true; } if (!more) return [...d.values()].every(Number.isFinite) ? d : null; } return null; };
  const back = arcs.map((e) => ({ u: e.v, v: e.u, c: e.c })), neg = (d) => d && new Map([...d].map(([u, x]) => [u, -x]));
  const tight = (fwd, rev) => { const first = run(fwd); if (!first) return null; const late = run(rev, neg(first)); return late && run(fwd, neg(late)); }; // ends that nothing holds are drawn in to their neighbors
  const A = tight(arcs, back), B = neg(tight(back, arcs)); return A && B && new Map(row.map((u) => [u, (A.get(u) + B.get(u)) / 2]));
}
