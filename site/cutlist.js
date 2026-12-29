// Cut list math, in inches. Pieces are laid along strips cut across the fabric.
import { shapeOf, isRect, rectSize } from "./geom.js";
import { isPoly, form, mirrored, hull } from "./poly.js";
export const STOCK = { yard: { name: "Yardage, 42 in usable width", w: 42 }, fat: { name: "Fat quarters, 18 × 21 in", w: 21, h: 18 } };
const EPS = 1e-6;
export const up8 = (n) => Math.ceil(n * 8 - EPS) / 8;
/** 2.375 -> 2 3/8 */
export function frac(n) { const e = Math.round(n * 8), w = Math.floor(e / 8), r = e % 8; if (!r) return String(w); const d = r % 4 === 0 ? 2 : r % 2 === 0 ? 4 : 8; return (w ? w + " " : "") + (r * d) / 8 + "/" + d; }

/** Push every edge of a convex shape outward by the seam allowance, keeping full points. */
export function grow(v, d) {
  const L = v.map(([x, y], i) => { const [X, Y] = v[(i + 1) % v.length], l = Math.hypot(X - x, Y - y), ux = (X - x) / l, uy = (Y - y) / l; return [x + uy * d, y - ux * d, ux, uy]; });
  return L.map((b, i) => { const a = L.at(i - 1), t = ((b[0] - a[0]) * b[3] - (b[1] - a[1]) * b[2]) / (a[2] * b[3] - a[3] * b[2]); return [a[0] + a[2] * t, a[1] + a[3] * t]; });
}
/** Left and right limits of a convex shape at height y. */
function span(v, y) {
  let l = Infinity, r = -Infinity; const add = (x) => { l = Math.min(l, x); r = Math.max(r, x); };
  v.forEach(([x, a], i) => { const [X, b] = v[(i + 1) % v.length]; if (Math.abs(a - y) < EPS) add(x); if ((a - y) * (b - y) < 0) add(x + ((X - x) * (y - a)) / (b - a)); });
  return [l, r];
}
/** Fewest inches of strips for n copies: try each edge on the strip, all one way or alternately flipped. */
export function strips(v, n, width, tallest = Infinity) {
  let best = null;
  v.forEach(([x0, y0], i) => {
    const [x1, y1] = v[(i + 1) % v.length], l = Math.hypot(x1 - x0, y1 - y0), c = (x1 - x0) / l, s = (y1 - y0) / l;
    const P = v.map(([x, y]) => [(x - x0) * c + (y - y0) * s, -(x - x0) * s + (y - y0) * c]), H = Math.max(...P.map((p) => p[1])), F = P.map(([x, y]) => [-x, H - y]);
    const ys = [...P, ...F].map((p) => p[1]).filter((y) => y > -EPS && y < H + EPS), gap = (A, B) => Math.max(...ys.map((y) => span(A, y)[1] - span(B, y)[0])), ends = (A) => [Math.min(...A.map((p) => p[0])), Math.max(...A.map((p) => p[0]))];
    for (const pair of [[P, P], [P, F]]) {
      const step = [gap(pair[0], pair[1]), gap(pair[1], pair[0])]; let at = 0, left = Infinity, right = -Infinity, per = 0;
      for (;;) { const [a, b] = ends(pair[per % 2]); left = Math.min(left, at + a); right = Math.max(right, at + b); if (right - left > width + EPS) break; at += step[per % 2]; per++; }
      const height = up8(H); if (!per || height > tallest + EPS) continue;
      const count = Math.ceil(n / per), used = count * height;
      if (!best || used < best.used - EPS || (used < best.used + EPS && height < best.height)) best = { per, height, count, used };
    }
  });
  return best;
}
/**
 * pieces: [{shape, side, fabric}], and for quilt parts a label, and raw when the
 * size already includes seams. Long narrow parts are joined from strips (row.join). Returns one entry per fabric plus paper counts.
 * Rows too big for a fat quarter fall back to yardage (row.yard); rows too big
 * even for that have no strips and are marked row.big. Rectangles need no paper.
 */
export function cutList(pieces, seam, stock) {
  const S = STOCK[stock], fabrics = new Map(), papers = new Map(), templates = new Map(), known = new Map();
  const base = (id) => { // the same drawn shape, turned or reflected, shares one template
    if (!isPoly(id)) return [id, 0]; const f = form(id); if (known.has(f)) return known.get(f);
    known.set(f, [id, 0]); const m = form(mirrored(id)); if (m !== f) known.set(m, [id, 1]); return known.get(f);
  };
  for (const p of pieces) {
    const [shape, back] = base(p.shape), key = `${shape}|${p.side}|${p.label || ""}|${p.raw ? 1 : ""}`; if (!isRect(shape) && !isPoly(shape)) papers.set(key, (papers.get(key) || 0) + 1);
    if (isPoly(shape)) { const t = templates.get(shape) || { shape, n: 0, back: 0 }; t.n++; t.back += back; templates.set(shape, t); }
    if (!fabrics.has(p.fabric)) fabrics.set(p.fabric, new Map()); const f = fabrics.get(p.fabric), o = f.get(key) || { n: 0, back: 0 }; o.n++; o.back += back; f.set(key, o);
  }
  const split = (key, n) => { const [shape, side, label, raw] = key.split("|"); return { shape, side: +side, n, ...(label && { label }), ...(raw && { raw: true }) }; };
  const row = ([k, { n, back }]) => {
    const q = split(k, n), edge = q.raw ? 0 : seam, full = grow(shapeOf(q.shape).v.map(([x, y]) => [x * q.side, y * q.side]), edge), v = isPoly(q.shape) ? hull(full) : full; if (back) q.back = back;
    const sided = (f) => { if (!f || !back) return f; const count = Math.ceil((n - back) / f.per) + Math.ceil(back / f.per); return { ...f, count, used: count * f.height }; }; // reversed pieces get strips of their own
    if (isRect(q.shape)) q.cut = rectSize(q.shape).map((d) => up8(d + 2 * edge));
    const fit = sided(strips(v, n, S.w, S.h));
    if (q.cut && Math.min(...q.cut) <= 13 && Math.max(...q.cut) > S.w) {
      const height = Math.min(...q.cut), count = Math.ceil((n * Math.max(...q.cut)) / (S.w - 2 * seam) - EPS);
      if (!fit || count * height < fit.used) return { ...q, join: true, height, count, used: count * height, yard: !S.h };
    }
    if (fit) return { ...q, ...fit, yard: !S.h };
    const long = S.h && sided(strips(v, n, STOCK.yard.w)); return long ? { ...q, ...long, yard: true } : { ...q, big: true };
  };
  return {
    papers: [...papers].map(([k, n]) => split(k, n)),
    templates: [...templates.values()].map((t) => { const v = grow(shapeOf(t.shape).v, seam), size = (k) => up8(Math.max(...v.map((p) => p[k])) - Math.min(...v.map((p) => p[k]))); return { ...t, cut: v, w: size(1), h: size(0) }; }),
    fabrics: [...fabrics].map(([fabric, m]) => {
      const rows = [...m].map(row), tall = (yard) => rows.filter((r) => !r.big && r.yard === yard).flatMap((r) => Array(r.count).fill(r.height));
      return { fabric, n: rows.reduce((a, r) => a + r.n, 0), rows, ...amount(tall(true), STOCK.yard), ...(S.h ? amount(tall(false), S) : {}) };
    }).sort((a, b) => b.n - a.n),
  };
}
function amount(heights, S) {
  if (!S.h) return { yards: up8(heights.reduce((a, b) => a + b, 0) / 36) };
  const left = []; // fill each quarter with the tallest strips first
  for (const h of [...heights].sort((a, b) => b - a)) { const i = left.findIndex((r) => r >= h - EPS); if (i < 0) left.push(S.h - h); else left[i] -= h; }
  return { quarters: left.length };
}
/** The background is one panel, or joined lengths when it is wider than the cloth. */
export function backing(w, h, seam, width = 42) {
  const W = w + 2 * seam, H = h + 2 * seam, [a, b] = W < H ? [W, H] : [H, W];
  if (b <= width + EPS) return { w: W, h: H, panels: 1, yards: up8(a / 36) };
  if (a <= width + EPS) return { w: W, h: H, panels: 1, yards: up8(b / 36) };
  const panels = Math.ceil((a - 2 * seam) / (width - 2 * seam)); return { w: W, h: H, panels, yards: up8((panels * b) / 36) };
}
/** Double-fold binding: strips joined on the diagonal, with 10 in spare for corners and the last join. */
export function bindingStrips(w, h, cut, width = 42) { const count = Math.ceil((2 * (w + h) + 10) / (width - cut) - EPS); return { count, cut, length: Math.ceil(2 * (w + h) + 10), yards: up8((count * cut) / 36) }; }
