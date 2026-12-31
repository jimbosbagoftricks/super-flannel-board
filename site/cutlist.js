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
const S16 = 16, near16 = (n) => Math.round(n * S16) / S16, up16 = (n) => Math.ceil(n * S16 - EPS) / S16;
/** 2.8125 -> 2 13/16 */
export function frac16(n) { const e = Math.round(n * S16); if (e % 2 === 0) return frac(e / S16); const w = Math.floor(e / S16); return (w ? w + " " : "") + (e % S16) + "/16"; }
/** The shape lying with edge i along the bottom of a strip, the same turned end for end, and how far apart copies sit. */
function lay(v, i) {
  const [x0, y0] = v[i], [x1, y1] = v[(i + 1) % v.length], l = Math.hypot(x1 - x0, y1 - y0), c = (x1 - x0) / l, s = (y1 - y0) / l;
  const P = v.map(([x, y]) => [(x - x0) * c + (y - y0) * s, -(x - x0) * s + (y - y0) * c]), H = Math.max(...P.map((p) => p[1])), F = P.map(([x, y]) => [-x, H - y]);
  const ys = [...P, ...F].map((p) => p[1]).filter((y) => y > -EPS && y < H + EPS), gap = (A, B) => Math.max(...ys.map((y) => span(A, y)[1] - span(B, y)[0]));
  const min = (A) => Math.min(...A.map((p) => p[0])), dx = min(P) - min(F), even = F.every(([x, y]) => P.some(([X, Y]) => Math.abs(x + dx - X) < 1e-4 && Math.abs(y - Y) < 1e-4)); // even: turning it end for end changes nothing
  return { P, F, H, gap, even };
}
/** Where the crosscuts go for copies laid all one way or alternately, as lengths along the strip's edge that a ruler can show. */
function crosscuts({ P, H }, cycle, flip, least, way) {
  const at = (y) => { const [a, b] = span(P, y); return b - a; }, low = at(0), top = at(H), straight = P.every((p) => Math.abs(p[1]) < EPS || Math.abs(p[1] - H) < EPS), [l0, r0] = span(P, 0), [l1, r1] = span(P, H), lean = (d) => Math.round((Math.atan2(H, Math.abs(d)) * 180) / Math.PI), L = lean(l1 - l0), R = lean(r1 - r0);
  const fit = (n) => (way === "eighth" ? up8(least) : way === "tight" ? near16(least) : Math.max(near16(n), up16(least - 1 / 32)));
  const piece = { kind: "piece", every: way === "trace" ? up16(least) : fit(cycle), pair: flip }; if (way === "trace" || !straight) return piece;
  if (!flip) {
    if (L === 90 && R === 90) return { kind: "straight", every: fit(cycle) }; if (Math.abs(low - top) > 1e-4) return piece;
    const sine = Math.sin(Math.atan2(H, Math.abs(l1 - l0))), across = near16(fit(cycle) * sine); return { kind: "angle", angle: L, every: fit(cycle), ...(across > least * sine - 0.01 && { across }) }; // left out when rounding would eat into the seam
  }
  if (L === 90 || R === 90) return top < EPS || low < EPS ? { kind: "half", every: fit(cycle) } : piece;
  if (L !== R) return piece;
  if (top < EPS) return { kind: "alternate", angle: L, every: fit(cycle) };
  const every = fit(cycle), long = near16(low); return { kind: "alternate", angle: L, every, marks: [long, every - long] };
}
/**
 * Fewest inches of strips for n copies: try each edge on the strip, all one way or alternately flipped.
 * Strips are rounded up to an eighth. The crosscuts spread that extra evenly, so a diamond stays a true diamond, unless that would cost a piece per strip.
 * way: "even" for paper shapes, "eighth" for rectangles, "trace" for drawn shapes.
 */
export function strips(v, n, width, tallest = Infinity, way = "even") {
  let best = null;
  v.forEach((_, i) => {
    const exact = lay(v, i), height = up8(exact.H); if (height > tallest + EPS) return;
    const extra = way === "even" ? (height - exact.H) / (lay(grow(v, 1), i).H - exact.H) : 0, roomy = extra > EPS ? lay(grow(v, extra), i) : exact;
    for (const flip of exact.even ? [false] : [false, true]) {
      const steps = (q) => (flip ? [q.gap(q.P, q.F), q.gap(q.F, q.P)] : [q.gap(q.P, q.P), 0]), sum = (a) => a[0] + a[1], least = sum(steps(exact)); let mine = null;
      for (const [q, how] of way === "even" ? [[roomy, "even"], [exact, "tight"]] : [[exact, way]]) {
        const own = steps(q), cuts = crosscuts(q, sum(own), flip, least, how), k = cuts.every / sum(own), ends = (A) => [Math.min(...A.map((p) => p[0])), Math.max(...A.map((p) => p[0]))]; let at = 0, left = Infinity, right = -Infinity, per = 0;
        for (;;) { const odd = flip && per % 2, [a, b] = ends(odd ? q.F : q.P); left = Math.min(left, at + a); right = Math.max(right, at + b); if (right - left > width + EPS) break; at += own[odd ? 1 : 0] * k; per++; }
        if (per && (!mine || per > mine.per)) mine = { per, height, cuts };
      }
      if (!mine) continue; const count = Math.ceil(n / mine.per), used = count * height;
      if (!best || used < best.used - EPS || (used < best.used + EPS && height < best.height)) best = { ...mine, count, used };
    }
  });
  return best;
}
/** The crosscuts in words, or nothing when a strip holds a single piece. */
export function cutText({ cuts, per, join, big }) {
  if (!cuts || per < 2 || join || big) return ""; const e = `${frac16(cuts.every)} in`;
  if (cuts.kind === "straight") return `straight cuts every ${e}`;
  if (cuts.kind === "angle") return `${cuts.angle}° cuts every ${e} along the edge${cuts.across ? ` (${frac16(cuts.across)} in straight across)` : ""}`;
  if (cuts.kind === "half") return `straight cuts every ${e}, then cut each square corner to corner`;
  if (cuts.kind === "alternate") return cuts.marks ? `${cuts.angle}° cuts, leaning left then right. Mark ${cuts.marks.map(frac16).join(" in, then ")} in along the edge, and repeat` : `${cuts.angle}° cuts in a zigzag, points every ${e} along each edge`;
  return cuts.pair ? `trace a pair every ${e}, one of them turned end for end` : `trace one piece every ${e}`;
}
/** What a tally of finished cutting is filed under: a drawn shape counts as the same however it is turned, its reflection does not. */
export const tallyKey = (fabric, { shape, side, label, raw }, back) => [fabric, isPoly(shape) ? form(back ? mirrored(shape) : shape) : shape, side, label || "", raw ? 1 : ""].join("|");
/**
 * pieces: [{shape, side, fabric}], and for quilt parts a label, and raw when the
 * size already includes seams. Long narrow parts are joined from strips (row.join). Returns one entry per fabric plus paper counts.
 * Rows too big for a fat quarter fall back to yardage (row.yard); rows too big
 * even for that have no strips and are marked row.big. Rectangles need no paper.
 * have: how many are already cut, by tallyKey. Strips and amounts are for the row.left still to cut; row.tally has the counts,
 * reversed pieces apart. Cut pieces the design has no row for come back in unused.
 */
export function cutList(pieces, seam, stock, have = {}) {
  const S = STOCK[stock], fabrics = new Map(), papers = new Map(), templates = new Map(), known = new Map(), seen = new Set();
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
  const row = (fabric) => ([k, { n: total, back: turned }]) => {
    const q = split(k, total), side = (n, reversed) => { const key = tallyKey(fabric, q, reversed); seen.add(key); return { key, n, done: have[key] || 0, reversed }; };
    q.tally = [...(total > turned ? [side(total - turned, false)] : []), ...(turned ? [side(turned, true)] : [])];
    const left = (reversed) => q.tally.reduce((a, t) => a + (t.reversed === reversed ? Math.max(0, t.n - t.done) : 0), 0), back = left(true), n = left(false) + back; q.left = n;
    if (isPoly(q.shape)) { const t = templates.get(q.shape); t.left = (t.left || 0) + n; t.leftBack = (t.leftBack || 0) + back; }
    const edge = q.raw ? 0 : seam, full = grow(shapeOf(q.shape).v.map(([x, y]) => [x * q.side, y * q.side]), edge), v = isPoly(q.shape) ? hull(full) : full; if (turned) q.back = turned;
    const sided = (f) => { if (!f || !back) return f; const count = Math.ceil((n - back) / f.per) + Math.ceil(back / f.per); return { ...f, count, used: count * f.height }; }; // reversed pieces get strips of their own
    if (isRect(q.shape)) q.cut = rectSize(q.shape).map((d) => up8(d + 2 * edge));
    if (!n) return q;
    const way = isRect(q.shape) ? "eighth" : isPoly(q.shape) ? "trace" : "even", fit = sided(strips(v, n, S.w, S.h, way));
    if (q.cut && Math.min(...q.cut) <= 13 && Math.max(...q.cut) > S.w) {
      const height = Math.min(...q.cut), count = Math.ceil((n * Math.max(...q.cut)) / (S.w - 2 * seam) - EPS);
      if (!fit || count * height < fit.used) return { ...q, join: true, height, count, used: count * height, yard: !S.h };
    }
    if (fit) return { ...q, ...fit, yard: !S.h };
    const long = S.h && sided(strips(v, n, STOCK.yard.w, Infinity, way)); return long ? { ...q, ...long, yard: true } : { ...q, big: true };
  };
  const list = [...fabrics].map(([fabric, m]) => {
    const rows = [...m].map(row(fabric)), tall = (yard) => rows.filter((r) => r.left && !r.big && r.yard === yard).flatMap((r) => Array(r.count).fill(r.height));
    return { fabric, n: rows.reduce((a, r) => a + r.n, 0), left: rows.reduce((a, r) => a + r.left, 0), rows, ...amount(tall(true), STOCK.yard), ...(S.h ? amount(tall(false), S) : {}) };
  }).sort((a, b) => b.n - a.n);
  return {
    papers: [...papers].map(([k, n]) => split(k, n)),
    templates: [...templates.values()].map((t) => { const v = grow(shapeOf(t.shape).v, seam), size = (k) => up8(Math.max(...v.map((p) => p[k])) - Math.min(...v.map((p) => p[k]))); return { ...t, cut: v, w: size(1), h: size(0) }; }),
    fabrics: list,
    unused: Object.entries(have).filter(([k, n]) => n && !seen.has(k)).map(([key, done]) => { const [fabric, ...rest] = key.split("|"); return { key, fabric, done, ...split(rest.join("|"), 0) }; }),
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
