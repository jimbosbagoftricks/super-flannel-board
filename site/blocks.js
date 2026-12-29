// Where repeated blocks go in a quilt. Inches, centred on 0,0, y down.
import { mod, verts, overlaps } from "./geom.js";
export const SETS = { straight: "Straight rows", point: "On point", brick: "Brick" };
export const TURNS = { same: "All the same", quarter: "Alternate", pinwheel: "Pinwheel", mirror: "Mirrored" };
export const PLAIN = "plain"; // a cell holding a plain square instead of a block
export const newSet = (main, cols = 2, rows = 2) => ({ on: true, cols, rows, set: "straight", turn: "same", main, other: "", fab: "#efe4cf", sash: 0, sashFab: "#2f4a6d", postFab: "#d8a13a", border: 0, borderFab: "#2f4a6d", cells: {} });
export const setKind = (s, w, h) => (s.set === "point" && Math.abs(w - h) > 1e-6 ? "straight" : s.set); // only squares sit on point

/** Rotation and flip a turning pattern gives the block in this row and column. A flip is left-right and happens before the turn. */
export function facing(turn, r, c, square) {
  const R = mod(r, 2), C = mod(c, 2);
  if (turn === "mirror") return { rot: R ? 180 : 0, flip: R !== C };
  if (turn === "pinwheel" && square) return { rot: R ? (C ? 180 : 270) : C ? 90 : 0, flip: false };
  return { rot: turn !== "same" && R !== C ? (square ? 90 : 180) : 0, flip: false };
}
/**
 * s: the settings above, w x h: block size.
 * cells: blocks {key, b, x, y, rot, flip}. rects: sashing, cornerstones, fillers and borders. tris: on-point edges.
 */
export function layout(s, w, h) {
  const kind = setKind(s, w, h), square = Math.abs(w - h) < 1e-6, { cols, rows } = s, cells = [], rects = [], tris = []; let W, H;
  const cell = (key, x, y, r, c, base = 0) => {
    const f = facing(s.turn, r, c, square), o = s.cells[key] || {}; let rot = mod(f.rot + (o.rot || 0), 360); if (!square && rot % 180) rot = mod(rot - 90, 360);
    cells.push({ key, x, y, b: o.b || (mod(r + c, 2) && s.other) || s.main, rot: mod(rot + base, 360), flip: f.flip !== !!o.flip });
  };
  const rect = (label, x, y, a, b, fabric) => rects.push({ label, x, y, w: a, h: b, fabric });
  if (kind === "point") {
    const d = w * Math.SQRT2, k = d / 2; W = cols * d; H = rows * d;
    for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
      const x = -W / 2 + (c + 0.5) * d, y = -H / 2 + (r + 0.5) * d; cell(`${r},${c}`, x, y, r - c, r + c, 45);
      if (r < rows - 1 && c < cols - 1) cell(`${r},${c},i`, x + k, y + k, r - c, r + c + 1, 45);
    }
    const tri = (label, ...pts) => tris.push({ label, pts, fabric: s.fab });
    for (const e of [-1, 1]) {
      for (let c = 1; c < cols; c++) { const x = -W / 2 + c * d, y = (e * H) / 2; tri("side", [x - k, y], [x + k, y], [x, y - e * k]); }
      for (let r = 1; r < rows; r++) { const y = -H / 2 + r * d, x = (e * W) / 2; tri("side", [x, y - k], [x, y + k], [x - e * k, y]); }
      for (const f of [-1, 1]) { const x = (e * W) / 2, y = (f * H) / 2; tri("corner", [x, y], [x - e * k, y], [x, y - f * k]); }
    }
  } else {
    const q = kind === "straight" ? s.sash : 0, X = (c) => -W / 2 + w / 2 + c * (w + q), Y = (r) => -H / 2 + h / 2 + r * (h + q);
    W = cols * w + (cols - 1) * q; H = rows * h + (rows - 1) * q;
    for (let r = 0; r < rows; r++) {
      const off = kind === "brick" && r % 2;
      for (let c = 0; c < cols - (off ? 1 : 0); c++) cell(`${r},${c}`, X(c) + (off ? w / 2 : 0), Y(r), r, c);
      if (off) for (const e of [-1, 1]) rect("End filler", e * (W / 2 - w / 4), Y(r), w / 2, h, s.fab);
      if (q) for (let c = 0; c < cols; c++) {
        if (c < cols - 1) rect("Sashing", X(c) + (w + q) / 2, Y(r), q, h, s.sashFab);
        if (r < rows - 1) rect("Sashing", X(c), Y(r) + (h + q) / 2, w, q, s.sashFab);
        if (c < cols - 1 && r < rows - 1) rect("Cornerstone", X(c) + (w + q) / 2, Y(r) + (h + q) / 2, q, q, s.postFab);
      }
    }
  }
  const b = s.border;
  if (b) { for (const e of [-1, 1]) { rect("Border", e * (W + b) / 2, 0, b, H, s.borderFab); rect("Border", 0, e * (H + b) / 2, W + 2 * b, b, s.borderFab); } W += 2 * b; H += 2 * b; }
  return { W, H, cells, rects, tris, kind };
}
/** Is this point inside a w x h block standing in the cell? */
export function inCell(q, w, h, x, y) { const t = (-q.rot * Math.PI) / 180, dx = x - q.x, dy = y - q.y; return Math.abs(dx * Math.cos(t) - dy * Math.sin(t)) <= w / 2 && Math.abs(dx * Math.sin(t) + dy * Math.cos(t)) <= h / 2; }
/** Squares to cut for on-point edges. A side square is cut twice corner to corner, a corner square once. */
export function triSquares(tris, w, seam) {
  const d = w * Math.SQRT2, n = (l) => tris.filter((t) => t.label === l).length;
  return [["Square, cut in 4 for side triangles", n("side") / 4, d + seam * (2 + 2 * Math.SQRT2)], ["Square, cut in 2 for corner triangles", n("corner") / 2, d / 2 + seam * (2 + Math.SQRT2)]]
    .filter((q) => q[1]).map(([label, count, size]) => ({ label, n: Math.ceil(count), size: Math.ceil(size * 8 - 1e-6) / 8 }));
}
/** How a block's pieces sit in it: covered (no background shows), pieces reaching past the edge, overlapping pieces. */
export function blockFacts(pieces, w, h) {
  let area = 0, past = 0; const bad = new Set();
  pieces.forEach((p, i) => {
    let v = verts(p); if (v.some(([x, y]) => Math.abs(x) > w / 2 + 0.01 || Math.abs(y) > h / 2 + 0.01)) past++;
    for (const [k, e, m] of [[0, 1, w / 2], [0, -1, w / 2], [1, 1, h / 2], [1, -1, h / 2]]) v = v.flatMap((a, j) => {
      const b = v[(j + 1) % v.length], da = m - e * a[k], db = m - e * b[k], out = da >= 0 ? [a] : [];
      if (da * db < 0) { const t = da / (da - db); out.push([a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]); } return out;
    });
    area += Math.abs(v.reduce((s, [x, y], j) => { const [X, Y] = v[(j + 1) % v.length]; return s + x * Y - X * y; }, 0)) / 2;
    for (let j = 0; j < i; j++) if (overlaps(p, pieces[j])) { bad.add(i); bad.add(j); }
  });
  return { covered: !bad.size && area > w * h * 0.999, past, bad: bad.size };
}
