// Pure geometry: inches, y down, angles in degrees (clockwise on screen).
// A piece is {shape, x, y, rot, side}: centroid, direction of its point, side length.
import { isPoly, polyOf, mirrored, parts, inside } from "./poly.js";
export { isPoly } from "./poly.js";
export const TAU = Math.PI * 2;
const rad = (d) => (d * Math.PI) / 180;
export const mod = (a, n) => ((a % n) + n) % n;
/** Signed smallest difference a-b on a circle of `period` degrees. */
export const adiff = (a, b, period = 180) => { const d = mod(a - b, period); return d > period / 2 ? d - period : d; };
const sin = (d) => Math.sin(rad(d)), cos = (d) => Math.cos(rad(d)), Q = Math.SQRT1_2;
const rhomb = (a) => [[cos(a / 2), 0], [0, sin(a / 2)], [-cos(a / 2), 0], [0, -sin(a / 2)]];
const regular = (n, first = 0) => Array.from({ length: n }, (_, k) => [cos(first + (360 * k) / n) / (2 * sin(180 / n)), sin(first + (360 * k) / n) / (2 * sin(180 / n))]);

// Corners for a 1 inch side, all wound the same way. Every shape is convex and
// symmetric about its own x axis, so a mirrored piece is just a turned one.
// `points` are the corners that may land on the symmetry centre (default: all).
export const SHAPES = {
  d45: { name: "45° diamond", v: rhomb(45), points: [0, 2] },
  d60: { name: "60° diamond", v: rhomb(60), points: [0, 2] },
  d72: { name: "72° diamond", v: rhomb(72), points: [0, 2] },
  d30: { name: "30° diamond", v: rhomb(30), points: [0, 2] },
  hexagon: { name: "Hexagon", v: regular(6) },
  halfhex: { name: "Half hexagon", v: [[0, -1], [0, 1], [-sin(60), 0.5], [-sin(60), -0.5]] },
  honeycomb: { name: "Honeycomb", v: [[0.5 + Q, 0], [0.5, Q], [-0.5, Q], [-0.5 - Q, 0], [-0.5, -Q], [0.5, -Q]], points: [0, 3] },
  triangle: { name: "Triangle", v: regular(3) },
  square: { name: "Square", v: regular(4, 45) },
  righttri: { name: "Right triangle", v: [[Q, 0], [0, Q], [0, -Q]] },
  kite: { name: "Kite", v: [[1, 0], [0.25, sin(60) / 2], [0, 0], [0.25, -sin(60) / 2]], points: [0] }, // six make a hexagon of this side
  pentagon: { name: "Pentagon", v: regular(5) },
  octagon: { name: "Octagon", v: regular(8, 22.5) },
};
function prepare(s) { // centre on the centroid, then precompute
  let a = 0, cx = 0; const n = s.v.length;
  s.v.forEach(([x, y], i) => { const [X, Y] = s.v[(i + 1) % n], c = x * Y - X * y; a += c; cx += (x + X) * c; });
  if (!s.drawn) s.v = s.v.map(([x, y]) => [x - cx / (3 * a), y]);
  s.points ??= s.v.map((_, i) => i);
  s.r = Math.max(...s.v.map(([x, y]) => Math.hypot(x, y)));
  s.dir = s.v.map(([x, y], i) => { const [X, Y] = s.v[(i + 1) % n]; return (Math.atan2(Y - y, X - x) * 180) / Math.PI; });
  const xs = s.v.map((p) => p[0]), ys = s.v.map((p) => p[1]);
  s.box = { x: Math.min(...xs), y: Math.min(...ys), w: Math.max(...xs) - Math.min(...xs), h: Math.max(...ys) - Math.min(...ys) };
  return s;
}
Object.values(SHAPES).forEach(prepare);

// Rectangles carry their size in inches in the name, "rect:18x32" (width x
// height when upright), and always have side 1.
const made = new Map();
export const isRect = (id) => /^rect:/.test(id);
export const rectId = (w, h) => `rect:${+w.toFixed(3)}x${+h.toFixed(3)}`;
export function rectSize(id) { const m = /^rect:(\d+(?:\.\d+)?)x(\d+(?:\.\d+)?)$/.exec(id), d = m && [+m[1], +m[2]]; return d && d.every((n) => n >= 0.5 && n <= 120) ? d : null; }
/** The shape for a name, or null if there is no such shape. */
export function shapeOf(id = "d45") {
  if (Object.hasOwn(SHAPES, id)) return SHAPES[id]; if (made.size > 3000) made.clear(); // reshaping a piece passes through many
  if (isPoly(id) && !made.has(id)) { const v = polyOf(id); if (!v) return null; made.set(id, prepare({ name: "Drawn shape", v, drawn: true, parts: parts(v) })); }
  if (!made.has(id)) { const d = isRect(id) && rectSize(id); if (!d) return null; const [w, h] = [d[0] / 2, d[1] / 2]; made.set(id, prepare({ name: `Rectangle ${d[0]} × ${d[1]} in`, v: [[h, -w], [h, w], [-h, w], [-h, -w]] })); }
  return made.get(id);
}
/** Shapes that carry their own size in inches: rectangles and drawn shapes. */
export const sized = (id) => isRect(id) || isPoly(id);
const def = (p) => shapeOf(p.shape), radius = (p) => def(p).r * p.side;

export function verts(p) {
  const c = cos(p.rot) * p.side, s = sin(p.rot) * p.side;
  return def(p).v.map(([x, y]) => [p.x + c * x - s * y, p.y + s * x + c * y]);
}

const place = (p, v) => { const c = cos(p.rot) * p.side, s = sin(p.rot) * p.side; return v.map(([x, y]) => [p.x + c * x - s * y, p.y + s * x + c * y]); };
const solids = (p) => (def(p).parts || [def(p).v]).map((v) => place(p, v)); // convex parts
const flipped = (op, p) => (op.m && isPoly(p.shape || "") ? { shape: mirrored(p.shape) } : null); // only drawn shapes can be lopsided

/** Symmetry copies. Mirror gives every radial spoke a reflected twin. */
export function ops(sym) {
  const out = [];
  for (const m of sym.mode === "mirror" ? [false, true] : [false])
    for (let k = 0; k < sym.n; k++) out.push({ a: (360 * k) / sym.n, m });
  return out;
}
export function applyOp(op, p, sym) {
  let dx = p.x - sym.cx, dy = p.y - sym.cy, r = p.rot;
  if (op.m) { dx = -dx; r = 180 - r; }
  const c = Math.cos(rad(op.a)), s = Math.sin(rad(op.a));
  return { ...p, ...flipped(op, p), x: sym.cx + dx * c - dy * s, y: sym.cy + dx * s + dy * c, rot: mod(r + op.a, 360) };
}
export function invertOp(op, p, sym) {
  let dx = p.x - sym.cx, dy = p.y - sym.cy, r = p.rot - op.a;
  const c = Math.cos(rad(-op.a)), s = Math.sin(rad(-op.a));
  [dx, dy] = [dx * c - dy * s, dx * s + dy * c];
  if (op.m) { dx = -dx; r = 180 - r; }
  return { ...p, ...flipped(op, p), x: sym.cx + dx, y: sym.cy + dy, rot: mod(r, 360) };
}
/** Same shape covering the same spot, however it was turned to get there. */
export function same(p, q) {
  if (((p.shape || "d45") !== (q.shape || "d45") && !(isPoly(p.shape || "") && isPoly(q.shape || ""))) || Math.hypot(p.x - q.x, p.y - q.y) > 0.01) return false;
  const A = verts(p), B = verts(q); return A.length === B.length && A.every(([x, y]) => B.some(([X, Y]) => Math.hypot(x - X, y - Y) < 0.02));
}

/** All copies of `lead`, which sits in slot `slot`. Coinciding copies merge. */
export function copies(lead, sym, slot = 0) {
  const list = ops(sym); if (slot >= list.length) slot = 0;
  const base = invertOp(list[slot], lead, sym), out = [{ ...lead, slot }];
  list.forEach((op, i) => {
    if (i === slot) return;
    const q = applyOp(op, base, sym);
    if (!out.some((o) => same(o, q))) out.push({ ...q, slot: i });
  });
  return out;
}

/** True when two pieces share area; touching edges and corners do not count. */
export function overlaps(p, q, eps = 0.01) {
  if (Math.hypot(p.x - q.x, p.y - q.y) > radius(p) + radius(q)) return false;
  const P = solids(p), Q = solids(q); return P.some((A) => Q.some((B) => clash(A, B, eps)));
}
function clash(A, B, eps) {
  for (const poly of [A, B]) for (let i = 0; i < poly.length; i++) {
    const [x1, y1] = poly[i], [x2, y2] = poly[(i + 1) % poly.length], l = Math.hypot(x2 - x1, y2 - y1);
    const nx = (y2 - y1) / l, ny = (x1 - x2) / l;
    let a0 = Infinity, a1 = -Infinity, b0 = Infinity, b1 = -Infinity;
    for (const [x, y] of A) { const d = x * nx + y * ny; a0 = Math.min(a0, d); a1 = Math.max(a1, d); }
    for (const [x, y] of B) { const d = x * nx + y * ny; b0 = Math.min(b0, d); b1 = Math.max(b1, d); }
    if (a1 <= b0 + eps || b1 <= a0 + eps) return false;
  }
  return true;
}
export function contains(p, x, y) {
  const V = verts(p); if (def(p).parts?.length > 1) return inside(V, x, y);
  return V.every(([ax, ay], i) => { const [bx, by] = V[(i + 1) % V.length]; return (bx - ax) * (y - ay) - (by - ay) * (x - ax) >= -1e-9; });
}

/** How far snapping reaches: like a paper piece with the same edges, further for big pieces. */
function reachOf(shape, side) {
  const me = shapeOf(shape), size = rectSize(shape) || (isPoly(shape) ? [me.box.w, me.box.h] : null); if (!size) return Math.min(3, side);
  const edge = me.v.reduce((s, [x, y], i) => { const [a, b] = me.v[(i + 1) % me.v.length]; return s + Math.hypot(a - x, b - y); }, 0) / me.v.length;
  return Math.max(0.5, Math.min(2, edge), Math.min(4, Math.min(...size) / 3));
}
/**
 * Where a held piece lands.
 * level "full": edges flush and corners matched. "edge": flush, free to slide.
 * "none": exactly at the cursor. Edges only pull a piece round by up to half
 * the angle step, so the rotation keys always stay in charge.
 * A piece with `guide` (a direction) is an edge to line up with, not a thing to avoid.
 */
export function snap({ shape = "d45", x, y, rot, side, pieces, pivot, step, level, grid, all }) {
  const me = shapeOf(shape), size = sized(shape), unit = reachOf(shape, side),
    free = { shape, x, y, rot, side, kind: "free", parent: null };
  if (level === "none") return free;
  const near = pieces.filter((q) => Math.hypot(q.x - x, q.y - y) < radius(q) + me.r * side + unit);
  const tol = step ? Math.min(22.5, step / 2) + 1e-6 : 4;
  let best = null;
  const offer = (c, cost) => {
    if (all) return all.push({ ...c, cost }); // a group weighs every offer itself
    if (near.some((q) => !q.guide && overlaps(c, q))) cost += unit * 0.4;
    if (!best || cost < best.cost - 1e-6) best = { ...c, cost };
  };
  /** How far to slide along u until an end of the touching edge meets a grid line; Infinity without one. */
  const gridStop = ([ux, uy], [c, ...ends]) => {
    let best = Infinity; if (!grid) return best; const gc = cos(grid.turn || 0), gs = sin(grid.turn || 0);
    for (const [lines, nx, ny] of [[grid.x, gc, gs], [grid.y, -gs, gc]]) { const run = ux * nx + uy * ny; if (Math.abs(run) > 0.5) for (const [vx, vy] of ends) for (const l of lines) { const s = (l - (c.x + vx) * nx - (c.y + vy) * ny) / run; if (Math.abs(s) < Math.abs(best)) best = s; } }
    return best;
  };
  for (const q of near) {
    const V = verts(q);
    for (let i = 0; i < V.length; i++) {
      const A = V[i], B = V[(i + 1) % V.length], len = Math.hypot(B[0] - A[0], B[1] - A[1]);
      const ux = (B[0] - A[0]) / len, uy = (B[1] - A[1]) / len, nx = uy, ny = -ux; // n points out of q
      if (q.guide && nx * q.guide[0] + ny * q.guide[1] < 0.99) continue;
      for (let j = 0; j < me.v.length; j++) {
        // flush means our edge runs opposite to the target edge
        const turn = adiff(q.rot + def(q).dir[i] + 180 - me.dir[j], rot, 360);
        if (Math.abs(turn) > tol) continue;
        const r = rot + turn, W = verts({ shape, x: 0, y: 0, rot: r, side }), P0 = W[j], P1 = W[(j + 1) % W.length];
        const own = Math.hypot(P1[0] - P0[0], P1[1] - P0[1]);
        const rx = x + P1[0] - A[0], ry = y + P1[1] - A[1], perp = rx * nx + ry * ny, t = rx * ux + ry * uy;
        const at = (tt) => ({ shape, x: A[0] + ux * tt - P1[0], y: A[1] + uy * tt - P1[1], rot: mod(r, 360), side, kind: "edge", parent: q, edge: [A, B] });
        const flush = Math.abs(perp) < unit * 0.35 && t > -own * 0.98 && t < len * 0.98;
        if (level === "edge") {
          if (flush) offer(at(t), Math.abs(perp));
        } else {
          // edges of different lengths have no single matching spot: corners win, but anywhere along the edge will do
          if (flush && Math.abs(len - own) > 0.01) {
            const s = gridStop([ux, uy], [at(t), P0, P1]); // with the grid on, stop where a grid line crosses the edge
            if (Math.abs(s) < unit * 0.6) offer(at(t + s), Math.hypot(perp, s) + unit * 0.3); else offer(at(t), Math.abs(perp) + unit * 0.45);
          }
          for (const tt of [0, len - own]) { // line up either end
          const d = Math.hypot(perp, t - tt);
          if (d < unit * 0.6) offer({ ...at(tt), kind: "corner" }, d);
          }
        }
      }
    }
  }
  if (level === "full") {
    const W = verts({ shape, x: 0, y: 0, rot, side });
    if (grid) { // a corner on a grid point, unless a neighbour's corner or edge end is closer
      const c = cos(grid.turn || 0), s = sin(grid.turn || 0), pick = (l, n) => l.reduce((b, k) => (Math.abs(k - n) < Math.abs(b - n) ? k : b), Infinity);
      for (const [vx, vy] of W) {
        const px = x + vx, py = y + vy, gx = pick(grid.x, px * c + py * s), gy = pick(grid.y, -px * s + py * c), tx = gx * c - gy * s, ty = gx * s + gy * c, d = Math.hypot(tx - px, ty - py);
        if (d < unit * 0.6) offer({ shape, x: tx - vx, y: ty - vy, rot: mod(rot, 360), side, kind: "grid", parent: null, point: [tx, ty] }, d + unit * 0.45);
      }
    }
    const tryPoint = (tx, ty, corners, reach, extra, parent) => {
      for (const i of corners) {
        const cx = tx - W[i][0], cy = ty - W[i][1], d = Math.hypot(cx - x, cy - y);
        if (d < reach) offer({ shape, x: cx, y: cy, rot: mod(rot, 360), side, kind: "point", parent, point: [tx, ty] }, d + extra);
      }
    };
    tryPoint(pivot.cx, pivot.cy, me.points, pieces.length || size ? unit * 0.45 : side * (me.r + 0.3), 0, null);
    // a piece may sit squarely on the centre when every copy lands on itself
    const mid = { shape, x: pivot.cx, y: pivot.cy, rot: mod(rot, 360), side }, off = Math.hypot(pivot.cx - x, pivot.cy - y);
    if (off < unit * 0.3 && pivot.n && copies(mid, pivot).length === 1) offer({ ...mid, kind: "point", parent: null, point: [mid.x, mid.y] }, off);
    for (const q of near) if (!q.guide) for (const [vx, vy] of verts(q)) tryPoint(vx, vy, me.v.map((_, i) => i), unit * 0.3, unit * 0.25, q);
  }
  return best || free;
}

/** How much edge a piece placed as V shares, flush, with piece q. */
function shared(V, q) {
  const W = verts(q); let sum = 0;
  for (let i = 0; i < W.length; i++) {
    const [ax, ay] = W[i], [bx, by] = W[(i + 1) % W.length], l = Math.hypot(bx - ax, by - ay), ux = (bx - ax) / l, uy = (by - ay) / l;
    if (q.guide && uy * q.guide[0] - ux * q.guide[1] < 0.99) continue;
    for (let j = 0; j < V.length; j++) {
      const p = V[j], r = V[(j + 1) % V.length], off = (k) => Math.abs((k[0] - ax) * uy - (k[1] - ay) * ux), along = (k) => (k[0] - ax) * ux + (k[1] - ay) * uy;
      if (off(p) < 0.01 && off(r) < 0.01 && along(p) > along(r)) sum += Math.max(0, Math.min(l, along(p)) - Math.max(0, along(r)));
    }
  }
  return sum;
}
const rims = new WeakMap(); // the pieces of a group with some edge no other piece of it covers
function rim(list) {
  if (!rims.has(list)) rims.set(list, list.filter((p) => { const V = verts(p), around = V.reduce((n, a, i) => { const b = V[(i + 1) % V.length]; return n + Math.hypot(a[0] - b[0], a[1] - b[1]); }, 0); return list.reduce((n, q) => (q !== p && Math.hypot(q.x - p.x, q.y - p.y) < radius(p) + radius(q) + 0.01 ? n + shared(V, q) : n), 0) < around - 0.05; }));
  return rims.get(list);
}
/**
 * Where a held group lands. `list` holds its pieces as they were, x, y, rot is where the
 * cursor has `lead`. Any outer piece of the group may find the fit, and the whole group moves
 * with it: positions that overlap nothing win, then those where the most edge meets. A group
 * is never turned to fit, and lines up with the quilt's outline only from inside or outside it.
 */
export function snapGroup({ list, lead, x, y, rot, pieces, ...o }) {
  const free = { shape: lead.shape, x, y, rot, side: lead.side, kind: "free", parent: null }; if (o.level === "none") return free;
  const t = ((rot - lead.rot) * Math.PI) / 180, cs = Math.cos(t), sn = Math.sin(t), unit = reachOf(lead.shape, lead.side), outer = new Set(rim(list));
  const crew = list.map((m) => ({ shape: m.shape, side: m.side, x: x + cs * (m.x - lead.x) - sn * (m.y - lead.y), y: y + sn * (m.x - lead.x) + cs * (m.y - lead.y), rot: mod(m.rot + rot - lead.rot, 360), r: radius(m), outer: outer.has(m) }));
  const wide = Math.max(...crew.map((m) => Math.hypot(m.x - x, m.y - y) + m.r)) + unit * 2, near = pieces.filter((q) => Math.hypot(q.x - x, q.y - y) < wide + radius(q)), spots = new Map();
  for (const m of crew) if (m.outer) {
    const all = []; snap({ ...o, pieces: near, shape: m.shape, side: m.side, x: m.x, y: m.y, rot: m.rot, all });
    for (const c of all) {
      if (Math.abs(adiff(c.rot, m.rot, 360)) > 0.01) continue; const dx = c.x - m.x, dy = c.y - m.y, key = Math.round(dx * 50) + "," + Math.round(dy * 50), was = spots.get(key);
      if (!was || c.cost < was.cost) spots.set(key, { ...free, x: x + dx, y: y + dy, dx, dy, kind: c.kind, parent: c.parent, edge: c.edge, point: c.point, cost: c.cost });
    }
  }
  const tries = [...spots.values()].sort((a, b) => a.cost - b.cost).slice(0, 40), pairs = []; // only pieces this close can touch wherever it lands
  for (const m of crew) for (const q of near) if (Math.hypot(q.x - m.x, q.y - m.y) < m.r + radius(q) + unit * 2) pairs.push([m, q]);
  let best = null;
  for (const c of tries) {
    const at = new Map(), placed = (m) => { let p = at.get(m); if (!p) at.set(m, (p = { ...m, x: m.x + c.dx, y: m.y + c.dy })); return p; }, touch = (m, q) => Math.hypot(q.x - m.x - c.dx, q.y - m.y - c.dy) < m.r + radius(q) + 0.01;
    const live = pairs.filter(([m, q]) => touch(m, q)), across = new Set(live.filter(([m, q]) => q.guide && overlaps(placed(m), q)).map(([, q]) => q)); if (across.has(c.parent)) continue;
    c.clash = live.some(([m, q]) => !q.guide && overlaps(placed(m), q)); c.meet = c.clash ? 0 : live.reduce((n, [m, q]) => (m.outer && !across.has(q) ? n + shared(verts(placed(m)), q) : n), 0); (best ??= []).push(c);
  }
  if (!best) return free;
  const most = Math.max(...best.map((c) => c.meet), 1e-6), score = (c) => c.cost + (c.clash ? unit * 2 : -unit * 0.8 * (c.meet / most));
  return best.reduce((a, b) => (score(b) < score(a) - 1e-9 ? b : a));
}

/**
 * Where a piece is cut from a photo W x H inches. p.a turns the outline on the
 * photo; x, y is the corner of the turned outline's bounding box, and ox, oy
 * is the piece's middle within that box. p.u, p.v (0..1) are its place in the
 * room left over, so a cut can never run off the fabric.
 */
export function cutOf(p, W, H) {
  const V = verts({ shape: p.shape, side: p.side, x: 0, y: 0, rot: p.a || 0 }), xs = V.map((q) => q[0]), ys = V.map((q) => q[1]);
  const bx = Math.min(...xs), by = Math.min(...ys), w = Math.max(...xs) - bx, h = Math.max(...ys) - by, k = Math.max(1, w / W, h / H);
  return { w, h, W: W * k, H: H * k, x: (p.u || 0) * (W * k - w), y: (p.v || 0) * (H * k - h), ox: -bx, oy: -by };
}
/** Put the piece's middle at fractions fx, fy of the photo, as near as the edges allow. */
export function centerCut(p, W, H, fx, fy) {
  const c = cutOf(p, W, H), at = (f, all, own, o) => (all - own < 1e-9 ? 0 : Math.min(1, Math.max(0, (f * all - o) / (all - own))));
  p.u = at(fx, c.W, c.w, c.ox); p.v = at(fy, c.H, c.h, c.oy);
}
export const cutCenter = (p, W, H) => { const c = cutOf(p, W, H); return [(c.x + c.ox) / c.W, (c.y + c.oy) / c.H]; };
/** Guides along the inside of a w x h outline turned by a degrees. */
export function guides(w, h, a = 0) {
  const c = cos(a), s = sin(a), at = (gx, gy, gw, gh) => { const x = gx * (w / 2 + 0.5), y = gy * (h / 2 + 0.5); return { shape: rectId(gw, gh), x: x * c - y * s, y: x * s + y * c, rot: mod(90 + a, 360), side: 1, guide: [-gx * c + gy * s, -gx * s - gy * c] }; };
  return [at(-1, 0, 1, h), at(1, 0, 1, h), at(0, -1, w, 1), at(0, 1, w, 1)];
}
/** Deals the fabrics of some pieces out among them again, always changing something. A cutout travels with its fabric between pieces of one shape and size. */
export function trade(pieces, random = Math.random) {
  if (new Set(pieces.map((p) => p.fabric)).size < 2) return null; let order;
  do { order = [...pieces]; for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(random() * (i + 1)); [order[i], order[j]] = [order[j], order[i]]; } } while (order.every((q, i) => q.fabric === pieces[i].fabric));
  return order.map((q, i) => { const p = pieces[i], alike = q.shape === p.shape && q.side === p.side; return { fabric: q.fabric, ...(alike && { u: q.u, v: q.v, a: q.a || 0 }) }; });
}
/**
 * New cutout spots for pieces of one fabric photo W x H inches, spread out so few look alike: each piece takes the
 * best of several random spots, away from the ones already used. Half may be cut upside down for more variety.
 * Returns [{u, v, a}] in the same order.
 */
export function scatter(pieces, W, H, random = Math.random) {
  const used = [];
  return pieces.map((p) => {
    let best = null;
    for (let i = 0; i < 12; i++) {
      const c = { u: random(), v: random(), a: mod((p.a || 0) + (random() < 0.5 ? 180 : 0), 360) }, k = cutOf({ ...p, ...c }, W, H), x = k.x + k.ox, y = k.y + k.oy;
      const near = Math.min(...used.map((o) => Math.hypot(o.x - x, o.y - y) + (o.a === c.a ? 0 : p.side)), Infinity);
      if (!best || near > best.near) best = { c, near, x, y, a: c.a };
    }
    used.push(best); return best.c;
  });
}
