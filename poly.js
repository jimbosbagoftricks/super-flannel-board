// Plain polygons: lists of [x, y] corners in inches, y down, wound clockwise on screen.
const EPS = 1e-6;
const cross = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
export const area = (v) => v.reduce((s, [x, y], i) => { const [X, Y] = v[(i + 1) % v.length]; return s + x * Y - X * y; }, 0) / 2;
export function centroid(v) {
  const [ox, oy] = v[0]; let a = 0, cx = 0, cy = 0;
  v.forEach((p, i) => { const q = v[(i + 1) % v.length], x = p[0] - ox, y = p[1] - oy, X = q[0] - ox, Y = q[1] - oy, c = x * Y - X * y; a += c; cx += (x + X) * c; cy += (y + Y) * c; });
  return [ox + cx / (3 * a), oy + cy / (3 * a)];
}
/** Drop doubled corners and corners in the middle of a straight edge, and wind it clockwise. */
export function clean(v, eps = 1e-3) {
  let out = v.filter((p, i) => dist(p, v[(i + 1) % v.length]) > eps);
  for (let i = 0; i < out.length && out.length > 2; ) {
    const a = out.at(i - 1), b = out[i], c = out[(i + 1) % out.length], l = dist(a, c);
    if (l < eps || Math.abs(cross(a, b, c)) / l < eps) { out.splice(i, 1); i = Math.max(0, i - 1); } else i++;
  }
  return area(out) < 0 ? out.reverse() : out;
}
/** Do segments ab and cd cross or touch? */
export function meet(a, b, c, d) {
  const o = [cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)], on = (p, q, r) => dist(p, r) + dist(r, q) - dist(p, q) < EPS;
  return (o[0] * o[1] < -EPS * EPS && o[2] * o[3] < -EPS * EPS) || on(a, b, c) || on(a, b, d) || on(c, d, a) || on(c, d, b);
}
/** True when no edge crosses or touches another. */
export const simple = (v) => v.length > 2 && v.every((a, i) => v.every((c, j) => j <= i + 1 || (i === 0 && j === v.length - 1) || !meet(a, v[(i + 1) % v.length], c, v[(j + 1) % v.length])));
export const convex = (v) => v.every((a, i) => cross(a, v[(i + 1) % v.length], v[(i + 2) % v.length]) > -1e-7);
export function inside(v, x, y) {
  let hit = false;
  for (let i = 0; i < v.length; i++) {
    const [ax, ay] = v[i], [bx, by] = v[(i + 1) % v.length], l = Math.hypot(bx - ax, by - ay), t = Math.max(0, Math.min(1, ((x - ax) * (bx - ax) + (y - ay) * (by - ay)) / (l * l)));
    if (Math.hypot(ax + (bx - ax) * t - x, ay + (by - ay) * t - y) < 1e-9) return true;
    if (ay > y !== by > y && x < ax + ((y - ay) * (bx - ax)) / (by - ay)) hit = !hit;
  }
  return hit;
}
/** Convex parts that make up the polygon: itself, or triangles when it has inward corners. */
export function parts(v) {
  if (convex(v)) return [v];
  const out = [], P = [...v];
  while (P.length > 3) {
    const i = P.findIndex((b, i) => { const a = P.at(i - 1), c = P[(i + 1) % P.length]; return cross(a, b, c) > EPS && !P.some((p) => p !== a && p !== b && p !== c && cross(a, b, p) >= -EPS && cross(b, c, p) >= -EPS && cross(c, a, p) >= -EPS); });
    if (i < 0) break; out.push([P.at(i - 1), P[i], P[(i + 1) % P.length]]); P.splice(i, 1);
  }
  out.push(P); return out;
}
export function hull(v) {
  const s = [...v].sort((a, b) => a[0] - b[0] || a[1] - b[1]), half = (l) => { const h = []; for (const p of l) { while (h.length > 1 && cross(h.at(-2), h.at(-1), p) <= EPS) h.pop(); h.push(p); } h.pop(); return h; };
  return [...half(s), ...half(s.reverse())];
}
/** Where line ab meets segment cd: { s: inches along ab, k: 0..1 along cd }, or null when parallel. */
function hitOf(a, b, c, d) {
  const l = dist(a, b), rx = (b[0] - a[0]) / l, ry = (b[1] - a[1]) / l, ex = d[0] - c[0], ey = d[1] - c[1], den = rx * ey - ry * ex; if (Math.abs(den) < 1e-9 * Math.hypot(ex, ey)) return null;
  return { s: ((c[0] - a[0]) * ey - (c[1] - a[1]) * ex) / den, k: ((c[0] - a[0]) * ry - (c[1] - a[1]) * rx) / den, u: [rx, ry] };
}
const offEdge = (v, p) => Math.min(...v.map((a, i) => { const b = v[(i + 1) % v.length], l = dist(a, b), t = Math.max(0, Math.min(1, ((p[0] - a[0]) * (b[0] - a[0]) + (p[1] - a[1]) * (b[1] - a[1])) / (l * l))); return dist(p, [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]); }));
/**
 * Cut a polygon along several lines at once, so symmetric lines give a symmetric result. A line that stops inside
 * runs on until it meets an edge or another line. Returns [v] when nothing is cut.
 */
export function carve(v, lines, least = 0.02) {
  const sides = v.map((a, i) => [a, v[(i + 1) % v.length]]), T = 1e-4;
  const within = (a, b) => { // the stretches of ab that run through the inside
    const l = dist(a, b), at = (s) => [a[0] + ((b[0] - a[0]) * s) / l, a[1] + ((b[1] - a[1]) * s) / l], stops = [0, l];
    for (const [c, d] of sides) { const h = hitOf(a, b, c, d); if (h && h.k > -1e-6 && h.k < 1 + 1e-6 && h.s > 0 && h.s < l) stops.push(h.s); }
    stops.sort((x, y) => x - y); return stops.slice(1).map((s, i) => [at(stops[i]), at(s)]).filter(([p, q]) => dist(p, q) > T && inside(v, (p[0] + q[0]) / 2, (p[1] + q[1]) / 2) && offEdge(v, [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2]) > T);
  };
  const base = lines.filter(([a, b]) => within(a, b).some(([p, q]) => dist(p, q) > 0.05)); if (!base.length) return [v];
  for (const all of [false, true]) { // second try: every line runs right to the edges
    const long = base.map((line) => {
      const run = (from, to) => { // move the end `to` on past where it stops
        if (!inside(v, ...to) || offEdge(v, to) < T) return to;
        const others = all ? [] : base.filter((o) => o !== line); if (others.some(([c, d]) => { const h = hitOf(from, to, c, d); return h && Math.abs(h.s - dist(from, to)) < 1e-3 && h.k > -1e-3 && h.k < 1 + 1e-3; })) return to;
        const l = dist(from, to), hits = [...sides, ...others].map(([c, d]) => hitOf(from, to, c, d)).filter((h) => h && h.k > -1e-6 && h.k < 1 + 1e-6 && h.s > l + T); if (!hits.length) return to;
        const h = hits.reduce((x, y) => (x.s < y.s ? x : y)); return [from[0] + h.u[0] * h.s, from[1] + h.u[1] * h.s];
      };
      return [run(line[1], line[0]), run(line[0], line[1])];
    });
    const made = faces([...sides, ...long.flatMap(([a, b]) => within(a, b))]).map((f) => clean(f)).filter((f) => f.length > 2);
    if (made.length > 1 && Math.abs(made.reduce((s, f) => s + area(f), 0) - area(v)) < 1e-3 * Math.max(1, area(v))) return made.some((f) => area(f) < least) ? [v] : made;
  }
  return [v];
}
/** The areas enclosed by a set of segments. */
function faces(segs) {
  const nodes = [], node = (p) => { let i = nodes.findIndex((q) => dist(p, q) < 1e-3); if (i < 0) i = nodes.push(p) - 1; return i; }, links = new Map(), link = (i, j) => { if (!links.has(i)) links.set(i, new Set()); links.get(i).add(j); };
  segs.forEach(([a, b], i) => {
    const l = dist(a, b), at = [0, l]; segs.forEach(([c, d], j) => { if (i === j) return; const h = hitOf(a, b, c, d); if (h && h.k > -1e-4 && h.k < 1 + 1e-4 && h.s > 0 && h.s < l) at.push(h.s); });
    const ids = at.sort((x, y) => x - y).map((s) => node([a[0] + ((b[0] - a[0]) * s) / l, a[1] + ((b[1] - a[1]) * s) / l])); for (let k = 1; k < ids.length; k++) if (ids[k] !== ids[k - 1]) { link(ids[k - 1], ids[k]); link(ids[k], ids[k - 1]); }
  });
  for (let again = true; again; ) { again = false; for (const [i, set] of links) if (set.size === 1) { const [j] = set; links.get(j).delete(i); set.clear(); again = true; } } // loose ends enclose nothing
  const dir = (i, j) => Math.atan2(nodes[j][1] - nodes[i][1], nodes[j][0] - nodes[i][0]), order = new Map([...links].map(([i, set]) => [i, [...set].sort((a, b) => dir(i, a) - dir(i, b))])), seen = new Set(), out = [];
  for (const [i, set] of links) for (const j of set) {
    if (seen.has(i + ">" + j)) continue; const f = []; let a = i, b = j;
    while (!seen.has(a + ">" + b)) { seen.add(a + ">" + b); f.push(nodes[a]); const o = order.get(b), next = o.at(o.indexOf(a) - 1); [a, b] = [b, next]; }
    if (area(f) > 1e-4) out.push(f);
  }
  return out;
}

// A drawn shape keeps its corners in its name, "poly:x,y;x,y;…", measured from its middle, so a
// quilt file needs nothing else to show it. Upright is rot 90, like a rectangle.
export const isPoly = (id) => /^poly:/.test(id);
const text = (v) => "poly:" + v.map((p) => p.map((n) => +n.toFixed(4) || 0).join()).join(";");
const read = new Map();
export function polyOf(id) {
  if (!read.has(id)) {
    const v = isPoly(id) && id.length < 2000 ? id.slice(5).split(";").map((p) => p.split(",").map(Number)) : [];
    read.set(id, v.length > 2 && v.length <= 60 && v.every((p) => p.length === 2 && p.every((n) => Number.isFinite(n) && Math.abs(n) <= 170)) && area(v) >= 0.01 && simple(v) ? v : null);
  }
  return read.get(id);
}
/** Name for corners measured from anywhere; they are moved to their own middle. */
export function polyId(v) { const [x, y] = centroid(v); return text(v.map((p) => [p[0] - x, p[1] - y])); }
/** The reflected shape. Reflecting twice gives the same name back. */
export function mirrored(id) { const v = polyOf(id); return v ? text([v[0], ...v.slice(1).reverse()].map(([x, y]) => [x, -y])) : id; }
/** The same text for the same shape however it is turned, but not when it is reflected. */
export function form(id) {
  const v = polyOf(id); if (!v) return id;
  const s = v.map((b, i) => { const a = v.at(i - 1), c = v[(i + 1) % v.length], t = (Math.atan2(cross(a, b, c), (b[0] - a[0]) * (c[0] - b[0]) + (b[1] - a[1]) * (c[1] - b[1])) * 180) / Math.PI; return `${Math.floor(dist(b, c) * 40 + 0.3713)}/${Math.floor(t * 2 + 0.3713)}`; });
  return s.map((_, i) => [...s.slice(i), ...s.slice(0, i)].join(" ")).sort()[0];
}
