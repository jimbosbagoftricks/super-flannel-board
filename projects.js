// Every project is kept in this browser by itself, and belongs to one window at a time.
// localStorage takes each change at once but may sit in memory for a minute or more, so a dead battery could bring back an
// older design. IndexedDB is told to finish writing first. Each change goes to both, and the newer copy wins at the start.
const DB = "super-flannel-board-projects", STORE = "projects", FAST = "super-flannel-board-v1/", LOCK = "super-flannel-board/";
let base = null, writing = null; const next = new Map(), unsafe = new Set();
const start = (name, store, make) => new Promise((ok, no) => { const r = indexedDB.open(name, 1); r.onupgradeneeded = () => r.result.createObjectStore(store, make); r.onsuccess = () => { r.result.onversionchange = () => r.result.close(); ok(r.result); }; r.onerror = r.onblocked = () => no(r.error); });
const soon = (p, or) => Promise.race([p, new Promise((ok) => setTimeout(ok, 3000, or))]).catch(() => or); // storage trouble must never hold up the board
async function run(mode, fn) {
  const db = await (base ??= start(DB, STORE, { keyPath: "id" }));
  return new Promise((ok, no) => { const t = db.transaction(STORE, mode, { durability: "strict" }), r = fn(t.objectStore(STORE)); t.oncomplete = () => ok(r.result); t.onerror = t.onabort = () => no(t.error); });
}
async function drain() {
  while (next.size) {
    const [id, rec] = next.entries().next().value; next.delete(id);
    try { await run("readwrite", (s) => s.put(rec)); unsafe.delete(id); }
    catch (e) { if (e?.name === "DataCloneError" && rec.file) next.set(id, { ...rec, file: null }); else unsafe.add(id); }
  }
  writing = null;
}
/** Keep { id, name, n, at, text, file }. False when the browser refuses. */
export function keepProject(rec) {
  next.set(rec.id, rec); writing ??= drain(); const { file, ...rest } = rec;
  try { localStorage.setItem(FAST + rec.id, JSON.stringify(rest)); return true; } catch { return false; }
}
/** Wait for the disk, then drop the fast copy. */
export async function settle(id) { await soon(writing); if (!next.has(id) && !unsafe.has(id)) localStorage.removeItem(FAST + id); }
const fast = (id) => { try { return JSON.parse(localStorage.getItem(FAST + id)); } catch { return null; } };
const newer = (a, b) => (!a ? b : !b ? a : b.at > a.at ? { ...a, ...b } : a);
export async function readProject(id) { if (next.has(id)) return next.get(id); return newer(await soon(run("readonly", (s) => s.get(id))), fast(id)); }
/** All of them, latest first. */
export async function allProjects() {
  const all = new Map(((await soon(run("readonly", (s) => s.getAll()), [])) || []).map((r) => [r.id, r]));
  for (const k of Object.keys(localStorage)) if (k.startsWith(FAST)) { const f = fast(k.slice(FAST.length)); if (f) all.set(f.id, newer(all.get(f.id), f)); }
  for (const [id, r] of next) all.set(id, r);
  return [...all.values()].sort((a, b) => b.at - a.at);
}
export async function dropProject(id) { localStorage.removeItem(FAST + id); await run("readwrite", (s) => s.delete(id)); }
/** Fast copies left by windows that went down move to the disk. */
export async function tidy() {
  const open = await openIds();
  for (const k of Object.keys(localStorage)) { const id = k.slice(FAST.length); if (!k.startsWith(FAST) || open.has(id)) continue; const f = fast(id); if (!f) continue; keepProject(await readProject(id)); await settle(id); }
}
/** Take a project for this window. Resolves to a function that lets it go, or null when another window has it. The browser lets go by itself when a window closes or crashes. */
export async function claim(id, wait = 0) {
  if (!navigator.locks) return () => {}; const end = Date.now() + wait;
  for (;;) {
    const free = await new Promise((ok) => navigator.locks.request(LOCK + id, { ifAvailable: true }, (l) => (l ? new Promise((done) => ok(done)) : ok(null))).catch(() => ok(() => {})));
    if (free || Date.now() >= end) return free; await new Promise((r) => setTimeout(r, 60));
  }
}
/** The projects some window has open, this one included. */
export async function openIds() { return new Set(((await navigator.locks?.query())?.held || []).filter((l) => l.name.startsWith(LOCK)).map((l) => l.name.slice(LOCK.length))); }
/** One window at a time works out what to open. */
export const inTurn = (fn) => (navigator.locks ? navigator.locks.request("super-flannel-board-start", fn) : fn());
/** What 0.35 kept, when there was one autosave for everything. */
export const readOld = () => soon(start("super-flannel-board", "autosave").then((db) => new Promise((ok, no) => { const r = db.transaction("autosave").objectStore("autosave").get("board"); r.onsuccess = () => { db.close(); ok(r.result); }; r.onerror = () => no(r.error); })));
