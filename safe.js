// A second copy of the board that is on the disk right away. The browser may hold localStorage in memory for a minute or
// more, so a dead battery or a crash could bring back an older design. IndexedDB can be told to finish writing first.
const NAME = "super-flannel-board", STORE = "autosave";
let base = null, next = null, busy = false;
const open = () => (base ??= new Promise((ok, no) => { const r = indexedDB.open(NAME, 1); r.onupgradeneeded = () => r.result.createObjectStore(STORE); r.onsuccess = () => ok(r.result); r.onerror = r.onblocked = () => no(r.error); }));
/** Write { at, text }. While one write is under way only the newest of the rest is kept. */
export async function keepSafe(copy) {
  next = copy; if (busy) return; busy = true;
  try { const db = await open(); while (next) { const c = next; next = null; await new Promise((ok, no) => { const t = db.transaction(STORE, "readwrite", { durability: "strict" }); t.objectStore(STORE).put(c, "board"); t.oncomplete = ok; t.onerror = t.onabort = () => no(t.error); }); } }
  catch {} // the ordinary autosave still stands
  busy = false;
}
/** The copy on the disk, or nothing. Never holds up the start for long. */
export function readSafe() {
  const read = open().then((db) => new Promise((ok, no) => { const r = db.transaction(STORE).objectStore(STORE).get("board"); r.onsuccess = () => ok(r.result); r.onerror = () => no(r.error); }));
  return Promise.race([read, new Promise((ok) => setTimeout(ok, 3000))]).catch(() => undefined);
}
