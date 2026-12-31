// CACHE_NAME is bumped by ./publish so open copies show "Update available".
const CACHE_NAME = "super-flannel-board-0.36.0";
const FABRICS = ["dragon-oak","scales","dragons-cream","dragons-red","songlines","waterholes","ridges","star-dreaming","purple-paths","gathering-circles","pods-berries","painted-gingham","leaves"];
const SHELL = ["./index.html", "./styles.css", "./app.js", "./geom.js", "./poly.js", "./draw.js", "./reflow.js", "./cutlist.js", "./projects.js", "./blocks.js", "./fabrics.js", "./manifest.webmanifest", "./icons/icon.svg", "./icons/icon-192.png", "./icons/icon-512.png", ...FABRICS.map((f) => `./fabrics/${f}.jpg`)];
self.addEventListener("install", (e) => e.waitUntil(caches.open(CACHE_NAME).then((c) => c.addAll(SHELL.map((u) => new Request(u, { cache: "reload" }))))));
self.addEventListener("activate", (e) => e.waitUntil(caches.keys().then((ks) => Promise.all(ks.filter((k) => k.startsWith("super-flannel-board-") && k !== CACHE_NAME).map((k) => caches.delete(k)))).then(() => self.clients.claim())));
self.addEventListener("message", (e) => { if (e.data?.type === "SKIP_WAITING") self.skipWaiting(); });
self.addEventListener("fetch", (e) => {
  if (e.request.method !== "GET" || new URL(e.request.url).origin !== location.origin) return;
  const key = e.request.mode === "navigate" ? "./index.html" : e.request;
  e.respondWith(caches.open(CACHE_NAME).then((c) => c.match(key)).then((hit) => hit || fetch(e.request)));
});
