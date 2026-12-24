/* Audiolibros · service worker: funciona sin conexión y recuerda las librerías de voz */
const VERSION = 'b0ed31993f';
const SHELL = 'shell-' + VERSION;
const KEEP = ['libs-v1', 'voices-v1', 'parts-v1'];            // cachés que gestiona la propia aplicación
const FILES = [
 "./",
 "index.html",
 "app.js",
 "styles.css",
 "manifest.webmanifest",
 "apple-touch-icon.png",
 "icons/apple-touch-icon-120.png",
 "icons/apple-touch-icon-152.png",
 "icons/apple-touch-icon-167.png",
 "icons/apple-touch-icon-180.png",
 "icons/favicon-32.png",
 "icons/favicon-64.png",
 "icons/icon-180.png",
 "icons/icon-192.png",
 "icons/icon-512.png",
 "icons/icon-maskable-512.png",
 "libs/pdf.min.mjs",
 "libs/pdf.worker.min.mjs"
];
const CDN = ['cdnjs.cloudflare.com', 'cdn.jsdelivr.net', 'unpkg.com'];

self.addEventListener('install', e => {
  e.waitUntil((async () => {
    const c = await caches.open(SHELL);
    const optional = f => f === 'apple-touch-icon.png' || f.indexOf('icons/') === 0;   // si el alojamiento no sirve los iconos, la app se instala igual (lleva el suyo incrustado)
    await Promise.all(FILES.map(async f => { try { const r = await fetch(f, { cache: 'reload' }); if (!r.ok) throw new Error(f + ' ' + r.status); await c.put(f, r); } catch (e) { if (!optional(f)) throw e; } }));
    await self.skipWaiting();
  })());
});
self.addEventListener('activate', e => {
  e.waitUntil((async () => {
    for (const k of await caches.keys()) if (k !== SHELL && KEEP.indexOf(k) < 0) await caches.delete(k);
    await self.clients.claim();
  })());
});
self.addEventListener('notificationclick', e => {
  e.notification.close(); const id = e.notification.data && e.notification.data.id;
  e.waitUntil((async () => {
    const all = await self.clients.matchAll({ type: 'window', includeUncontrolled: true });
    const url = new URL(id ? './#/libro/' + id : './', self.registration.scope).href;
    for (const c of all) { try { await c.focus(); if (id && c.navigate) await c.navigate(url).catch(() => {}); return; } catch (err) { /* siguiente */ } }
    await self.clients.openWindow(url);
  })());
});
self.addEventListener('fetch', e => {
  const req = e.request; if (req.method !== 'GET') return;
  const url = new URL(req.url);
  if (url.origin === self.location.origin) {
    e.respondWith((async () => {
      const c = await caches.open(SHELL);
      let hit = await c.match(req, { ignoreSearch: true });
      if (!hit && req.mode === 'navigate') hit = await c.match('index.html');
      if (hit) return hit;
      try { const r = await fetch(req); if (r.ok && url.pathname.indexOf('/libs/') >= 0) c.put(req, r.clone()); return r; }
      catch (err) { return new Response('Sin conexión', { status: 503, headers: { 'content-type': 'text/plain; charset=utf-8' } }); }
    })());
    return;
  }
  if (CDN.indexOf(url.hostname) >= 0) {
    e.respondWith((async () => {
      const c = await caches.open('libs-v1');
      const hit = await c.match(req); if (hit) return hit;
      const r = await fetch(req); if (r.ok) c.put(req, r.clone()); return r;
    })());
  }
  // Hugging Face (voces) y el resto: red directa; la aplicación guarda las voces en su propia caché
});
