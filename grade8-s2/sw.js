// يعمل الكتاب دون إنترنت: كلُّ ملفٍّ يُحفظ في الذاكرة المؤقتة ويُقدَّم منها
const CACHE = 'math8s2-book-v1';
const CORE = ['./js/pen.js', "./", "./fonts/tajawal.css", "./index.html", "./js/addons/controls/OrbitControls.js", "./js/app.js", "./js/data.js", "./js/kit.js", "./js/lab.js", "./js/lesson.js", "./js/offline.js", "./js/practice.js", "./js/three.module.min.js", "./lessons/fonts/tajawal.css", "./lessons/index.html", "./lessons/js/algebra.js", "./lessons/js/app.js", "./lessons/js/ch6.js", "./lessons/js/ch7.js", "./lessons/js/ch8.js", "./lessons/js/ch9.js", "./lessons/js/ch10.js", "./lessons/js/engine.js", "./lessons/js/kit8.js", "./lessons/js/kit8t.js", "./lessons/js/mathkit.js", "./lessons/js/nafes.js", "./lessons/js/play.js", "./lessons/js/stats.js", "./lessons/js/toc.js", "./manifest.webmanifest", "./precache.json"];
self.addEventListener('install', e => { e.waitUntil(caches.open(CACHE).then(c => Promise.allSettled(CORE.map(u => c.add(u)))).then(() => self.skipWaiting())); });
self.addEventListener('activate', e => { e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k.startsWith(CACHE.replace(/v\d+$/, '')) && k !== CACHE && k !== 'math8s2-book-v1').map(k => caches.delete(k)))).then(() => self.clients.claim())); });
self.addEventListener('fetch', e => {
  const r = e.request; if (r.method !== 'GET') return;
  e.respondWith(caches.match(r, { ignoreSearch: true }).then(hit => hit || fetch(r).then(res => {
    if (res && res.ok && new URL(r.url).origin === location.origin) { const cp = res.clone(); caches.open(CACHE).then(c => c.put(r, cp)); }
    return res;
  }).catch(() => r.mode === 'navigate' ? caches.match('./index.html') : Response.error())));
});
