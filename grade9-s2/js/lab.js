// معملُ الرياضيّات (الثالث المتوسط): مسطرة، حاسبة، مستوى إحداثي، خطُّ أعداد — أدواتٌ تُسحَبُ فوقَ الصفحة
const DIG = '٠١٢٣٤٥٦٧٨٩';
const AR = v => String(v).replace(/\./g, ',').replace(/\d/g, d => DIG[d]);
const el = (tag, cls, html) => { const e = document.createElement(tag); if (cls) e.className = cls; if (html != null) e.innerHTML = html; return e; };
const COLORS = ['#e8503a', '#3a7ae0', '#f2c230', '#2f9f6a', '#9a4ad8', '#f28a3a', '#3ab8c8', '#d84a9a'];
let AC; const tick = (f = 1400, d = .03, v = .05) => { try { AC ||= new (window.AudioContext || window.webkitAudioContext)(); const o = AC.createOscillator(), g = AC.createGain(); o.type = 'square'; o.frequency.value = f; g.gain.value = v; g.gain.exponentialRampToValueAtTime(.001, AC.currentTime + d); o.connect(g).connect(AC.destination); o.start(); o.stop(AC.currentTime + d); } catch (e) {} };

export function initLab() {
  const layer = el('div', '', ''); layer.id = 'labLayer'; document.body.appendChild(layer);
  const trash = el('div', 'labTrash', '🗑️<small>اسحبْ هنا للحذف</small>'); document.body.appendChild(trash);
  const dock = el('div', '', `<button class="labHead" title="معمل الرياضيات"><span>🧪</span><b class="lf">معملُ<br>الرياضيّات</b><b class="ls">المعمل</b></button>
    <div class="labBtns">
      <button data-t="calc"><span>🧮</span>الحاسبة</button>
      <button data-t="plane"><span>📈</span>المستوى</button>
      <button data-t="nline"><span>↔️</span>خطُّ الأعداد</button>
      <button data-t="ruler"><span>📏</span>المسطرة</button>
      <button data-t="clear" class="labClr"><span>🧹</span>مسحُ الكلّ</button>
    </div>`); dock.id = 'labDock'; document.body.appendChild(dock);
  const tray = el('div', '', ''); tray.id = 'labTray'; document.body.appendChild(tray);
  let open = localStorage.getItem('math9s2-lab') !== '0' && innerWidth > 700, z = 10, curTray = null;
  const setOpen = v => { open = v; dock.classList.toggle('open', v); try { localStorage.setItem('math9s2-lab', v ? '1' : '0'); } catch (e) {} if (!v) closeTray(); };
  dock.querySelector('.labHead').onclick = () => setOpen(!open);
  const closeTray = () => { tray.className = ''; tray.innerHTML = ''; curTray = null; dock.querySelectorAll('[data-t]').forEach(b => b.classList.remove('on')); };
  setOpen(open);
  dock.querySelectorAll('[data-t]').forEach(b => b.onclick = () => {
    const t = b.dataset.t; const mob = innerWidth <= 700; if (mob && t !== 'clear') dock.classList.remove('open');
    if (t === 'clear') { layer.innerHTML = ''; updDienes(); return; }
    if (t === 'ruler') return ruler();
    if (t === 'calc') return calc();
    if (t === 'plane') return plane();
    if (t === 'nline') return nline();
  });

  const center = () => { const r = document.getElementById('book')?.getBoundingClientRect(); return r && r.width ? { x: r.left + r.width / 2, y: r.top + r.height / 2 } : { x: innerWidth / 2, y: innerHeight / 2 }; };
  function place(node, x, y) { node.style.left = x + 'px'; node.style.top = y + 'px'; node.style.zIndex = ++z; layer.appendChild(node); return node; }
  function draggable(node, opt = {}) {
    let sx, sy, ox, oy, moved, pid, lastTap = 0;
    const handle = opt.handle ? node.querySelector(opt.handle) : node;
    handle.addEventListener('pointerdown', e => {
      if (e.button > 0 || (opt.skip && e.target.closest(opt.skip))) return;
      e.preventDefault(); e.stopPropagation(); pid = e.pointerId; handle.setPointerCapture(pid);
      sx = e.clientX; sy = e.clientY; ox = node.offsetLeft; oy = node.offsetTop; moved = false; node.style.zIndex = ++z; node.classList.add('drag');
    });
    handle.addEventListener('pointermove', e => {
      if (e.pointerId !== pid) return; const dx = e.clientX - sx, dy = e.clientY - sy;
      if (!moved && Math.hypot(dx, dy) < 4) return; moved = true;
      node.style.left = ox + dx + 'px'; node.style.top = oy + dy + 'px';
      if (!opt.noTrash) { trash.classList.add('show'); const r = trash.getBoundingClientRect(); trash.classList.toggle('hot', e.clientX > r.left && e.clientX < r.right && e.clientY > r.top && e.clientY < r.bottom); }
      opt.onMove && opt.onMove();
    });
    const up = e => {
      if (e.pointerId !== pid) return; pid = null; node.classList.remove('drag');
      if (trash.classList.contains('hot')) { node.remove(); opt.onRemove && opt.onRemove(); updDienes(); }
      trash.classList.remove('show', 'hot');
      if (!moved) { const now = Date.now(); if (now - lastTap < 350) { opt.onDouble && opt.onDouble(e); lastTap = 0; } else { lastTap = now; opt.onTap && opt.onTap(e); } }
      else opt.onDrop && opt.onDrop();
    };
    handle.addEventListener('pointerup', up); handle.addEventListener('pointercancel', up);
    return node;
  }
  // قطعةٌ من الدرج: نقرةٌ تضعُها في وسطِ الكتاب، والسحبُ يأخذُها مباشرة
  function trayPiece(btn, make, pos) {
    btn.addEventListener('pointerdown', e => {
      e.preventDefault(); const c = center(); const n = make(); const jitter = () => (Math.random() - .5) * 120;
      const P = pos ? pos(n) : null; place(n, P ? P.x : c.x + jitter() - 20, P ? P.y : c.y + jitter() - 20); updDienes();
      // ابدأ السحبَ فورًا من موضعِ الإصبع
      const w = n.offsetWidth, h = n.offsetHeight; let moved = false; const sx = e.clientX, sy = e.clientY;
      const mv = ev => { if (!moved && Math.hypot(ev.clientX - sx, ev.clientY - sy) < 6) return; moved = true; n.style.left = ev.clientX - w / 2 + 'px'; n.style.top = ev.clientY - h / 2 + 'px'; };
      const up = () => { removeEventListener('pointermove', mv); removeEventListener('pointerup', up); };
      addEventListener('pointermove', mv); addEventListener('pointerup', up);
    });
  }
  const closeBtn = node => { const x = el('button', 'labX', '✕'); x.onclick = () => { node.remove(); updDienes(); }; x.addEventListener('pointerdown', e => e.stopPropagation()); node.appendChild(x); return x; };

  /* ── الروليت ── */
  /* ── المسطرة ── */
  function ruler() {
    const R = el('div', 'labRuler', ''); let cm = 30, px = 30;
    const draw = () => { let t = ''; for (let i = 0; i <= cm * 10; i++) { const x = 10 + i * px / 10, h = i % 10 === 0 ? 22 : i % 5 === 0 ? 15 : 9; t += `<line x1="${x}" y1="0" x2="${x}" y2="${h}"/>`; if (i % 10 === 0) t += `<text x="${x}" y="36">${AR(i / 10)}</text>`; }
      const w = 20 + cm * px; R.innerHTML = `<svg width="${w}" height="60" viewBox="0 0 ${w} 60"><rect x="0" y="0" width="${w}" height="60" rx="6" fill="#f7e7a8" fill-opacity=".88" stroke="#b8962e"/><g stroke="#3a2f1a" stroke-width="1">${t}</g><text x="${w - 30}" y="54" class="u">سم</text></svg><button class="rRot" title="تدوير">⟳</button><button class="rZm" data-d="1" title="تكبير">＋</button><button class="rZm" data-d="-1" title="تصغير">－</button>`;
      closeBtn(R);
      R.querySelector('.rRot').addEventListener('pointerdown', rotStart);
      R.querySelectorAll('.rZm').forEach(b => { b.addEventListener('pointerdown', e => e.stopPropagation()); b.onclick = () => { px = Math.max(14, Math.min(60, px + 4 * b.dataset.d)); draw(); }; }); };
    let rot = 0; const rotStart = e => { e.preventDefault(); e.stopPropagation(); const r = R.getBoundingClientRect(); const cx = R.offsetLeft, cy = R.offsetTop + 30; // المحورُ عند بدايةِ المسطرة
      const mv = ev => { rot = Math.atan2(ev.clientY - cy, ev.clientX - cx) * 180 / Math.PI; if (Math.abs(rot % 45) < 4) rot = Math.round(rot / 45) * 45; R.style.transform = `rotate(${rot}deg)`; };
      const up = () => { removeEventListener('pointermove', mv); removeEventListener('pointerup', up); }; addEventListener('pointermove', mv); addEventListener('pointerup', up); };
    draw(); const c = center(); place(R, Math.max(10, c.x - 300), c.y + 40); draggable(R, { skip: 'button' });
  }


  /* ── الحاسبة ── */
  function calc() {
    const C = el('div', 'labCalc', ''); let cur = '', shown = '٠';
    const keys = ['7','8','9','÷','4','5','6','×','1','2','3','−','0','.','=','+','(',')','⌫','C'];
    const ev = s => { const t = s.replace(/×/g, '*').replace(/÷/g, '/').replace(/−/g, '-'); if (!/^[0-9+\-*/().\s]*$/.test(t)) return NaN; try { return Function('"use strict";return (' + t + ')')(); } catch (e) { return NaN; } };
    const draw = () => { C.innerHTML = `<div class="cd">${AR(shown)}</div><div class="cg">${keys.map(k => `<button data-k="${k}">${/\d/.test(k) ? AR(k) : k}</button>`).join('')}</div>`; closeBtn(C);
      C.querySelectorAll('[data-k]').forEach(b => { b.addEventListener('pointerdown', e => e.stopPropagation()); b.onclick = () => { const k = b.dataset.k;
        if (k === 'C') cur = ''; else if (k === '⌫') cur = cur.slice(0, -1); else if (k === '=') { const r = ev(cur); cur = Number.isFinite(r) ? String(Math.round(r * 1e9) / 1e9) : ''; shown = Number.isFinite(r) ? cur : 'خطأ'; draw(); return; } else cur += k;
        shown = cur || '0'; C.querySelector('.cd').textContent = AR(shown); }; }); };
    draw(); const c = center(); const o = off(); place(C, Math.max(10, c.x + 120 + o), Math.max(10, c.y - 160 + o)); draggable(C, { skip: 'button' });
  }
  /* ── المستوى الإحداثي: المسْ لتضعَ نقطة، وانظرِ الميلَ بين آخرِ نقطتين ── */
  function plane() {
    const P = el('div', 'labPlane', ''); const S = 300, R = 8, u = S / (2 * R); let pts = [];
    const X = v => S / 2 + v * u, Y = v => S / 2 - v * u;
    const draw = () => { let g = ''; for (let i = -R; i <= R; i++) { g += `<line x1="${X(i)}" y1="0" x2="${X(i)}" y2="${S}" stroke="#cdd6cf" stroke-width=".7"/><line x1="0" y1="${Y(i)}" x2="${S}" y2="${Y(i)}" stroke="#cdd6cf" stroke-width=".7"/>`; if (i && i % 2 === 0) g += `<text x="${X(i)}" y="${S / 2 + 11}" font-size="9" text-anchor="middle" fill="#456">${AR(i < 0 ? '−' + -i : i)}</text><text x="${S / 2 + 4}" y="${Y(i) + 3}" font-size="9" fill="#456">${AR(i < 0 ? '−' + -i : i)}</text>`; }
      const last = pts.slice(-2); let ln = '', info = 'المسِ المستوى لوضعِ نقطة.';
      if (last.length === 2) { const [a, b] = last; ln = `<line x1="${X(a[0] - 40)}" y1="${Y(a[1] - 40 * (b[1] - a[1]) / ((b[0] - a[0]) || 1e-9))}" x2="${X(a[0] + 40)}" y2="${Y(a[1] + 40 * (b[1] - a[1]) / ((b[0] - a[0]) || 1e-9))}" stroke="#2f5d8a" stroke-width="1.6"/>`; if (b[0] === a[0]) { ln = `<line x1="${X(a[0])}" y1="0" x2="${X(a[0])}" y2="${S}" stroke="#2f5d8a" stroke-width="1.6"/>`; info = 'مستقيمٌ رأسيّ: الميلُ غيرُ معرّف.'; } else { const m = (b[1] - a[1]) / (b[0] - a[0]); info = `الميلُ بين آخرِ نقطتين = ${AR(Math.round(m * 100) / 100)}`; } }
      P.innerHTML = `<svg width="${S}" height="${S}" viewBox="0 0 ${S} ${S}"><rect width="${S}" height="${S}" rx="8" fill="#fbfdfb" stroke="#7a8f84"/>${g}<line x1="0" y1="${S / 2}" x2="${S}" y2="${S / 2}" stroke="#223" stroke-width="1.4"/><line x1="${S / 2}" y1="0" x2="${S / 2}" y2="${S}" stroke="#223" stroke-width="1.4"/>${ln}${pts.map(p => `<circle cx="${X(p[0])}" cy="${Y(p[1])}" r="4.5" fill="#c0561a"/><text x="${X(p[0]) + 6}" y="${Y(p[1]) - 6}" font-size="10" fill="#222">(${AR(p[0] < 0 ? '−' + -p[0] : p[0])}، ${AR(p[1] < 0 ? '−' + -p[1] : p[1])})</text>`).join('')}</svg><div class="pi">${info} <button class="pc">مسح</button></div>`; closeBtn(P);
      const svg = P.querySelector('svg'); svg.addEventListener('pointerdown', e => e.stopPropagation());
      svg.addEventListener('click', e => { const r = svg.getBoundingClientRect(), f = S / r.width; const x = Math.round(((e.clientX - r.left) * f - S / 2) / u), y = Math.round((S / 2 - (e.clientY - r.top) * f) / u); if (Math.abs(x) <= R && Math.abs(y) <= R) { pts.push([x, y]); draw(); } });
      const pc = P.querySelector('.pc'); pc.addEventListener('pointerdown', e => e.stopPropagation()); pc.onclick = () => { pts = []; draw(); }; };
    draw(); const c = center(); const o = off(); place(P, Math.max(10, c.x - 330 + o), Math.max(10, c.y - 170 + o)); draggable(P, { skip: 'button,svg' });
  }
  /* ── خطُّ الأعداد: المسْ لتضعَ نقطةً وتقرأَ قيمتَها ── */
  function nline() {
    const N = el('div', 'labNline', ''); const W = Math.min(520, innerWidth - 30), a = -10, b = 10, ux = (W - 30) / (b - a); let dots = [];
    const X = v => 15 + (v - a) * ux;
    const draw = () => { let t = ''; for (let i = a; i <= b; i++) t += `<line x1="${X(i)}" y1="22" x2="${X(i)}" y2="${i % 5 ? 32 : 38}" stroke="#223"/>` + (i % 2 === 0 ? `<text x="${X(i)}" y="54" font-size="11" text-anchor="middle" fill="#234">${AR(i < 0 ? '−' + -i : i)}</text>` : '');
      N.innerHTML = `<svg width="${W}" height="70" viewBox="0 0 ${W} 70"><rect width="${W}" height="70" rx="8" fill="#fbfdfb" stroke="#7a8f84"/><line x1="10" y1="30" x2="${W - 10}" y2="30" stroke="#223" stroke-width="2"/>${t}${dots.map(d => `<circle cx="${X(d)}" cy="30" r="6" fill="#c0561a"/><text x="${X(d)}" y="14" font-size="11" text-anchor="middle" fill="#222">${AR(d < 0 ? '−' + -d : d)}</text>`).join('')}</svg><div class="pi">المسْ خطَّ الأعدادِ لتضعَ نقطة <button class="pc">مسح</button></div>`; closeBtn(N);
      const svg = N.querySelector('svg'); svg.addEventListener('pointerdown', e => e.stopPropagation());
      svg.addEventListener('click', e => { const r = svg.getBoundingClientRect(), f = W / r.width; const v = Math.round(((e.clientX - r.left) * f - 15) / ux + a); if (v >= a && v <= b) { dots.includes(v) ? dots = dots.filter(d => d !== v) : dots.push(v); draw(); } });
      const pc = N.querySelector('.pc'); pc.addEventListener('pointerdown', e => e.stopPropagation()); pc.onclick = () => { dots = []; draw(); }; };
    draw(); const c = center(); const o = off(); place(N, Math.max(10, c.x - W / 2 + o), c.y + 120 + o); draggable(N, { skip: 'button,svg' });
  }
  const st = document.createElement('style'); st.textContent = '.labCalc,.labPlane,.labNline{background:#fffdf6;border:1px solid #9aa89f;border-radius:14px;padding:8px;box-shadow:0 8px 24px #0004;direction:rtl}.labCalc{width:240px}.labCalc .cd{background:#223;color:#e8f3ea;border-radius:8px;padding:8px 10px;font:700 22px Tajawal,sans-serif;text-align:left;direction:ltr;min-height:40px;overflow:hidden}.labCalc .cg{display:grid;grid-template-columns:repeat(4,1fr);gap:5px;margin-top:6px}.labCalc .cg button{height:44px;border:0;border-radius:10px;background:#e8efe9;font:800 18px Tajawal,sans-serif}.labPlane .pi,.labNline .pi{font:600 13px Tajawal,sans-serif;color:#234;padding:4px 2px;display:flex;gap:8px;align-items:center;justify-content:space-between}.labPlane .pc,.labNline .pc{border:0;border-radius:8px;background:#e8efe9;min-height:36px;min-width:44px;font:700 13px Tajawal,sans-serif}'; document.head.appendChild(st);
  const updDienes = () => {}; let spawn = 0; const off = () => (spawn++ % 5) * 30;
  return { open: () => setOpen(true) };
}
