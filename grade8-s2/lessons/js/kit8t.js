// الأنشطةُ التفاعليّة للصفّ الثاني المتوسّط: خطُّ الأعداد، مستكشفُ فيثاغورس، المستوى الإحداثيّ، الصيغةُ العلميّة، التشابه، النسبةُ المئويّة، التحويلاتُ الهندسيّة، الزوايا
import { AR } from './mathkit.js';
import { gcd, frs } from './algebra.js';

const NS = 'http://www.w3.org/2000/svg';
const h = (tag, a = {}, kids = []) => { const e = document.createElementNS(NS, tag); for (const k in a) e.setAttribute(k, a[k]); [].concat(kids).forEach(c => c != null && e.append(c.nodeType ? c : document.createTextNode(c))); return e; };
const txt = (x, y, s, a = {}) => h('text', { x, y, 'text-anchor': 'middle', 'font-family': 'Tajawal,sans-serif', 'font-weight': 700, 'font-size': 14, fill: '#1d2a3a', ...a }, s);
const div = (cls, html) => { const d = document.createElement('div'); if (cls) d.className = cls; if (html != null) d.innerHTML = html; return d; };
const slider = (label, min, max, step, val, on) => { const w = div('row'); const id = 's' + Math.random().toString(36).slice(2, 8); w.innerHTML = `<label for="${id}">${label}: <b></b></label><input id="${id}" type="range" min="${min}" max="${max}" step="${step}" value="${val}" aria-label="${label}">`; const inp = w.querySelector('input'), b = w.querySelector('b'); const upd = () => { b.textContent = AR(inp.value); on(+inp.value); }; inp.addEventListener('input', upd); return { w, inp, set: v => { inp.value = v; upd(); }, upd }; };
const fmtN = v => AR(String(Math.round(v * 1000) / 1000)).replace(',', '٫');
const LT = s => `<bdi dir="ltr" class="lt">${s}</bdi>`;
const ptr = (svg, e) => { const p = svg.createSVGPoint(); p.x = e.clientX; p.y = e.clientY; return p.matrixTransform(svg.getScreenCTM().inverse()); };
const dragOn = (svg, onDown, onMove) => { let on = false; svg.addEventListener('pointerdown', e => { const p = ptr(svg, e); if (onDown(p) === false) return; on = true; svg.setPointerCapture(e.pointerId); e.preventDefault(); }); svg.addEventListener('pointermove', e => { if (on) onMove(ptr(svg, e)); }); const end = () => { on = false; }; svg.addEventListener('pointerup', end); svg.addEventListener('pointercancel', end); };

/* ═══ 1) خطُّ الأعداد: عددٌ نسبيٌّ أو حقيقيّ يُسحبُ عليه ═══ */
// o: { min, max, den: [2,3,4,...], marks: [[قيمة, نصّ]], real: false, start }
export function numLineTool(el, o = {}) {
  const min = o.min ?? -4, max = o.max ?? 4, W = 1000, pad = 40, px = v => pad + (v - min) / (max - min) * (W - 2 * pad);
  let den = (o.den || [1, 2, 3, 4, 5, 8, 10])[0], v = o.start ?? 0;
  const box = div('mtool'); const svg = h('svg', { viewBox: `0 0 ${W} 150`, role: 'img', 'aria-label': 'خطُّ أعدادٍ تفاعليّ: اسحبِ النقطةَ' });
  const info = div('ro'); const dens = div('row c');
  (o.den || [1, 2, 3, 4, 5, 8, 10]).forEach(d => { const b = document.createElement('button'); b.className = 'btn s sm'; b.textContent = d === 1 ? 'أعدادٌ صحيحة' : 'أجزاءٌ بالمقام ' + AR(d); b.onclick = () => { den = d; v = snap(v); draw(); }; dens.append(b); });
  if (o.free) { const b = document.createElement('button'); b.className = 'btn s sm'; b.textContent = 'حرّ'; b.onclick = () => { den = 0; draw(); }; dens.append(b); }
  const snap = x => den ? Math.round(x * den) / den : x; v = snap(v);
  function draw() {
    svg.replaceChildren(); svg.append(h('line', { x1: pad - 20, y1: 80, x2: W - pad + 20, y2: 80, stroke: '#1f4e79', 'stroke-width': 4, 'stroke-linecap': 'round' }));
    for (let i = Math.ceil(min); i <= max; i++) { svg.append(h('line', { x1: px(i), y1: 66, x2: px(i), y2: 94, stroke: '#1f4e79', 'stroke-width': 3 }), txt(px(i), 122, AR(i === 0 ? 0 : i < 0 ? '−' + -i : i), { 'font-size': 20 })); if (den > 1 && i < max) for (let k = 1; k < den; k++) svg.append(h('line', { x1: px(i + k / den), y1: 72, x2: px(i + k / den), y2: 88, stroke: '#7d9cbd', 'stroke-width': 2 })); }
    (o.marks || []).forEach(([m, t]) => { svg.append(h('circle', { cx: px(m), cy: 80, r: 7, fill: '#a2492f' }), txt(px(m), 52, t, { fill: '#a2492f', 'font-size': 16 })); });
    svg.append(h('circle', { cx: px(v), cy: 80, r: 15, fill: '#d08a1c', stroke: '#fff', 'stroke-width': 3, tabindex: 0, role: 'slider', 'aria-label': 'النقطةُ المتحرّكة' }));
    const f = den > 1 ? Math.round(v * den) : null; let t = `القيمةُ: <b>${fmtN(v)}</b>`; if (f !== null && f !== 0) { const g = gcd(f, den); t += ` &nbsp;=&nbsp; ${frs(f / g, den / g)}`; if (Math.abs(f / g) > den / g) { const w = Math.floor(Math.abs(f / g) / (den / g)); t += ` &nbsp;=&nbsp; ${f < 0 ? '−' : ''}${AR(w)} ${AR(Math.abs(f / g) % (den / g))}/${AR(den / g)}`; } }
    if (o.real) t += ` &nbsp; (مربّعُها = ${fmtN(v * v)})`; info.innerHTML = t;
  }
  dragOn(svg, p => { if (Math.abs(p.y - 80) > 60) return false; v = Math.max(min, Math.min(max, snap(min + (p.x - pad) / (W - 2 * pad) * (max - min)))); draw(); }, p => { v = Math.max(min, Math.min(max, snap(min + (p.x - pad) / (W - 2 * pad) * (max - min)))); draw(); });
  const sl = slider('القيمة', min, max, den ? 1 / (den * 10) : .01, v, x => { v = snap(x); draw(); }); sl.inp.step = o.free ? .01 : 1 / 120; sl.w.style.display = 'none';
  box.append(svg, info, dens); el.append(box); draw();
  // لوحةُ المفاتيح: السهمان
  svg.addEventListener('keydown', e => { const s = den ? 1 / den : .01; if (e.key === 'ArrowLeft') { v = Math.max(min, v - s); draw(); } if (e.key === 'ArrowRight') { v = Math.min(max, v + s); draw(); } });
  svg.tabIndex = 0;
}

/* ═══ 2) مستكشفُ فيثاغورس ═══ */
export function pythTool(el, o = {}) {
  const u = 14, P = { x: 170, y: 300 }; let a = o.a || 3, b = o.b || 4;
  const box = div('mtool'); const svg = h('svg', { viewBox: '0 0 520 460', role: 'img', 'aria-label': 'مثلثٌ قائمُ الزاوية ومربّعاتٌ على أضلاعه' }); const info = div('ro');
  const sa = slider('طولُ الضلعِ القائمِ الأفقيّ (أ)', 1, 10, 1, a, v => { a = v; draw(); }), sb = slider('طولُ الضلعِ القائمِ الرأسيّ (ب)', 1, 10, 1, b, v => { b = v; draw(); });
  function draw() {
    svg.replaceChildren(); const A = { x: P.x + u * a, y: P.y }, B = { x: P.x, y: P.y - u * b }, n = { x: u * b, y: -u * a };
    const poly = (pts, fill) => h('polygon', { points: pts.map(p => p.x + ',' + p.y).join(' '), fill, stroke: '#1f4e79', 'stroke-width': 2, 'fill-opacity': .55 });
    svg.append(poly([P, A, { x: A.x, y: A.y + u * a }, { x: P.x, y: P.y + u * a }], '#7fb2e5'), poly([P, B, { x: B.x - u * b, y: B.y }, { x: P.x - u * b, y: P.y }], '#8fd0a9'), poly([A, B, { x: B.x + n.x, y: B.y + n.y }, { x: A.x + n.x, y: A.y + n.y }], '#f2c46d'));
    svg.append(h('polygon', { points: `${P.x},${P.y} ${A.x},${A.y} ${B.x},${B.y}`, fill: '#fff', 'fill-opacity': .85, stroke: '#163a5c', 'stroke-width': 3 }), h('path', { d: `M${P.x + 12},${P.y} v-12 h-12`, fill: 'none', stroke: '#163a5c', 'stroke-width': 2, transform: `translate(0,0)` }));
    svg.append(txt(P.x + u * a / 2, P.y + u * a / 2 + 5, 'أ² = ' + AR(a * a), { 'font-size': 20 }), txt(P.x - u * b / 2, P.y - u * b / 2 + 5, 'ب² = ' + AR(b * b), { 'font-size': 20 }));
    const cx = (A.x + B.x) / 2 + n.x / 2, cy = (A.y + B.y) / 2 + n.y / 2; svg.append(txt(cx, cy + 5, 'جـ² = ' + AR(a * a + b * b), { 'font-size': 20 }));
    svg.append(h('circle', { cx: A.x, cy: A.y, r: 11, fill: '#d08a1c', stroke: '#fff', 'stroke-width': 3 }), h('circle', { cx: B.x, cy: B.y, r: 11, fill: '#d08a1c', stroke: '#fff', 'stroke-width': 3 }));
    const c = Math.sqrt(a * a + b * b), isInt = Number.isInteger(c);
    info.innerHTML = `${LT(`${AR(a * a)} + ${AR(b * b)} = ${AR(a * a + b * b)}`)} &nbsp;⟸&nbsp; جـ = ${LT('√' + AR(a * a + b * b))} ${isInt ? '= ' + LT('<b>' + AR(c) + '</b>') + ' (ثلاثيّةُ فيثاغورس)' : '≈ ' + LT('<b>' + fmtN(Math.round(c * 100) / 100) + '</b>')}`;
  }
  dragOn(svg, p => { const A = { x: P.x + u * a, y: P.y }, B = { x: P.x, y: P.y - u * b }; const dA = Math.hypot(p.x - A.x, p.y - A.y), dB = Math.hypot(p.x - B.x, p.y - B.y); if (Math.min(dA, dB) > 34) return false; svg._w = dA < dB ? 'a' : 'b'; mv(p); }, mv);
  function mv(p) { if (svg._w === 'a') { a = Math.max(1, Math.min(10, Math.round((p.x - P.x) / u))); sa.set(a); } else { b = Math.max(1, Math.min(10, Math.round((P.y - p.y) / u))); sb.set(b); } }
  box.append(svg, info, sa.w, sb.w); el.append(box); sa.upd(); sb.upd();
}

/* ═══ 3) المستوى الإحداثيّ: المسافةُ بينَ نقطتين ═══ */
export function coordTool(el, o = {}) {
  const R = o.r || 8, S = 30, W = (2 * R + 2) * S, ox = W / 2, oy = W / 2; let A = o.A || [-3, -2], B = o.B || [3, 2];
  const box = div('mtool'); const svg = h('svg', { viewBox: `0 0 ${W} ${W}`, role: 'img', 'aria-label': 'مستوى إحداثيّ: اسحبِ النقطتين' }); const info = div('ro');
  const X = x => ox + x * S, Y = y => oy - y * S;
  function draw() {
    svg.replaceChildren();
    for (let i = -R; i <= R; i++) { svg.append(h('line', { x1: X(i), y1: Y(-R), x2: X(i), y2: Y(R), stroke: i ? '#d5deea' : '#1f4e79', 'stroke-width': i ? 1 : 2.5 }), h('line', { x1: X(-R), y1: Y(i), x2: X(R), y2: Y(i), stroke: i ? '#d5deea' : '#1f4e79', 'stroke-width': i ? 1 : 2.5 })); if (i && i % 2 === 0) svg.append(txt(X(i), Y(0) + 15, AR(i < 0 ? '−' + -i : i), { 'font-size': 19, fill: '#5a6a7a' }), txt(X(0) - 12, Y(i) + 4, AR(i < 0 ? '−' + -i : i), { 'font-size': 19, fill: '#5a6a7a' })); }
    svg.append(h('polyline', { points: `${X(A[0])},${Y(A[1])} ${X(B[0])},${Y(A[1])} ${X(B[0])},${Y(B[1])}`, fill: 'none', stroke: '#a2492f', 'stroke-width': 3, 'stroke-dasharray': '7 5' }), h('line', { x1: X(A[0]), y1: Y(A[1]), x2: X(B[0]), y2: Y(B[1]), stroke: '#1f4e79', 'stroke-width': 4 }));
    [[A, 'أ'], [B, 'ب']].forEach(([p, l]) => svg.append(h('circle', { cx: X(p[0]), cy: Y(p[1]), r: 12, fill: '#d08a1c', stroke: '#fff', 'stroke-width': 3 }), txt(X(p[0]) + 18, Y(p[1]) - 12, `${l}(${AR(p[0])}، ${AR(p[1])})`, { 'font-size': 20 })));
    const dx = Math.abs(B[0] - A[0]), dy = Math.abs(B[1] - A[1]), s = dx * dx + dy * dy, d = Math.sqrt(s);
    info.innerHTML = `الفرقُ الأفقيّ = ${LT(AR(dx))} ، الفرقُ الرأسيّ = ${LT(AR(dy))}<br>المسافةُ = ${LT(`√(${AR(dx)}² + ${AR(dy)}²)`)} = ${LT('√' + AR(s))} ${Number.isInteger(d) ? '= ' + LT('<b>' + AR(d) + '</b>') : '≈ ' + LT('<b>' + fmtN(Math.round(d * 100) / 100) + '</b>')}`;
  }
  let w = null; const grid = p => [Math.max(-R, Math.min(R, Math.round((p.x - ox) / S))), Math.max(-R, Math.min(R, Math.round((oy - p.y) / S)))];
  dragOn(svg, p => { const g = grid(p); const da = Math.hypot(g[0] - A[0], g[1] - A[1]), db = Math.hypot(g[0] - B[0], g[1] - B[1]); w = da <= db ? 'A' : 'B'; if (w === 'A') A = g; else B = g; draw(); }, p => { const g = grid(p); if (w === 'A') A = g; else B = g; draw(); });
  box.append(svg, info); el.append(box); draw();
}

/* ═══ 4) الصيغةُ العلميّة ═══ */
export function sciTool(el) {
  let m = 3.5, e = 4; const box = div('mtool'); const out = div('ro'); out.style.fontSize = '1.2em';
  const sm = slider('العددُ بينَ 1 و 10', 1, 9.9, .1, m, v => { m = v; draw(); }), se = slider('الأسّ', -8, 12, 1, e, v => { e = v; draw(); });
  function draw() {
    const digits = String(Math.round(m * 10)); const val = Math.round(m * 10) * Math.pow(10, e - 1); let s;
    if (e >= 1) { const n = (BigInt(Math.round(m * 10)) * 10n ** BigInt(Math.max(e - 1, 0))).toString(); s = n.replace(/\B(?=(\d{3})+(?!\d))/g, ' '); if (e === 0) s = String(m); }
    if (e === 0) s = String(m); else if (e < 0) s = '0.' + '0'.repeat(-e - 1) + digits.replace(/0+$/, '');
    out.innerHTML = `<div dir="ltr" style="font-size:1.5em"><b>${fmtN(m)}</b> × 10<sup>${AR(e)}</sup></div><div dir="ltr">= ${AR(s)}</div><div class="meta" style="direction:rtl">${e > 0 ? `نحرّكُ الفاصلةَ ${AR(e)} ${e === 1 ? 'منزلةً' : 'منازلَ'} إلى اليمين` : e < 0 ? `نحرّكُ الفاصلةَ ${AR(-e)} ${-e === 1 ? 'منزلةً' : 'منازلَ'} إلى اليسار` : 'لا تتحرّكُ الفاصلة'}</div>`;
  }
  box.append(out, sm.w, se.w); el.append(box); sm.upd(); se.upd();
}

/* ═══ 5) التشابه والتكبير: معاملُ القياس ═══ */
export function scaleTool(el, o = {}) {
  const base = o.sides || [3, 4, 5]; let k = o.k ?? 2; const box = div('mtool'); const svg = h('svg', { viewBox: '0 0 560 300', role: 'img', 'aria-label': 'مثلثٌ ونسخةٌ مكبّرةٌ أو مصغّرةٌ منه' }); const info = div('ro');
  const sk = slider('معاملُ القياس', .5, 3, .5, k, v => { k = v; draw(); });
  const tri = (ox, oy, s, fill, lab) => { const [a, b, c] = base.map(x => x * s); const hgt = a * b / c; const t = Math.sqrt(a * a - hgt * hgt); const pts = [[0, 0], [c, 0], [t, -hgt]]; svg.append(h('polygon', { points: pts.map(p => `${ox + p[0]},${oy + p[1]}`).join(' '), fill, 'fill-opacity': .55, stroke: '#163a5c', 'stroke-width': 2.5 }), txt(ox + c / 2, oy + 20, lab, { 'font-size': 15 })); };
  function draw() { svg.replaceChildren(); const u = 22; tri(20, 140, u / 1.4 * 1.0, '#7fb2e5', 'الأصل: ' + base.map(AR).join(' ، ')); tri(230, 270, u / 1.4 * k, '#f2c46d', 'الصورة: ' + base.map(x => fmtN(x * k)).join(' ، '));
    info.innerHTML = `نسبةُ التشابه = ${fmtN(k)} ← كلُّ ضلعٍ في الصورةِ = ${fmtN(k)} × الضلعِ المقابلِ له<br>النسبةُ بينَ المحيطين = ${fmtN(k)} ، والنسبةُ بينَ المساحتين = ${fmtN(k * k)}`; }
  box.append(svg, info, sk.w); el.append(box); sk.upd();
}

/* ═══ 6) النسبةُ المئويّة ═══ */
export function percentTool(el, o = {}) {
  let B = 80, p = 25; const box = div('mtool'); const svg = h('svg', { viewBox: '0 0 600 120', role: 'img', 'aria-label': 'شريطُ النسبةِ المئويّة' }); const info = div('ro');
  const sB = slider('العددُ الكلّيّ', 10, 500, 10, B, v => { B = v; draw(); }), sp = slider('النسبةُ المئويّة ٪', 0, 200, 5, p, v => { p = v; draw(); });
  function draw() { svg.replaceChildren(); const W = 520, x0 = 40, fw = Math.min(p, 100) / 100 * W; svg.append(h('rect', { x: x0, y: 30, width: W, height: 44, fill: '#eaf1f8', stroke: '#1f4e79', 'stroke-width': 2, rx: 6 }), h('rect', { x: x0, y: 30, width: fw, height: 44, fill: '#3a78a8', rx: 6 })); for (let i = 0; i <= 10; i++) { svg.append(h('line', { x1: x0 + i * W / 10, y1: 74, x2: x0 + i * W / 10, y2: 84, stroke: '#1f4e79' })); if (i % 2 === 0) svg.append(txt(x0 + i * W / 10, 108, AR(i * 10) + '٪', { 'font-size': 21 })); }
    if (p > 100) svg.append(txt(300, 22, 'أكثرُ من الكلّ (' + AR(p) + '٪)', { fill: '#a2492f', 'font-size': 21 }));
    info.innerHTML = `${AR(p)}٪ من ${AR(B)} = ${AR(p)}/100 × ${AR(B)} = <b>${fmtN(p * B / 100)}</b>`; }
  box.append(svg, info, sB.w, sp.w); el.append(box); sB.upd(); sp.upd();
}

/* ═══ 7) التحويلاتُ الهندسيّة على مستوى إحداثيّ: انعكاس ، انسحاب ، دوران ═══ */
export function transTool(el, o = {}) {
  const R = 7, S = 30, W = (2 * R + 2) * S, ox = W / 2, oy = W / 2; const mode = o.mode || 'reflect';
  let tri = o.tri || [[1, 1], [4, 1], [1, 3]]; let ax = 'y', dx = 0, dy = 0, rot = 90;
  const box = div('mtool'); const svg = h('svg', { viewBox: `0 0 ${W} ${W}`, role: 'img', 'aria-label': 'مثلثٌ وصورتُه بعدَ التحويل' }); const info = div('ro');
  const X = x => ox + x * S, Y = y => oy - y * S;
  const ctrl = div('row c');
  if (mode === 'reflect') { [['y', 'محورُ الصادات'], ['x', 'محورُ السينات'], ['d', 'المستقيم ص = س']].forEach(([k, t]) => { const b = document.createElement('button'); b.className = 'btn s sm'; b.textContent = 'الانعكاسُ حولَ ' + t; b.onclick = () => { ax = k; draw(); }; ctrl.append(b); }); }
  if (mode === 'rotate') { [90, 180, 270].forEach(k => { const b = document.createElement('button'); b.className = 'btn s sm'; b.textContent = 'دورانٌ ' + AR(k) + '° (عكسَ عقاربِ الساعة)'; b.onclick = () => { rot = k; draw(); }; ctrl.append(b); }); }
  const sdx = mode === 'translate' ? slider('الحركةُ الأفقيّة', -6, 6, 1, 3, v => { dx = v; draw(); }) : null, sdy = mode === 'translate' ? slider('الحركةُ الرأسيّة', -6, 6, 1, -2, v => { dy = v; draw(); }) : null;
  if (sdx) { dx = 3; dy = -2; }
  const img = p => mode === 'reflect' ? (ax === 'y' ? [-p[0], p[1]] : ax === 'x' ? [p[0], -p[1]] : [p[1], p[0]]) : mode === 'translate' ? [p[0] + dx, p[1] + dy] : rot === 90 ? [-p[1], p[0]] : rot === 180 ? [-p[0], -p[1]] : [p[1], -p[0]];
  function draw() {
    svg.replaceChildren();
    for (let i = -R; i <= R; i++) svg.append(h('line', { x1: X(i), y1: Y(-R), x2: X(i), y2: Y(R), stroke: i ? '#d5deea' : '#1f4e79', 'stroke-width': i ? 1 : 2.5 }), h('line', { x1: X(-R), y1: Y(i), x2: X(R), y2: Y(i), stroke: i ? '#d5deea' : '#1f4e79', 'stroke-width': i ? 1 : 2.5 }));
    if (mode === 'reflect' && ax === 'd') svg.append(h('line', { x1: X(-R), y1: Y(-R), x2: X(R), y2: Y(R), stroke: '#a2492f', 'stroke-width': 2.5, 'stroke-dasharray': '8 5' }));
    const T2 = tri.map(img); const poly = (pts, fill) => h('polygon', { points: pts.map(p => `${X(p[0])},${Y(p[1])}`).join(' '), fill, 'fill-opacity': .55, stroke: '#163a5c', 'stroke-width': 2.5 });
    svg.append(poly(tri, '#7fb2e5'), poly(T2, '#f2c46d'));
    tri.forEach((p, i) => svg.append(txt(X(p[0]) - 12, Y(p[1]) + 5, 'أبج'[i], { 'font-size': 14 }))); T2.forEach((p, i) => svg.append(txt(X(p[0]) + 14, Y(p[1]) + 5, 'أبج'[i] + '′', { 'font-size': 14, fill: '#a2492f' })));
    info.innerHTML = tri.map((p, i) => `${'أبج'[i]}(${AR(p[0])}, ${AR(p[1])}) ← ${'أبج'[i]}′(${AR(T2[i][0])}, ${AR(T2[i][1])})`).join(' &nbsp;|&nbsp; ');
  }
  // سحبُ رؤوسِ المثلثِ الأصليّ
  let w = -1; dragOn(svg, p => { const g = [Math.round((p.x - ox) / S), Math.round((oy - p.y) / S)]; let best = 1e9; tri.forEach((q, i) => { const d = Math.hypot(q[0] - g[0], q[1] - g[1]); if (d < best) { best = d; w = i; } }); if (best > 1.6) return false; tri[w] = g.map(v => Math.max(-R, Math.min(R, v))); draw(); }, p => { tri[w] = [Math.round((p.x - ox) / S), Math.round((oy - p.y) / S)].map(v => Math.max(-R, Math.min(R, v))); draw(); });
  box.append(svg, info, ctrl); if (sdx) box.append(sdx.w, sdy.w); el.append(box); draw(); if (sdx) { sdx.upd(); sdy.upd(); }
}

/* ═══ 8) الزوايا: مستقيمان متوازيان وقاطع ═══ */
export function angleTool(el, o = {}) {
  let t = o.t || 65, rel = 'corr'; const box = div('mtool'); const svg = h('svg', { viewBox: '0 0 520 320', role: 'img', 'aria-label': 'مستقيمان متوازيان وقاطعٌ لهما' }); const info = div('ro');
  const RELS = { corr: ['متناظرتان', [[0, 0], [1, 1]], 'متساويتان'], alt: ['متبادلتان داخليًّا', [[3, 1], [2, 0]], 'متساويتان'], co: ['متحالفتان (داخليتان في جهةٍ واحدة)', [[3, 0], [2, 1]], 'مجموعُهما 180°'], vert: ['متقابلتان بالرأس', [[0, 2]], 'متساويتان'] };
  const bar = div('row c'); Object.entries(RELS).forEach(([k, v]) => { const b = document.createElement('button'); b.className = 'btn s sm'; b.textContent = v[0]; b.onclick = () => { rel = k; draw(); }; bar.append(b); });
  const st = slider('قياسُ الزاويةِ الحادّة', 20, 160, 5, t, v => { t = v; draw(); });
  function draw() {
    svg.replaceChildren(); const y1 = 100, y2 = 220, r = t * Math.PI / 180; const T = { x: 260, y: y1 }, B = { x: 260 - 120 / Math.tan(r), y: y2 };
    svg.append(h('line', { x1: 20, y1, x2: 500, y2: y1, stroke: '#1f4e79', 'stroke-width': 4 }), h('line', { x1: 20, y1: y2, x2: 500, y2: y2, stroke: '#1f4e79', 'stroke-width': 4 }));
    const dir = { x: Math.cos(r), y: -Math.sin(r) }; svg.append(h('line', { x1: T.x + dir.x * 85, y1: T.y + dir.y * 85, x2: B.x - dir.x * 85, y2: B.y - dir.y * 85, stroke: '#a2492f', 'stroke-width': 4 }));
    const ang = [[0, r], [r, Math.PI], [Math.PI, Math.PI + r], [Math.PI + r, 2 * Math.PI]]; const sel = RELS[rel][1].flat(); const pairs = RELS[rel][1];
    const arc = (c, k, on, tag) => { const [a0, a1] = ang[k], rr = on ? 30 : 20; const p0 = [c.x + rr * Math.cos(a0), c.y - rr * Math.sin(a0)], p1 = [c.x + rr * Math.cos(a1), c.y - rr * Math.sin(a1)]; const m = (a0 + a1) / 2, deg = Math.round((a1 - a0) * 180 / Math.PI); svg.append(h('path', { d: `M${p0[0]},${p0[1]} A${rr},${rr} 0 ${a1 - a0 > Math.PI ? 1 : 0} 0 ${p1[0]},${p1[1]}`, fill: 'none', stroke: on ? '#d08a1c' : '#9bb3cc', 'stroke-width': on ? 5 : 2 }), txt(c.x + (rr + 18) * Math.cos(m), c.y - (rr + 18) * Math.sin(m) + 5, AR(deg) + '°', { 'font-size': on ? 16 : 12, fill: on ? '#a2492f' : '#5a6a7a' })); };
    const V = rel === 'vert', onT = V ? new Set([0, 2]) : new Set(pairs.map(p => p[0])), onB = V ? new Set() : new Set(pairs.map(p => p[1]));
    for (let k = 0; k < 4; k++) { arc(T, k, onT.has(k)); arc(B, k, onB.has(k)); }
    const d0 = Math.round((ang[pairs[0][0]][1] - ang[pairs[0][0]][0]) * 180 / Math.PI), d1 = Math.round((ang[pairs[0][1]][1] - ang[pairs[0][1]][0]) * 180 / Math.PI);
    info.innerHTML = `الزاويتان ${RELS[rel][0]}: ${AR(d0)}° و ${AR(d1)}° ← ${RELS[rel][2]}`;
  }
  box.append(svg, info, bar, st.w); el.append(box); st.upd();
}
