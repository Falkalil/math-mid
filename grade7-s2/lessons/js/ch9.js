// الفصلُ التاسع: القياس — الأشكالُ ثنائيّةُ الأبعادِ وثلاثيّةُ الأبعاد (ص ١٤٨–٢٠٠) — المحتوى من الكتاب؛ كلُّ إجابةٍ تُحسبُ بالكود؛ ما ليس في الكتاب يُوسمُ «إثراء»
import { AR, fmt, rnd, pick, shuf, toW, parseNum, ansInput } from './mathkit.js';
import { $, $$, tbl, num, lst, mcq, ch, open, fld, fnq, frq } from './engine.js';
import { KB, A, T2, r6, W, cfu, FOUR, fixNegs, fr } from './kit7.js';

const units = {}; const G = {}; const GN = {};

/* ───────── أدواتٌ حسابيّةٌ مشتركة ───────── */
const rd = (x, d = 1) => { const f = 10 ** d; return Math.round((x + (x >= 0 ? 1 : -1) * 1e-9) * f) / f; };   // تقريبٌ إلى d منزلةٍ عشريّة
const NUM = v => A(r6(v));
const meta = (P, m) => { P._m = m; return P; };
const PV = { '3.14': 3.14, '22/7': 22 / 7, 'calc': Math.PI };
const PN = { '3.14': '٣٫١٤', '22/7': '٢٢/٧', 'calc': 'ط (مفتاحُ الحاسبة)' };
const U2 = u => u + '²', U3 = u => u + '³';
const TEN = 'قرّبْ إلى أقربِ عُشر';
const t = n => AR(String(n));
/* إجابةٌ عدديّةٌ تقبلُ أكثرَ من قيمةٍ (لاختلافِ قيمةِ ط المعتمدة: ٣٫١٤ أو ٢٢/٧ أو مفتاحِ الحاسبة) */
const numA = (tag, text, vals, o = {}) => { vals = vals.filter((v, i, a) => a.findIndex(w => Math.abs(w - v) < 1e-9) === i);
  if (vals.length === 1) return num(tag, text, vals[0], o);
  return fnq(tag, text, raw => { raw = String(raw || '').trim(); const v = parseNum(raw); if (!raw || isNaN(v) || /[\/^×÷+]/.test(raw.replace(/^-/, ''))) return { empty: true, msg: 'اكتبِ الناتجَ عددًا واحدًا.' };
    return vals.some(w => Math.abs(v - w) < 1e-6 * Math.max(1, Math.abs(w))) ? { ok: true } : { ok: false, msg: o.msg || 'راجِعِ الصيغةَ وقيمةَ ط والتقريب.' }; },
    NUM(vals[0]) + (o.unit ? ' ' + o.unit : '') + ` (أو ${vals.slice(1).map(NUM).join(' أو ')} بحسبِ قيمةِ ط المستعملة)`, o); };
const star = (P, v) => P;
const sup2 = '²';

/* ───────── مسائلُ مساحاتٍ وحجومٍ (كلُّها تُحسَبُ بالكودِ وتخزّنُ نموذجَها العدديّ في _m) ───────── */
const triV = (b, h) => b * h / 2, trapV = (a, b, h) => (a + b) * h / 2;
function triQ(tag, b, h, o = {}) { const d = o.d ?? 1, raw = triV(b, h), v = rd(raw, d), u = o.u || 'سم';
  return meta(num(tag, o.text || `احسبْ مساحةَ المثلثِ الذي طولُ قاعدتِه ${NUM(b)} ${u} وارتفاعُه ${NUM(h)} ${u}. (${d ? TEN : 'قرّبْ إلى أقربِ عددٍ كلّيّ'})`, v, { unit: U2(u), p: o.p, html: o.html, skill: o.skill || 'tri', sol: o.sol || [`م = ½ ق ع`, `= ½ × ${NUM(b)} × ${NUM(h)} = ${NUM(raw)}`, `المساحةُ ${r6(raw) !== v ? '≈ ' : '= '}${NUM(v)} ${U2(u)}`] }), { k: 'tri', b, h, d }); }
function trapQ(tag, a, b, h, o = {}) { const d = o.d ?? 1, raw = trapV(a, b, h), v = rd(raw, d), u = o.u || 'سم';
  return meta(num(tag, o.text || `احسبْ مساحةَ شبهِ المنحرفِ الذي قاعدتاه ${NUM(a)} ${u} و${NUM(b)} ${u} وارتفاعُه ${NUM(h)} ${u}. (${TEN})`, v, { unit: U2(u), p: o.p, html: o.html, skill: o.skill || 'trap', sol: o.sol || [`م = ½ ع (ق₁ + ق₂)`, `= ½ × ${NUM(h)} × (${NUM(a)} + ${NUM(b)}) = ½ × ${NUM(h)} × ${NUM(r6(a + b))} = ${NUM(raw)}`, `المساحةُ ${r6(raw) !== v ? '≈ ' : '= '}${NUM(v)} ${U2(u)}`] }), { k: 'trap', a, b, h, d }); }
/* محيطُ الدائرة: x نصفُ القطر (r) أو القطر (isD) ؛ o.pi لحصرِ القيمة، وإلا قُبلتْ ٣٫١٤ و٢٢/٧ */
const use227 = x2 => Math.abs(x2 / 3.5 - Math.round(x2 / 3.5)) < 1e-9;
function circC(tag, x, isD, o = {}) { const d = o.d ?? 1, dm = isD ? x : 2 * x, r = dm / 2, u = o.u || 'سم';
  const ps = o.pi ? [o.pi] : (use227(dm) ? ['22/7', '3.14'] : ['3.14', '22/7']), vals = ps.map(p => rd(PV[p] * dm, d)), p0 = ps[0];
  const sol = o.sol || [isD ? `نق = ${NUM(x)} ÷ ٢ = ${NUM(r)}` : `القطر = ٢ × ${NUM(x)} = ${NUM(dm)}`, `مح = ط ق ≈ ${PN[p0]} × ${NUM(dm)} = ${NUM(PV[p0] * dm)}`, `المحيطُ ≈ ${NUM(vals[0])} ${u}`];
  return meta(numA(tag, o.text || `احسبْ محيطَ الدائرةِ التي ${isD ? 'قطرُها' : 'نصفُ قطرِها'} ${NUM(x)} ${u}. (ط ≈ ${o.pi ? PN[o.pi] : '٣٫١٤ أو ٢٢/٧'}، ${TEN})`, vals, { unit: u, p: o.p, html: o.html, skill: o.skill || 'circC', sol }), { k: 'circC', dm, ps, d }); }
/* مساحةُ الدائرة (أو جزءٌ منها بكسرٍ f = [بسط، مقام]) ؛ الافتراضيّ: ط الحاسبة أو ٣٫١٤ أو ٢٢/٧ */
function circA(tag, x, isD, o = {}) { const d = o.d ?? 1, r = isD ? x / 2 : x, u = o.u || 'سم', f = o.f || [1, 1];
  const ps = o.pi ? [o.pi] : (use227(2 * r) ? ['22/7', '3.14', 'calc'] : ['calc', '3.14', '22/7']), vals = ps.map(p => rd(PV[p] * r * r * f[0] / f[1], d)), p0 = ps[0];
  const sol = o.sol || [isD ? `نق = ${NUM(x)} ÷ ٢ = ${NUM(r)}` : `نق = ${NUM(r)}`, `م = ${f[1] > 1 ? `${A(f[0])}/${A(f[1])} × ` : ''}ط نق² ≈ ${f[1] > 1 ? `${A(f[0])}/${A(f[1])} × ` : ''}${PN[p0]} × ${NUM(r)}² = ${NUM(PV[p0] * r * r * f[0] / f[1])}`, `المساحةُ ≈ ${NUM(vals[0])} ${U2(u)}`];
  return meta(numA(tag, o.text || `احسبْ مساحةَ الدائرةِ التي ${isD ? 'قطرُها' : 'نصفُ قطرِها'} ${NUM(x)} ${u}. (${TEN})`, vals, { unit: U2(u), p: o.p, html: o.html, skill: o.skill || 'circA', sol }), { k: 'circA', r, f, ps, d }); }
/* مجموعُ مساحاتٍ جزئيّة: أجزاءٌ ['+'|'-', 'r', a, b] مستطيل، 't' مثلث (ق،ع)، 'z' شبه منحرف (أ،ب،ع)، 'c' دائرة (نق، [بسط،مقام])، 'sq' مربع */
const partV = (p, pi = 3.14) => { const k = p[1]; return k === 'r' ? p[2] * p[3] : k === 't' ? p[2] * p[3] / 2 : k === 'z' ? (p[2] + p[3]) * p[4] / 2 : k === 'sq' ? p[2] * p[2] : k === 'c' ? pi * p[2] * p[2] * (p[3] ? p[3][0] / p[3][1] : 1) : NaN; };
function compQ(tag, parts, o = {}) { const d = o.d ?? 1, u = o.u || 'سم', pi = PV[o.pi || '3.14'], hasC = parts.some(p => p[1] === 'c');
  const raw = parts.reduce((s, p) => s + (p[0] === '-' ? -1 : 1) * partV(p, pi), 0), v = rd(raw, d);
  const names = { r: 'مستطيل', t: 'مثلث', z: 'شبه منحرف', c: 'دائرة', sq: 'مربع' };
  const sol = o.sol || [...parts.map(p => `${p[0] === '-' ? 'نطرحُ ' : ''}مساحةُ ${p[1] === 'c' && p[3] ? (p[3][1] === 2 ? 'نصفِ الدائرة' : 'ربعِ الدائرة') : names[p[1]]} = ${NUM(r6(partV(p, pi)))} ${U2(u)}`), `المجموعُ ${r6(raw) !== v ? '≈ ' : '= '}${NUM(v)} ${U2(u)}`];
  return meta(num(tag, o.text || `احسبْ مساحةَ الشكلِ المركّب. (${TEN})`, v, { unit: U2(u), p: o.p, html: o.html, skill: o.skill || 'comp', sol }), { k: 'sum', parts, d, pi: pi }); }
/* حجمُ متوازي المستطيلات / المنشور بمساحةِ القاعدة B وارتفاعه */
function boxQ(tag, a, b, c, o = {}) { const d = o.d ?? 1, raw = a * b * c, v = rd(raw, d), u = o.u || 'سم';
  return meta(num(tag, o.text || `احسبْ حجمَ متوازي المستطيلاتِ الذي أبعادُه ${NUM(a)} ${u} و${NUM(b)} ${u} و${NUM(c)} ${u}. (${TEN})`, v, { unit: U3(u), p: o.p, html: o.html, skill: o.skill || 'box', sol: o.sol || [`ح = ل × ض × ع`, `= ${NUM(a)} × ${NUM(b)} × ${NUM(c)} = ${NUM(raw)}`, `الحجمُ ${r6(raw) !== v ? '≈ ' : '= '}${NUM(v)} ${U3(u)}`] }), { k: 'box', a, b, c, d }); }
function tprismQ(tag, b, h, L, o = {}) { const d = o.d ?? 1, raw = b * h / 2 * L, v = rd(raw, d), u = o.u || 'سم';
  return meta(num(tag, o.text || `احسبْ حجمَ المنشورِ الثلاثيّ الذي قاعدتُه مثلثٌ طولُ قاعدتِه ${NUM(b)} ${u} وارتفاعُه ${NUM(h)} ${u}، وارتفاعُ المنشورِ ${NUM(L)} ${u}. (${TEN})`, v, { unit: U3(u), p: o.p, html: o.html, skill: o.skill || 'tprism', sol: o.sol || [`مساحةُ القاعدةِ ق = ½ × ${NUM(b)} × ${NUM(h)} = ${NUM(b * h / 2)} ${U2(u)}`, `ح = ق × ع = ${NUM(b * h / 2)} × ${NUM(L)} = ${NUM(raw)}`, `الحجمُ ${r6(raw) !== v ? '≈ ' : '= '}${NUM(v)} ${U3(u)}`] }), { k: 'tprism', b, h, L, d }); }
/* حجمُ الأسطوانة: x نصفُ القطر أو القطر */
function cylQ(tag, x, isD, h, o = {}) { const d = o.d ?? 1, r = isD ? x / 2 : x, u = o.u || 'سم';
  const ps = o.pi ? [o.pi] : ['calc', '3.14', '22/7'].filter(p => p !== '22/7' || use227(2 * r)), vals = ps.map(p => rd(PV[p] * r * r * h, d)), p0 = ps[0];
  const sol = o.sol || [isD ? `نق = ${NUM(x)} ÷ ٢ = ${NUM(r)}` : `نق = ${NUM(r)}`, `ح = ط نق² ع ≈ ${PN[p0]} × ${NUM(r)}² × ${NUM(h)} = ${NUM(PV[p0] * r * r * h)}`, `الحجمُ ≈ ${NUM(vals[0])} ${U3(u)}`];
  return meta(numA(tag, o.text || `احسبْ حجمَ الأسطوانةِ التي ${isD ? 'قطرُها' : 'نصفُ قطرِها'} ${NUM(x)} ${u} وارتفاعُها ${NUM(h)} ${u}. (${TEN})`, vals, { unit: U3(u), p: o.p, html: o.html, skill: o.skill || 'cyl', sol }), { k: 'cyl', r, h, ps, d }); }
const calcN = (tag, e, text, v, o = {}) => meta(num(tag, text, r6(v), { sol: o.sol || [`${e} = ${NUM(v)}`], skill: o.skill || 'prep', p: o.p, html: o.html, unit: o.unit }), { k: 'val', e, v: r6(v) });
const numCh = (tag, text, vals, exact, o = {}) => { const f = o.f || (v => NUM(v) + (o.u ? ' ' + o.u : '')); let i = 0; vals.forEach((v, j) => { if (Math.abs(v - exact) < Math.abs(vals[i] - exact)) i = j; }); if (!o.est && Math.abs(vals[i] - exact) > (o.tol ?? 1e-6)) throw new Error('numCh: لا خيارَ يساوي الناتجَ في ' + tag + ' → ' + exact);
  return meta(ch(tag, text, vals.map(f), i, { sol: o.sol || [`الناتجُ ${NUM(r6(exact))}`], p: o.p, html: o.html, skill: o.skill }), { k: 'numch', vals, exact, est: !!o.est, i, tol: o.tol }); };
/* اختيارٌ من متعدّد نصّيّ: الصحيحُ هو العنصرُ الأوّلُ في ok ثم تُخلطُ تلقائيًّا */
const pickCh = (tag, text, opts, ok, o = {}) => ch(tag, text, opts, ok, { sol: o.sol, p: o.p, html: o.html, skill: o.skill });
const tf = (tag, text, ok, o = {}) => ch(tag, text, ['صحيحة', 'خاطئة'], ok ? 0 : 1, o);
/* تقديرٌ: يُقبلُ ما قاربَ القيمةَ بنسبةٍ معيّنة */
const estF = (tag, text, exact, tol, show, o = {}) => meta(fnq(tag, text, raw => { const v = parseNum(raw); if (isNaN(v)) return { empty: true, msg: 'اكتبْ تقديرًا عدديًّا.' }; return Math.abs(v - exact) <= tol * exact ? { ok: true } : { ok: false, msg: 'تقديرُك بعيدٌ؛ قرّبِ القيمَ إلى أعدادٍ سهلةٍ ثمّ احسبْ.' }; }, show, o), { k: 'est', exact, tol });

/* ───────── الرسومُ الهندسيّة (SVG) ───────── */
const FILL = '#fdeeb0', STK = '#c9a227';
function geo(items, o = {}) { const Wd = o.w || 300, Ht = o.h || 180, M = o.m ?? 30; let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
  const ext = (x, y) => { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); };
  items.forEach(it => { if (it.pts) it.pts.forEach(p => ext(p[0], p[1])); if (it.t === 'circ') { ext(it.c[0] - it.r, it.c[1] - it.r); ext(it.c[0] + it.r, it.c[1] + it.r); }
    if (it.t === 'semi') { const [cx, cy] = it.c, r = it.r, d = it.dir || 'up'; if (d === 'up') { ext(cx - r, cy); ext(cx + r, cy + r); } else if (d === 'down') { ext(cx - r, cy - r); ext(cx + r, cy); } else if (d === 'left') { ext(cx - r, cy - r); ext(cx, cy + r); } else { ext(cx, cy - r); ext(cx + r, cy + r); } } });
  const bw = Math.max(x1 - x0, 1e-6), bh = Math.max(y1 - y0, 1e-6), s = Math.min((Wd - 2 * M) / bw, (Ht - 2 * M) / bh), ox = (Wd - bw * s) / 2, oy = (Ht - bh * s) / 2;
  const X = x => +(ox + (x - x0) * s).toFixed(1), Y = y => +(Ht - oy - (y - y0) * s).toFixed(1); let g = '';
  items.forEach(it => { const f = it.fill || FILL, st = it.stroke || STK;
    if (it.t === 'poly') g += `<polygon points="${it.pts.map(p => X(p[0]) + ',' + Y(p[1])).join(' ')}" fill="${f}" stroke="${st}" stroke-width="2" stroke-linejoin="round"/>`;
    else if (it.t === 'circ') g += `<circle cx="${X(it.c[0])}" cy="${Y(it.c[1])}" r="${(it.r * s).toFixed(1)}" fill="${it.fill || FILL}" stroke="${st}" stroke-width="2"/>`;
    else if (it.t === 'semi') { const [cx, cy] = it.c, r = it.r, d = it.dir || 'up', R = (r * s).toFixed(1); const pa = { up: [[cx - r, cy], [cx + r, cy], 1], down: [[cx - r, cy], [cx + r, cy], 0], left: [[cx, cy + r], [cx, cy - r], 0], right: [[cx, cy + r], [cx, cy - r], 1] }[d];
      g += `<path d="M${X(pa[0][0])} ${Y(pa[0][1])}A${R} ${R} 0 0 ${pa[2]} ${X(pa[1][0])} ${Y(pa[1][1])}Z" fill="${f}" stroke="${st}" stroke-width="2"/>`; }
    else if (it.t === 'seg') g += `<line x1="${X(it.a[0])}" y1="${Y(it.a[1])}" x2="${X(it.b[0])}" y2="${Y(it.b[1])}" stroke="${it.col || '#d6247a'}" stroke-width="${it.w || 1.6}" ${it.dash === false ? '' : 'stroke-dasharray="5 4"'}/>`;
    else if (it.t === 'dot') g += `<circle cx="${X(it.p[0])}" cy="${Y(it.p[1])}" r="3" fill="#223"/>`;
    else if (it.t === 'ra') { const k = 9, px = X(it.p[0]), py = Y(it.p[1]), a = [it.u[0] * k, -it.u[1] * k], b = [it.v[0] * k, -it.v[1] * k]; g += `<path d="M${px + a[0]} ${py + a[1]}L${px + a[0] + b[0]} ${py + a[1] + b[1]}L${px + b[0]} ${py + b[1]}" fill="none" stroke="#d6247a" stroke-width="1.4"/>`; }
    else if (it.t === 'txt') g += `<text x="${X(it.p[0]) + (it.dx || 0)}" y="${Y(it.p[1]) + (it.dy || 0)}" font-size="${it.fs || 13}" text-anchor="${it.a || 'middle'}" fill="${it.col || '#234'}" font-weight="700">${it.s}</text>`; });
  return `<figure style="margin:8px auto;text-align:center"><svg viewBox="0 0 ${Wd} ${Ht}" style="width:100%;max-width:${Math.min(Wd, 340)}px;display:block;margin:6px auto" role="img" aria-label="${o.alt || 'شكلٌ هندسيّ'}" dir="ltr">${g}</svg>${o.cap ? `<figcaption class="meta">${o.cap}</figcaption>` : ''}</figure>`; }
const L = (n, u) => A(r6(n)) + ' ' + u;   // تسميةُ قياس
/* مثلث: قاعدة b وارتفاع h ورأسٌ على بُعدِ ax من الطرف الأيسر (ax خارجَ [0,b] يعني مثلثًا منفرجًا) */
function triFig(b, h, u, o = {}) { const ax = o.ax ?? b / 2, items = [{ t: 'poly', pts: [[0, 0], [b, 0], [ax, h]] }, { t: 'seg', a: [ax, 0], b: [ax, h] }];
  const foot = Math.min(Math.max(ax, 0), b); if (ax < 0 || ax > b) items.push({ t: 'seg', a: ax < 0 ? [ax, 0] : [b, 0], b: ax < 0 ? [0, 0] : [ax, 0], dash: true, col: '#999' });
  items.push({ t: 'ra', p: [ax, 0], u: [ax <= b / 2 ? 1 : -1, 0], v: [0, 1] }, { t: 'txt', p: [b / 2, 0], s: o.bl || L(b, u), dy: 18 }, { t: 'txt', p: [ax, h / 2], s: o.hl || L(h, u), dx: ax < b / 2 ? 24 : -24, dy: 4 });
  return geo(items, { alt: `مثلثٌ قاعدتُه ${b} وارتفاعُه ${h}`, w: o.w || 300, h: o.hh || 170, cap: o.cap }); }
function trapFig(a, b, h, u, o = {}) { const off = (b - a) / 2, items = [{ t: 'poly', pts: [[0, 0], [b, 0], [off + a, h], [off, h]] }, { t: 'seg', a: [off, h], b: [off, 0] }, { t: 'ra', p: [off, 0], u: [1, 0], v: [0, 1] },
    { t: 'txt', p: [off + a / 2, h], s: o.l1 || L(a, u), dy: -8 }, { t: 'txt', p: [b / 2, 0], s: o.l2 || L(b, u), dy: 18 }, { t: 'txt', p: [off, h / 2], s: o.lh || (u === 'ع' ? 'ع' : L(h, u)), dx: -8, dy: 4, a: 'end' }];
  return geo(items, { alt: `شبهُ منحرفٍ قاعدتاه ${a} و${b} وارتفاعُه ${h}`, w: o.w || 300, h: o.hh || 170, cap: o.cap }); }
function circFig(x, isD, u, o = {}) { const r = 1, items = [{ t: 'circ', c: [0, 0], r, fill: o.fill || '#cfe3fb', stroke: '#2a6fc9' }, { t: 'dot', p: [0, 0] }];
  items.push(isD ? { t: 'seg', a: [-1, 0], b: [1, 0], col: '#d6247a', dash: false } : { t: 'seg', a: [0, 0], b: [1, 0], col: '#d6247a', dash: false }, { t: 'txt', p: [isD ? 0 : .5, 0], s: o.l || L(x, u), dy: -6, fs: 13 });
  return geo(items, { alt: `دائرةٌ ${isD ? 'قطرُها' : 'نصفُ قطرِها'} ${x} ${u}`, w: o.w || 200, h: o.hh || 160, m: 16, cap: o.cap }); }
/* مضلّعٌ مركّبٌ يُعطى بنقاطِه ووسومِه */
const polyFig = (pts, labels = [], extra = [], o = {}) => geo([{ t: 'poly', pts }, ...extra, ...labels.map(([x, y, s, dx, dy, a]) => ({ t: 'txt', p: [x, y], s, dx: dx || 0, dy: dy || 0, a: a || 'middle' }))], { alt: o.alt || 'شكلٌ مركّب', w: o.w || 300, h: o.hh || 190, cap: o.cap, m: o.m });

/* ═════════ أدواتٌ تفاعليّةٌ (إثراء) ═════════ */
const toolRow = (h) => `<div class="row c">${h}</div>`;
/* مساحةُ المثلثِ وشبهِ المنحرفِ ومتوازي الأضلاع */
function triTrapTool(el) {
  el.innerHTML = `<div class="row c"><span>الشكل:</span><select class="ftr"><option value="t">مثلث</option><option value="z">شبه منحرف</option><option value="p">متوازي أضلاع</option></select></div><div class="row c"><span class="l1">القاعدة:</span>${ansInput('', '80px')}<span class="l2">القاعدة ٢:</span>${ansInput('', '80px')}<span>الارتفاع:</span>${ansInput('', '80px')}<button class="btn sm">ارسمْ واحسبْ</button></div><div class="pb"></div><div class="fbox"></div>`;
  const sel = $('.ftr', el), [i1, i2, i3] = $$('input', el), l2 = $('.l2', el), l1 = $('.l1', el), box = $('.pb', el), fb = $('.fbox', el);
  const lab = () => { const m = sel.value; l2.style.display = i2.style.display = m === 'z' ? '' : 'none'; l1.textContent = m === 'z' ? 'القاعدة ١:' : 'القاعدة:'; };
  const go = () => { const m = sel.value, a = parseNum(i1.value), b = m === 'z' ? parseNum(i2.value) : 0, h = parseNum(i3.value);
    if ([a, h].some(x => isNaN(x) || x <= 0) || (m === 'z' && (isNaN(b) || b <= 0))) { fb.textContent = 'اكتبْ أعدادًا موجبة.'; return; }
    if (m === 't') { box.innerHTML = triFig(a, h, '', { ax: a * .3, bl: NUM(a), hl: NUM(h) }); fb.innerHTML = `م = ½ × ${NUM(a)} × ${NUM(h)} = <b>${NUM(rd(a * h / 2, 2))}</b> وحدةٍ مربّعة<br><span class="meta">المثلثُ نصفُ متوازي الأضلاعِ الذي له القاعدةُ والارتفاعُ نفسُهما (مساحتُه ${NUM(rd(a * h, 2))}).</span>`; }
    else if (m === 'z') { box.innerHTML = trapFig(Math.min(a, b), Math.max(a, b), h, '', { }).replace(/<text[^>]*>[^<]*<\/text>/g, s => s); fb.innerHTML = `م = ½ × ${NUM(h)} × (${NUM(a)} + ${NUM(b)}) = ½ × ${NUM(h)} × ${NUM(r6(a + b))} = <b>${NUM(rd((a + b) * h / 2, 2))}</b> وحدةٍ مربّعة`; }
    else { const sk = Math.min(a * .4, a * .6); box.innerHTML = geo([{ t: 'poly', pts: [[sk, 0], [sk + a, 0], [a, h], [0, h]] }, { t: 'seg', a: [sk, h], b: [sk, 0] }, { t: 'seg', a: [0, h], b: [a + sk, 0], col: '#2a6fc9' }, { t: 'txt', p: [a / 2 + sk / 2, 0], s: NUM(a), dy: 18 }, { t: 'txt', p: [sk, h / 2], s: NUM(h), dx: -8, a: 'end' }], { alt: 'متوازي أضلاع', w: 300, h: 170 }); fb.innerHTML = `م = ق × ع = ${NUM(a)} × ${NUM(h)} = <b>${NUM(rd(a * h, 2))}</b>؛ والقطرُ يقسمُه إلى مثلثين متطابقين، مساحةُ كلٍّ منهما <b>${NUM(rd(a * h / 2, 2))}</b>.`; } };
  sel.onchange = () => { lab(); box.innerHTML = ''; fb.textContent = ''; }; $('button.btn.sm', el).onclick = go; $$('input', el).forEach(i => i.addEventListener('keydown', e => e.key === 'Enter' && go())); lab();
  i1.value = ''; box.innerHTML = triFig(6, 3, 'سم', { ax: 2.2 }); fb.innerHTML = 'مثالٌ: قاعدة ٦ وارتفاع ٣ ← م = ½ × ٦ × ٣ = <b>٩</b>. جرّبْ أرقامَك.'; }
/* الدائرة: المحيطُ والمساحة */
function circTool(el) {
  el.innerHTML = `<div class="row c"><span>نصفُ القطر:</span>${ansInput('نق', '90px')}<span>قيمةُ ط:</span><select class="ftr"><option value="3.14">٣٫١٤</option><option value="22/7">٢٢/٧</option><option value="calc">مفتاحُ الحاسبة (٣٫١٤١٥٩…)</option></select><button class="btn sm">احسبْ</button></div><div class="pb"></div><div class="fbox"></div>`;
  const inp = $('input', el), sel = $('.ftr', el), box = $('.pb', el), fb = $('.fbox', el);
  const bars = d => { const w = 300, s = (w - 10) / Math.max(d * 3.2, 1), full = [0, 1, 2].map(i => `<rect x="${5 + i * d * s}" y="8" width="${d * s - 2}" height="16" rx="3" fill="#7aa8e8"/><text x="${5 + (i + .5) * d * s}" y="20" font-size="11" fill="#fff" text-anchor="middle">ق</text>`).join(''), rest = `<rect x="${5 + 3 * d * s}" y="8" width="${.14 * d * s}" height="16" rx="2" fill="#e07a1a"/>`; return `<svg viewBox="0 0 ${w} 56" style="width:100%;max-width:340px;display:block;margin:6px auto" role="img" aria-label="المحيط يساوي ثلاثةَ أقطارٍ وجزءًا من القطر" dir="ltr">${full}${rest}<line x1="5" y1="34" x2="${5 + 3.14 * d * s}" y2="34" stroke="#d6247a" stroke-width="2"/><text x="${5 + 1.57 * d * s}" y="50" font-size="12" text-anchor="middle" fill="#d6247a">المحيط ≈ ٣٫١٤ قطر</text></svg>`; };
  const go = () => { const r = parseNum(inp.value), p = sel.value; if (isNaN(r) || r <= 0) { fb.textContent = 'اكتبْ نصفَ قطرٍ موجبًا.'; return; } const pv = PV[p], d = 2 * r;
    box.innerHTML = circFig(r, false, '', { l: 'نق = ' + NUM(r) }) + bars(d);
    fb.innerHTML = `القطر = ٢ × ${NUM(r)} = <b>${NUM(d)}</b><br>المحيط = ط ق ≈ ${PN[p]} × ${NUM(d)} = <b>${NUM(rd(pv * d, 2))}</b><br>المساحة = ط نق² ≈ ${PN[p]} × ${NUM(r)}² = <b>${NUM(rd(pv * r * r, 2))}</b> وحدةٍ مربّعة`; };
  $('button.btn.sm', el).onclick = go; inp.addEventListener('keydown', e => e.key === 'Enter' && go()); sel.onchange = () => inp.value && go();
  box.innerHTML = circFig(3, false, 'سم') + bars(6); fb.innerHTML = 'مثالٌ: نق = ٣ سم ← المحيط ≈ ١٨٫٨٤ سم، المساحة ≈ ٢٨٫٢٦ سم². جرّبْ أرقامَك.'; }
/* الأشكالُ المركّبة: ثلاثةُ نماذج */
function compTool(el) {
  el.innerHTML = `<div class="row c"><span>النموذج:</span><select class="ftr"><option value="a">مستطيل + مثلث</option><option value="b">مستطيل + نصف دائرة</option><option value="c">شكل L (مستطيلٌ كبيرٌ − مستطيلٌ صغير)</option></select></div><div class="row c"><span class="l1">الطول:</span>${ansInput('', '70px')}<span class="l2">العرض:</span>${ansInput('', '70px')}<span class="l3">ارتفاع المثلث:</span>${ansInput('', '70px')}<button class="btn sm">احسبْ</button></div><div class="pb"></div><div class="fbox"></div>`;
  const sel = $('.ftr', el), [ia, ib, ic] = $$('input', el), l1 = $('.l1', el), l2 = $('.l2', el), l3 = $('.l3', el), box = $('.pb', el), fb = $('.fbox', el);
  const lab = () => { const m = sel.value; l1.textContent = m === 'c' ? 'الطول الكلّيّ:' : 'الطول:'; l2.textContent = m === 'c' ? 'العرض الكلّيّ:' : 'العرض:'; l3.textContent = m === 'a' ? 'ارتفاع المثلث:' : m === 'b' ? '(نصفُ الدائرةِ على العرض)' : 'طولُ الجزءِ المحذوف:'; ic.style.display = m === 'b' ? 'none' : ''; };
  const go = () => { const m = sel.value, a = parseNum(ia.value), b = parseNum(ib.value), c = parseNum(ic.value);
    if ([a, b].some(x => isNaN(x) || x <= 0) || (m !== 'b' && (isNaN(c) || c <= 0))) { fb.textContent = 'اكتبْ أعدادًا موجبة.'; return; }
    if (m === 'a') { box.innerHTML = geo([{ t: 'poly', pts: [[0, 0], [a, 0], [a, b], [0, b]] }, { t: 'poly', pts: [[0, b], [a, b], [a / 2, b + c]], fill: '#cfe3fb', stroke: '#2a6fc9' }, { t: 'txt', p: [a / 2, b / 2], s: 'مستطيل' }, { t: 'txt', p: [a / 2, b + c / 3], s: 'مثلث' }], { alt: 'مستطيل ومثلث', h: 190 }); const s1 = a * b, s2 = a * c / 2; fb.innerHTML = `المستطيل: ${NUM(a)} × ${NUM(b)} = ${NUM(rd(s1, 2))}<br>المثلث (قاعدتُه ${NUM(a)}): ½ × ${NUM(a)} × ${NUM(c)} = ${NUM(rd(s2, 2))}<br>المجموع = <b>${NUM(rd(s1 + s2, 2))}</b>`; }
    else if (m === 'b') { box.innerHTML = geo([{ t: 'poly', pts: [[0, 0], [b, 0], [b, a], [0, a]] }, { t: 'semi', c: [b / 2, a], r: b / 2, dir: 'up', fill: '#cfe3fb', stroke: '#2a6fc9' }, { t: 'txt', p: [b / 2, a / 2], s: 'مستطيل' }, { t: 'txt', p: [b / 2, a + b / 6], s: 'نصف دائرة' }], { alt: 'مستطيل ونصف دائرة', h: 190 }); const s1 = a * b, s2 = .5 * 3.14 * (b / 2) ** 2; fb.innerHTML = `المستطيل: ${NUM(a)} × ${NUM(b)} = ${NUM(rd(s1, 2))}<br>نصفُ الدائرة (نق = ${NUM(b / 2)}): ½ × ٣٫١٤ × ${NUM(b / 2)}² = ${NUM(rd(s2, 2))}<br>المجموع ≈ <b>${NUM(rd(s1 + s2, 2))}</b>`; }
    else { if (c >= a || c >= b) { fb.textContent = 'اجعلْ طولَ الجزءِ المحذوفِ أصغرَ من الطولِ والعرضِ الكلّيّين.'; return; } box.innerHTML = geo([{ t: 'poly', pts: [[0, 0], [a, 0], [a, b - c], [a - c, b - c], [a - c, b], [0, b]] }, { t: 'poly', pts: [[a - c, b - c], [a, b - c], [a, b], [a - c, b]], fill: '#fff', stroke: '#999' }, { t: 'txt', p: [a / 2.5, b / 2.2], s: 'الجزء المتبقي' }], { alt: 'شكل L', h: 190 }); const s1 = a * b, s2 = c * c; fb.innerHTML = `المستطيل الكبير: ${NUM(a)} × ${NUM(b)} = ${NUM(rd(s1, 2))}<br>الجزء المحذوف (مربّع ضلعُه ${NUM(c)}): ${NUM(rd(s2, 2))}<br>المساحة = ${NUM(rd(s1, 2))} − ${NUM(rd(s2, 2))} = <b>${NUM(rd(s1 - s2, 2))}</b>`; } };
  sel.onchange = () => { lab(); box.innerHTML = ''; fb.textContent = ''; }; $('button.btn.sm', el).onclick = go; $$('input', el).forEach(i => i.addEventListener('keydown', e => e.key === 'Enter' && go())); lab(); fb.innerHTML = 'اختر نموذجًا واكتبِ القياساتِ لترى تجزئةَ الشكلِ ومساحتَه.'; }

/* ───── المجسّماتُ ثلاثيّةُ الأبعاد: مجسّمٌ يدور بالسحب (SVG) ───── */
const rotP = (p, ay, ax) => { let [x, y, z] = p; const c = Math.cos(ay), s = Math.sin(ay); [x, y] = [x * c - y * s, x * s + y * c]; const c2 = Math.cos(ax), s2 = Math.sin(ax); [y, z] = [y * c2 - z * s2, y * s2 + z * c2]; return [x, y, z]; };
/* شبكةُ المجسّم: وجوهٌ كلٌّ منها مصفوفةُ رؤوس [x,y,z] (المحور z للأعلى) */
function mesh(kind, d = {}) { const F = []; const poly = (pts, tag) => F.push({ pts, tag });
  if (kind === 'box') { const a = (d.a || 3) / 2, b = (d.b || 2) / 2, c = (d.c || 2) / 2, v = [[-a, -b, -c], [a, -b, -c], [a, b, -c], [-a, b, -c], [-a, -b, c], [a, -b, c], [a, b, c], [-a, b, c]]; [[0, 1, 2, 3], [4, 5, 6, 7], [0, 1, 5, 4], [2, 3, 7, 6], [1, 2, 6, 5], [0, 3, 7, 4]].forEach(f => poly(f.map(i => v[i]))); }
  else if (kind === 'tprism') { const a = (d.a || 3) / 2, h = d.h || 2, L = (d.L || 3) / 2, v = [[-a, -L, -h / 2], [a, -L, -h / 2], [-a, -L, h / 2], [-a, L, -h / 2], [a, L, -h / 2], [-a, L, h / 2]]; [[0, 1, 2], [3, 4, 5], [0, 1, 4, 3], [0, 2, 5, 3], [1, 2, 5, 4]].forEach(f => poly(f.map(i => v[i]))); }
  else if (kind === 'pyr') { const a = (d.a || 3) / 2, h = d.h || 2.6, v = [[-a, -a, -h / 2], [a, -a, -h / 2], [a, a, -h / 2], [-a, a, -h / 2]], ap = [0, 0, h / 2]; poly(v); for (let i = 0; i < 4; i++) poly([v[i], v[(i + 1) % 4], ap]); }
  else if (kind === 'tpyr') { const a = (d.a || 3) / 2, h = d.h || 2.6, v = [[-a, -a * .6, -h / 2], [a, -a * .6, -h / 2], [0, a, -h / 2]], ap = [0, 0, h / 2]; poly(v); for (let i = 0; i < 3; i++) poly([v[i], v[(i + 1) % 3], ap]); }
  else if (kind === 'cyl' || kind === 'cone') { const r = d.r || 1.2, h = d.h || 2.4, n = 28, top = [], bot = []; for (let i = 0; i < n; i++) { const t = 2 * Math.PI * i / n; bot.push([r * Math.cos(t), r * Math.sin(t), -h / 2]); top.push(kind === 'cyl' ? [r * Math.cos(t), r * Math.sin(t), h / 2] : [0, 0, h / 2]); }
    poly(bot, 'base'); if (kind === 'cyl') poly(top, 'base'); for (let i = 0; i < n; i++) { const j = (i + 1) % n; poly(kind === 'cyl' ? [bot[i], bot[j], top[j], top[i]] : [bot[i], bot[j], top[0]], 'side'); } }
  else if (kind === 'sphere') { const r = 1.4, nu = 16, nv = 10; for (let j = 0; j < nv; j++) for (let i = 0; i < nu; i++) { const p = (u, v) => [r * Math.sin(Math.PI * v / nv) * Math.cos(2 * Math.PI * u / nu), r * Math.sin(Math.PI * v / nv) * Math.sin(2 * Math.PI * u / nu), r * Math.cos(Math.PI * v / nv)]; poly([p(i, j), p(i + 1, j), p(i + 1, j + 1), p(i, j + 1)], 'side'); } }
  return F; }
function renderMesh(F, ay, ax, o = {}) { const S = o.s || 56, W0 = o.w || 260, H0 = o.h || 200, light = [.35, -.5, .8], base = o.col || [74, 144, 226];
  const R = F.map(f => { const q = f.pts.map(p => rotP(p, ay, ax)); const cz = q.reduce((s, p) => s + p[1], 0) / q.length; let n = [0, 0, 1]; if (q.length >= 3) { const u = [q[1][0] - q[0][0], q[1][1] - q[0][1], q[1][2] - q[0][2]], v = [q[2][0] - q[0][0], q[2][1] - q[0][1], q[2][2] - q[0][2]]; n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]; const l = Math.hypot(...n) || 1; n = n.map(x => x / l); const cen = q.reduce((s, p) => [s[0] + p[0], s[1] + p[1], s[2] + p[2]], [0, 0, 0]).map(x => x / q.length); if (n[0] * cen[0] + n[1] * cen[1] + n[2] * cen[2] < 0) n = n.map(x => -x); } return { q, cz, n, tag: f.tag }; });
  R.sort((a, b) => b.cz - a.cz);   // الأبعدُ أوّلًا (المحور y عمقٌ نحو الخلف)
  return R.filter(f => f.n[1] < 0.02 || o.all).map(f => { const lum = Math.max(0, f.n[0] * light[0] + f.n[1] * light[1] + f.n[2] * light[2]); const k = .55 + .45 * Math.min(1, lum), col = base.map(c => Math.round(c * k)); return `<polygon points="${f.q.map(p => (W0 / 2 + p[0] * S).toFixed(1) + ',' + (H0 / 2 - p[2] * S).toFixed(1)).join(' ')}" fill="rgb(${col})" stroke="rgba(10,30,70,.55)" stroke-width="${f.tag === 'side' ? .4 : 1.2}" stroke-linejoin="round"/>`; }).join(''); }
const SOLID_INFO = { box: ['متوازي مستطيلات (منشور رباعي)', '٦ أوجه، ١٢ حرفًا، ٨ رؤوس'], tprism: ['منشور ثلاثي', '٥ أوجه، ٩ أحرف، ٦ رؤوس'], pyr: ['هرم رباعي', '٥ أوجه، ٨ أحرف، ٥ رؤوس'], tpyr: ['هرم ثلاثي', '٤ أوجه، ٦ أحرف، ٤ رؤوس'], cyl: ['أسطوانة', 'قاعدتان دائريّتان متطابقتان؛ لا رؤوسَ ولا أحرف'], cone: ['مخروط', 'قاعدةٌ دائريّةٌ واحدة ورأسٌ واحد'], sphere: ['كرة', 'لا أوجهَ ولا أحرفَ ولا رؤوس؛ كلُّ نقاطِها على بُعدٍ واحدٍ من المركز'] };
function solidViewer(el, kinds = ['box', 'tprism', 'pyr', 'tpyr', 'cyl', 'cone', 'sphere'], dims = {}) {
  el.innerHTML = `<div class="row c"><span>المجسّم:</span><select class="ftr">${kinds.map(k => `<option value="${k}">${SOLID_INFO[k][0]}</option>`).join('')}</select><button class="btn sm" data-a="auto">⏯ دوران</button></div><svg class="s3" viewBox="0 0 260 200" style="width:100%;max-width:340px;display:block;margin:6px auto;touch-action:none;background:#f4f8ff;border-radius:12px;cursor:grab" role="img" aria-label="مجسّمٌ ثلاثيُّ الأبعاد يدورُ بالسحب"></svg><div class="fbox meta"></div>`;
  const sel = $('.ftr', el), svg = $('.s3', el), fb = $('.fbox', el); let ay = .6, ax = .5, auto = true, F = mesh(kinds[0], dims), drag = null, raf = 0;
  const draw = () => { svg.innerHTML = renderMesh(F, ay, ax); }; const setK = () => { F = mesh(sel.value, dims); fb.innerHTML = `<b>${SOLID_INFO[sel.value][0]}</b> — ${SOLID_INFO[sel.value][1]}. اسحبْ لتديرَ المجسّم.`; draw(); }; sel.onchange = setK;
  svg.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY, ay, ax]; auto = false; svg.setPointerCapture(e.pointerId); }); svg.addEventListener('pointermove', e => { if (!drag) return; ay = drag[2] + (e.clientX - drag[0]) * .012; ax = Math.max(-1.4, Math.min(1.4, drag[3] + (e.clientY - drag[1]) * .012)); draw(); }); svg.addEventListener('pointerup', () => { drag = null; });
  const tick = () => { if (!el.isConnected) return; if (auto) { ay += .012; draw(); } raf = requestAnimationFrame(tick); }; $('[data-a="auto"]', el).onclick = () => { auto = !auto; }; setK(); if (typeof requestAnimationFrame === 'function') raf = requestAnimationFrame(tick); }

/* ───── مناظرُ المكعّباتِ (العلويّ والأماميّ والجانبيّ) ───── */
function isoCubes(H, o = {}) { const n = H.length, m = H[0].length, S = o.s || 26, c = Math.cos(Math.PI / 6), pr = (x, y, z) => [(x + y) * c * S, ((x - y) * .5 - z) * S], cubes = [];
  for (let y = 0; y < n; y++) for (let x = 0; x < m; x++) for (let z = 0; z < H[y][x]; z++) cubes.push([x, y, z]); cubes.sort((p, q) => (p[0] - p[1]) - (q[0] - q[1]) || p[2] - q[2] || (p[0] + p[1]) - (q[0] + q[1]));
  let g = '', xs = [], ys = []; const face = (pts, col) => { pts.forEach(p => { xs.push(p[0]); ys.push(p[1]); }); return `<polygon points="${pts.map(p => p.map(v => v.toFixed(1)).join(',')).join(' ')}" fill="${col}" stroke="#234" stroke-width="1" stroke-linejoin="round"/>`; };
  cubes.forEach(([x, y, z]) => { g += face([pr(x, y, z + 1), pr(x + 1, y, z + 1), pr(x + 1, y + 1, z + 1), pr(x, y + 1, z + 1)], '#b9d6ff') + face([pr(x + 1, y, z), pr(x + 1, y + 1, z), pr(x + 1, y + 1, z + 1), pr(x + 1, y, z + 1)], '#6aa0e8') + face([pr(x, y, z), pr(x + 1, y, z), pr(x + 1, y, z + 1), pr(x, y, z + 1)], '#8dbaf2'); });
  if (!cubes.length) return ''; const x0 = Math.min(...xs) - 6, y0 = Math.min(...ys) - 6, w = Math.max(...xs) - x0 + 6, h = Math.max(...ys) - y0 + 6; return `<svg viewBox="${x0.toFixed(0)} ${y0.toFixed(0)} ${w.toFixed(0)} ${h.toFixed(0)}" style="width:100%;max-width:${Math.min(300, w * 1.4)}px;display:block;margin:4px auto" role="img" aria-label="الشكلُ مرسومًا بالمنظورِ المتساويِ القياس" dir="ltr">${g}</svg>`; }
/* H[y][x]: ارتفاعُ العمودِ عند (x يمينًا، y عمقًا من الأمام إلى الخلف) */
const viewsOf = H => { const n = H.length, m = H[0].length, top = H.map(r => r.map(v => v > 0 ? 1 : 0)), front = Array.from({ length: m }, (_, x) => Math.max(...H.map(r => r[x]))), side = Array.from({ length: n }, (_, y) => Math.max(...H[y])); return { top, front, side, count: H.flat().reduce((a, b) => a + b, 0) }; };
const gridSVG = (rows, lab) => { const s = 16, R = rows.length, C = rows[0].length; let g = ''; rows.forEach((r, i) => r.forEach((v, j) => { if (v) g += `<rect x="${3 + j * s}" y="${3 + i * s}" width="${s}" height="${s}" fill="#9cc4f5" stroke="#234" stroke-width="1"/>`; }));
  return `<div style="text-align:center"><svg viewBox="0 0 ${C * s + 6} ${R * s + 6}" style="width:${Math.max(40, C * 34)}px;max-width:100%" role="img" aria-label="${lab}" dir="ltr">${g}</svg><div class="meta">${lab}</div></div>`; };
const frontRows = f => { const hmax = Math.max(...f, 1); return Array.from({ length: hmax }, (_, i) => f.map(v => (hmax - i) <= v ? 1 : 0)); };
function viewsHTML(H) { const V = viewsOf(H), flat = r => r; return `<div style="display:flex;flex-wrap:wrap;gap:14px;justify-content:center;align-items:flex-end">${gridSVG(V.top.slice().reverse().length ? V.top.slice().reverse().map(flat) : V.top, 'العلويّ')}${gridSVG(frontRows(V.front), 'الأماميّ')}${gridSVG(frontRows(V.side), 'الجانبيّ')}</div><div class="meta" style="text-align:center">عددُ المكعّبات = ${A(V.count)}</div>`; }
function viewsTool(el, H0 = [[2, 1, 0], [1, 0, 0], [0, 0, 0]]) {
  const H = H0.map(r => r.slice()); el.innerHTML = `<div class="meta">اضغطْ على الخانةِ لزيادةِ ارتفاعِ العمودِ (٠–٤) وبعد ٤ تعودُ إلى ٠. الصفُّ الأسفلُ هو الأمام.</div><div class="vg" style="display:grid;grid-template-columns:repeat(${H[0].length},44px);gap:4px;justify-content:center;margin:8px auto;direction:ltr"></div><div class="iso"></div><div class="vw"></div>`;
  const g = $('.vg', el), iso = $('.iso', el), vw = $('.vw', el);
  const draw = () => { g.innerHTML = ''; H.slice().reverse().forEach((r, ri) => r.forEach((v, x) => { const y = H.length - 1 - ri; const b = document.createElement('button'); b.className = 'btn sm'; b.style.cssText = 'min-width:44px;min-height:44px'; b.textContent = A(v); b.setAttribute('aria-label', `العمود ${A(x + 1)} من اليمين... الارتفاع ${A(v)}`); b.onclick = () => { H[y][x] = (H[y][x] + 1) % 5; draw(); }; g.appendChild(b); }));
    iso.innerHTML = isoCubes(H) || '<div class="meta" style="text-align:center">لا مكعّبات بعد.</div>'; vw.innerHTML = viewsHTML(H); }; draw(); }
/* شبكةُ متوازي المستطيلات والمساحةُ السطحيّة */
function netTool(el) {
  el.innerHTML = `<div class="row c"><span>الطول:</span>${ansInput('ل', '70px')}<span>العرض:</span>${ansInput('ض', '70px')}<span>الارتفاع:</span>${ansInput('ع', '70px')}<button class="btn sm">ارسمِ المخطّط</button></div><div class="pb"></div><div class="fbox"></div>`;
  const [il, iw, ih] = $$('input', el), box = $('.pb', el), fb = $('.fbox', el);
  const go = () => { const l = parseNum(il.value), w = parseNum(iw.value), h = parseNum(ih.value); if ([l, w, h].some(x => isNaN(x) || x <= 0)) { fb.textContent = 'اكتبْ ثلاثةَ أعدادٍ موجبة.'; return; }
    const rect = (x, y, a, b, s, c) => ({ t: 'poly', pts: [[x, y], [x + a, y], [x + a, y + b], [x, y + b]], fill: c }), tx = (x, y, s) => ({ t: 'txt', p: [x, y], s, fs: 11 });
    const items = [rect(h, h, l, w, 0, '#cfe3fb'), rect(h, h + w, l, h, 0, '#fdeeb0'), rect(h, 0, l, h, 0, '#fdeeb0'), rect(0, h, h, w, 0, '#d7f0d0'), rect(h + l, h, h, w, 0, '#d7f0d0'), rect(h + l + h, h, l, w, 0, '#cfe3fb'),
      tx(h + l / 2, h + w / 2, 'قاعدة ' + NUM(l * w)), tx(h + l / 2, h + w + h / 2, NUM(l * h)), tx(h + l / 2, h / 2, NUM(l * h)), tx(h / 2, h + w / 2, NUM(w * h)), tx(h + l + h / 2, h + w / 2, NUM(w * h)), tx(2 * h + l + l / 2, h + w / 2, 'قاعدة ' + NUM(l * w))];
    box.innerHTML = geo(items, { alt: 'مخطّطُ متوازي المستطيلات', w: 340, h: 230, m: 10 }); const S = 2 * (l * w + l * h + w * h);
    fb.innerHTML = `الأوجهُ الستّةُ ثلاثةُ أزواجٍ متطابقة: ٢ × (${NUM(l)}×${NUM(w)}) + ٢ × (${NUM(l)}×${NUM(h)}) + ٢ × (${NUM(w)}×${NUM(h)})<br>المساحةُ السطحيّة = <b>${NUM(rd(S, 3))}</b> وحدةٍ مربّعة`; };
  $('button.btn.sm', el).onclick = go; $$('input', el).forEach(i => i.addEventListener('keydown', e => e.key === 'Enter' && go())); fb.innerHTML = 'مثالٌ: ٤ × ٣ × ٢ ← ٢(١٢ + ٨ + ٦) = <b>٥٢</b>. جرّبْ أرقامَك.'; }
/* حجمُ المنشورِ والأسطوانة */
function volTool(el) {
  el.innerHTML = `<div class="row c"><span>المجسّم:</span><select class="ftr"><option value="b">متوازي مستطيلات</option><option value="t">منشور ثلاثي</option><option value="c">أسطوانة</option></select></div><div class="row c"><span class="l1"></span>${ansInput('', '70px')}<span class="l2"></span>${ansInput('', '70px')}<span class="l3"></span>${ansInput('', '70px')}<button class="btn sm">احسبْ</button></div><div class="s3h"></div><div class="fbox"></div>`;
  const sel = $('.ftr', el), [i1, i2, i3] = $$('input', el), [l1, l2, l3] = ['.l1', '.l2', '.l3'].map(s => $(s, el)), fb = $('.fbox', el), s3 = $('.s3h', el);
  const L3 = { b: ['الطول:', 'العرض:', 'الارتفاع:'], t: ['قاعدةُ المثلث:', 'ارتفاعُ المثلث:', 'ارتفاعُ المنشور:'], c: ['نصفُ القطر:', 'الارتفاع:', ''] };
  const lab = () => { const m = sel.value; [l1.textContent, l2.textContent, l3.textContent] = L3[m]; i3.style.display = l3.style.display = m === 'c' ? 'none' : ''; s3.innerHTML = ''; fb.textContent = ''; };
  const go = () => { const m = sel.value, a = parseNum(i1.value), b = parseNum(i2.value), c = parseNum(i3.value); if ([a, b].some(x => isNaN(x) || x <= 0) || (m !== 'c' && (isNaN(c) || c <= 0))) { fb.textContent = 'اكتبْ أعدادًا موجبة.'; return; }
    let h, kind, d; if (m === 'b') { const B = a * b; h = `مساحةُ القاعدةِ ق = ${NUM(a)} × ${NUM(b)} = ${NUM(rd(B, 3))}<br>ح = ق × ع = ${NUM(rd(B, 3))} × ${NUM(c)} = <b>${NUM(rd(B * c, 3))}</b> وحدةٍ مكعّبة`; kind = 'box'; d = { a, b, c: c }; }
    else if (m === 't') { const B = a * b / 2; h = `مساحةُ القاعدةِ ق = ½ × ${NUM(a)} × ${NUM(b)} = ${NUM(rd(B, 3))}<br>ح = ق × ع = ${NUM(rd(B, 3))} × ${NUM(c)} = <b>${NUM(rd(B * c, 3))}</b> وحدةٍ مكعّبة`; kind = 'tprism'; d = { a, h: b, L: c }; }
    else { const B = Math.PI * a * a; h = `مساحةُ القاعدةِ ق = ط نق² = ${NUM(rd(B, 3))}<br>ح = ق × ع = ${NUM(rd(B, 3))} × ${NUM(b)} = <b>${NUM(rd(B * b, 2))}</b> وحدةٍ مكعّبة (ط من مفتاحِ الحاسبة)`; kind = 'cyl'; d = { r: a, h: b }; }
    const k = 2.6 / Math.max(...Object.values(d)); Object.keys(d).forEach(q => d[q] *= k); const F = mesh(kind, d); s3.innerHTML = `<svg viewBox="0 0 260 200" style="width:100%;max-width:300px;display:block;margin:4px auto;background:#f4f8ff;border-radius:12px" role="img" aria-label="المجسّمُ بنسبِ أبعادِه">${renderMesh(F, .6, .5, { s: 48 })}</svg>`; fb.innerHTML = h; };
  sel.onchange = lab; $('button.btn.sm', el).onclick = go; $$('input', el).forEach(i => i.addEventListener('keydown', e => e.key === 'Enter' && go())); lab(); fb.innerHTML = 'اختر المجسّمَ واكتبْ أبعادَه.'; }

/* ───────── أسئلةُ ط بمفتاحِ الحاسبة: f × ط ───────── */
const piQ = (tag, text, f, o = {}) => { const d = o.d ?? 1; const vals = [rd(f * Math.PI, d), rd(f * 3.14, d)];
  return meta(numA(tag, text, vals, { p: o.p, skill: 'pikey', sol: [`نضغطُ مفتاحَ ط في الحاسبة: ${NUM(f)} × ط = ${NUM(r6(f * Math.PI))}`, `≈ ${NUM(vals[0])}${vals[1] !== vals[0] ? ` (وبـ ط ≈ ٣٫١٤ يكونُ ${NUM(vals[1])})` : ''}`] }), { k: 'pimul', f, d, ps: ['calc', '3.14'] }); };
const gtxt = (...a) => a.join('');
const pageNote = 'انظرْ إلى الشكلِ في صفحةِ الكتاب.';

/* ═════════ التهيئة (ص ١٤٩) ═════════ */
units.t9r = { kind: 'test', title: 'التهيئة', idea: 'أراجعُ الضربَ في الكسورِ العشريّةِ والقوى واستعمالَ مفتاحِ ط في الحاسبةِ قبلَ بدءِ الفصل.',
  ex: [['🧮 الاختبارُ السريع', 149, [
    calcN('١', '17*8', 'احسبْ قيمةَ: ١٧ × ٨', 17 * 8, { p: 149, sol: ['١٧ × ٨ = ١٣٦'] }), calcN('٢', '9.8*5.6', 'احسبْ قيمةَ: ٩٫٨ × ٥٫٦', 9.8 * 5.6, { p: 149, sol: ['٩٫٨ × ٥٫٦ = ٥٤٫٨٨ (منزلتان عشريّتان في الناتج)'] }),
    calcN('٣', '26*4*12', 'احسبْ قيمةَ: ٢٦ × ٤ × ١٢', 26 * 4 * 12, { p: 149, sol: ['٢٦ × ٤ = ١٠٤ ثمّ ١٠٤ × ١٢ = ١٢٤٨'] }), calcN('٤', '1.7*3.2*4.5', 'احسبْ قيمةَ: ١٫٧ × ٣٫٢ × ٤٫٥', 1.7 * 3.2 * 4.5, { p: 149, sol: ['١٫٧ × ٣٫٢ = ٥٫٤٤ ثمّ ٥٫٤٤ × ٤٫٥ = ٢٤٫٤٨'] }),
    calcN('٥', '14*11/2', 'احسبْ قيمةَ: ١٤ × ١١ × ١/٢', 14 * 11 / 2, { p: 149, sol: ['نضربُ ١١ في نصفِ ١٤ (= ٧): ٧ × ١١ = ٧٧'] }), calcN('٦', '2.3*8.8/2', 'احسبْ قيمةَ: ٢٫٣ × ٨٫٨ × ١/٢', 2.3 * 8.8 / 2, { p: 149, sol: ['نصفُ ٨٫٨ = ٤٫٤ ثمّ ٢٫٣ × ٤٫٤ = ١٠٫١٢'] }),
    numA('٧', 'تسوّق: اشترى فيصلٌ ٣ أطباقِ حلوى، فما مقدارُ ما دفعَه فيصلٌ إذا اشتراها في فترةِ التخفيضاتِ بنصفِ سعرِها، علمًا بأنّ سعرَ الطبقِ الواحدِ قبلَ التخفيضاتِ ٢٧٫٩٥ ريالًا؟ (اكتبِ الناتجَ كما هو أو مقرّبًا إلى أقربِ جزءٍ من مئة)', [r6(3 * 27.95 / 2), rd(3 * 27.95 / 2, 2)], { p: 149, unit: 'ريال', skill: 'prep', sol: ['ثمنُ الأطباقِ قبلَ التخفيض = ٣ × ٢٧٫٩٥ = ٨٣٫٨٥', 'نصفُ السعر: ٨٣٫٨٥ ÷ ٢ = ٤١٫٩٢٥ ≈ ٤١٫٩٣ ريالًا'] }),
    calcN('٨', '3**2', 'احسبْ قيمةَ: ٣²', 9, { p: 149, sol: ['٣² = ٣ × ٣ = ٩'] }), calcN('٩', '11**2', 'احسبْ قيمةَ مربّعِ العددِ ١١.', 121, { p: 149, sol: ['١١ × ١١ = ١٢١'] }),
    calcN('١٠', '5**3', 'احسبْ قيمةَ القوّةِ الثالثةِ للعددِ ٥.', 125, { p: 149, sol: ['٥ × ٥ × ٥ = ١٢٥'] }), calcN('١١', '6**2', 'احسبْ قيمةَ القوّةِ الثانيةِ للعددِ ٦.', 36, { p: 149, sol: ['٦ × ٦ = ٣٦'] }),
    calcN('١٢', '8**2', 'تبليط: إذا كان عددُ البلاطاتِ المستعملةِ في تبليطِ غرفةِ فهد ٨²، فما عددُ تلك البلاطات؟', 64, { p: 149, sol: ['٨² = ٦٤ بلاطة'] }),
    piQ('١٣', 'استعملْ مفتاحَ ط في الحاسبةِ لإيجادِ قيمةِ كلٍّ مما يأتي، وقرّبِ الناتجَ إلى أقربِ عُشر: ٤ × ط', 4, { p: 149 }), piQ('١٤', 'استعملْ مفتاحَ ط: ١٣٫٨ × ط. (قرّبْ إلى أقربِ عُشر)', 13.8, { p: 149 }),
    piQ('١٥', 'استعملْ مفتاحَ ط: ٥ × ط × ٢. (قرّبْ إلى أقربِ عُشر)', 10, { p: 149 }), piQ('١٦', 'استعملْ مفتاحَ ط: ٢ × ط × ١٫٧. (قرّبْ إلى أقربِ عُشر)', 3.4, { p: 149 }),
    piQ('١٧', 'استعملْ مفتاحَ ط: ٩² × ط. (قرّبْ إلى أقربِ عُشر)', 81, { p: 149 }), piQ('١٨', 'استعملْ مفتاحَ ط: ٦² × ط. (قرّبْ إلى أقربِ عُشر)', 36, { p: 149 })]]],
  gens: [] };

/* ═════════ استكشاف ٩-١: معمل القياس — المثلث وشبه المنحرف (ص ١٥٠) ═════════ */
units.x9a = { kind: 'explore', title: 'استكشاف: المثلث وشبه المنحرف', idea: 'أستنتجُ صيغةَ مساحةِ المثلثِ وصيغةَ مساحةِ شبهِ المنحرف.',
  intro: [{ h: 'نشاط: من المثلثِ إلى متوازي الأضلاع', p: 150, html: '<ol><li><b>الخطوة ١:</b> ارسمْ مثلثًا قاعدتُه ٦ وحدات، وارتفاعُه ٣ وحداتٍ على ورقةِ مربّعات، واستعملِ الحرفَ «ق» للدلالةِ على القاعدةِ والحرفَ «ع» للدلالةِ على الارتفاع.</li><li><b>الخطوة ٢:</b> اثنِ الورقةَ بحيثُ يكونُ أحدُ أضلاعِ المثلثِ هو خطَّ الطيّ، ثمّ قمْ بالقصِّ على أضلاعِ المثلثِ لتحصلَ على مثلثين متطابقين.</li><li><b>الخطوة ٣:</b> اقلبِ المثلثَ الجديدَ وألصقْه بجانبِ المثلثِ الأوّل.</li></ol>' + triFig(6, 3, 'وحدة', { ax: 2, cap: 'المثلثُ الأوّل: قاعدتُه ٦ وارتفاعُه ٣' }) },
    { h: 'من شبهِ المنحرفِ إلى متوازي الأضلاع', p: 150, html: '<p>اعملْ شبهَ منحرفٍ متطابقين مستعملًا ورقةَ مربّعاتٍ وبالطريقةِ نفسِها، ثمّ ألصقْ الشكلين معًا كما في الكتاب؛ فنحصلُ على متوازي أضلاعٍ <b>قاعدتُه ق₁ + ق₂</b> وارتفاعُه ع.</p>' + trapFig(3, 5, 2, 'وحدة', { cap: 'شبهُ المنحرفِ: القاعدتان ٣ و٥ والارتفاعُ ٢' }) },
    { tag: 'إثراء', h: '📐 أداةُ المثلثِ وشبهِ المنحرفِ ومتوازي الأضلاع', tool: el => triTrapTool(el) }],
  ex: [['🔎 حلّلِ النتائج (المثلث)', 150, [
    ch('١', 'ما الشكلُ الناتجُ عن المثلثين؟', ['متوازي أضلاع', 'مستطيل', 'شبه منحرف', 'مثلث'], 0, { p: 150, sol: ['المثلثان المتطابقان الملتصقان على ضلعٍ مشتركٍ يكوّنان متوازيَ أضلاع'] }),
    meta(num('٢', 'اكتبِ الصيغةَ التي تعطي مساحةَ الشكل (م = ق × ع)، ثمّ أوجدِ المساحةَ حين ق = ٦ وع = ٣.', 18, { p: 150, unit: 'وحدة مربّعة', sol: ['م = ق × ع = ٦ × ٣ = ١٨'] }), { k: 'val', e: '6*3', v: 18 }),
    meta(num('٣', 'ما مساحةُ كلِّ مثلث؟ (كيف توصّلتَ إلى إجابتِك؟)', 9, { p: 150, unit: 'وحدة مربّعة', sol: ['المثلثان متطابقان، فمساحةُ كلٍّ منهما نصفُ مساحةِ متوازي الأضلاع: ١٨ ÷ ٢ = ٩'] }), { k: 'val', e: '18/2', v: 9 }),
    open('٤', 'كرّرِ النشاطَ برسمِ مثلثاتٍ مختلفةٍ في الخطوةِ الأولى، ثمّ احسبْ مساحةَ كلِّ مثلث.', 'مساحةُ أيِّ مثلثٍ = نصفُ حاصلِ ضربِ قاعدتِه في ارتفاعِه؛ مثلًا قاعدة ٤ وارتفاع ٥ ← ١٠.', { p: 150 }),
    open('٥', 'قارنْ بين مساحةِ المثلثِ ومساحةِ متوازي الأضلاعِ اللذين لهما نفسُ طولِ القاعدةِ ونفسُ الارتفاع.', 'مساحةُ المثلثِ تساوي نصفَ مساحةِ متوازي الأضلاعِ الذي له القاعدةُ والارتفاعُ نفسُهما.', { p: 150 }),
    pickCh('٦', 'خمِّنْ: اكتبْ صيغةً تعطي مساحةَ مثلثٍ طولُ قاعدتِه «ق» وارتفاعُه «ع».', ['م = ½ ق ع', 'م = ق ع', 'م = ق + ع', 'م = ٢ ق ع'], 0, { p: 150, sol: ['مساحةُ المثلثِ نصفُ مساحةِ متوازي الأضلاعِ ق ع، فهي ½ ق ع'] })]],
   ['🔎 حلّلِ النتائج (شبه المنحرف)', 150, [
    pickCh('٧', 'اكتبْ عبارةً تمثّلُ قاعدةَ متوازي الأضلاعِ الناتجِ من لصقِ شبهي المنحرفِ.', ['ق₁ + ق₂', 'ق₁ − ق₂', 'ق₁ × ق₂', 'ع'], 0, { p: 150, sol: ['القاعدةُ = القاعدةُ الأولى + القاعدةُ الثانية = ق₁ + ق₂'] }),
    pickCh('٨', 'اكتبْ صيغةً لمساحةِ متوازي الأضلاعِ «م» باستعمالِ «ق₁» و«ق₂» و«ع».', ['م = (ق₁ + ق₂) ع', 'م = ق₁ ق₂ ع', 'م = ق₁ + ق₂ + ع', 'م = ½ ق₁ ع'], 0, { p: 150, sol: ['م = القاعدة × الارتفاع = (ق₁ + ق₂) × ع'] }),
    open('٩', 'ما العلاقةُ بين مساحةِ شبهِ المنحرفِ ومساحةِ متوازي الأضلاع؟', 'مساحةُ شبهِ المنحرفِ تساوي نصفَ مساحةِ متوازي الأضلاعِ الناتج.', { p: 150 }),
    pickCh('١٠', 'خمِّنْ: اكتبْ صيغةً لمساحةِ شبهِ منحرفٍ طولا قاعدتَيه «ق₁» و«ق₂» وارتفاعُه «ع».', ['م = ½ ع (ق₁ + ق₂)', 'م = ع (ق₁ + ق₂)', 'م = ½ ق₁ ق₂ ع', 'م = ق₁ + ق₂ + ع'], 0, { p: 150, sol: ['مساحةُ شبهِ المنحرفِ نصفُ مساحةِ متوازي الأضلاعِ: ½ (ق₁ + ق₂) ع'] })]]],
  gens: ['tri', 'trap'] };

/* ═════════ ٩-١ مساحةُ المثلثِ وشبهِ المنحرف (ص ١٥١–١٥٥) ═════════ */
const t1 = (tag, b, h, o) => triQ(tag, b, h, o);
units['9-1'] = { kind: 'lesson', title: 'مساحة المثلث وشبه المنحرف', idea: 'أجدُ مساحةَ المثلثِ وشبهِ المنحرف.',
  vocab: [['الارتفاع', 'البعدُ العموديُّ بين الرأسِ والمستقيمِ الذي يحتوي القاعدةَ المقابلةَ له.'], ['قاعدتا شبه المنحرف', 'الضلعان المتوازيان فيه؛ وارتفاعُه هو البعدُ العموديُّ بين قاعدتَيه.']],
  readyText: 'نشاط: ارسمْ متوازيَ أضلاعٍ طولُ قاعدتِه ٦ وحدات، وارتفاعُه ٤ وحداتٍ على ورقةِ مربّعات، وارسمْ قطرًا ثمّ قصَّه من قطرِه: مساحةُ متوازي الأضلاعِ ٢٤، وكلُّ مثلثٍ ناتجٍ مساحتُه ١٢ (نصفُها).',
  ready: [meta(num('🔹', 'ما مساحةُ كلٍّ من المثلثين الناتجين عن قصِّ متوازي الأضلاعِ (قاعدتُه ٦ وارتفاعُه ٤) من قطرِه؟', 12, { p: 151, sol: ['مساحةُ متوازي الأضلاعِ = ٦ × ٤ = ٢٤', 'المثلثان متطابقان ← مساحةُ كلٍّ منهما ٢٤ ÷ ٢ = ١٢'] }), { k: 'val', e: '6*4/2', v: 12 })],
  intro: [{ h: 'مساحةُ المثلث', p: 151, html: KB('مساحةُ المثلث', '<p><b>التعبيرُ اللفظيّ:</b> مساحةُ المثلثِ (م) تساوي نصفَ ناتجِ ضربِ طولِ القاعدةِ في الارتفاع.</p><p><b>الرموز:</b> م = ½ ق ع</p>') + '<p>يمكنُك حسابُ مساحةِ مثلثٍ باستعمالِ طولِ قاعدتِه وارتفاعِه. يمكنُ أن تكونَ القاعدةُ أيَّ ضلعٍ من أضلاعِ المثلث، والارتفاعُ هو البعدُ العموديُّ بين الرأسِ والمستقيمِ الذي يحتوي القاعدةَ المقابلةَ له.</p>' + triFig(4, 3, 'ع', { ax: 1.6, bl: 'ق', hl: 'ع' }) },
    { h: 'مساحةُ شبهِ المنحرف', p: 152, html: '<p>لشبهِ المنحرفِ قاعدتان ق₁ وَ ق₂ (الضلعان المتوازيان فيه)، وارتفاعُه هو البعدُ العموديُّ بين قاعدتَيه.</p>' + KB('مساحةُ شبهِ المنحرف', '<p><b>التعبيرُ اللفظيّ:</b> مساحةُ شبهِ المنحرفِ تساوي نصفَ حاصلِ ضربِ مجموعِ قاعدتَيه في ارتفاعِه.</p><p><b>الرموز:</b> م = ½ ع (ق₁ + ق₂)</p>') + trapFig(3, 5, 2, '', { l1: 'ق₁', l2: 'ق₂', lh: 'ع' }) + '<div class="meta"><b>قراءةُ الرياضيّات:</b> الأرقامُ السفليّة: ق₁ تقرأ «قاف واحد»، وق₂ «قاف اثنان»؛ وتشيرُ الأرقامُ السفليّةُ إلى أنّ المتغيّرين مختلفا القيمة.</div>' },
    { tag: 'إثراء', h: '📐 أداةُ المثلثِ وشبهِ المنحرف', tool: el => triTrapTool(el) }],
  examples: [
    W('مثال ١: حسابُ مساحةِ المثلث', 151, 'احسبْ مساحةَ المثلثِ الذي طولُ قاعدتِه ١٠ م وارتفاعُه ٦٫٥ م.', [['التقدير', 'م ≈ ½ × ١٠ × ٧ = ٣٥'], ['صيغةُ مساحةِ المثلث', 'م = ½ ق ع'], ['عوِّضْ', 'ق = ١٠ ، ع = ٦٫٥ ← م = ½ × ١٠ × ٦٫٥'], ['اضرب', '= ٣٢٫٥'], ['إذن', 'مساحةُ المثلثِ تساوي ٣٢٫٥ م²'], ['تحقّقْ من معقوليّةِ الإجابة', '٣٢٫٥ ≈ ٣٥ ✔']], { html: triFig(10, 6.5, 'م', { ax: 2 }) }),
    cfu(triQ('تحقّق من فهمك (أ)', 14, 11, { u: 'م', p: 152, text: 'احسبْ مساحةَ المثلثِ الذي قاعدتُه ١٤ م وارتفاعُه ١١ م، وقرّبِ الناتجَ إلى أقربِ عُشر.', html: triFig(14, 11, 'م', { ax: 8 }) }), 152),
    cfu(triQ('تحقّق من فهمك (ب)', 7.5, 8, { u: 'سم', p: 152, text: 'احسبْ مساحةَ المثلثِ الذي قاعدتُه ٧ ١/٢ سم وارتفاعُه ٨ سم، وقرّبِ الناتجَ إلى أقربِ عُشر.', html: triFig(7.5, 8, 'سم', { ax: 8.5, bl: '٧ ١/٢ سم' }) }), 152),
    W('مثال ٢: إيجادُ مساحةِ شبهِ المنحرف', 152, 'احسبْ مساحةَ شبهِ منحرفٍ طولا قاعدتَيه ٥ سم وَ ١٢ سم، وارتفاعُه ٧ سم.', [['صيغةُ مساحةِ شبهِ المنحرف', 'م = ½ ع (ق₁ + ق₂)'], ['عوِّضْ', 'ق₁ = ٥ ، ق₂ = ١٢ ، ع = ٧ ← م = ½ × ٧ × (٥ + ١٢)'], ['اجمعْ ٥ إلى ١٢', '= ½ × ٧ × ١٧'], ['اضرب', '= ٥٩٫٥'], ['إذن', 'مساحةُ شبهِ المنحرفِ هي ٥٩٫٥ سم²']], { html: trapFig(5, 12, 7, 'سم', {}) }),
    cfu(trapQ('تحقّق من فهمك (جـ)', 2.5, 4.8, 4, { u: 'م', p: 152, text: 'احسبْ مساحةَ شبهِ المنحرفِ الذي قاعدتاه ٢٫٥ م وَ ٤٫٨ م وارتفاعُه ٤ م، وقرّبِ الناتجَ إلى أقربِ عُشر.', html: trapFig(2.5, 4.8, 4, 'م', {}) }), 152),
    cfu(trapQ('تحقّق من فهمك (د)', 1, 0.5, 0.3, { u: 'م', p: 152, text: 'احسبْ مساحةَ شبهِ المنحرفِ الذي قاعدتاه ١ م وَ ٠٫٥ م وارتفاعُه ٠٫٣ م، وقرّبِ الناتجَ إلى أقربِ عُشر.', html: trapFig(0.5, 1, 0.3, 'م', {}) }), 152),
    W('مثال ٣ من واقعِ الحياة: جغرافيا', 153, 'يشبهُ شكلُ منطقةِ نجران في المملكةِ العربيّةِ السعوديّةِ شبهَ منحرفٍ كما في الشكل. احسبِ المساحةَ التقريبيّةَ لها (القاعدتان ٧٦٠ كلم و٧٠٠ كلم، والارتفاعُ ٤٥٠ كلم).', [['صيغةُ مساحةِ شبهِ المنحرف', 'م = ½ ع (ق₁ + ق₂)'], ['عوِّضْ', 'ع = ٤٥٠ ، ق₁ = ٧٠٠ ، ق₂ = ٧٦٠ ← م = ½ × ٤٥٠ × (٧٦٠ + ٧٠٠)'], ['اجمع', '= ½ × ٤٥٠ × ١٤٦٠'], ['اضرب', '= ٣٢٨٥٠٠'], ['إذن', 'المساحةُ التقريبيّةُ لمنطقةِ نجرانَ هي ٣٢٨٥٠٠ كلم²']], { html: trapFig(700, 760, 450, 'كلم', {}) }),
    cfu(trapQ('تحقّق من فهمك (هـ)', 1000, 1240, 1024, { u: 'م', d: 0, p: 153, text: 'يمثّلُ الشكلُ المجاورُ أرضًا زراعيّةً على شكلِ شبهِ منحرفٍ (القاعدتان ١٠٠٠ م وَ ١٢٤٠ م، والارتفاعُ ١٠٢٤ م). احسبْ مساحةَ هذه الأرض.', html: trapFig(1000, 1240, 1024, 'م', {}) }), 153)],
  ex: [
    ['✅ تأكّدْ', 153, [triQ('١', 4, 3, { p: 153, html: triFig(4, 3, 'سم', { ax: 2 }) }), triQ('٢', 12.8, 16.5, { u: 'م', p: 153, html: triFig(12.8, 16.5, 'م', { ax: 12.8 + 0.01 }) }), trapQ('٣', 7, 15.6, 8, { u: 'ملم', p: 153, html: trapFig(7, 15.6, 8, 'ملم', {}) }),
      trapQ('٤', 15, 19, 12, { u: 'م', p: 153, text: 'رياضة: يمثّلُ الشكلُ المجاورُ ساحةً في فناءِ مدرسةٍ تُستعملُ لمزاولةِ ألعابٍ رياضيّة (القاعدتان ١٥ م وَ ١٩ م، والارتفاعُ ١٢ م). احسبْ مساحتَها.', html: trapFig(15, 19, 12, 'م', {}) })]],
    ['✍️ تدرّبْ وحلَّ المسائل (احسبْ مساحةَ كلٍّ من الأشكالِ الآتية، وقرّبِ الناتجَ إلى أقربِ عُشر)', 154, [
      triQ('٥', 21, 14, { p: 154, html: triFig(21, 14, 'سم', { ax: 15 }) }), triQ('٦', 9.6, 8, { u: 'ملم', p: 154, html: triFig(9.6, 8, 'ملم', { ax: 0 }) }),
      trapQ('٧', 2.1, 3.4, 2, { p: 154, text: 'احسبْ مساحةَ شبهِ المنحرفِ الذي قاعدتاه ٢٫١ سم وَ ٣٫٤ سم، وارتفاعُه ٢ سم. (قرّبْ إلى أقربِ عُشر)', html: trapFig(2.1, 3.4, 2, 'سم', {}) }),
      trapQ('٨', 17.75, 10.25, 8, { u: 'م', p: 154, html: trapFig(10.25, 17.75, 8, 'م', {}) }), triQ('٩', 16.7, 22, { p: 154, html: triFig(16.7, 22, 'سم', { ax: 0 }) }),
      trapQ('١٠', 15, 23, 8.5, { u: 'م', p: 154, html: trapFig(15, 23, 8.5, 'م', {}) }),
      triQ('١١', 175, 115, { u: 'كلم', p: 154, text: 'جغرافيا: منطقةُ جازان في المملكةِ العربيّةِ السعوديّةِ مثلّثةُ الشكلِ تقريبًا (القاعدةُ ١٧٥ كلم والارتفاعُ ١١٥ كلم). احسبِ المساحةَ التقريبيّةَ لها. (قرّبْ إلى أقربِ عُشر)', html: triFig(175, 115, 'كلم', { ax: 120 }) }),
      trapQ('١٢', 13, 15, 7, { u: 'م', p: 154, text: 'جبر: أوجدْ مساحةَ شبهِ منحرفٍ طولا قاعدتَيه ١٣ م، ١٥ م، وارتفاعُه ٧ م.' }),
      meta(num('١٣', 'جبر: احسبْ ارتفاعَ المثلثِ س، إذا كانت مساحتُه م = ١١٥٠٠ م² وقاعدتُه ١٨٤ م.', 125, { unit: 'م', p: 154, html: triFig(184, 125, 'م', { ax: 184 + .01, hl: 'س', bl: '١٨٤ م', cap: 'م = ١١٥٠٠ م²' }), sol: ['م = ½ ق س ← ١١٥٠٠ = ½ × ١٨٤ × س = ٩٢ س', 'س = ١١٥٠٠ ÷ ٩٢ = ١٢٥ م'] }), { k: 'val', e: '11500/(184/2)', v: 125 }),
      meta(num('١٤', 'جبر: احسبْ ارتفاعَ شبهِ المنحرفِ س، إذا كانت مساحتُه ٢٩١٨٥ سم² وقاعدتاه ٢٦٤ سم وَ ١٨٥ سم.', 130, { unit: 'سم', p: 154, html: trapFig(185, 264, 130, 'سم', { lh: 'س' }), sol: ['م = ½ س (٢٦٤ + ١٨٥) = ½ × ٤٤٩ × س = ٢٢٤٫٥ س', '٢٩١٨٥ = ٢٢٤٫٥ س ← س = ٢٩١٨٥ ÷ ٢٢٤٫٥ = ١٣٠ سم'] }), { k: 'val', e: '29185/((264+185)/2)', v: 130 }),
      open('١٥', 'ارسمْ مثلثًا غيرَ قائمِ الزاويةِ ومساحتُه أقلُّ من ١٢ سم²، ثمّ احسبْ مساحتَه.', 'مثلًا: مثلثٌ قاعدتُه ٦ سم وارتفاعُه ٣ سم ← م = ½ × ٦ × ٣ = ٩ سم² < ١٢ (والارتفاعُ عموديٌّ على القاعدةِ لكنّ زاويةَ المثلثِ غيرُ قائمة).', { p: 154 }),
      open('١٦', 'ارسمْ شبهَ منحرفٍ فيه زاويةٌ قائمةٌ ومساحتُه أكبرُ من ٤٠ سم²، ثمّ احسبْ مساحتَه.', 'مثلًا: قاعدتاه ٨ سم وَ ١٠ سم، وارتفاعُه ٩ سم (ضلعٌ جانبيٌّ عموديٌّ على القاعدتين) ← م = ½ × ٩ × ١٨ = ٨١ سم² > ٤٠.', { p: 154 }),
      fld('١٧', 'بنايات: يبيّنُ الشكلُ المجاورُ مخطّطَ بنايةٍ تجاريّةٍ مقامةٍ على قطعةِ أرضٍ شبهِ منحرفٍ (القاعدتان ٣٠ م وَ ٤٢ م، والارتفاعُ ٢٤ م، والبنايةُ مستطيلةٌ ١٥ م × ١٨٫٦ م). احسبِ المساحةَ الكلّيّةَ للأرض، ثمّ مساحةَ الأرضِ المحيطةِ بالبناية.', [['المساحةُ الكلّيّةُ للأرضِ (م²)', 864], ['مساحةُ الأرضِ المحيطةِ بالبناية (م²)', 585]], { p: 154, html: trapFig(30, 42, 24, 'م', {}), skill: 'comp', sol: ['مساحةُ الأرضِ = ½ × ٢٤ × (٣٠ + ٤٢) = ٨٦٤ م²', 'مساحةُ البنايةِ = ١٥ × ١٨٫٦ = ٢٧٩ م²', 'المساحةُ المحيطةُ = ٨٦٤ − ٢٧٩ = ٥٨٥ م²'] })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 155, [
      fld('١٨', 'تحدٍّ: أ ب جـ مثلثٌ طولُ قاعدتِه ٤ وحدات، وارتفاعُه ٨ وحدات. د هـ و مثلثٌ طولا قاعدتِه وارتفاعِه ضعفا طولَي قاعدةِ وارتفاعِ المثلثِ أ ب جـ. احسبْ مساحةَ كلٍّ منهما، ثمّ ناتجَ قسمةِ مساحةِ الكبيرِ على الصغير.', [['مساحةُ المثلثِ أ ب جـ', 16], ['مساحةُ المثلثِ د هـ و', 64], ['مساحةُ الكبيرِ ÷ مساحةِ الصغير', 4]], { p: 155, sol: ['أ ب جـ: ½ × ٤ × ٨ = ١٦', 'د هـ و: القاعدةُ ٨ والارتفاعُ ١٦ ← ½ × ٨ × ١٦ = ٦٤', 'نسبةُ القاعدتين ٢ : ١ أمّا نسبةُ المساحتين فهي ٤ : ١ (مربّعُ نسبةِ القاعدتين)'] }),
      open('١٩', 'اكتبْ: صِفِ العلاقةَ بين مساحتي متوازي الأضلاعِ والمثلثِ اللذين لهما نفسُ القاعدةِ والارتفاع.', 'مساحةُ المثلثِ تساوي نصفَ مساحةِ متوازي الأضلاع (م = ق ع للمتوازي، و م = ½ ق ع للمثلث).', { p: 155 })]],
    ['🎯 تدريبٌ على الاختبار', 155, [
      numCh('٢٠', 'ما مساحةُ المثلثِ س ص ع في الشكلِ الآتي؟ (ص س = ٤ سم، ص ع = ٦ سم والزاويةُ عند ص قائمة)', [24, 12, 10, 6], 12, { p: 155, f: v => NUM(v) + ' سم²', sol: ['م = ½ × ٦ × ٤ = ١٢ سم²'] }),
      meta(num('٢١', 'إجابةٌ قصيرة: ما مساحةُ قطعةِ الأرضِ المبيّنةِ في الشكلِ الآتي؟ (القاعدتان ٥٠ م وَ ٢٢٥ م، والارتفاعُ ٨٠ م)', 11000, { unit: 'م²', p: 155, html: trapFig(50, 225, 80, 'م', {}), sol: ['م = ½ × ٨٠ × (٥٠ + ٢٢٥) = ٤٠ × ٢٧٥ = ١١٠٠٠ م²'] }), { k: 'trap', a: 50, b: 225, h: 80, d: 0 })]],
    ['🔁 مراجعةٌ تراكميّة', 155, [
      meta(num('٢٢', 'هندسة: أوجدْ قيمةَ س في الشكلِ الرباعيّ الآتي: الزوايا ١٢٠° ، ١١٠° ، ٤٥° ، س°. (الدرس ٨-٦)', 85, { unit: '°', p: 155, sol: ['مجموعُ زوايا الشكلِ الرباعيّ ٣٦٠°', 'س = ٣٦٠ − (١٢٠ + ١١٠ + ٤٥) = ٣٦٠ − ٢٧٥ = ٨٥°'] }), { k: 'val', e: '360-(120+110+45)', v: 85 }),
      meta(num('٢٣', 'ما العددُ الذي يساوي ٥٦٪ من ٦٠٠؟ (قرّبْ إلى أقربِ عُشرٍ إذا لزم)', 336, { p: 155, sol: ['٠٫٥٦ × ٦٠٠ = ٣٣٦'] }), { k: 'val', e: '0.56*600', v: 336 }),
      meta(num('٢٤', 'ما النسبةُ المئويّةُ للعددِ ٢٤٫٥ من ٩٨؟ (قرّبْ إلى أقربِ عُشرٍ إذا لزم)', 25, { unit: '٪', p: 155, sol: ['٢٤٫٥ ÷ ٩٨ = ٠٫٢٥ = ٢٥٪'] }), { k: 'val', e: '24.5/98*100', v: 25 }),
      meta(num('٢٥', 'ما العددُ الذي ٤٥٪ منه يساوي ٧٢؟ (قرّبْ إلى أقربِ عُشرٍ إذا لزم)', 160, { p: 155, sol: ['٠٫٤٥ × ك = ٧٢ ← ك = ٧٢ ÷ ٠٫٤٥ = ١٦٠'] }), { k: 'val', e: '72/0.45', v: 160 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق (مفتاحُ ط في الحاسبة)', 155, [
      piQ('٢٦', 'استعملْ مفتاحَ ط: ط × ١٣. (قرّبْ إلى أقربِ عُشر)', 13, { p: 155 }), piQ('٢٧', 'استعملْ مفتاحَ ط: ط × ٢٩. (قرّبْ إلى أقربِ عُشر)', 29, { p: 155 }), piQ('٢٨', 'استعملْ مفتاحَ ط: ٢ × ط × ١٦. (قرّبْ إلى أقربِ عُشر)', 32, { p: 155 }), piQ('٢٩', 'استعملْ مفتاحَ ط: ٢ × ط × ٤٫٨. (قرّبْ إلى أقربِ عُشر)', 9.6, { p: 155 })]]],
  gens: ['tri', 'trap', 'trapx'] };

/* مجموعُ مساحاتٍ تقبلُ أكثرَ من قيمةٍ لـ ط (٣٫١٤ أو الحاسبة) */
function compA(tag, parts, o = {}) { const d = o.d ?? 1, u = o.u || 'سم', pis = o.pis || ['3.14', 'calc'];
  const val = pk => parts.reduce((s, p) => s + (p[0] === '-' ? -1 : 1) * partV(p, PV[pk]), 0), vals = pis.map(pk => rd(val(pk), d)), p0 = pis[0];
  const names = { r: 'مستطيل', t: 'مثلث', z: 'شبه منحرف', c: 'دائرة', sq: 'مربع' };
  const sol = o.sol || [...parts.map(p => `${p[0] === '-' ? 'نطرحُ ' : ''}مساحةُ ${p[1] === 'c' && p[3] ? (p[3][1] === 2 ? 'نصفِ الدائرة' : 'ربعِ الدائرة') : names[p[1]]} = ${NUM(r6(partV(p, PV[p0])))} ${U2(u)}`), `المجموعُ ≈ ${NUM(vals[0])} ${U2(u)}`];
  return meta(numA(tag, o.text || `احسبْ مساحةَ الشكلِ المركّب. (${TEN})`, vals, { unit: U2(u), p: o.p, html: o.html, skill: o.skill || 'comp', sol }), { k: 'sum', parts, d, pis }); }

/* ═════════ استكشاف ٩-٢: محيطُ الدائرة (ص ١٥٦) ═════════ */
units.x9b = { kind: 'explore', title: 'استكشاف: محيط الدائرة', idea: 'أستكشفُ العلاقةَ بين محيطِ الدائرةِ وقطرِها.',
  intro: [{ h: 'نشاط: قياسُ محيطِ الدائرةِ وقطرِها', p: 156, html: '<p>أحضرْ ثلاثةَ أجسامٍ دائريّةٍ (كأسًا، علبةً، قرصًا). قِسْ قطرَ كلٍّ منها بالمسطرة، ثمّ قِسْ محيطَه بلفِّ خيطٍ حولَه وقياسِ طولِه، وسجّلِ النتائجَ في جدولٍ، ثمّ اقسمْ المحيطَ على القطر.</p>' + circFig(1, true, 'ق', { l: 'ق' }) },
    { tag: 'إثراء', h: '⭕ أداةُ الدائرة: المحيطُ ÷ القطرِ ≈ ط', tool: el => circTool(el) }],
  ex: [['🔎 حلّلِ النتائج', 156, [
    open('١', 'انظرْ إلى الجدولِ الذي سجّلتَ فيه قياساتِك: ماذا تلاحظُ على نسبةِ المحيطِ إلى القطرِ في الأجسامِ الثلاثة؟', 'تكادُ تكونُ النسبةُ ثابتةً في الأجسامِ كلِّها وتقاربُ ٣٫١٤ (وهي العددُ ط).', { p: 156 }),
    numA('٢', 'قدّرْ محيطَ دائرةٍ قطرُها ١٨ سم باستعمالِ ط ≈ ٣٫١٤. (قرّبْ إلى أقربِ عُشر)', [rd(18 * 3.14, 1)], { p: 156, unit: 'سم', sol: ['المحيطُ ≈ ٣٫١٤ × ١٨ = ٥٦٫٥٢ ≈ ٥٦٫٥ سم'] }),
    pickCh('٣', 'خمِّنْ: اكتبْ قاعدةً تربطُ محيطَ الدائرةِ «مح» بقطرِها «ق».', ['مح = ط × ق', 'مح = ق + ط', 'مح = ط ÷ ق', 'مح = ق²'], 0, { p: 156, sol: ['المحيطُ ÷ القطرِ = ط ← مح = ط ق'] }),
    circC('٤', 45, true, { p: 156, pi: '3.14', text: 'استعملِ القاعدةَ التي كتبتَها لإيجادِ محيطِ دائرةٍ قطرُها ٤٥ سم. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' })]]],
  gens: ['circC'] };

/* ═════════ ٩-٢ محيطُ الدائرة (ص ١٥٧–١٦١) ═════════ */
units['9-2'] = { kind: 'lesson', title: 'محيط الدائرة', idea: 'أجدُ محيطَ الدائرة.',
  vocab: [['الدائرة', 'مجموعةُ نقاطٍ في المستوى تبعدُ بعدًا ثابتًا عن نقطةٍ ثابتةٍ تُسمّى المركز.'], ['المحيط', 'طولُ المنحنى المغلقِ الذي يحدُّ الدائرة.'], ['القطر', 'قطعةٌ مستقيمةٌ تمرُّ بالمركزِ وطرفاها على الدائرة.'], ['نصف القطر', 'قطعةٌ مستقيمةٌ طرفاها المركزُ ونقطةٌ على الدائرة.'], ['ط (باي)', 'النسبةُ بين محيطِ الدائرةِ وقطرِها، وتساوي تقريبًا ٣٫١٤ أو ٢٢/٧.']],
  readyText: 'أستعيدُ: القطرُ ضعفُ نصفِ القطر، ونسبةُ المحيطِ إلى القطرِ في أيّ دائرةٍ هي العددُ ط.',
  ready: [calcN('🔹', '2*7', 'إذا كان نصفُ قطرِ دائرةٍ ٧ سم، فما طولُ قطرِها؟', 14, { p: 157, sol: ['القطرُ = ٢ × نصفِ القطرِ = ٢ × ٧ = ١٤ سم'] })],
  intro: [{ h: 'محيطُ الدائرة', p: 157, html: KB('محيطُ الدائرة', '<p><b>التعبيرُ اللفظيّ:</b> محيطُ الدائرةِ (مح) يساوي حاصلَ ضربِ ط في طولِ القطر؛ أو ضعفَ حاصلِ ضربِ ط في نصفِ القطر.</p><p><b>الرموز:</b> مح = ط ق &nbsp; أو &nbsp; مح = ٢ ط نق</p>') + '<p>استعملْ ٣٫١٤ قيمةً تقريبيّةً لـ ط، أو ٢٢/٧ إذا كان نصفُ القطرِ أو القطرُ من مضاعفاتِ ٧.</p>' + circFig(1, true, '', { l: 'ق' }) },
    { tag: 'إثراء', h: '⭕ أداةُ الدائرة', tool: el => circTool(el) }],
  examples: [
    W('مثال ١ من واقعِ الحياة: ساعةُ مكّةَ المكرّمة', 157, 'يبلغُ قطرُ ساعةِ أبراجِ البيتِ في مكّةَ المكرّمةِ ٤٦ م تقريبًا. احسبْ محيطَها مقرّبًا الناتجَ إلى أقربِ عُشر. (ط ≈ ٣٫١٤)', [['صيغةُ المحيط', 'مح = ط ق'], ['عوِّضْ', 'مح ≈ ٣٫١٤ × ٤٦'], ['اضرب', '= ١٤٤٫٤٤'], ['إذن', 'محيطُ الساعةِ ≈ ١٤٤٫٤ م']], { html: circFig(46, true, 'م', {}) }),
    cfu(circC('تحقّق من فهمك (أ)', 4, false, { u: 'م', p: 158, pi: '3.14', html: circFig(4, false, 'م', {}), text: 'أوجدْ محيطَ الدائرةِ التي نصفُ قطرِها ٤ م. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }), 158),
    cfu(circC('تحقّق من فهمك (ب)', 175, true, { u: 'سم', p: 158, pi: '3.14', text: 'أوجدْ محيطَ الدائرةِ التي قطرُها ١٧٥ سم. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }), 158),
    W('مثال ٢: استعمالُ ٢٢/٧', 158, 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ٢١ سم. (ط ≈ ٢٢/٧)', [['صيغةُ المحيط', 'مح = ٢ ط نق'], ['عوِّضْ', 'مح ≈ ٢ × ٢٢/٧ × ٢١'], ['اختصرْ ٢١ مع ٧', '= ٢ × ٢٢ × ٣'], ['اضرب', '= ١٣٢'], ['إذن', 'المحيطُ ≈ ١٣٢ سم']], { html: circFig(21, false, 'سم', {}) }),
    cfu(circC('تحقّق من فهمك (جـ)', 70, true, { u: 'م', p: 159, pi: '22/7', text: 'أوجدْ محيطَ الدائرةِ التي قطرُها ٧٠ م. (ط ≈ ٢٢/٧)' }), 159),
    cfu(meta(num('تحقّق من فهمك (د)', 'أوجدْ محيطَ الدائرةِ التي نصفُ قطرِها ٧/٨ سم. (ط ≈ ٢٢/٧، قرّبْ إلى أقربِ عُشر)', rd(2 * 22 / 7 * 7 / 8, 1), { unit: 'سم', p: 159, skill: 'circC', sol: ['مح = ٢ × ٢٢/٧ × ٧/٨ = ٤٤/٨ = ٥٫٥ سم'] }), { k: 'val', e: '2*(22/7)*(7/8)', v: rd(2 * 22 / 7 * 7 / 8, 1), d: 1 }), 159)],
  ex: [
    ['✅ تأكّدْ (أوجدْ محيطَ كلِّ دائرةٍ فيما يأتي، وقرّبِ الناتجَ إلى أقربِ عُشر)', 159, [
      circC('١', 5, false, { u: 'سم', p: 159, pi: '3.14', html: circFig(5, false, 'سم', {}) }), circC('٢', 11.7, true, { u: 'م', p: 159, pi: '3.14', html: circFig(11.7, true, 'م', {}) }), circC('٣', 14, true, { u: 'م', p: 159, pi: '22/7', html: circFig(14, true, 'م', {}) }), circC('٤', 42, false, { u: 'سم', p: 159, pi: '22/7', html: circFig(42, false, 'سم', {}) }),
      circC('٥', 21.4, false, { u: 'سم', p: 159, pi: '3.14', text: 'ساعاتٌ: عقربُ الدقائقِ في ساعةِ حائطٍ يرسمُ دائرةً نصفُ قطرِها ٢١٫٤ سم. ما محيطُ هذه الدائرة؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 160, [
      circC('٦', 16, true, { u: 'م', p: 160, pi: '3.14', html: circFig(16, true, 'م', {}) }), circC('٧', 5.8, false, { u: 'كلم', p: 160, pi: '3.14', html: circFig(5.8, false, 'كلم', {}) }), circC('٨', 7, false, { u: 'سم', p: 160, pi: '22/7', html: circFig(7, false, 'سم', {}) }),
      meta(num('٩', 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ١ ٣/٤ سم. (ط ≈ ٢٢/٧)', 11, { unit: 'سم', p: 160, skill: 'circC', sol: ['مح = ٢ × ٢٢/٧ × ١٫٧٥ = ٢ × ٢٢ × ٠٫٢٥ = ١١ سم'] }), { k: 'val', e: '2*(22/7)*1.75', v: 11 }),
      meta(num('١٠', 'أوجدْ محيطَ دائرةٍ قطرُها ١٠ ١/٢ سم. (ط ≈ ٢٢/٧)', 33, { unit: 'سم', p: 160, skill: 'circC', sol: ['مح = ٢٢/٧ × ١٠٫٥ = ٢٢ × ١٫٥ = ٣٣ سم'] }), { k: 'val', e: '(22/7)*10.5', v: 33 }),
      circC('١١', 15.1, true, { u: 'م', p: 160, pi: '3.14' }),
      meta(num('١٢', 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ٩ ٥/٨ سم. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)', rd(2 * 3.14 * 9.625, 1), { unit: 'سم', p: 160, skill: 'circC', sol: ['٩ ٥/٨ = ٩٫٦٢٥', 'مح ≈ ٢ × ٣٫١٤ × ٩٫٦٢٥ = ٦٠٫٤٤٥ ≈ ٦٠٫٤ سم'] }), { k: 'val', e: '2*3.14*9.625', v: rd(2 * 3.14 * 9.625, 1), d: 1 }),
      meta(num('١٣', 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ٤ ١/٥ دسم. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)', rd(2 * 3.14 * 4.2, 1), { unit: 'دسم', p: 160, skill: 'circC', sol: ['٤ ١/٥ = ٤٫٢', 'مح ≈ ٢ × ٣٫١٤ × ٤٫٢ = ٢٦٫٣٧٦ ≈ ٢٦٫٤ دسم'] }), { k: 'val', e: '2*3.14*4.2', v: rd(2 * 3.14 * 4.2, 1), d: 1 }),
      circC('١٤', 2.5, true, { u: 'م', p: 160, pi: '3.14' }),
      circC('١٥', 6, false, { u: 'م', p: 160, pi: '3.14', text: 'مسبح: يرادُ تثبيتُ إطارٍ من الألمنيومِ حولَ حافّةِ مسبحٍ دائريٍّ نصفُ قطرِه ٦ م. ما طولُ الإطارِ اللازم؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }),
      circC('١٦', 8, true, { u: 'سم', p: 160, pi: '3.14', text: 'علبةٌ أسطوانيّةٌ قطرُها ٨ سم. ما محيطُ قاعدتِها؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }),
      circC('١٧', 3.25, false, { u: 'سم', p: 160, pi: '3.14', text: 'علبةٌ أسطوانيّةٌ نصفُ قطرِها ٣٫٢٥ سم. ما محيطُ قاعدتِها؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }),
      meta(num('١٨', 'علبةٌ أسطوانيّةٌ قطرُها ١٥ ١/٢ سم. ما محيطُ قاعدتِها؟ (ط ≈ ٢٢/٧، قرّبْ إلى أقربِ عُشر)', rd(22 / 7 * 15.5, 1), { unit: 'سم', p: 160, skill: 'circC', sol: ['مح ≈ ٢٢/٧ × ١٥٫٥ = ٤٨٫٧١٤ ≈ ٤٨٫٧ سم'] }), { k: 'val', e: '(22/7)*15.5', v: rd(22 / 7 * 15.5, 1), d: 1 }),
      open('١٩', 'نشاطٌ عمليّ: قِسْ محيطَ جسمٍ دائريٍّ (كوب أو علبة) باستعمالِ خيطٍ ومسطرة، وقِسْ قطرَه.', 'اللفُّ حولَ الجسمِ بالخيطِ ثمّ قياسُ طولِ الخيطِ يعطي المحيطَ، والقطرُ يُقاسُ من أبعدِ نقطتين على الحافّةِ مارًّا بالمركز.', { p: 160 }),
      open('٢٠', 'احسبِ المحيطَ بالصيغةِ للجسمِ نفسِه وقارنْه بقياسِك.', 'يتقاربُ الناتجان؛ والفرقُ البسيطُ سببُه أخطاءُ القياس.', { p: 160 }),
      open('٢١', 'فسِّرْ سببَ اختلافِ قياسِك عن الناتجِ الحسابيّ إن وُجد.', 'قد يكونُ السببُ عدمَ دقّةِ لفِّ الخيطِ أو قراءةِ المسطرة أو تقريبَ قيمةِ ط.', { p: 160 })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 161, [
      meta(num('٢٢', 'جبر: محيطُ دائرةٍ ٢٥ سم. أوجدْ قطرَها مقرّبًا إلى أقربِ عُشر. (ط ≈ ٣٫١٤)', rd(25 / 3.14, 1), { unit: 'سم', p: 161, skill: 'circD', sol: ['مح = ط ق ← ٢٥ ≈ ٣٫١٤ × ق', 'ق ≈ ٢٥ ÷ ٣٫١٤ = ٧٫٩٦ ≈ ٨٫٠ سم'] }), { k: 'val', e: '25/3.14', v: rd(25 / 3.14, 1), d: 1 }),
      meta(num('٢٣', 'جبر: محيطُ دائرةٍ ٤٨ سم. أوجدْ نصفَ قطرِها مقرّبًا إلى أقربِ عُشر. (ط ≈ ٣٫١٤)', rd(48 / (2 * 3.14), 1), { unit: 'سم', p: 161, skill: 'circD', sol: ['مح = ٢ ط نق ← ٤٨ ≈ ٢ × ٣٫١٤ × نق', 'نق ≈ ٤٨ ÷ ٦٫٢٨ = ٧٫٦٤ ≈ ٧٫٦ سم'] }), { k: 'val', e: '48/(2*3.14)', v: rd(48 / (2 * 3.14), 1), d: 1 }),
      meta(num('٢٤', 'دراجةٌ أحاديّةُ العجلةِ نصفُ قطرِ عجلتِها ٢٤٫٥ سم. كم مترًا تقطعُ إذا دارتِ العجلةُ ٥ دوراتٍ كاملة؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)', rd(5 * 2 * 3.14 * 24.5 / 100, 1), { unit: 'م', p: 161, skill: 'circC', sol: ['محيطُ العجلةِ ≈ ٢ × ٣٫١٤ × ٢٤٫٥ = ١٥٣٫٨٦ سم', 'في ٥ دوراتٍ: ١٥٣٫٨٦ × ٥ = ٧٦٩٫٣ سم ≈ ٧٫٧ م'] }), { k: 'val', e: '5*2*3.14*24.5/100', v: rd(5 * 2 * 3.14 * 24.5 / 100, 1), d: 1 }),
      circC('٢٥', 60, true, { u: 'م', p: 161, pi: '3.14', text: 'دوّار: قطرُ دوّارٍ في أحدِ الشوارعِ ٦٠ م. ما محيطُه؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }),
      open('٢٦', 'مسألةٌ مفتوحةٌ: ارسمْ دائرتين مختلفتين وقدّرْ محيطَ كلٍّ منهما بقياسِ القطر، ثمّ تحقّقْ.', 'محيطُ كلِّ دائرةٍ ≈ ٣٫١٤ × قطرِها.', { p: 161 }),
      open('٢٧', 'مسألةٌ مفتوحةٌ: اكتبْ مسألةً من واقعِ الحياةِ تحتاجُ إلى حسابِ محيطِ دائرة، وحلَّها.', 'مثلًا: كم مترًا من الشريطِ اللاصقِ يلزمُ لتحديدِ حافّةِ طاولةٍ دائريّةٍ قطرُها ١٫٢ م؟ ← ٣٫١٤ × ١٫٢ ≈ ٣٫٨ م.', { p: 161 }),
      pickCh('٢٨', 'اكتشفِ الخطأ / اكتبْ: بيّنْ كيف تكتبُ صيغةَ المحيطِ بدلالةِ نصفِ القطرِ «س».', ['مح = ٢ ط س', 'مح = ط س²', 'مح = ط س', 'مح = ٤ ط س'], 0, { p: 161, sol: ['القطرُ = ٢ س، فالمحيطُ = ط × ٢ س = ٢ ط س'] }),
      pickCh('٢٩', 'تحدٍّ: ماذا يحدثُ لمحيطِ الدائرةِ إذا ضوعفَ نصفُ قطرِها؟', ['يتضاعفُ المحيط', 'يصيرُ أربعةَ أمثاله', 'لا يتغيّر', 'ينقصُ إلى النصف'], 0, { p: 161, sol: ['مح = ٢ ط نق؛ فإذا ضوعفَ نق ضوعفَ المحيط'] })]],
    ['🎯 تدريبٌ على الاختبار', 161, [
      pickCh('٣٠', 'ما محيطُ دائرةٍ قطرُها ١٨ وحدةً؟', ['٢ × ٩ × ط', '٩² × ط', '٣٦ × ط²', '١٨ + ط'], 0, { p: 161, sol: ['نق = ٩ ← مح = ٢ × ٩ × ط'] }),
      numCh('٣١', 'ساعةٌ قطرُها ٥ بوصات. أيُّ القيمِ الآتيةِ أقربُ إلى محيطِها؟ (ط ≈ ٣٫١٤)', [7.9, 15.7, 31.4, 78.5], 15.7, { p: 161, f: v => NUM(v) + ' بوصة', sol: ['مح ≈ ٣٫١٤ × ٥ = ١٥٫٧ بوصة'] })]],
    ['🔁 مراجعةٌ تراكميّة', 161, [
      trapQ('٣٢', 2.4, 3.8, 1.2, { u: 'م', p: 161, text: 'أوجدْ مساحةَ شبهِ المنحرفِ الذي قاعدتاه ٢٫٤ م وَ ٣٫٨ م وارتفاعُه ١٫٢ م. (قرّبْ إلى أقربِ عُشر)' }),
      meta(num('٣٣', 'احتمال: اختيرَ عددٌ عشوائيًّا من ١ إلى ٥٠. ما عددُ الأعدادِ الأوّليّةِ بينها؟ (ثمّ احتمالُ الأوّليّ = عددُها ÷ ٥٠)', 15, { p: 161, skill: 'prob', sol: ['الأوّليّة: ٢، ٣، ٥، ٧، ١١، ١٣، ١٧، ١٩، ٢٣، ٢٩، ٣١، ٣٧، ٤١، ٤٣، ٤٧ = ١٥ عددًا', 'الاحتمالُ = ١٥/٥٠ = ٣/١٠'] }), { k: 'prime', n: 50, v: 15 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق (قرّبْ إلى أقربِ عُشر)', 161, [
      piQ('٣٤', 'ط × ٥²', 25, { p: 161 }), piQ('٣٥', 'ط × ٧²', 49, { p: 161 }), piQ('٣٦', 'ط × ٢٫٤²', 5.76, { p: 161 }), piQ('٣٧', 'ط × ٤٫٥²', 20.25, { p: 161 })]]],
  gens: ['circC', 'circCd', 'circR'] };

/* ═════════ ٩-٣ مساحةُ الدائرة (ص ١٦٢–١٦٦) ═════════ */
units['9-3'] = { kind: 'lesson', title: 'مساحة الدائرة', idea: 'أجدُ مساحةَ الدائرة.',
  vocab: [['مساحة الدائرة', 'عددُ الوحداتِ المربّعةِ التي تغطّي سطحَ الدائرة.'], ['نصف الدائرة', 'نصفُ الدائرةِ المقطوعُ بقطرِها.']],
  readyText: 'أستعيدُ: القوةُ الثانيةُ لعددٍ هي ناتجُ ضربِه في نفسِه، مثلًا ٥² = ٢٥.',
  ready: [calcN('🔹', '4.5**2', 'احسبْ ٤٫٥²', 20.25, { p: 162, sol: ['٤٫٥ × ٤٫٥ = ٢٠٫٢٥'] })],
  intro: [{ h: 'مساحةُ الدائرة', p: 162, html: KB('مساحةُ الدائرة', '<p><b>التعبيرُ اللفظيّ:</b> مساحةُ الدائرةِ (م) تساوي حاصلَ ضربِ ط في مربّعِ نصفِ القطر.</p><p><b>الرموز:</b> م = ط نق²</p>') + '<p>إذا أُعطيَ القطرُ فاقسمْه على ٢ لتحصلَ على نصفِ القطرِ قبلَ التعويض.</p>' + circFig(1, false, '', { l: 'نق' }) },
    { tag: 'إثراء', h: '⭕ أداةُ الدائرة', tool: el => circTool(el) }],
  examples: [
    W('مثال ١: مساحةُ دائرةٍ نصفُ قطرِها معلوم', 162, 'أوجدْ مساحةَ دائرةٍ نصفُ قطرِها ٢ سم، وقرّبِ الناتجَ إلى أقربِ عُشر.', [['صيغةُ المساحة', 'م = ط نق²'], ['عوِّضْ', 'م = ط × ٢²'], ['اضرب', '= ٤ ط ≈ ١٢٫٥٦٦'], ['إذن', 'المساحةُ ≈ ١٢٫٦ سم²']], { html: circFig(2, false, 'سم', {}) }),
    cfu(circA('تحقّق من فهمك (أ)', 3.2, false, { u: 'سم', p: 163, html: circFig(3.2, false, 'سم', {}) }), 163),
    W('مثال ٢ من واقعِ الحياة: قطعةٌ نقديّة', 163, 'قطرُ قطعةٍ نقديّةٍ من فئةِ الريالِ الواحد ٢٤ مم. أوجدْ مساحةَ سطحِها مقرّبًا إلى أقربِ عُشر.', [['نصفُ القطر', 'نق = ٢٤ ÷ ٢ = ١٢ مم'], ['صيغةُ المساحة', 'م = ط نق²'], ['عوِّضْ', 'م = ط × ١٢² = ١٤٤ ط'], ['استعملْ مفتاحَ ط', '≈ ٤٥٢٫٣٨٩'], ['إذن', 'المساحةُ ≈ ٤٥٢٫٤ مم²']], { html: circFig(24, true, 'مم', {}) }),
    cfu(circA('تحقّق من فهمك (ب)', 9, true, { u: 'م', p: 163, text: 'مسبح: أوجدْ مساحةَ مسبحٍ دائريٍّ قطرُه ٩ م. (قرّبْ إلى أقربِ عُشر)', html: circFig(9, true, 'م', {}) }), 163),
    W('مثال ٣: نصفُ دائرة', 164, 'أيُّ القيمِ الآتيةِ أقربُ إلى مساحةِ نصفِ دائرةٍ قطرُها ١٦ سم؟ (أ) ١٠٠ سم²', [['نصفُ القطر', 'نق = ١٦ ÷ ٢ = ٨ سم'], ['مساحةُ الدائرةِ كاملة', 'م = ط × ٨² = ٦٤ ط ≈ ٢٠١'], ['نصفُها', '٢٠١ ÷ ٢ ≈ ١٠٠٫٥'], ['إذن', 'الإجابةُ الصحيحةُ هي (أ)']], { html: geo([{ t: 'semi', c: [0, 0], r: 8 }, { t: 'txt', p: [0, 0], s: '١٦ سم', dy: 16 }], { alt: 'نصف دائرة قطرها ١٦ سم', w: 240, h: 130 }) }),
    cfu(compA('تحقّق من فهمك (جـ)', [['+', 'c', 10], ['-', 'c', 7]], { d: 0, u: 'سم', p: 164, text: 'ما مقدارُ الفرقِ التقريبيّ بين مساحتَي دائرتين نصفا قطرَيهما ١٠ سم وَ ٧ سم؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)' }), 164)],
  ex: [
    ['✅ تأكّدْ (أوجدْ مساحةَ كلِّ دائرةٍ، وقرّبِ الناتجَ إلى أقربِ عُشر)', 164, [
      circA('١', 5, false, { u: 'سم', p: 164, html: circFig(5, false, 'سم', {}) }), circA('٢', 6, false, { u: 'م', p: 164, html: circFig(6, false, 'م', {}) }), circA('٣', 16, true, { u: 'م', p: 164, html: circFig(16, true, 'م', {}) }), circA('٤', 13, true, { u: 'سم', p: 164, html: circFig(13, true, 'سم', {}) }),
      circA('٥', 14, false, { u: 'سم', p: 164, f: [1, 4], pi: '22/7', d: 0, text: 'أوجدْ مساحةَ ربعِ دائرةٍ نصفُ قطرِها ١٤ سم. (ط ≈ ٢٢/٧)' })]],
    ['✍️ تدرّبْ وحلَّ المسائل (قرّبِ الناتجَ إلى أقربِ عُشر)', 165, [
      circA('٦', 8, false, { u: 'سم', p: 165 }), circA('٧', 3, false, { u: 'م', p: 165 }), circA('٨', 11, true, { u: 'دسم', p: 165 }), circA('٩', 17, true, { u: 'سم', p: 165 }), circA('١٠', 2.4, false, { u: 'م', p: 165 }), circA('١١', 3.2, false, { u: 'مم', p: 165 }),
      circA('١٢', 8.4, true, { u: 'م', p: 165 }), circA('١٣', 12.6, true, { u: 'سم', p: 165 }), circA('١٤', 4.5, false, { u: 'سم', p: 165, text: 'أوجدْ مساحةَ دائرةٍ نصفُ قطرِها ٤ ١/٢ سم. (قرّبْ إلى أقربِ عُشر)' }),
      circA('١٥', 3.75, false, { u: 'م', p: 165, text: 'أوجدْ مساحةَ دائرةٍ نصفُ قطرِها ٣ ٣/٤ م. (قرّبْ إلى أقربِ عُشر)' }), circA('١٦', 9.5, true, { u: 'كلم', p: 165, text: 'أوجدْ مساحةَ دائرةٍ قطرُها ٩ ١/٢ كلم. (قرّبْ إلى أقربِ عُشر)' }), circA('١٧', 20.75, true, { u: 'م', p: 165, text: 'أوجدْ مساحةَ دائرةٍ قطرُها ٢٠ ٣/٤ م. (قرّبْ إلى أقربِ عُشر)' }),
      circA('١٨', 9, false, { u: 'م', p: 165, text: 'ريّ: يغطّي رشّاشُ ريٍّ دائرةً نصفُ قطرِها ٩ م. ما مساحةُ المنطقةِ التي يرويها؟ (قرّبْ إلى أقربِ عُشر)' }),
      circA('١٩', 7, false, { u: 'م', p: 165, text: 'سجّاد: غرفةٌ دائريّةٌ نصفُ قطرِها ٧ م تُغطّى بالسجّاد. ما مساحةُ السجّاد اللازمة؟ (قرّبْ إلى أقربِ عُشر)' }),
      circA('٢٠', 8, true, { u: 'سم', p: 165, text: 'قرصٌ مدمجٌ قطرُه ٨ سم. ما مساحةُ سطحِه؟ (قرّبْ إلى أقربِ عُشر)' }), circA('٢١', 5.9, false, { u: 'م', p: 165 }),
      estF('٢٢', 'قدّرْ مساحةَ دائرةٍ قطرُها ١٣٫٨ مم، بتقريبِ القطرِ إلى ١٤ وط إلى ٣.', Math.PI * 6.9 * 6.9, 0.2, '≈ ١٥٠ مم² (الدقيقُ ≈ ١٤٩٫٦)', { p: 165, sol: ['نق ≈ ٧ ← م ≈ ٣ × ٤٩ = ١٤٧', 'والمساحةُ الدقيقةُ ≈ ١٤٩٫٦ مم²'] }),
      open('٢٣', 'نشاطٌ عمليّ: ارسمْ دائرةً نصفُ قطرِها ٣ وحداتٍ على ورقةِ مربّعات، وعُدَّ المربّعاتِ التامّةَ داخلَها.', 'يُعدُّ نحوُ ٢٤ مربّعًا تامًّا داخلَ الدائرة (بحسبِ الرسم).', { p: 165 }),
      open('٢٤', 'عُدَّ المربّعاتِ غيرَ التامّةِ، ثمّ قدّرْ مجموعَها.', 'نقدّرُ كلَّ مربّعين ناقصين بمربّعٍ كاملٍ تقريبًا، ثمّ نجمعُ مع التامّة.', { p: 165 }),
      open('٢٥', 'قارنْ تقديرَك بمساحةِ الدائرةِ المحسوبةِ بالصيغةِ ط نق² = ٢٨٫٣ وحدة².', 'تتقاربُ القيمتان.', { p: 165 }),
      open('٢٦', 'ماذا تلاحظُ؟', 'العدُّ تقريبٌ أمّا الصيغةُ فتعطي المساحةَ الدقيقة.', { p: 165 })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 166, [
      compA('٢٧', [['+', 'c', 4.3, [1, 2]]], { u: 'م', p: 166, text: 'أوجدْ مساحةَ نصفِ دائرةٍ قطرُها ٨٫٦ م. (قرّبْ إلى أقربِ عُشر)' }),
      meta(ch('٢٨', 'مثلثٌ قاعدتُه ١٠٠ وحدةٍ وارتفاعُه ١٠٠ وحدةٍ ودائرةٌ قطرُها ١٠٠ وحدةٍ. أيُّهما مساحتُه أكبر؟ (مساحةُ المثلثِ ٥٠٠٠، ومساحةُ الدائرةِ ≈ ٧٨٥٤)', ['الدائرة', 'المثلث', 'متساويتان'], 0, { p: 166, sol: ['المثلثُ: ½ × ١٠٠ × ١٠٠ = ٥٠٠٠', 'الدائرةُ: ط × ٥٠² ≈ ٧٨٥٤', 'الدائرةُ أكبر'] }), { k: 'cmp', a: 5000, b: Math.PI * 2500 }),
      circA('٢٩', 128, false, { u: 'كلم', p: 166, d: 0, text: 'جغرافيا: يبلغُ نصفُ قطرِ بحيرةٍ دائريّةٍ تقريبًا ١٢٨ كلم. أوجدْ مساحتَها التقريبيّة. (قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
      pickCh('٣٠', 'تحدٍّ: إذا ضوعفَ نصفُ قطرِ دائرةٍ ثلاثَ مرّات، فكم مرّةً تتضاعفُ مساحتُها؟', ['٩ مرّات', '٣ مرّات', '٦ مرّات', '٢٧ مرّة'], 0, { p: 166, sol: ['م = ط (٣ نق)² = ٩ ط نق²'] }),
      compA('٣١', [['+', 'c', 6], ['-', 'c', 4]], { u: 'م', p: 166, text: 'حلقةٌ: قطرُها الخارجيّ ١٢ م وقطرُها الداخليّ ٨ م. أوجدْ مساحةَ الحلقة. (قرّبْ إلى أقربِ عُشر)' }),
      compA('٣٢', [['+', 'sq', 5.25], ['-', 'c', 2.625]], { u: 'مم', p: 166, text: 'مربّعٌ طولُ ضلعِه ٥٫٢٥ مم رُسمتْ بداخلِه دائرةٌ تمسُّ أضلاعَه. أوجدْ مساحةَ الجزءِ المظلّلِ بين المربّعِ والدائرة. (قرّبْ إلى أقربِ عُشر)' }),
      compA('٣٣', [['+', 'c', 6.25], ['-', 'c', 1.75], ['-', 'c', 1.75]], { u: 'سم', p: 166, text: 'دائرةٌ قطرُها ١٢٫٥ سم قُصَّ منها دائرتان قطرُ كلٍّ منهما ٣٫٥ سم. أوجدْ مساحةَ الجزءِ المتبقّي. (قرّبْ إلى أقربِ عُشر)' }),
      pickCh('٣٤', 'اكتشفِ الخطأ: قالَ سعودٌ إنّ مساحةَ دائرةٍ قطرُها ١٦ سم هي ط × ١٦²، وقالَ مشعلٌ إنّها ط × ٨². أيُّهما إجابتُه صحيحة؟', ['مشعل؛ لأنّ نصفَ القطرِ ٨', 'سعود؛ لأنّ القطرَ ١٦', 'كلاهما صحيح', 'كلاهما خاطئ'], 0, { p: 166, sol: ['م = ط نق² ونق = ١٦ ÷ ٢ = ٨ ← م = ط × ٦٤ ≈ ٢٠١ سم²', 'استعملَ سعودٌ القطرَ بدلَ نصفِ القطر'] }),
      open('٣٥', 'اكتبْ: اشرحْ لماذا يُستعملُ نصفُ القطرِ لا القطرُ في صيغةِ مساحةِ الدائرة.', 'لأنّ المساحةَ تُحسبُ من ط نق²؛ والقطرُ ضعفُ نصفِ القطرِ فتصبحُ المساحةُ أربعةَ أمثالِها إن استُعملَ القطرُ خطأً.', { p: 166 })]],
    ['🎯 تدريبٌ على الاختبار', 166, [
      pickCh('٣٦', 'ما مساحةُ دائرةٍ قطرُها ١٤ وحدةً؟', ['٤٩ ط', '١٤ ط', '٧ ط', '١٩٦ ط'], 0, { p: 166, sol: ['نق = ٧ ← م = ط × ٧² = ٤٩ ط'] }),
      compA('٣٧', [['+', 'c', 1.95, [1, 2]]], { d: 0, u: 'سم', p: 166, text: 'ما مساحةُ نصفِ دائرةٍ نصفُ قطرِها ١٫٩٥ سم؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
      pickCh('٣٨', 'أيُّ الأشكالِ الآتيةِ مساحتُه أقربُ إلى ١٠٠ وحدة؟ (١: مستطيلٌ ٨ × ١٢، ٢: مثلثٌ ١٢ × ٧٫٥، ٣: نصفُ دائرةٍ نصفُ قطرِها ١٢، ٤: شبهُ منحرفٍ قاعدتاه ١٠ و٦ وارتفاعُه ١٢)', ['١ و٤ (٩٦ لكلٍّ منهما)', '٢ فقط (٤٥)', '٣ فقط (≈ ٢٢٦)', '٢ و٣'], 0, { p: 166, sol: ['١: ٨ × ١٢ = ٩٦', '٢: ½ × ١٢ × ٧٫٥ = ٤٥', '٣: ½ × ط × ١٢² ≈ ٢٢٦', '٤: ½ × ١٢ × (١٠ + ٦) = ٩٦'] })]],
    ['🔁 مراجعةٌ تراكميّة', 166, [
      circC('٣٩', 8, false, { u: 'مم', p: 166, pi: '3.14', text: 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ٨ مم. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }), triQ('٤٠', 21, 27, { u: 'سم', p: 166, text: 'أوجدْ مساحةَ مثلثٍ قاعدتُه ٢١ سم وارتفاعُه ٢٧ سم. (قرّبْ إلى أقربِ عُشر)' })]],
    ['📌 الاستعدادُ للدرسِ اللاحق', 166, [
      calcN('٤١', '8.5**2', 'احسبْ ٨٫٥²', 72.25, { p: 166 }), calcN('٤٢', '3.14*6**2', 'احسبْ ٣٫١٤ × ٦²', 113.04, { p: 166 }), calcN('٤٣', '0.5*5.4**2+11', 'احسبْ ½ × ٥٫٤² + ١١', 25.58, { p: 166 }), calcN('٤٤', '0.5*7**2+9*14', 'احسبْ ½ × ٧² + ٩ × ١٤', 150.5, { p: 166 })]]],
  gens: ['circA', 'circAd', 'semiA'] };

/* ═════════ ٩-٤ استراتيجيةُ حلِّ المسألة: حلُّ مسألةٍ أبسط (ص ١٦٧–١٦٨) ═════════ */
units['9-4'] = { kind: 'lesson', title: 'استراتيجية حل المسألة: حل مسألة أبسط', idea: 'أحلُّ مسائلَ المساحةِ بتجزئتِها إلى مسائلَ أبسط.',
  readyText: 'عندما تبدو المسألةُ صعبةً، جزّئْها إلى مسائلَ أبسط تعرفُ حلَّها، ثمّ اجمعِ النتائج.',
  ready: [],
  intro: [{ h: 'خطواتُ الحلّ', p: 167, html: KB('استراتيجيّةُ حلِّ المسألة', '<ol><li><b>افهمْ:</b> ما المعطياتُ وما المطلوب؟</li><li><b>خطّطْ:</b> قسّمِ الشكلَ إلى أشكالٍ بسيطةٍ (مستطيل، مثلث...) أو جزّئِ المسألة.</li><li><b>حلَّ:</b> احسبْ مساحةَ كلِّ جزءٍ، ثمّ اجمعْ أو اطرح.</li><li><b>تحقّقْ:</b> هل الناتجُ معقول؟ حلَّ المسألةَ بطريقةٍ أخرى.</li></ol>') }],
  examples: [
    W('مثال: لوحٌ خشبيّ', 167, 'يريدُ نجّارٌ حسابَ مساحةِ لوحٍ خشبيٍّ مركّبٍ من مستطيلين: أبعادُ الأوّلِ ١٠ سم × ٥ سم والثاني ٧ سم × ٨ سم. ما مساحةُ اللوح؟', [['افهمْ', 'اللوحُ مكوّنٌ من مستطيلين مفصولين، والمطلوبُ مساحتُه.'], ['خطّطْ', 'احسبْ مساحةَ كلِّ مستطيلٍ ثمّ اجمعْ (حلُّ مسألةٍ أبسط).'], ['حلَّ', 'المستطيلُ الأوّل: ١٠ × ٥ = ٥٠ سم² ، المستطيلُ الثاني: ٧ × ٨ = ٥٦ سم²'], ['اجمعْ', '٥٠ + ٥٦ = ١٠٦ سم²'], ['تحقّقْ', 'يمكنُ التحقّقُ بتقديرِ المساحةِ: ٥٠ + ٥٦ ≈ ١٠٠ ✔']])],
  ex: [['✍️ تدرّبْ (حلَّ كلَّ مسألةٍ بحلِّ مسألةٍ أبسط)', 168, [
    meta(num('٤', 'جدارٌ مستطيلٌ طولُه ٤ م وارتفاعُه ٣٫٥ م فيه نافذةٌ أبعادُها ١ م × ٢ م. ما مساحةُ الجزءِ المراد دهنُه من الجدار؟', 4 * 3.5 - 1 * 2, { unit: 'م²', p: 168, skill: 'comp', sol: ['مساحةُ الجدارِ = ٤ × ٣٫٥ = ١٤ م²', 'مساحةُ النافذةِ = ١ × ٢ = ٢ م²', 'المساحةُ المراد دهنُها = ١٤ − ٢ = ١٢ م²'] }), { k: 'val', e: '4*3.5-1*2', v: 12 }),
    meta(num('٥', 'جغرافيا: مساحةُ اليابسةِ في العالمِ ١٤٧٬٢١٤٬٦١٠ كلم² تقريبًا. تشكّلُ إحدى القاراتِ ٣٠٪ منها. ما مساحتُها؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)', Math.round(147214610 * 0.3), { unit: 'كلم²', p: 168, skill: 'pof', sol: ['٣٠٪ من ١٤٧٬٢١٤٬٦١٠ = ٠٫٣ × ١٤٧٬٢١٤٬٦١٠ = ٤٤٬١٦٤٬٣٨٣ كلم²'] }), { k: 'val', e: '147214610*0.3', v: Math.round(147214610 * 0.3), d: 0 }),
    meta(num('٦', 'سفر: المسافةُ بين مكّةَ المكرّمةِ والمدينةِ المنوّرةِ ٤٥٤ كلم. بعد ٣ ساعاتٍ من سيرِ سيارةٍ قطعتْ ٣/٤ المسافة. إذا بقيتْ سرعتُها ثابتةً، فكم ساعةً تحتاجُ لإكمالِ الرحلة بعدَ ذلك؟', 3 / 3, { unit: 'ساعة', p: 168, skill: 'strategy', sol: ['٣/٤ المسافةِ تُقطعُ في ٣ ساعات، فكلُّ ربعٍ يُقطعُ في ساعةٍ واحدة', 'المتبقّي ربعٌ واحدٌ ← ساعةٌ واحدة'] }), { k: 'val', e: '3/3', v: 1 }),
    pickCh('٧', 'ترفيه: أرادتْ أسرةٌ شراءَ تذاكرَ ألعابٍ تكلفتُها ٣٣ ريالًا بالضبط (التزلّج ١٠٫٥ ريال، السيّارات ٧ ريالات، القطار ٨٫٥ ريال). أيُّ الخياراتِ الآتيةِ تحقّقُ ذلك؟', ['١ تزلّج، ٢ سيّارات، ١ قطار', '٢ تزلّج، ١ سيّارات، ١ قطار', '١ تزلّج، ١ سيّارات، ٢ قطار', '٢ تزلّج، ٢ سيّارات، ٠ قطار'], 0, { p: 168, skill: 'strategy', sol: ['١٠٫٥ + ٢ × ٧ + ٨٫٥ = ٣٣ ✔', 'الخيارُ ٢: ٣٦٫٥ ، الخيارُ ٣: ٣٤٫٥ ، الخيارُ ٤: ٣٥'] }),
    meta(num('٨', 'رياضة: بدأ لاعبٌ تدريبَ الرماية يومَ السبتِ ٤٥ دقيقةً، ويزيدُ كلَّ يومٍ ثُلثَ ساعة. كم دقيقةً يتدرّبُ يومَ السبتِ التالي؟', 45 + 7 * 20, { unit: 'دقيقة', p: 168, skill: 'strategy', sol: ['ثلثُ الساعةِ = ٢٠ دقيقة', 'بعدَ ٧ أيّامٍ: ٤٥ + ٧ × ٢٠ = ١٨٥ دقيقة = ٣ ساعاتٍ و٥ دقائق'] }), { k: 'val', e: '45+7*20', v: 185 }),
    compA('٩', [['+', 'c', 9], ['-', 'c', 5]], { u: 'م', pis: ['3.14'], p: 168, text: 'نافورةٌ: حوضٌ دائريٌّ نصفُ قطرِه الخارجيّ ٩ م ونصفُ قطرِه الداخليّ ٥ م. أوجدْ مساحةَ الحلقةِ بينهما. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)' }),
    meta(num('١٠', 'مدرسةٌ فيها ٣٤٧ طالبًا، ٢٢٪ منهم يفضّلون التنس. كم طالبًا يفضّلُ التنس تقريبًا؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)', Math.round(347 * 0.22), { unit: 'طالبًا', p: 168, skill: 'pof', sol: ['٠٫٢٢ × ٣٤٧ = ٧٦٫٣٤ ≈ ٧٦'] }), { k: 'val', e: '347*0.22', v: 76, d: 0 })]],
  ],
  gens: ['comp'] };

/* ═════════ ٩-٥ مساحةُ الأشكالِ المركّبة (ص ١٦٩–١٧٢) ═════════ */
const R_ = (w, h) => [[0, 0], [w, 0], [w, h], [0, h]];
units['9-5'] = { kind: 'lesson', title: 'مساحة أشكال مركبة', idea: 'أجدُ مساحةَ الأشكالِ المركّبة.',
  vocab: [['الشكل المركّب', 'شكلٌ يتكوّنُ من شكلين أو أكثرَ من الأشكالِ البسيطة (مستطيل، مثلث، دائرة...).']],
  readyText: 'أستعيدُ: م مستطيل = ل × ض ، م مثلث = ½ ق ع ، م شبه منحرف = ½ ع (ق₁ + ق₂) ، م دائرة = ط نق².',
  ready: [],
  intro: [{ h: 'مساحةُ الشكلِ المركّب', p: 169, html: KB('مساحةُ الشكلِ المركّب', '<p>لإيجادِ مساحةِ شكلٍ مركّبٍ: قسِّمْه إلى أشكالٍ بسيطةٍ، واحسبْ مساحةَ كلٍّ منها، ثمّ اجمعِ المساحاتِ (أو اطرحْ إن كان جزءٌ مقطوعًا).</p>') },
    { tag: 'إثراء', h: '🧩 أداةُ الأشكالِ المركّبة', tool: el => compTool(el) }],
  examples: [
    W('مثال ١: مستطيلٌ ومثلث', 169, 'أوجدْ مساحةَ الشكلِ المركّبِ الآتي (مستطيلٌ ١٠ سم × ٦ سم يعلوه مثلثٌ قاعدتُه ٤ سم وارتفاعُه ٤ سم).', [['قسِّمِ الشكلَ', 'مستطيلٌ ومثلث'], ['مساحةُ المستطيل', '١٠ × ٦ = ٦٠ سم²'], ['مساحةُ المثلث', '½ × ٤ × ٤ = ٨ سم²'], ['المجموع', '٦٠ + ٨ = ٦٨ سم²']], { html: polyFig([[0, 0], [10, 0], [10, 6], [7, 6], [5, 10], [3, 6], [0, 6]], [[5, 0, '١٠ سم', 0, 16], [10, 3, '٦ سم', 24, 4], [5, 8, '٤ سم', 18, 4]], [{ t: 'seg', a: [0, 6], b: [10, 6] }]) }),
    cfu(compQ('تحقّق من فهمك (أ)', [['+', 'r', 12, 4], ['+', 't', 4, 6]], { u: 'م', p: 170, text: 'أوجدْ مساحةَ الشكلِ المركّبِ: مستطيلٌ ١٢ م × ٤ م ومثلثٌ قاعدتُه ٤ م وارتفاعُه ٦ م. (قرّبْ إلى أقربِ عُشر)' }), 170),
    cfu(compA('تحقّق من فهمك (ب)', [['+', 'r', 9.2, 1.5], ['+', 'c', 3.35, [1, 2]]], { u: 'سم', p: 170, text: 'أوجدْ مساحةَ الشكلِ المركّبِ: مستطيلٌ ٩٫٢ سم × ١٫٥ سم ونصفُ دائرةٍ قطرُها ٦٫٧ سم. (قرّبْ إلى أقربِ عُشر)' }), 170),
    W('مثال ٢ من واقعِ الحياة: مسبح', 170, 'مسبحٌ على شكلِ مستطيلٍ ٢٨ م × ١٤ م وملحقٌ به شبهُ منحرفٍ قاعدتاه ٦ م وَ ٤ م وارتفاعُه ٢ م. أوجدْ مساحةَ المسبح.', [['مساحةُ المستطيل', '٢٨ × ١٤ = ٣٩٢ م²'], ['مساحةُ شبهِ المنحرف', '½ × ٢ × (٦ + ٤) = ١٠ م²'], ['المجموع', '٣٩٢ + ١٠ = ٤٠٢ م²']]),
    cfu(compQ('تحقّق من فهمك (جـ)', [['+', 'r', 36, 14], ['+', 'z', 36, 20, 6]], { u: 'م', p: 171, text: 'أوجدْ مساحةَ الشكلِ البنّيّ: مستطيلٌ ٣٦ م × ١٤ م وشبهُ منحرفٍ قاعدتاه ٣٦ م وَ ٢٠ م وارتفاعُه ٦ م.' }), 171)],
  ex: [
    ['✅ تأكّدْ (أوجدْ مساحةَ كلِّ شكلٍ مركّب)', 171, [
      compQ('١', [['+', 'r', 14, 12], ['-', 'r', 7, 8]], { u: 'م', p: 171, text: 'أوجدْ مساحةَ الشكلِ على هيئةِ حرفِ L: مستطيلٌ ١٤ م × ١٢ م قُطعَ منه مستطيلٌ ٧ م × ٨ م.' }),
      compA('٢', [['+', 'r', 15, 6], ['+', 'c', 3, [1, 2]]], { u: 'سم', p: 171, text: 'أوجدْ مساحةَ الشكلِ: مستطيلٌ ١٥ سم × ٦ سم ونصفُ دائرةٍ قطرُها ٦ سم. (قرّبْ إلى أقربِ عُشر)' }),
      compQ('٣', [['+', 'r', 10, 10], ['+', 't', 18, 5]], { u: 'م', p: 171, text: 'سهمٌ: أوجدْ مساحتَه المركّبةَ من مستطيلٍ ١٠ م × ١٠ م ومثلثٍ قاعدتُه ١٨ م وارتفاعُه ٥ م.' }),
      compQ('٤', [['+', 'r', 11, 4], ['+', 'z', 11, 5, 2]], { u: 'م', p: 171, text: 'سجّاد: غرفةٌ مستطيلةٌ ١١ م × ٤ م يتّصلُ بها شبهُ منحرفٍ قاعدتاه ١١ م وَ ٥ م وارتفاعُه ٢ م. ما المساحةُ الكلّيّة؟' }),
      compQ('٥', [['+', 'r', 16, 12], ['+', 'z', 4, 2, 1]], { u: 'م', p: 171, text: 'مسجد: يتكوّنُ مصلّى من مستطيلٍ ١٦ م × ١٢ م وشبهِ منحرفٍ قاعدتاه ٤ م وَ ٢ م وارتفاعُه ١ م. ما مساحتُه؟' })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 172, [
      compQ('٦', [['+', 'r', 10, 7], ['+', 't', 7, 5]], { u: 'سم', p: 172, text: 'أوجدْ مساحةَ الشكلِ: مستطيلٌ ١٠ سم × ٧ سم ومثلثٌ قاعدتُه ٧ سم وارتفاعُه ٥ سم.' }),
      compQ('٧', [['+', 'r', 8, 8], ['-', 't', 2.7, 4]], { u: 'م', p: 172, text: 'أوجدْ مساحةَ الشكلِ: مربّعٌ ضلعُه ٨ م قُطعَ منه مثلثٌ قاعدتُه ٢٫٧ م وارتفاعُه ٤ م. (قرّبْ إلى أقربِ عُشر)' }),
      compA('٨', [['+', 'r', 7, 5], ['+', 'c', 3.5, [1, 2]]], { u: 'دسم', p: 172, text: 'أوجدْ مساحةَ الشكلِ: مستطيلٌ ٧ دسم × ٥ دسم ونصفُ دائرةٍ قطرُها ٧ دسم. (قرّبْ إلى أقربِ عُشر)' }),
      compA('٩', [['+', 'c', 10, [1, 2]], ['+', 't', 20, 10]], { d: 0, u: 'مم', p: 172, text: 'أوجدْ مساحةَ الشكلِ: نصفُ دائرةٍ نصفُ قطرِها ١٠ مم ومثلثٌ قاعدتُه ٢٠ مم وارتفاعُه ١٠ مم. (قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
      compQ('١٠', [['+', 't', 8, 11.3], ['+', 't', 11.3, 4.3]], { u: 'كلم', p: 172, text: 'جغرافيا: تشبهُ جزيرةٌ شكلًا مكوّنًا من مثلثين: الأوّلُ قاعدتُه ٨ كلم وارتفاعُه ١١٫٣ كلم، والثاني قاعدتُه ١١٫٣ كلم وارتفاعُه ٤٫٣ كلم. أوجدْ مساحتَها. (قرّبْ إلى أقربِ عُشر)' }),
      compQ('١١', [['+', 't', 11.2, 7], ['+', 'sq', 5.2]], { u: 'م', p: 172, text: 'أوجدْ مساحةَ الشكلِ: مثلثٌ قاعدتُه ١١٫٢ م وارتفاعُه ٧ م ومربّعٌ ضلعُه ٥٫٢ م. (قرّبْ إلى أقربِ عُشر)' }),
      compA('١٢', [['+', 'r', 14, 12], ['+', 'c', 6, [1, 2]]], { u: 'م', p: 172, text: 'أوجدْ مساحةَ الشكلِ: مستطيلٌ ١٤ م × ١٢ م ونصفُ دائرةٍ قطرُها ١٢ م. (قرّبْ إلى أقربِ عُشر)' }),
      compA('١٣', [['+', 'r', 36, 20], ['+', 'c', 9, [1, 2]]], { u: 'قدم', p: 172, text: 'مسبح: أوجدْ مساحةَ مسبحٍ مكوّنٍ من مستطيلٍ ٣٦ قدمًا × ٢٠ قدمًا ونصفِ دائرةٍ قطرُها ١٨ قدمًا. (قرّبْ إلى أقربِ عُشر)' }),
      compQ('١٤', [['+', 'z', 33, 46, 34], ['-', 't', 18, 34]], { d: 0, u: 'سم', p: 172, text: 'أوجدْ مساحةَ الشكلِ: شبهُ منحرفٍ قاعدتاه ٣٣ سم وَ ٤٦ سم وارتفاعُه ٣٤ سم قُطعَ منه مثلثٌ قاعدتُه ١٨ سم وارتفاعُه ٣٤ سم.' }),
      compA('١٥', [['+', 'r', 25, 14], ['-', 'c', 7]], { u: 'م', p: 172, text: 'أوجدْ مساحةَ الجزءِ المتبقّي: مستطيلٌ ٢٥ م × ١٤ م قُطعتْ منه دائرةٌ نصفُ قطرِها ٧ م. (قرّبْ إلى أقربِ عُشر)' }),
      open('١٦', 'خريطة: على شبكةٍ مربّعاتٍ مساحةُ كلِّ مربّعٍ ٦١٤٤ كلم²، قدّرْ مساحةَ المنطقةِ المظلّلة.', 'نعدُّ المربّعاتِ التامّةَ ونقدّرُ الناقصةَ ثمّ نضربُ العددَ في ٦١٤٤ كلم² (انظرِ الخريطةَ في الكتاب).', { p: 172 }),
      compQ('١٧', [['+', 'r', 7, 5], ['+', 't', 5, 2]], { u: 'سم', p: 172, text: 'اكتبْ: مركّبٌ من مستطيلٍ ٧ سم × ٥ سم ومثلثٍ قاعدتُه ٥ سم وارتفاعُه ٢ سم. أوجدْ مساحتَه، واشرحْ طريقتَك.' })]],
    ['🎯 تدريبٌ على الاختبار', 172, [
      pickCh('١٨', 'مستطيلٌ طولُه ٣٦ وعرضُه ١٤ أُخذَ منه مربّعٌ ضلعُه س. أيُّ العباراتِ تمثّلُ مساحةَ الجزءِ المتبقّي؟', ['٥٠٤ − س²', '٥٠٠ − س²', '٥٠٤ + س²', '٥٠ − س'], 0, { p: 172, sol: ['مساحةُ المستطيلِ = ٣٦ × ١٤ = ٥٠٤', 'مساحةُ المربّعِ = س²', 'المتبقّي = ٥٠٤ − س²'] }),
      meta(num('١٩', 'مساحةُ كلِّ مربّعٍ في الشبكةِ ٥ سم² وعددُ المربّعاتِ المظلّلةِ تقريبًا ٣٣ مربّعًا. قدّرْ مساحةَ الجزءِ المظلّل.', 33 * 5, { unit: 'سم²', p: 172, sol: ['٣٣ × ٥ = ١٦٥ سم²'] }), { k: 'val', e: '33*5', v: 165 })]],
    ['🔁 مراجعةٌ تراكميّة', 172, [
      estF('٢٠', 'أنفقتْ أسرةٌ ٥٣٤ ريالًا منها ٧١٪ على الغذاء. قدّرْ ما أُنفقَ على غيرِ الغذاء.', 534 * 0.29, 0.05, '≈ ١٥٥ ريالًا', { p: 172, sol: ['٢٩٪ من ٥٣٤ ≈ ٠٫٢٩ × ٥٣٤ = ١٥٤٫٨٦ ≈ ١٥٥ ريالًا'] }),
      circA('٢١', 12, false, { u: 'بوصة', p: 172 }), circA('٢٢', 15, true, { u: 'م', p: 172 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق', 172, [
      open('٢٣', 'ارسمْ نموذجًا ثلاثيَّ الأبعادِ لعلبةٍ مستطيلةٍ (أو قطعةٍ من المكعّبات).', 'يُرسمُ متوازي مستطيلاتٍ بثلاثةِ أبعاد: الطولُ والعرضُ والارتفاع.', { p: 172 }),
      open('٢٤', 'ارسمْ نموذجًا آخرَ لشكلٍ ثلاثيِّ الأبعادِ تعرفُه.', 'مثلًا: أسطوانة أو هرم.', { p: 172 })]]],
  gens: ['comp', 'compc'] };

/* ═════════ توسّعٌ ٩-٥: المخطّطاتُ والمساحةُ السطحيّة (ص ١٧٣–١٧٤) ═════════ */
const surf = (a, b, c) => 2 * (a * b + a * c + b * c);
units.x9c = { kind: 'explore', title: 'توسع: المخططات والمساحة السطحية', idea: 'أستعملُ المخطّطَ لإيجادِ المساحةِ السطحيّةِ للمنشورِ والهرم.',
  intro: [{ h: 'مخطّطُ المنشورِ المستطيل', p: 173, html: '<p>المخطّطُ شكلٌ ثنائيُّ الأبعادِ يمكنُ طيُّه لتكوينِ شكلٍ ثلاثيِّ الأبعاد. <b>المساحةُ السطحيّةُ</b> هي مجموعُ مساحاتِ أوجهِ الشكل.</p>' + KB('المساحةُ السطحيّةُ لمنشورٍ مستطيل', '<p>م = ٢ (ل ض + ل ع + ض ع)</p>') },
    { tag: 'إثراء', h: '📦 أداةُ المخطّطِ والمساحةِ السطحيّة', tool: el => netTool(el) }],
  ex: [['✍️ تدرّبْ وحلَّ المسائل', 174, [
    meta(num('٣', 'أوجدِ المساحةَ السطحيّةَ لصندوقٍ أبعادُه ٥ م × ٤ م × ٦ م.', surf(5, 4, 6), { unit: 'م²', p: 174, skill: 'surf', sol: ['م = ٢ (٥ × ٤ + ٥ × ٦ + ٤ × ٦) = ٢ (٢٠ + ٣٠ + ٢٤) = ١٤٨ م²'] }), { k: 'val', e: '2*(5*4+5*6+4*6)', v: 148 }),
    meta(num('٤', 'أوجدِ المساحةَ السطحيّةَ لمنشورٍ أبعادُه ٢ دسم × ٣ دسم × ٨ دسم.', surf(2, 3, 8), { unit: 'دسم²', p: 174, skill: 'surf', sol: ['م = ٢ (٦ + ١٦ + ٢٤) = ٩٢ دسم²'] }), { k: 'val', e: '2*(2*3+2*8+3*8)', v: 92 }),
    meta(num('٥', 'أوجدِ المساحةَ السطحيّةَ لمنشورٍ أبعادُه ١٢ سم × ٤٫٥ سم × ٤٫٥ سم.', surf(12, 4.5, 4.5), { unit: 'سم²', p: 174, skill: 'surf', sol: ['م = ٢ (١٢ × ٤٫٥ + ١٢ × ٤٫٥ + ٤٫٥ × ٤٫٥) = ٢ (٥٤ + ٥٤ + ٢٠٫٢٥) = ٢٥٦٫٥ سم²'] }), { k: 'val', e: '2*(12*4.5+12*4.5+4.5*4.5)', v: 256.5 }),
    pickCh('٦', 'اكتبْ صيغةً للمساحةِ السطحيّةِ لمنشورٍ مستطيلٍ أبعادُه ل، ض، ع.', ['٢ (ل ض + ل ع + ض ع)', 'ل ض ع', '٣ (ل + ض + ع)', 'ل + ض + ع'], 0, { p: 174, sol: ['للمنشورِ ٦ أوجه: وجهان ل × ض ووجهان ل × ع ووجهان ض × ع'] }),
    fld('٧', 'أوجدِ المساحةَ السطحيّةَ لمكعّباتٍ طولُ حرفِها ١ ثمّ ٢ ثمّ ٣ وحدات.', [['حرفُه ١', 6], ['حرفُه ٢', 24], ['حرفُه ٣', 54]], { p: 174, skill: 'surf', sol: ['م = ٦ × ح²: ٦ × ١ = ٦ ، ٦ × ٤ = ٢٤ ، ٦ × ٩ = ٥٤'] }),
    pickCh('٨', 'ماذا يحدثُ لمساحةِ سطحِ مكعّبٍ إذا ضوعفَ طولُ حرفِه؟ وإذا ثُلّثَ؟', ['تصيرُ ٤ أمثالِها، ثمّ ٩ أمثالِها', 'تتضاعفُ، ثمّ تتضاعفُ ٣ مرّات', 'تصيرُ ٨ أمثالِها، ثمّ ٢٧ مثلًا', 'لا تتغيّر'], 0, { p: 174, sol: ['م = ٦ ح²؛ فإذا ضوعفَ ح صارت المساحةُ ٤ أمثالِها، وإذا ثُلّثَ صارت ٩ أمثالِها'] }),
    open('٩', 'ارسمْ مخطّطَ هرمٍ قاعدتُه مربّعةٌ (مربّعٌ تحيطُ به أربعةُ مثلثات).', 'مربّعٌ في الوسطِ وعلى كلِّ ضلعٍ من أضلاعِه مثلثٌ متطابقٌ مع بقيّةِ المثلثات.', { p: 174 }),
    open('١٠', 'كم وجهًا للهرمِ الرباعيِّ؟ وما شكلُها؟', 'خمسةُ أوجه: قاعدةٌ مربّعةٌ وأربعةُ مثلثاتٍ.', { p: 174 }),
    open('١١', 'كيف تجدُ المساحةَ السطحيّةَ لهرمٍ قاعدتُه مربّعة؟', 'مساحةُ القاعدةِ + مجموعُ مساحاتِ المثلثاتِ الأربعةِ الجانبيّة.', { p: 174 }),
    open('١٢', 'ارسمْ مخطّطَ هرمٍ قاعدتُه مثلث.', 'مثلثٌ في الوسطِ وعلى كلِّ ضلعٍ من أضلاعِه مثلثٌ آخر.', { p: 174 }),
    open('١٣', 'كم وجهًا للهرمِ الثلاثيِّ؟', 'أربعةُ أوجهٍ كلُّها مثلثات.', { p: 174 }),
    meta(num('١٤', 'هرمٌ قاعدتُه مربّعةٌ طولُ ضلعِها ٨ سم، وارتفاعُ كلٍّ من أوجهِه المثلّثةِ ٥ سم. أوجدْ مساحتَه السطحيّة.', 8 * 8 + 4 * 8 * 5 / 2, { unit: 'سم²', p: 174, skill: 'surf', sol: ['القاعدةُ: ٨ × ٨ = ٦٤', 'كلُّ مثلثٍ: ½ × ٨ × ٥ = ٢٠ ← ٤ مثلثاتٍ = ٨٠', 'المساحةُ السطحيّةُ = ٦٤ + ٨٠ = ١٤٤ سم²'] }), { k: 'val', e: '8*8+4*8*5/2', v: 144 })]]],
  gens: ['surf'] };

/* ═════════ اختبارُ منتصفِ الفصل (ص ١٧٥) ═════════ */
units.t9m = { kind: 'test', title: 'اختبار منتصف الفصل', idea: 'اختبارُ منتصفِ الفصل: الدروسُ من ٩-١ إلى ٩-٥.',
  ex: [['📝 اختبارُ منتصفِ الفصل', 175, [
    trapQ('١', 26.4, 18.5, 12.8, { u: 'م', p: 175, text: 'أوجدْ مساحةَ شبهِ منحرفٍ قاعدتاه ٢٦٫٤ م وَ ١٨٫٥ م وارتفاعُه ١٢٫٨ م. (قرّبْ إلى أقربِ عُشر)' }),
    triQ('٢', 9.5, 12, { u: 'سم', p: 175, text: 'أوجدْ مساحةَ مثلثٍ قاعدتُه ٩ ١/٢ سم وارتفاعُه ١٢ سم.' }), triQ('٣', 23, 18, { u: 'سم', p: 175, text: 'أوجدْ مساحةَ مثلثٍ قاعدتُه ٢٣ سم وارتفاعُه ١٨ سم.' }),
    circC('٤', 21.75, true, { u: 'م', p: 175, text: 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ١٠ ٧/٨ م. (قرّبْ إلى أقربِ عُشر)' }), circC('٥', 21, true, { u: 'سم', p: 175, pi: '22/7', text: 'أوجدْ محيطَ دائرةٍ قطرُها ٢١ سم. (ط ≈ ٢٢/٧)' }),
    circC('٦', 8.8, false, { u: 'م', p: 175, text: 'أوجدْ محيطَ دائرةٍ نصفُ قطرِها ٨٫٨ م. (قرّبْ إلى أقربِ عُشر)' }), circC('٧', 22, true, { u: 'سم', p: 175, text: 'أوجدْ محيطَ دائرةٍ قطرُها ٢٢ سم. (قرّبْ إلى أقربِ عُشر)' }),
    pickCh('٨', 'اختيارٌ من متعدّد: ما محيطُ دائرةٍ قطرُها ٩٫٨ بوصة؟', ['ط × ٩٫٨', '٢ × ط × ٩٫٨', 'ط × ٩٫٨²', 'ط × ٤٫٩²'], 0, { p: 175, sol: ['مح = ط ق = ط × ٩٫٨'] }),
    circA('٩', 4.25, false, { u: 'سم', p: 175, text: 'أوجدْ مساحةَ دائرةٍ نصفُ قطرِها ٤ ١/٤ سم. (قرّبْ إلى أقربِ عُشر)' }), circA('١٠', 6.8, true, { u: 'م', p: 175, text: 'أوجدْ مساحةَ دائرةٍ قطرُها ٦ ٤/٥ م. (قرّبْ إلى أقربِ عُشر)' }),
    circA('١١', 14.6, true, { u: 'م', p: 175 }), circA('١٢', 7.75, false, { u: 'م', p: 175, text: 'أوجدْ مساحةَ دائرةٍ نصفُ قطرِها ٧ ٣/٤ م. (قرّبْ إلى أقربِ عُشر)' }),
    meta(num('١٣', 'إذا كانت مسافةٌ ٢٥٬٦٨٨ كلم وزادتْ بنسبةِ ١٩٫٥٪، فما المسافةُ بعدَ الزيادة؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)', Math.round(25688 * 1.195), { unit: 'كلم', p: 175, skill: 'inc', sol: ['٢٥٬٦٨٨ × (١ + ٠٫١٩٥) = ٢٥٬٦٨٨ × ١٫١٩٥ = ٣٠٬٦٩٧٫١٦ ≈ ٣٠٬٦٩٧'] }), { k: 'val', e: '25688*1.195', v: Math.round(25688 * 1.195), d: 0 }),
    compQ('١٤', [['+', 'r', 44, 27], ['-', 'r', 6, 22], ['-', 'r', 6, 22]], { d: 0, u: 'م', p: 175, text: 'حديقةٌ مستطيلةٌ ٤٤ م × ٢٧ م يقطعُها ممرّان مستطيلان أبعادُ كلٍّ منهما ٦ م × ٢٢ م. ما مساحةُ الجزءِ المتبقّي؟' }),
    compQ('١٥', [['+', 't', 6, 9], ['+', 'z', 9, 2, 12]], { d: 0, u: 'م', p: 175, text: 'أوجدْ مساحةَ الشكلِ المركّبِ: مثلثٌ قاعدتُه ٦ م وارتفاعُه ٩ م وشبهُ منحرفٍ قاعدتاه ٩ م وَ ٢ م وارتفاعُه ١٢ م.' }),
    open('١٦', 'مسألةٌ مفتوحة: نافذةٌ على شكلِ مستطيلٍ يعلوه نصفُ دائرة (عرضُها غيرُ مطبوعٍ في الشكل): كيف تحسبُ مساحتَها؟', 'مساحةُ النافذةِ = ع × ل + ½ ط (ع/٢)² حيث ع عرضُ النافذةِ (= قطرُ نصفِ الدائرة) ول ارتفاعُ المستطيل.', { p: 175 })]]],
  gens: [] };

/* جدولُ المجسّماتِ (وجوه، أحرف، رؤوس) — يُتحقَّقُ منه بعلاقةِ أويلر في السكربت */
const SOL = { 'المكعّب': [6, 12, 8], 'المنشور الرباعيّ (متوازي المستطيلات)': [6, 12, 8], 'المنشور الثلاثيّ': [5, 9, 6], 'الهرم الرباعيّ': [5, 8, 5], 'الهرم الثلاثيّ': [4, 6, 4], 'الهرم الخماسيّ': [6, 10, 6], 'المنشور السداسيّ': [8, 18, 12], 'المنشور الخماسيّ': [7, 15, 10] };
const solidQ = (tag, name, what, o = {}) => { const i = ['وجهًا', 'حرفًا', 'رأسًا'].indexOf(what), v = SOL[name][i]; return meta(num(tag, `كم ${what} لـ ${name}؟`, v, { p: o.p, skill: 'solid', sol: [`${name}: ${A(SOL[name][0])} أوجهٍ و${A(SOL[name][1])} أحرفٍ و${A(SOL[name][2])} رؤوس`] }), { k: 'solid', name, what, v }); };

/* ═════════ ٩-٦ الأشكالُ ثلاثيّةُ الأبعاد (ص ١٧٦–١٨٠) ═════════ */
units['9-6'] = { kind: 'lesson', title: 'الأشكال الثلاثية الأبعاد', idea: 'أصنّفُ الأشكالَ ثلاثيّةَ الأبعادِ وأحدّدُ خصائصَها.',
  vocab: [['الوجه', 'سطحٌ مستوٍ من أسطحِ المجسّم.'], ['الحرف', 'قطعةٌ مستقيمةٌ يلتقي عندها وجهان.'], ['الرأس', 'النقطةُ التي تلتقي عندها ثلاثةُ أحرفٍ أو أكثر.'], ['المنشور', 'مجسّمٌ له قاعدتان متطابقتان ومتوازيتان، وأوجهُه الجانبيّةُ مستطيلات.'], ['الهرم', 'مجسّمٌ له قاعدةٌ واحدةٌ وأوجهُه الجانبيّةُ مثلثات تلتقي في رأسٍ واحد.'], ['الأسطوانة', 'مجسّمٌ له قاعدتان دائريّتان متطابقتان ومتوازيتان.'], ['المخروط', 'مجسّمٌ له قاعدةٌ دائريّةٌ واحدةٌ ورأسٌ واحد.'], ['الكرة', 'مجسّمٌ كلُّ نقاطِ سطحِه تبعدُ بعدًا واحدًا عن مركزِه.']],
  readyText: 'أستعيدُ أسماءَ المجسّماتِ: مكعّب، منشور، هرم، أسطوانة، مخروط، كرة.',
  ready: [],
  intro: [{ h: 'الأشكالُ ثلاثيّةُ الأبعاد', p: 176, html: KB('المنشورُ والهرم', '<p><b>المنشور:</b> له قاعدتان متطابقتان ومتوازيتان، وتُسمّى باسمِ شكلِ القاعدة (منشورٌ ثلاثيّ، رباعيّ، خماسيّ، سداسيّ...)، وأوجهُه الجانبيّةُ مستطيلات.</p><p><b>الهرم:</b> له قاعدةٌ واحدةٌ مضلّعة، وأوجهُه الجانبيّةُ مثلثاتٌ تلتقي في رأسٍ واحد.</p>') },
    { tag: 'إثراء', h: '🧊 مجسّماتٌ تدورُ بالسحب', tool: el => solidViewer(el) }],
  examples: [
    W('مثال ١: تصنيفُ مجسّم', 176, 'صنّفِ المجسّمَ الذي له قاعدةٌ دائريّةٌ واحدةٌ ورأسٌ واحد.', [['الخصائص', 'قاعدةٌ دائريّةٌ واحدة، وسطحٌ منحنٍ يلتقي في رأسٍ واحد'], ['إذن', 'المجسّمُ هو مخروط (الإجابةُ (أ))']]),
    W('مثال ٢: المكعّبُ منشورٌ رباعيّ', 177, 'صنّفِ المجسّمَ الذي له ستّةُ أوجهٍ مربّعةٍ متطابقة.', [['الوجوه', '٦ أوجهٍ مربّعة، وقاعدتاه مربّعتان متطابقتان ومتوازيتان'], ['إذن', 'منشورٌ رباعيّ، ويُسمّى مكعّبًا']]),
    cfu(pickCh('تحقّق من فهمك (أ)', 'ما اسمُ المجسّمِ الذي له قاعدةٌ مثلّثةٌ وأوجهٌ جانبيّةٌ مثلثةٌ تلتقي في رأسٍ واحد؟', ['هرمٌ ثلاثيّ', 'منشورٌ ثلاثيّ', 'مخروط', 'أسطوانة'], 0, { p: 177, sol: ['قاعدةٌ واحدةٌ وأوجهٌ مثلثةٌ تلتقي في رأسٍ ← هرم، وقاعدتُه مثلث ← هرمٌ ثلاثيّ'] }), 177),
    cfu(pickCh('تحقّق من فهمك (ب)', 'ما اسمُ المجسّمِ الذي له قاعدتان دائريّتان متطابقتان ومتوازيتان؟', ['أسطوانة', 'مخروط', 'كرة', 'هرم'], 0, { p: 177, sol: ['قاعدتان دائريّتان متطابقتان ← أسطوانة'] }), 177),
    W('مثال ٣ من واقعِ الحياة: آلةُ تصوير', 178, 'يشبهُ شكلُ آلةِ تصويرٍ مجسّمًا ثلاثيَّ الأبعاد. ما اسمُه؟', [['نلاحظُ', 'لها ٦ أوجهٍ كلُّها مستطيلات'], ['إذن', 'منشورٌ رباعيّ (متوازي مستطيلات)']])],
  ex: [
    ['✅ تأكّدْ', 178, [
      open('١', 'صنّفِ المجسّمَ المبيّنَ في الكتابِ (له ٥ رؤوس) وسمِّه.', 'الهرمُ الرباعيُّ له ٥ رؤوسٍ و٥ أوجه (قاعدةٌ مربّعةٌ و٤ مثلثات) و٨ أحرف. انظرْ إلى قاعدتِه لتعرفَ نوعَه.', { p: 178 }),
      pickCh('٢', 'صنّفِ المجسّمَ المبيّنَ في الكتاب: قاعدتاه مثلثان متطابقان وأوجهُه الجانبيّةُ مستطيلات.', ['منشورٌ ثلاثيّ', 'هرمٌ ثلاثيّ', 'أسطوانة', 'مخروط'], 0, { p: 178, sol: ['قاعدتان مثلثتان متطابقتان ← منشورٌ ثلاثيّ'] }),
      pickCh('٣', 'صنّفِ المجسّمَ المبيّنَ في الكتاب: قاعدتاه دائريّتان متطابقتان.', ['أسطوانة', 'مخروط', 'منشورٌ رباعيّ', 'كرة'], 0, { p: 178, sol: ['قاعدتان دائريّتان ← أسطوانة'] }),
      open('٤', 'أبراجُ الكويت: صنّفِ الأشكالَ ثلاثيّةَ الأبعادِ التي تشبهُ أجزاءَ الأبراجِ (انظرِ الصورةَ في الكتاب).', 'تتكوّنُ من أسطواناتٍ ومخاريطَ وكرات.', { p: 178 })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 179, [
      pickCh('٥', 'صنّفِ المجسّمَ ذا القاعدةِ المثلّثةِ وجميعِ أوجهِه مثلثات.', ['هرمٌ ثلاثيّ', 'منشورٌ ثلاثيّ', 'مخروط', 'كرة'], 0, { p: 179, sol: ['جميعُ أوجهِه مثلثاتٌ وله ٤ أوجه ← هرمٌ ثلاثيّ'] }),
      open('٦', 'صنّفِ المجسّمَ المبيّنَ في الكتابِ (الشكل ٦).', 'عُدَّ الأوجهَ والرؤوسَ وحدِّدْ نوعَ القاعدةِ ثمّ طابقْ بالتعريفات.', { p: 179 }), open('٧', 'صنّفِ المجسّمَ المبيّنَ في الكتابِ (الشكل ٧).', 'عُدَّ الأوجهَ والرؤوسَ وحدِّدْ نوعَ القاعدةِ ثمّ طابقْ بالتعريفات.', { p: 179 }),
      pickCh('٨', 'صنّفِ المجسّمَ ذا الأوجهِ الستّةِ المربّعةِ المتطابقة.', ['مكعّب', 'هرمٌ رباعيّ', 'منشورٌ ثلاثيّ', 'أسطوانة'], 0, { p: 179, sol: ['٦ أوجهٍ مربّعةٍ متطابقة ← مكعّب'] }),
      pickCh('٩', 'مثلّجات: ما المجسّمُ الذي يشبهُ قمعَ المثلّجات؟', ['مخروط', 'أسطوانة', 'هرم', 'كرة'], 0, { p: 179, sol: ['قاعدةٌ دائريّةٌ ورأسٌ واحد ← مخروط'] }),
      pickCh('١٠', 'ما المجسّمُ الذي يشبهُ كتابَ الرياضيّات؟', ['منشورٌ رباعيّ (متوازي مستطيلات)', 'أسطوانة', 'هرمٌ ثلاثيّ', 'كرة'], 0, { p: 179, sol: ['له ٦ أوجهٍ مستطيلة ← متوازي مستطيلات'] }),
      open('١١', 'صنّفِ المجسّمَ المبيّنَ في الكتابِ (الشكل ١١).', 'عُدَّ الأوجهَ والرؤوسَ وحدِّدْ نوعَ القاعدة.', { p: 179 }),
      pickCh('١٢', 'صنّفِ الهرمَ الذي قاعدتُه مخمّس.', ['هرمٌ خماسيّ', 'منشورٌ خماسيّ', 'هرمٌ سداسيّ', 'مخروط'], 0, { p: 179, sol: ['قاعدةٌ خماسيّةٌ وأوجهٌ مثلثة ← هرمٌ خماسيّ'] }),
      meta(num('١٣', 'منشورٌ سداسيّ: كم حرفًا رأسيًّا (جانبيًّا) له؟', 6, { p: 179, skill: 'solid', sol: ['لكلِّ رأسٍ من رؤوسِ القاعدةِ السداسيّةِ حرفٌ جانبيّ ← ٦ أحرف'] }), { k: 'val', e: '6', v: 6 }),
      open('١٤', 'برجُ الفيصليّة: ما المجسّماتُ التي تشبهُ أجزاءَه؟ (انظرِ الصورةَ في الكتاب)', 'انظرْ إلى الصورةِ وحدّدِ المجسّماتِ المكوّنةَ للبرج.', { p: 179 }), open('١٥', 'ما المجسّمُ الذي يشبهُ القلمَ الرصاص؟ (انظرِ الصورةَ في الكتاب)', 'الجزءُ الأسطوانيُّ أو المنشوريُّ والرأسُ المخروطيّ.', { p: 179 }), open('١٦', 'ما المجسّماتُ المكوّنةُ للمنزلِ في الصورة؟', 'منشورٌ رباعيٌّ للجدرانِ وهرمٌ أو منشورٌ ثلاثيٌّ للسقف.', { p: 179 }),
      pickCh('١٧ أ', 'طابقْ: له رأسٌ واحدٌ وقاعدةٌ دائريّة.', ['مخروط', 'أسطوانة', 'هرمٌ ثلاثيّ', 'كرة'], 0, { p: 179, sol: ['مخروط'] }),
      pickCh('١٧ ب', 'طابقْ: له ستّةُ أوجهٍ فقط.', ['متوازي مستطيلات', 'منشورٌ ثلاثيّ', 'هرمٌ رباعيّ', 'أسطوانة'], 0, { p: 179, sol: ['٦ أوجهٍ ← متوازي مستطيلات (أو مكعّب)'] }),
      pickCh('١٧ جـ', 'طابقْ: قاعدتاه مثلثان متطابقان.', ['منشورٌ ثلاثيّ', 'هرمٌ ثلاثيّ', 'مخروط', 'أسطوانة'], 0, { p: 179, sol: ['منشورٌ ثلاثيّ'] }),
      pickCh('١٧ د', 'طابقْ: جميعُ أوجهِه مثلثةُ الشكل.', ['هرمٌ ثلاثيّ', 'منشورٌ ثلاثيّ', 'مكعّب', 'أسطوانة'], 0, { p: 179, sol: ['هرمٌ ثلاثيّ'] }),
      open('١٨', 'أجبْ عن السؤالِ المبيّنِ في الكتابِ (ص ١٧٩) بعدَ تصنيفِ المجسّمِ المرسوم.', 'يُصنَّفُ المجسّمُ بعدّ الأوجهِ والرؤوسِ ونوعِ القاعدة.', { p: 179 })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 180, [
      pickCh('١٩', 'صنّفِ المجسّماتِ إلى مجموعتين: (أ) أسطحُها كلُّها مستوية (ب) فيها سطحٌ منحنٍ. أيُّها في المجموعة (ب)؟', ['الأسطوانة والمخروط والكرة', 'المنشور والهرم والمكعّب', 'المكعّب فقط', 'الهرم فقط'], 0, { p: 180, sol: ['المجموعةُ (أ): المنشورُ والهرمُ والمكعّب؛ المجموعةُ (ب): الأسطوانةُ والمخروطُ والكرة'] }),
      pickCh('٢٠', 'إذا زدنا ارتفاعَ مكعّبٍ دون تغييرِ قاعدتِه فما المجسّمُ الناتج؟', ['منشورٌ رباعيّ (متوازي مستطيلات)', 'هرمٌ رباعيّ', 'أسطوانة', 'كرة'], 0, { p: 180, sol: ['القاعدتان تبقيان مربّعتين والأوجهُ جانبيّةٌ مستطيلة ← منشورٌ رباعيّ'] }),
      open('٢١', 'مسألةٌ مفتوحة: اذكرْ ثلاثةَ أشياءَ من حولِك على شكلِ منشوراتٍ.', 'مثلًا: علبةُ حليب، كتاب، صندوق.', { p: 180 }), open('٢٢', 'اكتبْ: بيّنِ الفرقَ بين المنشورِ والهرم.', 'للمنشورِ قاعدتان متطابقتان ومتوازيتان وأوجهٌ جانبيّةٌ مستطيلة، وللهرمِ قاعدةٌ واحدةٌ وأوجهٌ جانبيّةٌ مثلثةٌ تلتقي في رأس.', { p: 180 })]],
    ['🎯 تدريبٌ على الاختبار', 180, [
      pickCh('٢٣', 'أيُّ العباراتِ الآتيةِ تصفُ منشورًا ثلاثيًّا؟', ['قاعدتاه مثلثان متطابقان', 'له قاعدةٌ واحدة', 'قاعدتاه دائريّتان', 'جميعُ أوجهِه مثلثات'], 0, { p: 180, sol: ['المنشورُ الثلاثيُّ قاعدتاه مثلثان متطابقان'] }),
      pickCh('٢٤', 'أيُّ المجسّماتِ الآتيةِ له قاعدةٌ واحدةٌ فقط؟', ['الهرم', 'المنشور', 'الأسطوانة', 'المكعّب'], 0, { p: 180, sol: ['للهرمِ قاعدةٌ واحدة، وللمنشورِ والأسطوانةِ قاعدتان'] })]],
    ['🔁 مراجعةٌ تراكميّة', 180, [
      compQ('٢٥', [['+', 'sq', 4], ['+', 't', 4, 3.5], ['+', 't', 4, 3.5], ['+', 't', 4, 3.5], ['+', 't', 4, 3.5]], { d: 0, u: 'سم', p: 180, text: 'مخطّطُ هرمٍ قاعدتُه مربّعٌ طولُ ضلعِه ٤ سم، وارتفاعُ كلٍّ من مثلثاتِه الأربعةِ ٣٫٥ سم. أوجدْ مجموعَ مساحاتِ أوجهِه.' }),
      circA('٢٦', 7.5, false, { u: 'سم', p: 180 }),
      meta(num('٢٧', 'جبر: زوايا شكلٍ رباعيّ ٩٠° ، ٧٠° ، ١٢٣° ، س°. أوجدْ س.', 77, { unit: '°', p: 180, sol: ['٣٦٠ − (٩٠ + ٧٠ + ١٢٣) = ٣٦٠ − ٢٨٣ = ٧٧°'] }), { k: 'val', e: '360-(90+70+123)', v: 77 }),
      meta(num('٢٨', 'جبر: زوايا شكلٍ رباعيّ ٨٧° ، ٩٢° ، ١٢٨° ، س°. أوجدْ س.', 53, { unit: '°', p: 180, sol: ['٣٦٠ − (٨٧ + ٩٢ + ١٢٨) = ٣٦٠ − ٣٠٧ = ٥٣°'] }), { k: 'val', e: '360-(87+92+128)', v: 53 }),
      meta(num('٢٩', 'جبر: زوايا شكلٍ رباعيّ ٦٨° ، ٩٤° ، ١٠٠° ، س°. أوجدْ س.', 98, { unit: '°', p: 180, sol: ['٣٦٠ − (٦٨ + ٩٤ + ١٠٠) = ٣٦٠ − ٢٦٢ = ٩٨°'] }), { k: 'val', e: '360-(68+94+100)', v: 98 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق', 180, [open('٣٠', 'ارسمْ المنظرَ العلويَّ لعلبةٍ مستطيلة.', 'مستطيل.', { p: 180 }), open('٣١', 'ارسمْ المنظرَ العلويَّ لأسطوانة.', 'دائرة.', { p: 180 })]]],
  gens: ['solidF', 'solidE', 'solidV'] };

/* ═════════ استكشاف ٩-٧: معملُ الهندسة — المكعّبات (ص ١٨١) ═════════ */
units.x9d = { kind: 'explore', title: 'استكشاف: الأشكال ثلاثية الأبعاد', idea: 'أبني مجسّماتٍ من المكعّباتِ وأرسمُ مناظرَها العلويّةَ والأماميّةَ والجانبيّة.',
  intro: [{ h: 'نشاط: مجسّمٌ من المكعّبات', p: 181, html: '<p>ابنِ مجسّمًا من المكعّباتِ المتّصلة، ثمّ ارسمْ ما تراه من الأعلى ومن الأمامِ ومن الجانب. في الأداةِ الآتيةِ اضغطْ على الخاناتِ لتبنيَ المجسّم وشاهدِ المناظرَ الثلاثة.</p>' },
    { tag: 'إثراء', h: '🧊 أداةُ بناءِ المجسّمِ والمناظر', tool: el => viewsTool(el) }],
  ex: [['🔎 حلّلِ النتائج', 181, [
    open('١', 'ارسمِ المنظرَ العلويَّ والأماميَّ والجانبيَّ للمجسّمِ الذي بنيتَه.', 'استعملِ الأداةَ لمقارنةِ رسمِك بالمناظرِ الظاهرة.', { p: 181 }),
    open('٢', 'هل يمكنُ لمجسّمين مختلفين أن يكونَ لهما المناظرُ الثلاثةُ نفسُها؟ جرّبْ بالأداة.', 'نعم؛ قد تُخفي المناظرُ مكعّباتٍ داخليّةً فلا تتغيّر.', { p: 181 })]]],
  gens: ['viewG'] };

/* ═════════ ٩-٧ رسمُ الأشكالِ ثلاثيّةِ الأبعاد (ص ١٨٢–١٨٦) ═════════ */
const VIEWS = { 'الأسطوانة': ['دائرة', 'مستطيل', 'مستطيل'], 'المخروط': ['دائرة', 'مثلث', 'مثلث'], 'الكرة': ['دائرة', 'دائرة', 'دائرة'], 'المكعّب': ['مربّع', 'مربّع', 'مربّع'], 'متوازي المستطيلات': ['مستطيل', 'مستطيل', 'مستطيل'], 'الهرم الرباعيّ': ['مربّع', 'مثلث', 'مثلث'], 'المنشور الثلاثيّ (قاعدتُه المثلثةُ على الأرض)': ['مثلث', 'مستطيل', 'مستطيل'] };
const VW = ['المنظر العلويّ', 'المنظر الأماميّ', 'المنظر الجانبيّ'];
const viewQ = (tag, name, i, o = {}) => meta(ch(tag, `ما شكلُ ${VW[i]} لـ ${name}؟`, ['دائرة', 'مثلث', 'مستطيل', 'مربّع'], ['دائرة', 'مثلث', 'مستطيل', 'مربّع'].indexOf(VIEWS[name][i]), { p: o.p, skill: 'views', sol: [`${VW[i]} لـ ${name} هو ${VIEWS[name][i]}`] }), { k: 'view', name, i, v: VIEWS[name][i] });
units['9-7'] = { kind: 'lesson', title: 'رسم الأشكال الثلاثية الأبعاد', idea: 'أرسمُ الأشكالَ ثلاثيّةَ الأبعادِ ومناظرَها العلويّةَ والأماميّةَ والجانبيّة.',
  vocab: [['المنظر العلويّ', 'ما يُرى عند النظرِ إلى المجسّمِ من الأعلى.'], ['المنظر الأماميّ', 'ما يُرى عند النظرِ إلى المجسّمِ من الأمام.'], ['المنظر الجانبيّ', 'ما يُرى عند النظرِ إلى المجسّمِ من الجانب.'], ['الرسم المتساويُّ القياس', 'رسمٌ ثلاثيُّ الأبعادِ على ورقةِ نقاطٍ متساويةِ البُعد.']],
  readyText: 'أستعيدُ: المناظرُ الثلاثةُ تساعدُ على تصوّرِ المجسّم.', ready: [],
  intro: [{ h: 'المناظرُ العلويّةُ والأماميّةُ والجانبيّة', p: 182, html: '<p>يمكنُ رسمُ أيِّ مجسّمٍ بعدّةِ مناظر: العلويّ والأماميّ والجانبيّ. ويمكنُ بناءُ مجسّمٍ من مكعّباتٍ بالاستعانةِ بمناظرِه.</p>' + '<ul><li>المنشورُ الثلاثيُّ: المنظرُ العلويُّ مثلث، والأماميُّ مستطيل، والجانبيُّ مستطيل.</li><li>جهازُ الألعابِ: المناظرُ الثلاثةُ مستطيلات.</li></ul>' },
    { tag: 'إثراء', h: '🧊 أداةُ المكعّباتِ والمناظر', tool: el => viewsTool(el) }, { tag: 'إثراء', h: '🧊 مجسّماتٌ تدورُ بالسحب', tool: el => solidViewer(el) }],
  examples: [
    W('مثال ١: مناظرُ منشورٍ ثلاثيّ', 182, 'ارسمِ المناظرَ العلويّةَ والأماميّةَ والجانبيّةَ لمنشورٍ ثلاثيٍّ قاعدتُه المثلثةُ على الأرض.', [['المنظرُ العلويّ', 'مثلث (القاعدة)'], ['المنظرُ الأماميّ', 'مستطيل'], ['المنظرُ الجانبيّ', 'مستطيل']]),
    W('مثال ٢ من واقعِ الحياة: جهازُ ألعاب', 183, 'ارسمِ المناظرَ الثلاثةَ لجهازِ ألعابٍ على شكلِ متوازي مستطيلات.', [['العلويّ', 'مستطيل'], ['الأماميّ', 'مستطيل'], ['الجانبيّ', 'مستطيل']]),
    cfu(viewQ('تحقّق من فهمك (أ)', 'الأسطوانة', 0, { p: 183 }), 183), cfu(viewQ('تحقّق من فهمك (ب)', 'المخروط', 1, { p: 184 }), 184)],
  ex: [
    ['✅ تأكّدْ', 184, [viewQ('١', 'الهرم الرباعيّ', 0, { p: 184 }), viewQ('٢', 'الهرم الرباعيّ', 1, { p: 184 }), viewQ('٣', 'متوازي المستطيلات', 2, { p: 184 }), viewQ('٤', 'المكعّب', 1, { p: 184 })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 185, [
      viewQ('٥', 'الأسطوانة', 1, { p: 185 }), viewQ('٦', 'الأسطوانة', 2, { p: 185 }), viewQ('٧', 'المخروط', 0, { p: 185 }), viewQ('٨', 'المخروط', 2, { p: 185 }), viewQ('٩', 'الكرة', 0, { p: 185 }), viewQ('١٠', 'الكرة', 1, { p: 185 }),
      viewQ('١١', 'المنشور الثلاثيّ (قاعدتُه المثلثةُ على الأرض)', 0, { p: 185 }), viewQ('١٢', 'المنشور الثلاثيّ (قاعدتُه المثلثةُ على الأرض)', 1, { p: 185 }), viewQ('١٣', 'المكعّب', 0, { p: 185 }), viewQ('١٤', 'متوازي المستطيلات', 0, { p: 185 }),
      open('١٥', 'ارسمِ المنظرَ العلويَّ والأماميَّ والجانبيَّ للمجسّمِ المبيّنِ في الكتاب (الأسئلة ١٥–٢٧ على صفحة ١٨٥-١٨٦).', 'استعملْ أداةَ المكعّباتِ لتجربةِ المجسّمِ ومناظرِه.', { p: 185 })]],
    ['🧠 اختبارٌ وتفكيرٌ', 186, [
      open('٢٨', 'اختبرْ: اختر المجسّمَ ثلاثيَّ الأبعادِ الذي يطابقُ المناظرَ المعطاةَ في الكتاب.', 'قارنِ المنظرَ العلويَّ والأماميَّ والجانبيَّ لكلِّ خيارٍ بالمناظرِ المعطاة.', { p: 186 })]],
    ['🔁 مراجعةٌ تراكميّة', 186, [
      pickCh('٢٩', 'صنّفِ المجسّمَ ذا السطحِ المنحني الذي يبعدُ كلُّ نقاطِه بُعدًا واحدًا عن المركز.', ['كرة', 'أسطوانة', 'مخروط', 'هرم'], 0, { p: 186, sol: ['كرة'] }),
      meta(num('٣٣', 'إحصاء: درجاتُ طالبٍ في أربعةِ اختباراتٍ قصيرةٍ هي ١٥ ، ٨ ، ١٨ ، ١٩. ما متوسّطُها الحسابيّ؟', 15, { p: 186, sol: ['المجموعُ = ١٥ + ٨ + ١٨ + ١٩ = ٦٠', 'المتوسّطُ = ٦٠ ÷ ٤ = ١٥'] }), { k: 'val', e: '(15+8+18+19)/4', v: 15 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق', 186, [
      calcN('٣٤', '6*7.5', 'احسبْ: ٦ × ٧ ١/٢', 45, { p: 186 }), calcN('٣٥', '8*2.75', 'احسبْ: ٨ × ٢ ٣/٤', 22, { p: 186 }), calcN('٣٦', '9/5*5/6', 'احسبْ: ١ ٤/٥ × ٥/٦', 1.5, { p: 186 })]]],
  gens: ['viewG', 'viewQ'] };

/* ═════════ ٩-٨ حجمُ المنشور (ص ١٨٧–١٩٢) ═════════ */
units['9-8'] = { kind: 'lesson', title: 'حجم المنشور', idea: 'أجدُ حجمَ المنشور.',
  vocab: [['الحجم', 'مقدارُ الحيّزِ الذي يشغلُه المجسّم، ويُقاسُ بالوحداتِ المكعّبة.']],
  readyText: 'أستعيدُ: حجمُ المنشورِ = مساحةُ القاعدةِ × الارتفاع.',
  ready: [calcN('🔹', '5*4', 'ما مساحةُ مستطيلٍ ٥ سم × ٤ سم؟', 20, { p: 187, sol: ['٥ × ٤ = ٢٠ سم²'] })],
  intro: [{ h: 'حجمُ المنشور', p: 187, html: KB('حجمُ المنشور', '<p><b>التعبيرُ اللفظيّ:</b> حجمُ المنشورِ (ح) يساوي مساحةَ قاعدتِه (ق) مضروبةً في ارتفاعِه (ع).</p><p><b>الرموز:</b> ح = ق × ع</p><p>ولمتوازي المستطيلات: ح = ل × ض × ع</p>') },
    { tag: 'إثراء', h: '🧊 أداةُ الحجم', tool: el => volTool(el) }, { tag: 'إثراء', h: '🧊 مجسّماتٌ تدورُ بالسحب', tool: el => solidViewer(el) }],
  examples: [
    W('مثال ١: حجمُ متوازي مستطيلات', 187, 'أوجدْ حجمَ متوازي المستطيلاتِ الذي أبعادُه ٥ سم و٤ سم و٣ سم.', [['صيغةُ الحجم', 'ح = ل × ض × ع'], ['عوِّضْ', 'ح = ٥ × ٤ × ٣'], ['اضرب', '= ٦٠'], ['إذن', 'الحجمُ ٦٠ سم³']]),
    cfu(boxQ('تحقّق من فهمك (أ)', 9.5, 5, 3, { u: 'م', p: 188 }), 188),
    W('مثال ٢ من واقعِ الحياة: كيسان', 188, 'كيسان على شكلِ متوازي مستطيلات: (أ) ١٩ × ٩٫٥ × ٢٥ ، (ب) ٢٠ × ٩٫٥ × ٢٤ سم. أيُّهما أكبرُ حجمًا؟', [['الكيس (أ)', '١٩ × ٩٫٥ × ٢٥ = ٤٥١٢٫٥ سم³'], ['الكيس (ب)', '٢٠ × ٩٫٥ × ٢٤ = ٤٥٦٠ سم³'], ['إذن', 'الكيسُ (ب) أكبرُ حجمًا']]),
    cfu(meta(ch('تحقّق من فهمك (ب)', 'علبتا فشار: (أ) ٨٫٥ × ٨٫٥ × ١٢ سم، (ب) ٩٫٥ × ١٠ × ٩٫٥ سم. أيُّهما أكبرُ حجمًا؟ (حجمُ (أ) = ٨٦٧ ، حجمُ (ب) = ٩٠٢٫٥)', ['العلبة (ب)', 'العلبة (أ)', 'متساويتان'], 0, { p: 189, sol: ['(أ): ٨٫٥ × ٨٫٥ × ١٢ = ٨٦٧ سم³', '(ب): ٩٫٥ × ١٠ × ٩٫٥ = ٩٠٢٫٥ سم³'] }), { k: 'cmp', a: 8.5 * 8.5 * 12, b: 9.5 * 10 * 9.5 }), 189),
    W('مثال ٣: منشورٌ ثلاثيّ', 189, 'أوجدْ حجمَ منشورٍ ثلاثيٍّ قاعدتُه مثلثٌ قائمُ الزاويةِ ضلعاه ٦ سم و٨ سم وارتفاعُ المنشورِ ٩ سم.', [['مساحةُ القاعدة', 'ق = ½ × ٦ × ٨ = ٢٤ سم²'], ['حجمُ المنشور', 'ح = ق × ع = ٢٤ × ٩ = ٢١٦ سم³']]),
    cfu(tprismQ('تحقّق من فهمك (جـ)', 4, 5, 7, { p: 190, text: 'أوجدْ حجمَ منشورٍ ثلاثيٍّ قاعدتُه مثلثٌ ضلعاه القائمان ٤ سم و٥ سم وارتفاعُه ٧ سم.' }), 190),
    cfu(tprismQ('تحقّق من فهمك (د)', 3, 6, 5.2, { u: 'ملم', p: 190, text: 'أوجدْ حجمَ منشورٍ ثلاثيٍّ قاعدتُه مثلثٌ ضلعاه القائمان ٣ ملم و٦ ملم وارتفاعُه ٥٫٢ ملم.' }), 190)],
  ex: [
    ['✅ تأكّدْ (أوجدْ حجمَ كلِّ منشورٍ، وقرّبْ إلى أقربِ عُشر)', 190, [
      boxQ('١', 11, 4, 5, { u: 'دسم', p: 190 }), boxQ('٢', 12.2, 8, 7, { p: 190 }), tprismQ('٣', 7, 3, 6, { u: 'م', p: 190 }), tprismQ('٤', 3.4, 5, 8.6, { p: 190 }),
      meta(ch('٥', 'قياس: صندوقان: (أ) ٣ × ٢٫٥ × ٥ ، (ب) ٤ × ٣٫٥ × ٤٫٥ سم. أيُّهما أكبرُ حجمًا؟', ['الصندوق (ب)', 'الصندوق (أ)', 'متساويان'], 0, { p: 190, sol: ['(أ): ٣ × ٢٫٥ × ٥ = ٣٧٫٥', '(ب): ٤ × ٣٫٥ × ٤٫٥ = ٦٣'] }), { k: 'cmp', a: 37.5, b: 63 })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 191, [
      boxQ('٦', 20, 6, 8, { p: 191 }), boxQ('٧', 3, 3, 10, { u: 'دسم', p: 191 }), boxQ('٨', 13.1, 7, 9, { p: 191 }), tprismQ('٩', 8, 9, 11, { p: 191, text: 'أوجدْ حجمَ منشورٍ ثلاثيٍّ ضلعا قاعدتِه القائمان ٨ سم و٩ سم وارتفاعُه ١١ سم.' }),
      tprismQ('١٠', 4, 8.75, 9.5, { p: 191, text: 'أوجدْ حجمَ منشورٍ ثلاثيٍّ قاعدتُه مثلثٌ قاعدتُه ٤ سم وارتفاعُه ٨ ٣/٤ سم وارتفاعُ المنشورِ ٩ ١/٢ سم.' }),
      boxQ('١١', 3.5, 3.5, 3.5, { p: 191, text: 'أوجدْ حجمَ مكعّبٍ طولُ حرفِه ٣ ١/٢ سم. (قرّبْ إلى أقربِ عُشر)' }),
      meta(ch('١٢', 'منظّفات: علبةٌ زرقاءُ ٣٠ × ٣٣ × ٢٠ سم وعلبةٌ حمراءُ ٣٣ × ٢٣ × ٢٠ سم. أيُّهما تتّسعُ لكميّةٍ أكبر؟', ['الزرقاء', 'الحمراء', 'متساويتان'], 0, { p: 191, sol: ['الزرقاء: ٣٠ × ٣٣ × ٢٠ = ١٩٨٠٠ سم³', 'الحمراء: ٣٣ × ٢٣ × ٢٠ = ١٥١٨٠ سم³'] }), { k: 'cmp', a: 30 * 33 * 20, b: 33 * 23 * 20 }),
      meta(num('١٣', 'وعاءٌ أبعادُه ١٫٨ م × ١٫٥ م × ٠٫٣٦ م. ما حجمُه؟ وهل يتّسعُ لـ ٢ م³ من الماء؟ (اكتبِ الحجمَ بالمتر المكعّب)', 0.972, { unit: 'م³', p: 191, skill: 'box', sol: ['ح = ١٫٨ × ١٫٥ × ٠٫٣٦ = ٠٫٩٧٢ م³', 'وهو أقلُّ من ٢ م³، فلا يتّسعُ لـ ٢ م³'] }), { k: 'val', e: '1.8*1.5*0.36', v: 0.972 }),
      meta(num('١٤', 'مبانٍ: ارتفاعُ مبنى فلاتيرون ٢٨٥ م وقاعدتُه مثلثٌ طولُ قاعدتِه ٨٧ م وارتفاعُه ١٧٤ م. أوجدْ حجمَه.', 87 * 174 / 2 * 285, { unit: 'م³', p: 191, skill: 'tprism', sol: ['مساحةُ القاعدةِ = ½ × ٨٧ × ١٧٤ = ٧٥٦٩', 'ح = ٧٥٦٩ × ٢٨٥ = ٢١٥٧١٦٥ م³'] }), { k: 'val', e: '87*174/2*285', v: 87 * 174 / 2 * 285 }),
      meta(num('١٥', 'إذا كان المبنى في المسألةِ السابقةِ ٢٠ طابقًا متساويةً، فما حجمُ كلِّ طابق؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)', Math.round(87 * 174 / 2 * 285 / 20), { unit: 'م³', p: 191, skill: 'tprism', sol: ['٢١٥٧١٦٥ ÷ ٢٠ = ١٠٧٨٥٨٫٢٥ ≈ ١٠٧٨٥٨ م³'] }), { k: 'val', e: '87*174/2*285/20', v: Math.round(87 * 174 / 2 * 285 / 20), d: 0 }),
      meta(num('١٦', 'جبر: مساحةُ قاعدةِ منشورٍ ١٩٫٤ م² وحجمُه ٣٠٦٫٥٢ م³. أوجدْ ارتفاعَه.', rd(306.52 / 19.4, 1), { unit: 'م', p: 191, skill: 'box', sol: ['ح = ق × ع ← ٣٠٦٫٥٢ = ١٩٫٤ × ع', 'ع = ٣٠٦٫٥٢ ÷ ١٩٫٤ = ١٥٫٨ م'] }), { k: 'val', e: '306.52/19.4', v: rd(306.52 / 19.4, 1), d: 1 }),
      open('١٧', 'قدّرْ حجمَ المنشورِ الثلاثيِّ المبيّنِ في الكتابِ (ص ١٩١) بتقريبِ الأبعادِ إلى أعدادٍ سهلة.', 'قرّبْ كلَّ بُعدٍ إلى أقربِ عددٍ صحيحٍ ثمّ احسبْ ½ ق ع × الارتفاع.', { p: 191 }),
      estF('١٨', 'قدّرْ حجمَ متوازي مستطيلاتٍ أبعادُه ٥ ١/٤ و٣ ٣/٤ و٢ ١/٨ سم.', 5.25 * 3.75 * 2.125, 0.1, '≈ ٤٠ سم³ (الدقيقُ ٤١٫٨)', { p: 191, sol: ['٥ × ٤ × ٢ = ٤٠ تقريبًا', 'والحجمُ الدقيقُ ≈ ٤١٫٨ سم³'] }),
      meta(num('١٩', 'تكييف: أبعادُ مكتبٍ ٩ م × ٧ م × ٣٫٥ م. إذا كانت تكلفةُ تكييفِ المترِ المكعّبِ الواحدِ ١٠ ريالاتٍ سنويًّا، فما التكلفةُ الشهريّةُ لتكييفِ المكتبِ كلِّه؟ (بالريال)', 9 * 7 * 3.5 * 10 / 12, { unit: 'ريال', p: 191, skill: 'box', sol: ['ح = ٩ × ٧ × ٣٫٥ = ٢٢٠٫٥ م³', 'التكلفةُ السنويّة = ٢٢٠٫٥ × ١٠ = ٢٢٠٥ ريالًا', 'الشهريّة = ٢٢٠٥ ÷ ١٢ = ١٨٣٫٧٥ ريالًا'] }), { k: 'val', e: '9*7*3.5*10/12', v: 9 * 7 * 3.5 * 10 / 12 }),
      meta(num('٢٠', 'مسبحٌ حجمُ مائِه ٧٣ م³ وقاعدتُه مستطيلةٌ ٧٫٥ م × ٥٫٤ م. أوجدْ عمقَه. (قرّبْ إلى أقربِ عُشر)', rd(73 / (7.5 * 5.4), 1), { unit: 'م', p: 191, skill: 'box', sol: ['مساحةُ القاعدةِ = ٧٫٥ × ٥٫٤ = ٤٠٫٥ م²', 'ع = ٧٣ ÷ ٤٠٫٥ = ١٫٨٠٢ ≈ ١٫٨ م'] }), { k: 'val', e: '73/(7.5*5.4)', v: rd(73 / 40.5, 1), d: 1 }),
      meta(num('٢١', 'كم سنتيمترًا مكعّبًا في المترِ المكعّب؟', 1000000, { unit: 'سم³', p: 192, skill: 'box', sol: ['١ م = ١٠٠ سم ← ١ م³ = ١٠٠ × ١٠٠ × ١٠٠ = ١٬٠٠٠٬٠٠٠ سم³'] }), { k: 'val', e: '100**3', v: 1000000 }),
      pickCh('٢٢', 'ماذا يحدثُ لحجمِ متوازي مستطيلاتٍ إذا ضوعفتْ أبعادُه الثلاثةُ؟', ['يصيرُ ٨ أمثالِه', 'يتضاعفُ مرّتين', 'يصيرُ ٤ أمثالِه', 'لا يتغيّر'], 0, { p: 192, sol: ['ح = ل ض ع ← (٢ل)(٢ض)(٢ع) = ٨ ل ض ع'] }),
      open('٢٣', 'اكتبْ: كيف تجدُ حجمَ المنشورِ الثلاثيِّ؟', 'أجدُ مساحةَ القاعدةِ المثلثةِ (½ ق ع) ثمّ أضربُها في ارتفاعِ المنشور.', { p: 192 })]],
    ['🎯 تدريبٌ على الاختبار', 192, [
      boxQ('٢٤', 14, 12, 24, { d: 0, u: 'بوصة', p: 192, text: 'حوضُ أسماكٍ أبعادُه ١٤ بوصة × ١٢ بوصة × ٢٤ بوصة. ما حجمُه؟' }),
      open('٢٥', 'قِسْ أبعادَ العلبةِ المبيّنةِ في الكتابِ بالمسطرةِ واحسبْ حجمَها.', 'يُحسبُ الحجمُ بضربِ الأبعادِ الثلاثةِ المقيسة.', { p: 192 })]],
    ['🔁 مراجعةٌ تراكميّة', 192, [open('٢٦', 'ارسمِ المجسّمَ الذي مناظرُه معطاةٌ في الكتاب.', 'استعملْ أداةَ المكعّبات.', { p: 192 })]],
    ['📌 الاستعدادُ للدرسِ اللاحق (قدّرْ)', 192, [
      estF('٣٠', 'قدّرْ ٣٫١٤ × ٦', 3.14 * 6, 0.1, '≈ ١٩', { p: 192, sol: ['٣ × ٦ = ١٨ ← ≈ ١٩ (الدقيقُ ١٨٫٨٤)'] }), estF('٣١', 'قدّرْ ٥ × (٢٫٧)²', 5 * 2.7 * 2.7, 0.1, '≈ ٣٦', { p: 192, sol: ['٥ × ٧٫٢٩ = ٣٦٫٤٥ ≈ ٣٦'] }),
      estF('٣٢', 'قدّرْ ٩٫١ × ٨٫٣', 9.1 * 8.3, 0.1, '≈ ٧٥', { p: 192, sol: ['٩ × ٨ = ٧٢ ← الدقيقُ ٧٥٫٥٣'] }), estF('٣٣', 'قدّرْ ٣٫١ × (١٫٧٥)² × ٢', 3.1 * 1.75 * 1.75 * 2, 0.1, '≈ ١٩', { p: 192, sol: ['الدقيقُ ≈ ١٩٫٠'] })]]],
  gens: ['box', 'tpr', 'volh'] };

const SC = [78, 92, 83, 88, 89, 91, 96, 72, 74, 99, 81, 88, 86, 95, 73, 97, 78, 78, 60, 84, 85, 90, 92, 98, 74, 76, 80, 83];
const SC_SUM = SC.reduce((a, b) => a + b, 0), SC_MEAN = rd(SC_SUM / SC.length, 1), SCs = SC.slice().sort((a, b) => a - b), SC_MED = (SCs[SC.length / 2 - 1] + SCs[SC.length / 2]) / 2;
const SC_MODE = (() => { const m = {}; SC.forEach(v => m[v] = (m[v] || 0) + 1); return +Object.keys(m).sort((a, b) => m[b] - m[a])[0]; })();
/* ═════════ ٩-٩ حجمُ الأسطوانة (ص ١٩٣–١٩٧) ═════════ */
units['9-9'] = { kind: 'lesson', title: 'حجم الأسطوانة', idea: 'أجدُ حجمَ الأسطوانة.',
  vocab: [['الأسطوانة', 'مجسّمٌ له قاعدتان دائريّتان متطابقتان ومتوازيتان.']],
  readyText: 'أستعيدُ: مساحةُ الدائرةِ = ط نق².',
  ready: [piQ('🔹', 'مساحةُ دائرةٍ نصفُ قطرِها ٣ = ط × ٣². احسبْها بمفتاحِ ط. (قرّبْ إلى أقربِ عُشر)', 9, { p: 193 })],
  intro: [{ h: 'حجمُ الأسطوانة', p: 193, html: KB('حجمُ الأسطوانة', '<p><b>التعبيرُ اللفظيّ:</b> حجمُ الأسطوانةِ (ح) يساوي مساحةَ قاعدتِها (ق) مضروبةً في ارتفاعِها (ع).</p><p><b>الرموز:</b> ح = ق × ع = ط نق² ع</p>') + '<p>استعملْ مفتاحَ ط في الحاسبةِ ما لم يُطلبْ غيرُ ذلك، وقرّبْ إلى أقربِ عُشر.</p>' },
    { tag: 'إثراء', h: '🧊 أداةُ الحجم', tool: el => volTool(el) }, { tag: 'إثراء', h: '🧊 مجسّماتٌ تدورُ بالسحب', tool: el => solidViewer(el, ['cyl', 'cone', 'sphere', 'box']) }],
  examples: [
    W('مثال ١: حجمُ أسطوانة', 193, 'أوجدْ حجمَ أسطوانةٍ نصفُ قطرِ قاعدتِها ٥ سم وارتفاعُها ٨٫٣ سم. قرّبْ إلى أقربِ عُشر.', [['صيغةُ الحجم', 'ح = ط نق² ع'], ['عوِّضْ', 'ح = ط × ٥² × ٨٫٣'], ['استعملِ الحاسبة', '≈ ٦٥١٫٨٩'], ['إذن', 'الحجمُ ≈ ٦٥١٫٩ سم³']]),
    cfu(cylQ('تحقّق من فهمك (أ)', 3, false, 1.8, { u: 'سم', p: 194 }), 194), cfu(cylQ('تحقّق من فهمك (ب)', 2.4, false, 9, { u: 'م', p: 194, text: 'أوجدْ حجمَ أسطوانةٍ نصفُ قطرِ قاعدتِها ٢٫٤ م وطولُها ٩ م. (قرّبْ إلى أقربِ عُشر)' }), 194),
    W('مثال ٢ من واقعِ الحياة: مقياسُ المطر', 194, 'مقياسُ مطرٍ أسطوانيٌّ قطرُه ٣ سم وارتفاعُه ١٣ سم. أوجدْ حجمَه.', [['نصفُ القطر', 'نق = ٣ ÷ ٢ = ١٫٥ سم'], ['عوِّضْ', 'ح = ط × ١٫٥² × ١٣'], ['إذن', 'ح ≈ ٩١٫٩ سم³']]),
    cfu(cylQ('تحقّق من فهمك (جـ)', 40, true, 50, { u: 'سم', p: 195, text: 'علبةُ دهانٍ أسطوانيّةٌ قطرُها ٤٠ سم وارتفاعُها ٥٠ سم. أوجدْ حجمَها. (قرّبْ إلى أقربِ عُشر)' }), 195)],
  ex: [
    ['✅ تأكّدْ (قرّبِ الناتجَ إلى أقربِ عُشر)', 195, [
      cylQ('١', 3, false, 5, { u: 'م', p: 195 }), cylQ('٢', 1.5, false, 8, { u: 'سم', p: 195 }), cylQ('٣', 11, true, 6.5, { u: 'ملم', p: 195 }),
      cylQ('٤', 7, true, 15, { u: 'سم', p: 195, text: 'عصير: علبةُ عصيرٍ أسطوانيّةٌ قطرُها ٧ سم وارتفاعُها ١٥ سم. ما حجمُها؟ (قرّبْ إلى أقربِ عُشر)' }),
      cylQ('٥', 4, false, 12, { u: 'سم', p: 195, text: 'شمعةٌ أسطوانيّةٌ نصفُ قطرِ قاعدتِها ٤ سم وارتفاعُها ١٢ سم. ما حجمُها؟ (قرّبْ إلى أقربِ عُشر)' })]],
    ['✍️ تدرّبْ وحلَّ المسائل', 196, [
      cylQ('٦', 4, false, 8, { u: 'م', p: 195 }), cylQ('٧', 9, false, 16, { p: 195 }), cylQ('٨', 24, true, 5, { u: 'ملم', p: 195 }), cylQ('٩', 21, true, 8, { u: 'م', p: 195 }), cylQ('١٠', 2, false, 13.3, { p: 195 }), cylQ('١١', 1.8, false, 3.5, { u: 'م', p: 195 }),
      cylQ('١٢', 15, true, 4.8, { u: 'ملم', p: 195 }), cylQ('١٣', 4.5, true, 6.5, { u: 'م', p: 195 }), cylQ('١٤', 6, false, 16 / 3, { p: 195, text: 'أوجدْ حجمَ أسطوانةٍ نصفُ قطرِها ٦ سم وارتفاعُها ٥ ١/٣ سم. (قرّبْ إلى أقربِ عُشر)' }),
      cylQ('١٥', 3.5, false, 7.5, { p: 195, text: 'أوجدْ حجمَ أسطوانةٍ نصفُ قطرِها ٣ ١/٢ سم وارتفاعُها ٧ ١/٢ سم. (قرّبْ إلى أقربِ عُشر)' }), cylQ('١٦', 3.5, false, 14, { p: 195, text: 'زجاجة: أسطوانةٌ نصفُ قطرِها ٣ ١/٢ سم وارتفاعُها ١٤ سم. ما حجمُها؟ (قرّبْ إلى أقربِ عُشر)' }),
      cylQ('١٧', 4, true, 18, { p: 195, text: 'علبةُ عصيرٍ قطرُها ٤ سم وارتفاعُها ١٨ سم. ما حجمُها؟ (قرّبْ إلى أقربِ عُشر)' }), cylQ('١٨', 26, false, 40, { u: 'ملم', p: 195 }),
      cylQ('١٩', 4, true, 75, { u: 'م', p: 195, text: 'أنبوبٌ أسطوانيٌّ قطرُه ٤ م وطولُه ٧٥ م. ما حجمُه؟ (قرّبْ إلى أقربِ عُشر)' }), cylQ('٢٠', 32, false, 86, { p: 195, text: 'أسطوانةٌ نصفُ قطرِها ٣٢ سم وطولُها ٨٦ سم. ما حجمُها؟ (قرّبْ إلى أقربِ عُشر)' }),
      numCh('٢١', 'قدّرْ حجمَ أسطوانةٍ نصفُ قطرِها ٤٫١ وارتفاعُها ٥.', [264, 111, 91, 48], Math.PI * 4.1 * 4.1 * 5, { est: true, p: 195, f: v => NUM(v), sol: ['≈ ٣ × ١٦ × ٥ = ٢٤٠ ، والأقربُ ٢٦٤'] }),
      numCh('٢٢', 'قدّرْ حجمَ أسطوانةٍ قطرُها ٨ وارتفاعُها ٢٫٢.', [264, 111, 91, 48], Math.PI * 16 * 2.2, { est: true, p: 195, f: v => NUM(v), sol: ['نق = ٤ ← ≈ ٣ × ١٦ × ٢ = ٩٦ ، والأقربُ ١١١'] }),
      numCh('٢٣', 'قدّرْ حجمَ أسطوانةٍ قطرُها ٦٫٢ وارتفاعُها ٣.', [264, 111, 91, 48], Math.PI * 3.1 * 3.1 * 3, { est: true, p: 195, f: v => NUM(v), sol: ['نق = ٣٫١ ← ≈ ٣ × ٩ × ٣ = ٨١ ، والأقربُ ٩١'] }),
      numCh('٢٤', 'قدّرْ حجمَ أسطوانةٍ نصفُ قطرِها ٢ وارتفاعُها ٣٫٨.', [264, 111, 91, 48], Math.PI * 4 * 3.8, { est: true, p: 195, f: v => NUM(v), sol: ['≈ ٣ × ٤ × ٤ = ٤٨'] }),
      cylQ('٢٥', 11, true, 25, { pi: '3.14', d: 0, u: 'سم', p: 195, text: 'وعاءُ طبخٍ أسطوانيٌّ قطرُه ١١ سم وارتفاعُه ٢٥٠ ملم. أوجدْ حجمَه بالسنتيمترِ المكعّب. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
      meta(ch('٢٦', 'مقالي: مقلاةٌ مستطيلةٌ ٣٢ × ٢٢ × ٥ سم ومقلاتان دائريّتان قطرُ كلٍّ منهما ٢٠ سم وارتفاعُها ٥ سم. أيُّهما أكبرُ حجمًا: المستطيلةُ أم مجموعُ الدائريّتين؟', ['المستطيلة (٣٥٢٠ سم³)', 'الدائريّتان معًا (≈ ٣١٤٠ سم³)', 'متساويتان'], 0, { p: 196, sol: ['المستطيلة: ٣٢ × ٢٢ × ٥ = ٣٥٢٠', 'الدائريّتان: ٢ × ٣٫١٤ × ١٠² × ٥ = ٣١٤٠'] }), { k: 'cmp', a: 3520, b: 2 * 3.14 * 100 * 5 }),
      meta(num('٢٧', 'أسطوانتان: (أ) نصفُ قطرِها ٤ سم وارتفاعُها ٢ سم، (ب) نصفُ قطرِها ٢ سم. ما ارتفاعُ (ب) ليكونَ حجمُهما متساويًا؟', 8, { unit: 'سم', p: 196, skill: 'cyl', sol: ['حجمُ (أ) = ط × ١٦ × ٢ = ٣٢ ط', 'حجمُ (ب) = ط × ٤ × ع = ٣٢ ط ← ع = ٨ سم'] }), { k: 'val', e: '16*2/4', v: 8 }),
      fld('٢٨', 'أكملْ جدولَ الحجومِ (ط ≈ ٣٫١٤): الأسطوانةُ التي (نق، ع) = (٢، ٤) ثمّ (٤، ٨) ثمّ (٨، ١٦) ثمّ (١٦، ٣٢).', [['(٢، ٤)', 50.24], ['(٤، ٨)', 401.92], ['(٨، ١٦)', 3215.36], ['(١٦، ٣٢)', 25722.88]], { p: 196, skill: 'cyl', sol: ['٣٫١٤ × ٤ × ٤ = ٥٠٫٢٤', '٣٫١٤ × ١٦ × ٨ = ٤٠١٫٩٢', '٣٫١٤ × ٦٤ × ١٦ = ٣٢١٥٫٣٦', '٣٫١٤ × ٢٥٦ × ٣٢ = ٢٥٧٢٢٫٨٨'] }),
      pickCh('٢٩', 'ما أثرُ مضاعفةِ نصفِ القطرِ والارتفاعِ معًا في حجمِ الأسطوانة؟', ['يصيرُ ٨ أمثالِه', 'يتضاعفُ', 'يصيرُ ٤ أمثالِه', 'لا يتغيّر'], 0, { p: 196, sol: ['ط (٢نق)² (٢ع) = ٨ ط نق² ع'] }),
      pickCh('٣٠', 'ورقتان متطابقتان مستطيلتان لُفّتا إحداهما بالطولِ والأخرى بالعرضِ لتكوينِ أسطوانتين. أيُّهما أكبرُ حجمًا؟', ['الأسطوانةُ ذاتُ القاعدةِ الأكبر (الأقصرُ ارتفاعًا)', 'الأسطوانةُ الأطولُ ارتفاعًا', 'متساويتان'], 0, { p: 197, sol: ['نصفُ القطرِ يُربَّعُ في الصيغة فتأثيرُه أكبرُ من الارتفاع'] }),
      open('٣١', 'مسألةٌ مفتوحة: اكتبْ مسألةً عن حجمِ أسطوانةٍ من واقعِ الحياةِ وحلَّها.', 'مثلًا: خزّانٌ أسطوانيٌّ نصفُ قطرِه ٢ م وارتفاعُه ٣ م ← ط × ٤ × ٣ ≈ ٣٧٫٧ م³.', { p: 197 }),
      pickCh('٣٢', 'أسطوانتان لهما نصفُ القطرِ نفسُه، وارتفاعُ الأولى ضعفُ الثانية. ما نسبةُ حجمِ الأولى إلى الثانية؟', ['٢ : ١', '١ : ٢', '٤ : ١', '١ : ١'], 0, { p: 197, sol: ['الحجمُ يتناسبُ مع الارتفاعِ عند ثباتِ نصفِ القطر ← ٢ : ١'] }),
      pickCh('٣٣', 'أسطوانتان لهما الارتفاعُ نفسُه، ونصفُ قطرِ الأولى ضعفُ الثانية. ما نسبةُ حجمِ الأولى إلى الثانية؟', ['٤ : ١', '٢ : ١', '١ : ٤', '٨ : ١'], 0, { p: 197, sol: ['الحجمُ يتناسبُ مع مربّعِ نصفِ القطر ← ٤ : ١'] }),
      open('٣٤', 'اكتبْ: اشرحْ كيف تجدُ حجمَ أسطوانةٍ.', 'نجدُ مساحةَ القاعدةِ الدائريّة (ط نق²) ثمّ نضربُها في الارتفاع.', { p: 197 })]],
    ['🎯 تدريبٌ على الاختبار', 197, [
      cylQ('٣٥', 3.5, true, 9, { pi: '3.14', d: 2, u: 'سم', p: 197, text: 'ما حجمُ أسطوانةٍ قطرُها ٣ ١/٢ سم وارتفاعُها ٩ سم؟ (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ جزءٍ من مئة)' }),
      meta(ch('٣٦', 'أسطوانتان: الأولى نصفُ قطرِها ٧ وارتفاعُها ٤ والثانيةُ نصفُ قطرِها ٤ وارتفاعُها ٧. أيُّ العباراتِ صحيحة؟', ['حجمُ الأولى أكبرُ من حجمِ الثانية', 'حجمُ الثانية أكبرُ', 'الحجمان متساويان'], 0, { p: 197, sol: ['الأولى: ط × ٤٩ × ٤ = ١٩٦ ط', 'الثانية: ط × ١٦ × ٧ = ١١٢ ط'] }), { k: 'cmp', a: 196, b: 112 })]],
    ['🔁 مراجعةٌ تراكميّة', 197, [
      boxQ('٣٧', 6, 4.9, 5.2, { d: 2, u: 'م', p: 197, text: 'قياس: احسبْ حجمَ متوازي المستطيلاتِ الذي طولُه ٦ أمتار وعرضُه ٤٫٩ أمتار وارتفاعُه ٥٫٢ أمتار. (قرّبْ إلى أقربِ جزءٍ من مئة)' }),
      open('٣٨', 'ارسمْ شكلًا ثلاثيَّ الأبعادِ له المناظرُ المعطاةُ في الكتاب. (الدرس ٩-٧)', 'استعملْ أداةَ المكعّباتِ لتجربةِ المجسّمِ ومناظرِه.', { p: 197 }),
      open('٣٩', 'ارسمْ شكلًا ثلاثيَّ الأبعادِ له المناظرُ المعطاةُ في الكتاب (الشكل الثاني). (الدرس ٩-٧)', 'استعملْ أداةَ المكعّباتِ لتجربةِ المجسّمِ ومناظرِه.', { p: 197 }),
      fld('٤٠', 'درجاتُ طلّابِ فصلٍ في مادةِ الدراساتِ الاجتماعيّة: ٧٨ ٩٢ ٨٣ ٨٨ ٨٩ ٩١ ٩٦ ٧٢ ٧٤ ٩٩ / ٨١ ٨٨ ٨٦ ٩٥ ٧٣ ٩٧ ٧٨ ٧٨ ٦٠ / ٨٤ ٨٥ ٩٠ ٩٢ ٩٨ ٧٤ ٧٦ ٨٠ ٨٣. أوجدِ المتوسّطَ والوسيطَ والمنوال. (قرّبْ إلى أقربِ عُشر)', [['المتوسّط', SC_MEAN], ['الوسيط', SC_MED], ['المنوال', SC_MODE]], { p: 197, skill: 'stat', sol: [`المجموعُ ${A(SC_SUM)} ÷ ${A(SC.length)} ≈ ${A(SC_MEAN)}`, `الوسيطُ (بعدَ الترتيب) = ${A(SC_MED)}`, `المنوالُ (الأكثرُ تكرارًا) = ${A(SC_MODE)}`] })]]],
  gens: ['cyl', 'cylD', 'volh'] };


/* ═════════ اختبارُ الفصل (ص ١٩٨) ═════════ */
units.t9c = { kind: 'test', title: 'اختبار الفصل', idea: 'اختبارُ الفصلِ التاسع: الدروسُ من ٩-١ إلى ٩-٩.',
  ex: [['📝 اختبارُ الفصل', 198, [
    meta(num('١', 'أوجدْ مساحةَ متوازي أضلاعٍ قاعدتُه ٩٫٦ سم وارتفاعُه ٨ سم.', 9.6 * 8, { unit: 'سم²', p: 198, skill: 'tri', sol: ['م = ق × ع = ٩٫٦ × ٨ = ٧٦٫٨ سم²'] }), { k: 'val', e: '9.6*8', v: 76.8 }),
    meta(num('٢', 'أوجدْ مساحةَ مثلثٍ قاعدتُه ١٥ سم وارتفاعُه ٧ ١/٣ سم. (قرّبْ إلى أقربِ عددٍ كلّيّ)', Math.round(15 * (22 / 3) / 2), { unit: 'سم²', p: 198, skill: 'tri', sol: ['م = ½ × ١٥ × ٢٢/٣ = ٥٥ سم²'] }), { k: 'val', e: '0.5*15*22/3', v: 55, d: 0 }),
    trapQ('٣', 8, 5, 6, { u: 'كلم', p: 198, d: 0, text: 'أوجدْ مساحةَ شبهِ منحرفٍ قاعدتاه ٨ كلم و٥ كلم وارتفاعُه ٦ كلم.' }),
    compA('٤', [['+', 't', 12, 16], ['+', 'c', 6, [1, 2]]], { u: 'ملم', p: 198, text: 'أوجدْ مساحةَ الشكلِ المركّبِ: مثلثٌ قاعدتُه ١٢ ملم وارتفاعُه ١٦ ملم ونصفُ دائرةٍ نصفُ قطرِها ٦ ملم. (قرّبْ إلى أقربِ عُشر)' }),
    circC('٥', 3.5, false, { u: 'م', p: 198, pi: '22/7', d: 0, text: 'سجّاد: سجادةٌ دائريّةٌ نصفُ قطرِها ٣ ١/٢ م. ما محيطُها؟ (ط ≈ ٢٢/٧، قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
    circA('٦', 9, false, { u: 'سم', p: 198, d: 1 }), circA('٧', 5.2, true, { u: 'م', p: 198 }),
    pickCh('٨', 'نافورةٌ دائريّةٌ قطرُها ٨٫٨ م. أيُّ العباراتِ تمثّلُ مساحتَها؟', ['ط × ٤٫٤²', 'ط × ٨٫٨²', '٢ × ط × ٤٫٤', 'ط × ٨٫٨'], 0, { p: 198, sol: ['نق = ٨٫٨ ÷ ٢ = ٤٫٤ ← م = ط × ٤٫٤²'] }),
    meta(ch('٩', 'يريدُ مهندسٌ بناءَ مسبحٍ على شكلِ مستطيلٍ ١٠ م × ٦ م تتّصلُ به دائرةٌ (نصفا دائرةٍ على الجانبين) نصفُ قطرِها ٣ م. هل يمكنُ بناؤه في أرضٍ مساحتُها ٨٥ م²؟', ['لا، مساحتُه ≈ ٨٨٫٣ م² أكبرُ من ٨٥', 'نعم، مساحتُه أقلُّ من ٨٥', 'نعم، مساحتُه تساوي ٨٥'], 0, { p: 198, sol: ['المستطيل: ١٠ × ٦ = ٦٠ م²', 'نصفا الدائرة = دائرة: ٣٫١٤ × ٣² = ٢٨٫٢٦ م²', 'المجموعُ = ٨٨٫٢٦ م² > ٨٥ م²'] }), { k: 'cmp', a: 60 + 3.14 * 9, b: 85 }),
    pickCh('١٠', 'ما اسمُ المجسّمِ الذي له قاعدتان مستطيلتان متطابقتان وأوجهٌ جانبيّةٌ مستطيلة؟', ['منشورٌ رباعيّ', 'هرمٌ رباعيّ', 'أسطوانة', 'مخروط'], 0, { p: 198, sol: ['منشورٌ رباعيّ (متوازي مستطيلات)'] }),
    pickCh('١١', 'ما اسمُ المجسّمِ الذي قاعدتاه مثلثان متطابقان؟', ['منشورٌ ثلاثيّ', 'هرمٌ ثلاثيّ', 'مخروط', 'كرة'], 0, { p: 198, sol: ['منشورٌ ثلاثيّ'] }),
    pickCh('١٢', 'ما المجسّمُ الذي تشبهُه أسطوانةُ المناديلِ الورقيّةِ؟', ['أسطوانة', 'مخروط', 'هرم', 'كرة'], 0, { p: 198, sol: ['أسطوانة'] }),
    pickCh('١٣', 'ما اسمُ المجسّمِ الذي له قاعدةٌ واحدةٌ وأوجهٌ جانبيّةٌ مثلثةٌ تلتقي في رأس؟', ['هرم', 'منشور', 'أسطوانة', 'كرة'], 0, { p: 198, sol: ['هرم'] }),
    open('١٤', 'ارسمِ المنظرَ العلويَّ والأماميَّ والجانبيَّ للمجسّمِ المبيّنِ في الكتاب.', 'استعملْ أداةَ المكعّبات.', { p: 198 }), open('١٥', 'ارسمِ المجسّمَ الذي مناظرُه معطاةٌ في الكتاب.', 'استعملْ أداةَ المكعّبات.', { p: 198 }),
    cylQ('١٦', 0.75, false, 6, { u: 'سم', p: 198 }), boxQ('١٧', 8, 3, 5, { u: 'سم', p: 198, d: 0 }), boxQ('١٨', 9.75, 3.625, 5.5, { u: 'دسم', p: 198 }), cylQ('١٩', 6, false, 12, { u: 'ملم', p: 198 }),
    numA('٢٠', 'كوبٌ على شكلِ نصفِ أسطوانةٍ نصفُ قطرِها ٤ سم وارتفاعُها ١٠ سم. ما حجمُه؟ (قرّبْ إلى أقربِ عُشر)', [rd(Math.PI * 16 * 10 / 2, 1), rd(3.14 * 16 * 10 / 2, 1)], { unit: 'سم³', p: 198, skill: 'cyl', sol: ['حجمُ الأسطوانةِ كاملةً = ط × ١٦ × ١٠ = ٥٠٢٫٦٥', 'نصفُه ≈ ٢٥١٫٣ سم³'] })]]],
  gens: [] };

/* ═════════ الاختبارُ التراكميّ (٩) (ص ١٩٩–٢٠٠) ═════════ */
units.t9x = { kind: 'test', title: 'الاختبار التراكمي (٩)', idea: 'اختبارٌ تراكميٌّ يشملُ الفصولَ من ١ إلى ٩.',
  ex: [['📝 الاختبارُ التراكميّ', 199, [
    circA('١', 12, false, { u: 'سم', p: 199, f: [1, 4], d: 0, text: 'ما مساحةُ ربعِ دائرةٍ نصفُ قطرِها ١٢ سم؟ (قرّبْ إلى أقربِ عددٍ كلّيّ)' }),
    pickCh('٢', 'سجّادةٌ دائريّةٌ قطرُها ٦ م. أيُّ العباراتِ تمثّلُ محيطَها؟', ['ط × ٦', 'ط × ٣²', '٢ × ط × ٦', 'ط × ٦²'], 0, { p: 199, sol: ['مح = ط ق = ط × ٦'] }),
    meta(num('٣', 'زاويتان متتامّتان، قياسُ إحداهما ٣٥°. ما قياسُ الأخرى؟', 55, { unit: '°', p: 199, sol: ['مجموعُ المتتامّتين ٩٠° ← ٩٠ − ٣٥ = ٥٥°'] }), { k: 'val', e: '90-35', v: 55 }),
    pickCh('٤', 'مضلّعان زواياهما المتناظرةُ متطابقةٌ وأضلاعُهما المتناظرةُ متناسبة. ماذا نسمّيهما؟', ['متشابهين', 'متطابقين', 'متوازيين', 'متعامدين'], 0, { p: 199, sol: ['تطابقُ الزوايا وتناسبُ الأضلاعِ يعني التشابه'] }),
    boxQ('٥', 11, 5, 6, { d: 0, u: 'سم', p: 199, text: 'ما حجمُ متوازي المستطيلاتِ الذي أبعادُه ١١ سم و٥ سم و٦ سم؟' }),
    meta(num('٦', 'كيسٌ فيه ٥ كراتٍ حمراء و٨ زرقاء و٢ صفراء. سُحبتْ كرةٌ زرقاءُ دون إرجاع. ما احتمالُ أن تكونَ الكرةُ الثانيةُ زرقاء؟ (اكتبْه كسرًا عشريًّا)', 7 / 14, { p: 199, skill: 'prob', sol: ['بقي ١٤ كرةً منها ٧ زرقاء', 'الاحتمالُ = ٧/١٤ = ١/٢ = ٠٫٥'] }), { k: 'val', e: '7/14', v: 0.5 }),
    meta(num('٧', 'ما مساحةُ المضلّعِ المبيّنِ في الشكلِ (ص ١٩٩ - انظرْ إلى الشكلِ في الكتاب)؟', 107, { unit: 'سم²', p: 199, sol: ['قسِّمِ المضلّعَ إلى مستطيلاتٍ واجمعْ مساحاتِها أو اطرحْ منه الجزءَ المقصوص (المساحةُ ١٠٧ سم²)'] }), { k: 'val', e: '107', v: 107 }),
    estF('٨', 'قدّرْ ١٥٪ من ٢٣٩٥.', 0.15 * 2395, 0.1, '≈ ٣٦٠', { p: 199, sol: ['١٥٪ ≈ ٠٫١٥ و٢٣٩٥ ≈ ٢٤٠٠ ← ٠٫١٥ × ٢٤٠٠ = ٣٦٠'] }),
    pickCh('٩', 'أيُّ التناسباتِ الآتيةِ يمثّلُ المسألةَ «٣٨٪ من ٨٨ هو جـ»؟', ['٣٨/١٠٠ = جـ/٨٨', '٣٨/٨٨ = جـ/١٠٠', '١٠٠/٣٨ = جـ/٨٨', '٣٨/جـ = ١٠٠/٨٨'], 0, { p: 199, sol: ['النسبةُ المئويّةُ/١٠٠ = الجزءُ/الكلّ ← ٣٨/١٠٠ = جـ/٨٨'] }),
    meta(num('١٠', 'أوجدِ الوسيطَ للأعداد: ١٢٫٨ ، ٢٣٫١ ، ١٩٫٦ ، ١٥٫٧.', (15.7 + 19.6) / 2, { p: 200, sol: ['رتّبْ: ١٢٫٨ ، ١٥٫٧ ، ١٩٫٦ ، ٢٣٫١', 'الوسيطُ = (١٥٫٧ + ١٩٫٦) ÷ ٢ = ١٧٫٦٥'] }), { k: 'val', e: '(15.7+19.6)/2', v: 17.65 }),
    numA('١١ أ', 'أنبوبٌ بلاستيكيٌّ قطرُه الخارجيّ ٣ سم وقطرُه الداخليّ ٢٫٥ سم وطولُه ١٢ سم. ما سعةُ الماءِ التي يتّسعُ لها داخلُ الأنبوب؟ (قرّبْ إلى أقربِ عُشر)', [rd(Math.PI * 1.25 ** 2 * 12, 1), rd(3.14 * 1.25 ** 2 * 12, 1)], { unit: 'سم³', p: 200, skill: 'cyl', sol: ['نق الداخليّ = ٢٫٥ ÷ ٢ = ١٫٢٥', 'ح = ط × ١٫٢٥² × ١٢ ≈ ٥٨٫٩ سم³'] }),
    numA('١١ ب', 'ما حجمُ البلاستيكِ المصنوعِ منه الأنبوبُ نفسُه (الفرقُ بين الأسطوانتين الخارجيّةِ والداخليّة)؟ (قرّبْ إلى أقربِ عُشر)', [rd(Math.PI * 12 * (1.5 ** 2 - 1.25 ** 2), 1), rd(3.14 * 12 * (1.5 ** 2 - 1.25 ** 2), 1)], { unit: 'سم³', p: 200, skill: 'cyl', sol: ['نق الخارجيّ = ١٫٥', 'ح = ط × ١٢ × (١٫٥² − ١٫٢٥²) = ط × ١٢ × ٠٫٦٨٧٥ ≈ ٢٥٫٩ سم³'] })]]],
  gens: [] };

/* ═════════ المولّداتُ (تدريبٌ لا نهائيّ) ═════════ */
const dec = (a, b, k = 10) => r6(rnd(a * k, b * k) / k);
G.tri = L => triQ('', dec(3, 40), dec(2, 30), { skill: 'tri', u: pick(['سم', 'م', 'ملم']) });
G.trap = L => trapQ('', rnd(3, 25), rnd(3, 25), rnd(2, 20), { skill: 'trap', u: pick(['سم', 'م']) });
G.trapx = L => trapQ('', dec(2, 20), dec(2, 20), dec(2, 15), { skill: 'trap', u: pick(['سم', 'م', 'كلم']) });
G.circC = L => { const r = pick([3, 5, 7, 9, 10, 12, 14, 15, 21, 25, 3.5, 4.5]); return circC('', r, false, { skill: 'circC' }); };
G.circCd = L => circC('', pick([8, 11, 14, 16, 18, 20, 28, 35, 42, 50, 7, 21]), true, { skill: 'circC' });
G.circR = L => { const c = pick([20, 25, 30, 40, 48, 50, 62.8, 75]), isR = pick([true, false]); return meta(num('', `محيطُ دائرةٍ ${NUM(c)} سم. أوجدْ ${isR ? 'نصفَ قطرِها' : 'قطرَها'}. (ط ≈ ٣٫١٤، قرّبْ إلى أقربِ عُشر)`, rd(isR ? c / 6.28 : c / 3.14, 1), { unit: 'سم', skill: 'circD', sol: [isR ? `نق = ${NUM(c)} ÷ (٢ × ٣٫١٤) = ${NUM(c / 6.28)}` : `ق = ${NUM(c)} ÷ ٣٫١٤ = ${NUM(c / 3.14)}`] }), { k: 'val', e: isR ? `${c}/6.28` : `${c}/3.14`, v: rd(isR ? c / 6.28 : c / 3.14, 1), d: 1 }); };
G.circA = L => circA('', pick([2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 2.5, 3.5]), false, { skill: 'circA' });
G.circAd = L => circA('', pick([6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 7.2]), true, { skill: 'circA' });
G.semiA = L => { const r = pick([2, 3, 4, 5, 6, 8, 10, 2.5]); return compA('', [['+', 'c', r, [1, 2]]], { u: 'سم', skill: 'circA', text: `أوجدْ مساحةَ نصفِ دائرةٍ نصفُ قطرِها ${A(r)} سم. (قرّبْ إلى أقربِ عُشر)` }); };
G.comp = L => { const a = rnd(5, 20), b = rnd(4, 14), c = rnd(3, 12), d = rnd(2, 10); return compQ('', [['+', 'r', a, b], ['+', 't', c, d]], { u: 'سم', skill: 'comp', text: `أوجدْ مساحةَ الشكلِ المركّبِ: مستطيلٌ ${A(a)} سم × ${A(b)} سم ومثلثٌ قاعدتُه ${A(c)} سم وارتفاعُه ${A(d)} سم.` }); };
G.compc = L => { const a = rnd(5, 20), b = rnd(4, 14), r = pick([2, 3, 4, 5]); return compA('', [['+', 'r', a, b], ['+', 'c', r, [1, 2]]], { u: 'سم', skill: 'comp', text: `أوجدْ مساحةَ الشكلِ المركّبِ: مستطيلٌ ${A(a)} سم × ${A(b)} سم ونصفُ دائرةٍ نصفُ قطرِها ${A(r)} سم. (قرّبْ إلى أقربِ عُشر)` }); };
G.surf = L => { const a = rnd(2, 12), b = rnd(2, 12), c = rnd(2, 12); return meta(num('', `أوجدِ المساحةَ السطحيّةَ لمنشورٍ مستطيلٍ أبعادُه ${A(a)} سم × ${A(b)} سم × ${A(c)} سم.`, surf(a, b, c), { unit: 'سم²', skill: 'surf', sol: [`م = ٢ (${A(a * b)} + ${A(a * c)} + ${A(b * c)}) = ${A(surf(a, b, c))}`] }), { k: 'val', e: `2*(${a}*${b}+${a}*${c}+${b}*${c})`, v: surf(a, b, c) }); };
const SOLN = Object.keys(SOL);
G.solidF = L => solidQ('', pick(SOLN), 'وجهًا');
G.solidE = L => solidQ('', pick(SOLN), 'حرفًا');
G.solidV = L => solidQ('', pick(SOLN), 'رأسًا');
G.viewG = L => viewQ('', pick(Object.keys(VIEWS)), rnd(0, 2));
G.viewQ = G.viewG;
G.box = L => boxQ('', dec(2, 20), dec(2, 15), dec(2, 12), { skill: 'box', u: pick(['سم', 'م', 'دسم']) });
G.tpr = L => tprismQ('', rnd(3, 14), rnd(3, 12), dec(2, 15), { skill: 'tprism', u: pick(['سم', 'م']) });
G.volh = L => { const a = rnd(3, 12), b = rnd(3, 12), h = rnd(2, 10), V = a * b * h; return meta(num('', `حجمُ منشورٍ مستطيلٍ ${A(V)} سم³ ومساحةُ قاعدتِه ${A(a * b)} سم². أوجدِ ارتفاعَه.`, h, { unit: 'سم', skill: 'box', sol: [`ع = ح ÷ ق = ${A(V)} ÷ ${A(a * b)} = ${A(h)}`] }), { k: 'val', e: `${V}/${a * b}`, v: h }); };
G.cyl = L => cylQ('', pick([2, 3, 4, 5, 6, 7, 8, 10, 1.5, 2.5]), false, rnd(2, 20), { skill: 'cyl' });
G.cylD = L => cylQ('', pick([4, 6, 8, 10, 12, 14, 16, 20, 5]), true, rnd(2, 20), { skill: 'cyl' });
Object.assign(GN, { tri: 'مساحةُ المثلث', trap: 'مساحةُ شبهِ المنحرف', trapx: 'شبهُ منحرفٍ بقيمٍ عشريّة', circC: 'محيطُ الدائرةِ (نصفُ القطر)', circCd: 'محيطُ الدائرةِ (القطر)', circR: 'إيجادُ القطرِ أو نصفِ القطرِ من المحيط', circA: 'مساحةُ الدائرةِ (نصفُ القطر)', circAd: 'مساحةُ الدائرةِ (القطر)', semiA: 'مساحةُ نصفِ الدائرة', comp: 'مساحةُ شكلٍ مركّبٍ (مستطيلٌ ومثلث)', compc: 'مساحةُ شكلٍ مركّبٍ (مستطيلٌ ونصفُ دائرة)', surf: 'المساحةُ السطحيّةُ لمنشورٍ مستطيل', solidF: 'عددُ أوجهِ المجسّم', solidE: 'عددُ أحرفِ المجسّم', solidV: 'عددُ رؤوسِ المجسّم', viewG: 'مناظرُ المجسّمات', viewQ: 'مناظرُ المجسّمات', box: 'حجمُ متوازي المستطيلات', tpr: 'حجمُ المنشورِ الثلاثيّ', volh: 'إيجادُ ارتفاعِ منشور', cyl: 'حجمُ الأسطوانةِ (نصفُ القطر)', cylD: 'حجمُ الأسطوانةِ (القطر)' });

/* عناوينُ قوائمِ التدرّب: نصُّ السؤالِ وحدَه (لا نصُّ الرسمِ المرفق) */
Object.values(units).forEach(U => (U.ex || []).forEach(s => s[2].forEach(P => { if (P.html && !P.ltitle) P.ltitle = P.text; })));

export default fixNegs({ units, gens: G, gnames: GN, skills: GN });
