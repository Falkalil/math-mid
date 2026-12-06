// أدواتُ الصفّ الثاني المتوسّط: الأعدادُ النسبيّة (كسورٌ دقيقة)، لغةُ العباراتِ [٣/٤] × ٢، مولّداتُ المسائل، بطاقةُ «أداة مساعدة»
import { AR, fmt, rnd, pick, shuf, toW } from './mathkit.js';
import { toast, pageUrl, star } from './engine.js';
import { fr, frs, mixed, gcd } from './algebra.js';
import * as EN from './engine.js';
export { rnd, pick, shuf, AR, fmt, star };
const tg = t => typeof t === 'number' ? AR(t) : t;
export const num = (t, ...a) => EN.num(tg(t), ...a), ch = (t, ...a) => EN.ch(tg(t), ...a), mcq = (t, ...a) => EN.mcq(tg(t), ...a), open = (t, ...a) => EN.open(tg(t), ...a), fld = (t, ...a) => EN.fld(tg(t), ...a), fnq = (t, ...a) => EN.fnq(tg(t), ...a);

/* ═════════ الأعدادُ النسبيّة ═════════ */
export class Q {
  constructor(n, d = 1) { if (!d) throw new Error('قسمةٌ على صفر'); if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; this.n = n / g; this.d = d / g; }
  add(o) { return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { return new Q(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { return new Q(this.n * o.n, this.d * o.d); }
  div(o) { return new Q(this.n * o.d, this.d * o.n); }
  neg() { return new Q(-this.n, this.d); }
  abs() { return new Q(Math.abs(this.n), this.d); }
  pow(k) { if (k < 0) return new Q(1).div(this.pow(-k)); let r = new Q(1); for (let i = 0; i < k; i++) r = r.mul(this); return r; }
  get v() { return this.n / this.d; }
  get int() { return this.d === 1; }
  cmp(o) { return this.n * o.d - o.n * this.d; }
  eq(o) { return this.cmp(o) === 0; }
  /** هل يُكتبُ كسرًا عشريًّا منتهيًا؟ */
  get terminating() { let d = this.d; while (d % 2 === 0) d /= 2; while (d % 5 === 0) d /= 5; return d === 1; }
  static parse(s) {
    s = toW(String(s)).replace(/[−–]/g, '-').trim(); let m;
    if ((m = s.match(/^(-?)(\d+)\s+(\d+)\s*\/\s*(\d+)$/))) return new Q((m[1] ? -1 : 1) * (+m[2] * +m[4] + +m[3]), +m[4]);
    if ((m = s.match(/^(-?\d+)\s*\/\s*(\d+)$/))) return new Q(+m[1], +m[2]);
    if ((m = s.match(/^(-?)(\d*)\.(\d+)$/))) return new Q((m[1] ? -1 : 1) * +((m[2] || '0') + m[3]), Math.pow(10, m[3].length));
    if ((m = s.match(/^-?\d+$/))) return new Q(+s, 1);
    return null;
  }
}
export const q = (n, d = 1) => new Q(n, d);
/** نصٌّ يُكتبُ في خانةِ الإجابة: 3/4 ، -3/4 ، -1 1/2 ، 5 */
export function qs(x, form) {
  if (x.int) return String(x.n);
  if (form === 'mixed' && Math.abs(x.n) > x.d) { const a = Math.abs(x.n), w = Math.floor(a / x.d); return (x.n < 0 ? '-' : '') + w + ' ' + (a % x.d) + '/' + x.d; }
  return x.n + '/' + x.d;
}
/** عرضُ عددٍ نسبيٍّ بالصيغةِ المطلوبة: كسر ، عددٌ كسريّ ، كسرٌ عشريّ */
export function qh(x, form) {
  if (form === 'dec') return AR(decOf(x));
  if (x.int) return AR(x.n);
  if (form === 'mixed' && Math.abs(x.n) > x.d) { const a = Math.abs(x.n), w = Math.floor(a / x.d); return (x.n < 0 ? '<span class="mxd"><b class="w">−</b>' : '<span class="mxd">') + `<b class="w">${AR(w)}</b>${fr(a % x.d, x.d)}</span>`; }
  return frs(x.n, x.d);
}
/** الكسرُ العشريّ المنتهي (أو مقرّبٌ إلى 6 منازل) */
export function decOf(x, max = 6) { const v = x.v; if (x.terminating) { const s = String(Math.round(v * 1e9) / 1e9); return s; } return String(Math.round(v * Math.pow(10, max)) / Math.pow(10, max)); }
/** كسرٌ عشريٌّ دوريّ: يعيدُ {int, pre, rep} لقيمةٍ موجبة */
export function repDec(x) {
  const neg = x.n < 0; let n = Math.abs(x.n), d = x.d; const w = Math.floor(n / d); let r = n % d; const seen = new Map(), digs = []; let start = -1;
  while (r && start < 0 && digs.length < 40) { if (seen.has(r)) { start = seen.get(r); break; } seen.set(r, digs.length); r *= 10; digs.push(Math.floor(r / d)); r %= d; }
  return { neg, int: w, pre: (start < 0 ? digs : digs.slice(0, start)).join(''), rep: start < 0 ? '' : digs.slice(start).join('') };
}
export function repHTML(x) { const o = repDec(x); return `<span class="dnum" dir="ltr">${o.neg ? '−' : ''}${o.int}${o.pre || o.rep ? '.' : ''}${o.pre}${o.rep ? `<span class="ovl">${o.rep}</span>` : ''}</span>`; }

/* ═════════ لغةُ العبارات ═════════
   [3/4]  كسر ·  [2 1/3]  عددٌ كسريّ ·  [-3/4] سالب ·  0.25 عشريّ ·  + - × ÷ ^ ( ) */
export function E(src) {
  const T = []; const s = String(src); let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (c === ' ') { i++; continue; }
    if (c === '[') { const j = s.indexOf(']', i); T.push({ t: 'L', v: s.slice(i + 1, j) }); i = j + 1; continue; }
    if (/[\d.]/.test(c)) { let j = i; while (j < s.length && /[\d.]/.test(s[j])) j++; T.push({ t: 'N', v: s.slice(i, j) }); i = j; continue; }
    if ('+-−×*÷:^()'.includes(c)) { T.push({ t: c === '−' ? '-' : c === '*' ? '×' : c === ':' ? '÷' : c }); i++; continue; }
    if (c === 'ل') { T.push({ t: 'V', v: c }); i++; continue; }
    throw new Error('رمزٌ غيرُ معروفٍ في العبارة: ' + c + ' في ' + src);
  }
  let k = 0; const peek = () => T[k] && T[k].t, take = () => T[k++];
  const lit = v => { const x = Q.parse(v); if (!x) throw new Error('عددٌ غيرُ صالح: ' + v); const m = v.match(/^(-?)(\d+)\s+(\d+)\/(\d+)$/); const h = m ? `<span class="mxd">${m[1] ? '<b class="w">−</b>' : ''}<b class="w">${AR(m[2])}</b>${fr(m[3], m[4])}</span>` : /\//.test(v) ? frs(...v.replace(/[−–]/g, '-').split('/').map(Number)) : (/^[-−–]/.test(v) ? `<i class="op">\u2212</i>` : '') + `<b class="n">${AR(v.replace(/^[-−–]/, ''))}</b>`; return { q: x, h }; };
  const atom = () => { const t = take(); if (!t) throw new Error('عبارةٌ ناقصة: ' + src);
    if (t.t === 'L') return lit(t.v); if (t.t === 'N') return lit(t.v);
    if (t.t === '(') { const e = expr(); if (take().t !== ')') throw new Error('قوسٌ ناقص'); return { q: e.q, h: `<i class="pr">(</i>${e.h}<i class="pr">)</i>`, par: 1 }; }
    throw new Error('رمزٌ غيرُ متوقّع: ' + t.t); };
  const power = () => { let b = atom(); if (peek() === '^') { take(); let neg = false; if (peek() === '-') { take(); neg = true; } const e = atom(); const ev = e.q.v * (neg ? -1 : 1); if (!Number.isInteger(ev)) throw new Error('أسٌّ غيرُ صحيح'); b = { q: b.q.pow(ev), h: `${b.h.includes('class="fr"') && !b.par ? `<i class="pr">(</i>${b.h}<i class="pr">)</i>` : b.h}<sup>${neg ? '−' : ''}${e.h.replace(/<i class="pr">[()]<\/i>/g, '').replace(/<b class="n">٠<\/b>/g, '<b class="n z0">٠</b>')}</sup>` }; } return b; };
  const unary = () => { if (peek() === '-') { take(); const u = unary(); return { q: u.q.neg(), h: `<i class="op">−</i>${u.h}` }; } return power(); };
  const term = () => { let a = unary(); while (peek() === '×' || peek() === '÷') { const o = take().t; const b = unary(); a = { q: o === '×' ? a.q.mul(b.q) : a.q.div(b.q), h: `${a.h}<i class="op">${o}</i>${b.h}` }; } return a; };
  const expr = () => { let a = term(); while (peek() === '+' || peek() === '-') { const o = take().t; const b = term(); a = { q: o === '+' ? a.q.add(b.q) : a.q.sub(b.q), h: `${a.h}<i class="op">${o === '-' ? '−' : '+'}</i>${b.h}` }; } return a; };
  const r = expr(); if (k < T.length) throw new Error('بقيّةٌ في العبارة: ' + src);
  return { q: r.q, h: `<span class="mx">${r.h}</span>`, src };
}
/** عرضٌ فقط */
export const X = src => E(src).h;
/** قيمةٌ فقط */
export const V = src => E(src).q;

/* ═════════ أنواعُ الإجابات المخصّصة ═════════ */
const fnAns = (fn, show, o = {}) => ({ type: 'fn', fn, show, kp: o.kp, w: o.w, ph: o.ph });
const sup = s => String(s).replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹⁻]/g, c => c === '⁻' ? '^-' : '^' + '⁰¹²³⁴⁵⁶⁷⁸⁹'.indexOf(c));

/** إجابةٌ نسبيّة: تقبلُ كسرًا أو عددًا كسريًّا أو عشريًّا حسبَ o.form */
export function rat(tag, text, x, o = {}) {
  const form = o.form; const A = { type: 'frac', v: qs(x, form), simplest: o.any ? false : (form === 'dec' ? false : true), form };
  if (form === 'dec') A.form = undefined;
  return { tag: tg(tag), text, ans: A, sol: o.sol, mc: o.mc === false ? undefined : mcRat(x, form), ...strip(o, ['form', 'any', 'mc', 'sol']) };
}
const strip = (o, ks) => { const r = { ...o }; ks.forEach(k => delete r[k]); return r; };
/** مسألةُ عبارةٍ نسبيّة: أوجدِ الناتج في أبسطِ صورة */
export function rq(tag, src, o = {}) {
  const e = E(src); const form = o.form; const word = form === 'mixed' ? 'اكتبِ الناتجَ عددًا كسريًّا في أبسط صورة' : form === 'improper' ? 'اكتبِ الناتجَ كسرًا غيرَ فعليّ' : form === 'dec' ? 'أوجدِ الناتجَ كسرًا عشريًّا' : 'أوجدِ الناتجَ في أبسط صورة';
  const P = rat(tag, `${o.text || word + ':'} <div class="exp">${e.h}</div>`, e.q, { form, any: o.any, sol: o.sol || [`${e.h} = ${qh(e.q, form)}`] });
  return { ...P, ...strip(o, ['form', 'any', 'sol', 'text']) };
}
/** عبارةٌ عدديّة ناتجُها عدد (صحيح أو عشريّ) */
export function nq(tag, src, o = {}) {
  const e = E(src); const v = Math.round(e.q.v * 1e9) / 1e9;
  return { tag: tg(tag), text: `${o.text || 'أوجدْ قيمةَ العبارة:'} <div class="exp">${e.h}</div>`, ans: { type: 'num', v, unit: o.unit }, sol: o.sol || [`${e.h} = ${AR(v)}`], mc: undefined, ...strip(o, ['sol', 'text', 'unit']) };
}
/** مقارنة: ضعْ > أو < أو = */
export function cq(tag, a, b, o = {}) {
  const A = typeof a === 'string' ? E(a) : a, B = typeof b === 'string' ? E(b) : b; const c = A.q.cmp(B.q);
  return { tag: tg(tag), text: o.text || 'ضعْ <b>&gt;</b> أو <b>&lt;</b> أو <b>=</b> مكانَ ○:', html: `<div class="exp">${A.h} <b class="cmpc">○</b> ${B.h}</div>`, htmlOpt: true, ans: { type: 'choice', opts: ['&gt;', '&lt;', '='], v: c > 0 ? 0 : c < 0 ? 1 : 2 }, sol: o.sol || [`${A.h} ${c > 0 ? '&gt;' : c < 0 ? '&lt;' : '='} ${B.h}`], ...strip(o, ['sol', 'text']) };
}
/** ترتيبُ أعدادٍ نسبيّةٍ تُكتبُ مفصولةً بالفاصلة */
export function oq(tag, items, o = {}) {
  const Es = items.map(s => E(s)); const idx = Es.map((e, i) => i).sort((i, j) => (o.desc ? -1 : 1) * Es[i].q.cmp(Es[j].q)); const want = idx.map(i => Es[i]);
  const judge = raw => { const parts = String(raw).split(/[،;؛]|,(?=\s)|\s{2,}/).map(x => x.trim()).filter(Boolean); if (parts.length < 2) return { empty: true, msg: 'اكتبِ الأعدادَ مفصولةً بالفاصلة «،» مثل: -1/2، 0.3، 2/3' }; const L = parts.map(x => Q.parse(x)); if (L.some(x => !x)) return { empty: true, msg: 'اكتبِ كلَّ عددٍ كسرًا أو عشريًّا مثل: -3/4 أو 0.5' }; const ok = L.length === want.length && L.every((x, i) => x.eq(want[i].q)); return { ok, msg: ok ? '' : 'راجعْ ترتيبَك: حوِّلِ الأعدادَ إلى صورةٍ واحدةٍ (كسورٍ عشريّة) ثم قارنْ.' }; };
  const show = want.map(w => w.h).join('<i class="op">،</i> ');
  return { tag: tg(tag), text: `${o.text || (o.desc ? 'رتّبِ الأعدادَ الآتيةَ من الأكبرِ إلى الأصغر' : 'رتّبِ الأعدادَ الآتيةَ من الأصغرِ إلى الأكبر')} (اكتبْها مفصولةً بفاصلة):<div class="exp">${Es.map(e => e.h).join('<i class="op">،</i> ')}</div>`, ans: fnAns(judge, show, { kp: 'rat', w: '280px', ph: 'مثل: -1/2، 0.3، 2/3' }), sol: [show], ...strip(o, ['desc', 'text']) };
}
/** الصيغةُ العلميّة: a × 10^n */
export function sciOf(v) { if (v === 0) return { m: 0, e: 0 }; const neg = v < 0; v = Math.abs(v); let e = Math.floor(Math.log10(v)); let m = v / Math.pow(10, e); m = Math.round(m * 1e9) / 1e9; if (m >= 10) { m /= 10; e++; } if (m < 1) { m *= 10; e--; } m = Math.round(m * 1e9) / 1e9; return { m: neg ? -m : m, e }; }
export const sciH = (m, e) => `<span class="mx" dir="ltr"><b class="n">${AR(m)}</b><i class="op">×</i><b class="n">10</b><sup>${AR(e)}</sup></span>`;
export function sq(tag, text, v, o = {}) {
  const w = sciOf(v);
  const judge = raw => { let s = sup(toW(String(raw))).replace(/[−–]/g, '-').replace(/\s+/g, '').replace(/[xX*·]/g, '×'); const m = s.match(/^(-?\d*\.?\d+)×10\^?\(?(-?\d+)\)?$/); if (!m) return { empty: true, msg: 'اكتبْها هكذا: 3.5 × 10^4 (استعملْ ^ للأس).' }; const a = +m[1], e = +m[2]; if (Math.abs(a - w.m) < 1e-9 && e === w.e) return { ok: true }; if (Math.abs(a * Math.pow(10, e) - v) < Math.abs(v) * 1e-9) return { ok: false, msg: 'القيمةُ صحيحة، لكنّ الصيغةَ العلميّةَ تتطلّبُ أن يكونَ العددُ الأوّلُ أكبرَ من أو يساوي 1 وأقلَّ من 10.' }; return { ok: false, msg: '' }; };
  return { tag: tg(tag), text, ans: fnAns(judge, sciH(w.m, w.e), { kp: 'sci', w: '210px', ph: 'مثل: 3.5 × 10^4' }), sol: o.sol || [sciH(w.m, w.e)], ...strip(o, ['sol']) };
}
/** عددٌ بالصيغةِ القياسيّة (يُقبلُ بدونِ فواصلِ الآلاف) */
export const std = (tag, text, v, o = {}) => num(tag, text, v, { sol: [`${AR(v)}`], ...o });

/** حقلان أو أكثر مرتبطان: [[label, value]] */
export const two = (tag, text, pairs, o = {}) => fld(tag, text, pairs.map(([l, v]) => [l, v]), o);
/** تحويلُ قيمةٍ إلى سؤالِ اختيارٍ من متعدّد (للألعاب) */
export function mcRat(x, form) {
  const cand = []; const push = r => { if (r && isFinite(r.v) && !r.eq(x)) cand.push(r); };
  push(x.neg()); if (x.n) push(new Q(x.d, x.n)); push(new Q(x.n + 1, x.d)); push(new Q(x.n, x.d + 1)); push(new Q(x.n * 2, x.d * 3)); push(new Q(x.n + x.d, x.d)); push(new Q(x.n - x.d, x.d)); push(new Q(x.n * x.d, x.d * x.d + 1));
  const seen = new Set([qh(x, form)]), ds = [];
  for (const c of shuf(cand)) { const h = qh(c, form); if (!seen.has(h)) { seen.add(h); ds.push(h); } if (ds.length === 3) break; }
  if (ds.length < 3) return undefined; const opts = shuf([qh(x, form), ...ds]); return { opts, a: opts.indexOf(qh(x, form)) };
}
/** اختيارٌ من متعدّد لعددٍ صحيح/عشريّ */
export function mcNum(v, unit = '') {
  const u = unit ? ' ' + unit : ''; const c = shuf([v + 1, v - 1, v * 2, v + 10, v - 10, v / 2, -v, v + 2].map(x => Math.round(x * 1e6) / 1e6).filter(x => x !== v)); const ds = [...new Set(c)].slice(0, 3); if (ds.length < 3) return undefined; const opts = shuf([v, ...ds]).map(x => AR(String(x)) + u); return { opts, a: opts.indexOf(AR(String(v)) + u) };
}

/* ═════════ أرقامٌ عشوائيّة للمولّدات ═════════ */
export const rf = (maxN = 9, maxD = 9, neg = true) => { const d = rnd(2, maxD); let n = rnd(1, maxN); if (n % d === 0) n++; return new Q(neg && Math.random() < .45 ? -n : n, d); };
export const lit = x => '[' + qs(x) + ']';
export const litM = x => '[' + qs(x, 'mixed') + ']';

/* ═════════ مقتطفٌ من صفحةِ الكتاب (يُعرضُ الشكلُ الأصليّ) ═════════ */
export function crop(p, box, alt, maxW = 560) {
  const [x0, y0, x1, y1] = box, w = x1 - x0, h = y1 - y0;
  return `<div class="pfig" role="img" aria-label="${alt || 'شكلٌ من الكتاب، صفحة ' + p}" style="max-width:${maxW}px;aspect-ratio:${w}/${h};background-image:url(${pageUrl(p)});background-size:${1000 / w * 100}% ${1288 / h * 100}%;background-position:${w >= 1000 ? 0 : x0 / (1000 - w) * 100}% ${h >= 1288 ? 0 : y0 / (1288 - h) * 100}%"></div>`;
}

/* ═════════ بطاقةُ «أداة مساعدة» (روابطُ خارجيّة تُفتحُ في نافذةٍ جديدة) ═════════ */
export const EXT = {
  eq: { t: 'محرّر المعادلات العربي', u: 'https://claude.ai/artifact/2edn1jpowbcpRVsK87sPuy', i: '🧮', d: 'اكتبْ معادلاتِك ورموزَك الرياضيّةَ بالعربيّة.' },
  board: { t: 'السبورة الذكيّة', u: 'https://claude.ai/artifact/Q6mhwxy3nBNtd4mPwMs16W', i: '🖍️', d: 'سبّورةٌ للرسمِ والشرح — تصميم: أ. حسن الزهراني.' },
};
export function extLinks(root = document) {
  root.querySelectorAll('a[data-ext]').forEach(a => { if (a._x) return; a._x = 1; a.addEventListener('click', e => { if (typeof navigator !== 'undefined' && navigator.onLine === false) { e.preventDefault(); toast('📡 هذه الأداةُ تحتاجُ إلى اتّصالٍ بالإنترنت. اتّصلْ ثم أعدِ المحاولة، وبقيّةُ الكتابِ تعملُ دونَ اتّصال.'); } }); });
}
export function helperCard(el, kinds = ['eq', 'board'], note) {
  el.innerHTML = `<p class="meta">${note || 'أدواتٌ إضافيّةٌ تُفتحُ في نافذةٍ جديدة (تحتاجُ إلى اتّصالٍ بالإنترنت).'}</p><div class="helpers">${kinds.map(k => `<a class="helper" data-ext href="${EXT[k].u}" target="_blank" rel="noopener noreferrer"><span>${EXT[k].i}</span><b>${EXT[k].t}</b><small>${EXT[k].d}</small></a>`).join('')}</div>`;
  extLinks(el);
}
export const helper = (kinds, note) => ({ tag: '🧰 أداة مساعدة', h: 'أداةٌ مساعدة', tool: el => helperCard(el, kinds, note) });

/* ═════════ تجميعُ الوحدة ═════════ */
export const L = (...items) => items;

/* ═════════ الكسورُ العشريّةُ الدوريّة: D('-3.0(9)') ═════════ */
export function D(spec) {
  const m = String(spec).match(/^(-?)(\d+)(?:\.(\d*)(?:\((\d+)\))?)?$/); if (!m) throw new Error('كسرٌ عشريٌّ غيرُ صالح: ' + spec);
  const neg = !!m[1], w = m[2], pre = m[3] || '', rep = m[4] || ''; let x = new Q(+w);
  if (pre) x = x.add(new Q(+pre, Math.pow(10, pre.length)));
  if (rep) x = x.add(new Q(+rep, Math.pow(10, pre.length) * (Math.pow(10, rep.length) - 1)));
  if (neg) x = x.neg();
  const h = `<span class="dnum" dir="ltr">${neg ? '\u2212' : ''}${AR(w)}${pre || rep ? ',' : ''}${AR(pre)}${rep ? `<span class="ovl">${AR(rep)}</span>` : ''}</span>`;
  return { q: x, h, spec };
}
/** نصٌّ للكسرِ العشريّ من Q (دوريّ إن لزم) بصيغةِ D */
export function specOf(x) { const o = repDec(x); return (o.neg ? '-' : '') + o.int + (o.pre || o.rep ? '.' + o.pre : '') + (o.rep ? '(' + o.rep + ')' : ''); }
/** كسرٌ ← كسرٌ عشريّ: منتهٍ فيُكتبُ رقمًا، ودوريٌّ فيُختارُ من متعدّد */
export function fd(tag, src, o = {}) {
  const e = typeof src === 'string' ? E(src) : src; const x = e.q;
  if (x.terminating) return { tag: tg(tag), text: `${o.text || 'اكتبْ الكسرَ أو العددَ الكسريَّ الآتيَ على صورةِ كسرٍ عشريّ:'} <div class="exp">${e.h}</div>`, ans: { type: 'num', v: Math.round(x.v * 1e9) / 1e9 }, sol: [`${e.h} = ${AR(decOf(x))}`], hints: ['اقسمِ البسطَ على المقام: ' + AR(Math.abs(x.n)) + ' ÷ ' + AR(x.d)], ...o.rest };
  const right = specOf(x), o2 = repDec(x); const D1 = s => D(s).h; const cand = new Set(); const pre = o2.pre, rep = o2.rep, w = (o2.neg ? '-' : '') + o2.int;
  const push = (p, r) => { const sp = w + (p || r ? '.' + p + (r ? '(' + r + ')' : '') : ''); if (sp !== right) cand.add(sp); };
  if (pre) { push('', pre + rep); push(pre + rep, ''); push(pre.slice(0, -1), pre.slice(-1) + rep); } else { push(rep, ''); push(rep.slice(0, 1), rep.slice(1) || rep); push(rep + rep.slice(0, 1), ''); }
  push(rep.slice(0, 1), ''); push(pre, rep.slice(0, 1)); const ds = [...cand].slice(0, 3); if (ds.length < 3) push(pre + '0', rep), ds.push(...[...cand].filter(c => !ds.includes(c)).slice(0, 3 - ds.length));
  const opts = shuf([right, ...ds.slice(0, 3)]);
  return { tag: tg(tag), text: `${o.text || 'اكتبْ الكسرَ أو العددَ الكسريَّ الآتيَ على صورةِ كسرٍ عشريّ، واخترْ الكتابةَ الصحيحة:'} <div class="exp">${e.h}</div>`, ans: { type: 'choice', opts: opts.map(D1), v: opts.indexOf(right) }, sol: [`${e.h} = ${D1(right)} (الأرقامُ التي تحتَها خطٌّ تتكرّرُ إلى ما لا نهاية)`], hints: ['اقسمِ البسطَ على المقامِ حتى يتكرّرَ الباقي.'], htmlOpt: true, mc: { opts: opts.map(D1), a: opts.indexOf(right) } };
}
/** كسرٌ عشريّ (منتهٍ أو دوريّ) ← كسرٌ اعتياديّ في أبسطِ صورة */
export function df(tag, spec, o = {}) {
  const d = D(spec); return rat(tag, `${o.text || 'اكتبْ الكسرَ العشريَّ الآتيَ على صورةِ كسرٍ اعتياديٍّ أو عددٍ كسريٍّ في أبسطِ صورة:'} <div class="exp">${d.h}</div>`, d.q, { form: o.form || 'mixed', sol: o.sol || [`${d.h} = ${qh(d.q, o.form || 'mixed')}`], hints: o.hints || (/\(/.test(spec) ? ['سمِّ الكسرَ س، واضربْ في 10 أو 100 بحسبِ عددِ الأرقامِ المتكرّرة، ثم اطرحْ.'] : ['اكتبِ الكسرَ بمقامٍ 10 أو 100 أو 1000 ثم بسِّطْ.']) });
}
/** تقريبُ ناتجِ قسمةٍ إلى منزلةٍ عشريّة */
export function rd(tag, text, v, digits = 3, o = {}) { const r = Math.round(v * Math.pow(10, digits)) / Math.pow(10, digits); return num(tag, text, r, { sol: [`${AR(r)}`], ...o }); }

/* ═════════ الجذور والقوائم (الفصل ٢) ═════════ */
export const lst = (t, ...a) => EN.lst(tg(t), ...a);
/** جذرٌ تربيعيّ بصيغةِ HTML: x نصٌّ جاهزٌ (أرقامٌ عربيّة أو كسر) */
export const RT = (x, idx) => `<span class="mx rad" dir="ltr">${idx ? `<sup class="ri">${AR(idx)}</sup>` : ''}<i class="op rs">√</i><span class="rb">${x}</span></span>`;
/** جذر عدد/كسر: RTQ(Q) */
export const RTQ = (x, idx) => RT(x.d === 1 ? AR(x.n) : fr(x.n, x.d), idx);
export const dsp = v => AR(String(Math.round(v * 1e9) / 1e9));
/** قيمةٌ عدديّة (الجذرُ يُحسب بالكود) */
export const nv = (tag, text, v, o = {}) => num(tag, text, Math.round(v * 1e9) / 1e9, { sol: o.sol || [dsp(v)], ...o });
/** حلُّ س² = ن: الجوابُ ±r (قائمةٌ غيرُ مرتّبة) */
export const sqSol = (tag, varName, nHtml, r, o = {}) => lst(tag, `حلَّ المعادلةَ: <span class="mx" dir="ltr">${varName}<sup>٢</sup> = ${nHtml}</span> وتحقّقْ من حلّك. (اكتبِ الحلّين مفصولين بفاصلة «،»${Number.isInteger(r) ? '' : ' بصورةٍ عشريّة'})`, [-r, r], { unordered: true, sol: [`${varName} = ± ${dsp(r)}`], ...o });

/* أرقامٌ هنديّة في نصٍّ/HTML (خارجَ الوسوم فقط): الفاصلةُ العشريّةُ «٫» */
export const hin = h => String(h).replace(/(<[^>]*>)|([^<]+)/g, (m, t, x) => t ? t : x.replace(/(\d)\.(?=\d)/g, '$1٫').replace(/\d/g, d => '٠١٢٣٤٥٦٧٨٩'[d]));
