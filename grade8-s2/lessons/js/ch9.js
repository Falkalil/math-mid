// الفصلُ التاسع: الجبر — المعادلاتُ والمتباينات (ص ١٣٦–١٧٥) — المحتوى من الكتاب؛ كلُّ إجابةٍ تُحسبُ بالكود؛ ما ليس في الكتاب يُوسمُ «إثراء»
import { AR, fmt, rnd, pick, shuf, toW, parseNum } from './mathkit.js';
import { $, $$, tbl, star } from './engine.js';
import { num, ch, open, fld, fnq, lst, crop, helper } from './kit8.js';

const units = {}; const G = {}; const GN = {};
const r6 = x => Math.round(x * 1e6) / 1e6;
/* عرضُ الأعداد: العددُ العشريُّ الطويلُ (٣١٣٣٣٣…) يُعرضُ كسرًا بسيطًا بدلَ الفاصلةِ العائمة */
const A = s => { if (typeof s === 'number' && Number.isFinite(s)) { const v = r6(s); if (Math.abs(v * 1e4 - Math.round(v * 1e4)) > 1e-6) for (let d = 2; d <= 60; d++) { const n = Math.round(v * d); if (Math.abs(v - n / d) < 2e-6) return AR(`${n}/${d}`); } s = v; } return AR(String(s)).replace(/,/g, '٫'); };
const S = (title, html, pred) => pred ? [title, html, pred] : [title, html];
const W = (tag, text, ws, o = {}) => ({ tag, text, ws, ...o });
const KB = (t, h) => `<div class="kb"><b>${t}</b><br>${h}</div>`;
const O = (tag, text, model, o = {}) => open(tag, text, model, o);
const fig = (p, box, alt, w = 420) => { const [a, b, c, d] = box; return crop(p, [Math.max(0, a - 12), Math.max(0, b - 12), Math.min(1000, c + 14), Math.min(1288, d + 10)], alt, w); };
const cf = P => ({ ...P, cfu: true });
const PGN = (p, w = 560) => crop(p, [0, 0, 1000, 1288], 'صفحة ' + A(p) + ' من الكتاب', w);   // الصفحةُ كاملةً (للأسئلةِ التي تعتمدُ على الشكل)

/* ═════════ محرّكُ كثيراتِ الحدود (يحسبُ كلَّ إجابةٍ ويتحقّقُ من تكافؤِ عباراتِ الطالب) ═════════ */
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', SUPA = n => String(n).replace(/\d/g, d => SUP[d]);
const nrm = s => toW(String(s)).replace(/⟨\s*(\S+)\s+(\S+)\/(\S+)\s*⟩/g, '($1+$2/$3)').replace(/[٫]/g, '.').replace(/[−–—]/g, '-').replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/ـ/g, '').replace(/[\[\{]/g, '(').replace(/[\]\}]/g, ')');
function lexP(s) {
  s = nrm(s); const T = []; let i = 0;
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    if (/[0-9.]/.test(c)) { let j = i; while (j < s.length && /[0-9.]/.test(s[j])) j++; T.push({ t: 'n', v: parseFloat(s.slice(i, j)) }); i = j; continue; }
    if (SUP.includes(c)) { let j = i, e = ''; while (j < s.length && SUP.includes(s[j])) { e += SUP.indexOf(s[j]); j++; } T.push({ t: '^' }, { t: 'n', v: +e }); i = j; continue; }
    if ('+-*/^()'.includes(c)) { T.push({ t: c }); i++; continue; }
    if (/[ء-يa-zA-Z]/.test(c)) { T.push({ t: 'v', v: c }); i++; continue; }
    throw new Error('رمزٌ غيرُ معروف: ' + c);
  }
  return T;
}
const mkey = o => Object.keys(o).filter(k => o[k]).sort().map(k => k + o[k]).join('');
const kparse = k => { const o = {}; k.replace(/([^\d])(\d+)/g, (_, v, e) => { o[v] = +e; }); return o; };
const clean = m => { for (const [k, v] of [...m]) { const r = Math.round(v * 1e9) / 1e9; if (Math.abs(r) < 1e-9) m.delete(k); else m.set(k, r); } return m; };
const padd = (a, b, s = 1) => { const r = new Map(a); for (const [k, v] of b) r.set(k, (r.get(k) || 0) + s * v); return clean(r); };
const pmul = (a, b) => { const r = new Map(); for (const [ka, va] of a) for (const [kb, vb] of b) { const o = kparse(ka), p = kparse(kb); for (const k in p) o[k] = (o[k] || 0) + p[k]; const k = mkey(o); r.set(k, (r.get(k) || 0) + va * vb); } return clean(r); };
const pconst = c => clean(new Map([['', c]]));
const pvar = v => new Map([[v + '1', 1]]);
const ppow = (a, n) => { let r = pconst(1); for (let i = 0; i < n; i++) r = pmul(r, a); return r; };
export function parseP(s) {
  const T = lexP(s); let i = 0;
  const peek = () => T[i], eat = t => { if (T[i] && T[i].t === t) { i++; return true; } return false; };
  function expr() { let r = term(); for (;;) { if (eat('+')) r = padd(r, term()); else if (eat('-')) r = padd(r, term(), -1); else break; } return r; }
  function term() { let r = unary(); for (;;) { const p = peek(); if (!p) break; if (p.t === '*') { i++; r = pmul(r, unary()); } else if (p.t === '/') { i++; const d = unary(); if (d.size !== 1 || !d.has('')) throw new Error('قسمةٌ على غيرِ عدد'); r = pmul(r, pconst(1 / d.get(''))); } else if (p.t === 'v' || p.t === '(' || p.t === 'n') r = pmul(r, unary()); else break; } return r; }
  function unary() { if (eat('-')) return pmul(pconst(-1), unary()); if (eat('+')) return unary(); return power(); }
  function power() { let b = atom(); if (eat('^')) { const e = T[i++]; if (!e || e.t !== 'n') throw new Error('أسٌّ غيرُ صالح'); b = ppow(b, e.v); } return b; }
  function atom() { const p = T[i++]; if (!p) throw new Error('عبارةٌ غيرُ مكتملة'); if (p.t === 'n') return pconst(p.v); if (p.t === 'v') return pvar(p.v); if (p.t === '(') { const r = expr(); if (!eat(')')) throw new Error('قوسٌ ناقص'); return r; } throw new Error('عبارةٌ غيرُ صالحة'); }
  const r = expr(); if (i < T.length) throw new Error('عبارةٌ غيرُ صالحة'); return r;
}
export const peq = (a, b) => a.size === b.size && [...a].every(([k, v]) => Math.abs((b.get(k) || 0) - v) < 1e-7);
const varsIn = s => [...new Set(lexP(s).filter(t => t.t === 'v').map(t => t.v))];
const dv = v => v === 'ج' ? 'جـ' : v === 'ه' ? 'هـ' : v;
const degOf = k => { const o = kparse(k); return Object.values(o).reduce((x, y) => x + y, 0); };
/* عرضُ كثيرةِ حدودٍ نصًّا: الحدودُ ذاتُ الدرجةِ الأعلى أوّلًا والثوابتُ أخيرًا */
export function showP(P, order = [], frac = false) {
  const ks = [...P.keys()]; if (!ks.length) return '٠';
  const rank = k => { const o = kparse(k); const vs = Object.keys(o); return vs.length ? Math.min(...vs.map(v => { const x = order.indexOf(v); return x < 0 ? 99 : x; })) : 100; };
  ks.sort((a, b) => degOf(b) - degOf(a) || rank(a) - rank(b) || (a < b ? -1 : 1));
  return ks.map((k, idx) => {
    const c = P.get(k), o = kparse(k), vs = Object.keys(o).sort((x, y) => (order.indexOf(x) < 0 ? 99 : order.indexOf(x)) - (order.indexOf(y) < 0 ? 99 : order.indexOf(y)));
    const body = vs.map(v => dv(v) + (o[v] > 1 ? SUPA(o[v]) : '')).join('');
    const ca = Math.abs(c); let cs = (ca === 1 && body) ? '' : A(r6(ca)); if (frac && Number.isInteger(ca) === false) { for (let d = 2; d <= 12; d++) { const n = Math.round(ca * d); if (Math.abs(ca - n / d) < 1e-9) { cs = `{${A(n)}/${A(d)}}`; break; } } }
    const t = cs + body;
    return idx === 0 ? (c < 0 ? '−' : '') + t : (c < 0 ? ' − ' : ' + ') + t;
  }).join('');
}
export const simp = s => showP(parseP(s), varsIn(s));
/* عرضُ عبارةٍ مكتوبةٍ بالأرقامِ العربيّةِ كما هي (اتجاهُ النصّ من اليمين) */
export const X = s => `<span class="ax" dir="rtl">${String(s).replace(/⟨\s*(\S+)\s+(\S+)\/(\S+)\s*⟩/g, (_, w, a, b) => `${w}<span class="fr"><b>${a}</b><b>${b}</b></span>`).replace(/\{([^{}\/]+)\/([^{}]+)\}/g, (_, a, b) => `<span class="fr"><b>${a}</b><b>${b}</b></span>`).replace(/\d/g, d => '٠١٢٣٤٥٦٧٨٩'[d]).replace(/-/g, '−').replace(/\./g, '٫')}</span>`;
export const XS = s => X(s);
/* تقسيمُ العبارةِ إلى حدودٍ عليا (بلا فتحِ الأقواس) */
function topTerms(s) {
  s = nrm(s).replace(/\s+/g, ''); const out = []; let d = 0, cur = '';
  for (const c of s) { if (c === '(') d++; if (c === ')') d--; if (d === 0 && (c === '+' || c === '-') && cur) { out.push(cur); cur = c === '-' ? '-' : ''; } else cur += c; }
  if (cur) out.push(cur); return out;
}
/* الحدود المتغيّرةُ والثوابتُ بالترتيب الذي كُتبتْ به العبارة (الحدُّ = بلا أقواس) */
export function termsOf(s) { return topTerms(s).map(t => { const P = parseP(t); const k = [...P.keys()][0] ?? ''; return { src: t, coef: P.get(k) ?? 0, key: k, isConst: k === '' }; }); }
/* التحقّقُ من إجابةِ الطالب: مكافئةٌ ومبسّطةٌ (بلا أقواسٍ وبلا حدودٍ متشابهةٍ غيرِ مجمَّعة) */
export const judgeEx = (target, o = {}) => raw => {
  let P; try { P = parseP(raw); } catch (e) { return { empty: true, msg: 'اكتبِ العبارةَ مثل: ٥س + ٢٠ (استعملْ لوحةَ الأزرار)' }; }
  if (!peq(P, target)) return { ok: false, msg: o.wrong || 'العبارةُ التي كتبتَها غيرُ مكافئةٍ للمطلوب؛ راجعْ ضربَ كلِّ حدٍّ وإشاراتِ الحدود.' };
  if (!o.allowParens && /[()\[\]]/.test(raw)) return { ok: false, msg: 'العبارةُ مكافئةٌ، لكنْ أعدْ كتابتَها بلا أقواس.' };
  if (!o.allowLike) { let T; try { T = termsOf(raw); } catch (e) { return { empty: true, msg: 'اكتبِ العبارةَ بصورةٍ صحيحة.' }; } const ks = T.map(t => t.key); if (new Set(ks).size < ks.length) return { ok: false, msg: 'العبارةُ مكافئةٌ، لكنْ ما زالتْ فيها حدودٌ متشابهةٌ لم تُجمَع؛ بسّطْها أكثر.' }; }
  return { ok: true };
};
/* إظهارُ مفاتيحِ المتغيّراتِ في لوحةِ الأزرار لهذه المسألة */
const keysMount = (vars, extra = []) => el => { const root = el.closest('.pc') || el.parentElement, keys = [...new Set([...vars.map(dv), '+', '−', '×', '(', ')', ...extra])].join(' ').replace(/جـ/g, 'جـ');
  const set = () => root.querySelectorAll('input.ans').forEach(i => { if (!i.dataset.kpx) i.dataset.kpx = keys; }); set(); new MutationObserver(set).observe(root, { childList: true, subtree: true }); };
/* سؤالُ كتابةِ عبارةٍ: الجوابُ كثيرةُ حدودٍ مبسَّطة */
export function exQ(tag, text, src, o = {}) {
  const P = parseP(src), order = varsIn(src), vs = o.vars || order, show = o.show || showP(P, order);
  return fnq(tag, text, judgeEx(P, o), X(show), { kp: 'expr', mount: keysMount(vs, o.sup ? ['^'] : []), sol: o.sol, p: o.p, skill: o.skill, ph: 'اكتبِ العبارة', w: '220px', html: o.html, hints: o.hints, _poly: P, _show: show, _src: src });
}
/* ═════ ملاحظةٌ: حلُّ خطوات التوزيع كما في الكتاب ═════ */
function groups(s) { s = nrm(s).replace(/\s+/g, ''); const gs = []; let d = 0, st = -1; for (let i = 0; i < s.length; i++) { if (s[i] === '(') { if (d === 0) st = i; d++; } else if (s[i] === ')') { d--; if (d === 0) gs.push([st, i]); } } return { s, gs }; }
export function distSteps(src) {
  const { s, gs } = groups(src); let m, inner;
  if (gs.length === 1 && gs[0][0] > 0) { m = s.slice(0, gs[0][0]); inner = s.slice(gs[0][0] + 1, gs[0][1]); }
  else if (gs.length === 2 && gs[0][0] === 0 && gs[1][0] === gs[0][1] + 1) { const a = s.slice(1, gs[0][1]), b = s.slice(gs[1][0] + 1, gs[1][1]); if (topTerms(b).length === 1) { m = b; inner = a; } else { m = a; inner = b; } }
  else if (gs.length === 1 && gs[0][0] === 0 && gs[0][1] < s.length - 1) { m = s.slice(gs[0][1] + 1); inner = s.slice(1, gs[0][1]); }
  else return null;
  const ts = topTerms(inner), D = t => t.replace(/^-/, '').replace(/\*/g, '×');
  const mm = m.startsWith('-') ? `(${m})` : m;
  const l2 = ts.map((t, i) => { const neg = t.startsWith('-'); return (i ? ' + ' : '') + `${mm} × ${neg ? '(' + t + ')' : t}`; }).join('');
  return [X(src.replace(/-/g, '−')) + ' = ' + X(l2), '= ' + X(simp(src))];
}

/* ═════════ معادلاتٌ ومتباينات: تحقّقٌ بالتناسب (اسمُ المتغيّرِ حرٌّ) ═════════ */
const renameP = (P, from, to) => { const r = new Map(); for (const [k, v] of P) { const o = kparse(k); if (from in o) { o[to] = (o[to] || 0) + o[from]; delete o[from]; } r.set(mkey(o), (r.get(mkey(o)) || 0) + v); } return r; };
const eqPoly = s => { const p = nrm(s).split('='); if (p.length !== 2 || !p[0].trim() || !p[1].trim()) throw new Error('معادلةٌ غيرُ صالحة'); return padd(parseP(p[0]), parseP(p[1]), -1); };
const proportional = (a, b) => { if (a.size !== b.size || !a.size) return false; let c = null; for (const [k, v] of a) { if (!b.has(k)) return false; const q = v / b.get(k); if (c === null) c = q; else if (Math.abs(q - c) > 1e-7) return false; } return Math.abs(c) > 1e-9; };
const varOnly = P => { const s = new Set(); for (const k of P.keys()) Object.keys(kparse(k)).forEach(v => s.add(v)); return [...s]; };
/* سؤالُ كتابةِ معادلة: يقبلُ أيَّ معادلةٍ مكافئةٍ بالتناسبِ (تبديلُ الطرفين أو ترتيبُ الحدود) وأيَّ اسمٍ للمتغيّر */
export function eqQ(tag, text, src, o = {}) {
  const srcs = Array.isArray(src) ? src : [src], Ts = srcs.map(eqPoly), tv = varOnly(Ts[0]);
  const judge = raw => { let P; try { P = eqPoly(raw); } catch (e) { return { empty: true, msg: 'اكتبِ المعادلةَ بإشارةِ = مثل: ٢س + ٣ = −٥' }; }
    const rv = varOnly(P); let Q = P; if (rv.length === 1 && tv.length === 1 && rv[0] !== tv[0]) Q = renameP(P, rv[0], tv[0]);
    return Ts.some(T => proportional(Q, T)) ? { ok: true } : { ok: false, msg: o.wrong || 'المعادلةُ لا تمثّلُ الجملةَ؛ حدّدِ المتغيّرَ ثمّ ترجمْ كلَّ جزءٍ من الجملة.' }; };
  return fnq(tag, text, judge, X(srcs[0]), { kp: 'expr', mount: keysMount(tv.length ? tv : ['س'], ['=']), sol: o.sol, p: o.p, skill: o.skill, ph: 'اكتبِ المعادلة', w: '240px', html: o.html, _eq: srcs[0], _alts: srcs });
}
/* حقلُ معادلةٍ داخلَ سؤالٍ متعدّدِ الحقول */
const eqF = (label, src) => { const srcs = Array.isArray(src) ? src : [src], Ts = srcs.map(eqPoly), tv = varOnly(Ts[0]); return [label, 0, 'fn', { kp: 'expr', w: '220px', show: X(srcs[0]), fn: raw => { let P; try { P = eqPoly(raw); } catch (e) { return { empty: true, msg: 'اكتبِ المعادلةَ بإشارةِ =' }; } const rv = varOnly(P); let Q = P; if (rv.length === 1 && tv.length === 1 && rv[0] !== tv[0]) Q = renameP(P, rv[0], tv[0]); return Ts.some(T => proportional(Q, T)) ? { ok: true } : { ok: false, msg: 'المعادلةُ لا تمثّلُ المسألة.' }; }, _eqs: srcs }]; };
/* عددٌ بأكثرَ من قيمةٍ مقبولة (اختلافُ قيمةِ ط) */
const numA = (tag, text, vals, o = {}) => fnq(tag, text, raw => { raw = String(raw || '').trim(); const v = parseNum(raw); if (!raw || isNaN(v) || /[\/^×÷+]/.test(raw.replace(/^-/, ''))) return { empty: true, msg: 'اكتبِ الناتجَ عددًا واحدًا.' }; return vals.some(w => Math.abs(v - w) < 1e-6) ? { ok: true } : { ok: false, msg: o.msg || 'راجعِ الحسابَ والتقريب.' }; },
  A(vals[0]) + (o.unit ? ' ' + o.unit : '') + (vals.length > 1 ? ` (أو ${vals.slice(1).map(A).join(' أو ')} بحسبِ قيمةِ ط المستعملة)` : ''), o);
const TF = ['صحيحة', 'خاطئة'];
/* مقارنةُ عددين: اختيارٌ صحيحةٌ/خاطئة تُحسبُ آليًّا */
const cmpQ = (tag, a, op, b, o = {}) => { const t = { '>': a > b, '<': a < b, '≥': a >= b, '≤': a <= b }[op]; return ch(tag, `بيّنْ ما إذا كانتِ العبارةُ الآتيةُ صحيحةً أم خاطئة: ${X(`${a < 0 ? '−' : ''}${Math.abs(a)} ${op} ${b < 0 ? '−' : ''}${Math.abs(b)}`)}` + (o.after || ''), TF, t ? 0 : 1, { sol: [`${A(a)} ${t ? 'تحقّقُ' : 'لا تحقّقُ'} العلاقةَ ${op} ${A(b)} على خطِّ الأعداد؛ فالعبارةُ ${t ? 'صحيحة' : 'خاطئة'}.`], p: o.p, skill: 'cmp' }); };
const rd1 = x => Math.round((x + 1e-9) * 10) / 10;

/* ═════════ حلُّ المعادلاتِ الخطّيّة وخطواتُه ═════════ */
const eqVar = src => varOnly(eqPoly(src))[0];
export function solveLin(src) { const D = eqPoly(src), v = varOnly(D); if (v.length !== 1) throw new Error('متغيّرٌ واحد: ' + src); const a = D.get(v[0] + '1') || 0, b = D.get('') || 0; if (!a) throw new Error('لا حلَّ وحيد: ' + src); return r6(-b / a); }
const fracOf = c => { for (let d = 1; d <= 12; d++) { const n = Math.round(c * d); if (Math.abs(c - n / d) < 1e-9) return [n, d]; } return null; };
const vtxt = (c, v) => showP(new Map([[v + '1', c]]), [v], true);
export function eqSteps(src) {
  const [ls, rs] = src.split('='); let L = parseP(ls), R = parseP(rs); const v = eqVar(src), vk = v + '1', out = [X(src)];
  if ((L.get(vk) || 0) === 0 && (R.get(vk) || 0) !== 0) { [L, R] = [R, L]; out.push('نكتبُ الطرفَ الذي فيه المتغيّرُ على اليمين: ' + X(`${showP(L, [v], true)} = ${showP(R, [v], true)}`)); }
  const aL = L.get(vk) || 0, bL = L.get('') || 0, aR = R.get(vk) || 0, bR = R.get('') || 0, fr = /[{\/]/.test(src);
  const cur = `${showP(L, [v], fr)} = ${showP(R, [v], fr)}`; if (cur.replace(/\s/g, '') !== nrm(src).replace(/\s/g, '').replace(/-/g, '−') && out.length === 1) out.push('بعدَ التبسيط: ' + X(cur));
  let a = aL, b = bL, c = bR;
  if (aR !== 0) { a = r6(aL - aR); out.push(`${aR > 0 ? 'نطرحُ' : 'نضيفُ'} ${X(vtxt(Math.abs(aR), v))} ${aR > 0 ? 'من' : 'إلى'} الطرفين: ` + X(`${showP(new Map([[vk, a], ['', bL]].filter(x => x[1] !== 0)), [v], fr) || '٠'} = ${A(bR)}`)); }
  if (b !== 0) { c = r6(c - b); out.push(`${b > 0 ? 'نطرحُ' : 'نضيفُ'} ${A(Math.abs(b))} ${b > 0 ? 'من' : 'إلى'} الطرفين: ` + X(`${vtxt(a, v)} = ${fr ? (fracOf(c) && fracOf(c)[1] > 1 ? '{' + A(fracOf(c)[0]) + '/' + A(fracOf(c)[1]) + '}' : A(c)) : A(c)}`)); }
  const val = r6(c / a), f = fracOf(a);
  if (a !== 1) out.push(fr && f && f[1] > 1 && Math.abs(f[0]) !== 1 ? `نضربُ الطرفين في مقلوبِ المعامل` : fr && f && f[1] > 1 ? `نضربُ الطرفين في ${A(f[1] * Math.sign(f[0]))}` : `نقسمُ الطرفين على ${A(a)}`);
  out.push(X(`${v} = ${A(val)}`));
  return out;
}
const chkLine = (src, val) => { const v = eqVar(src), [ls, rs] = src.split('='), sub = t => t.replace(new RegExp(v, 'g'), `(${A(val)})`); return `التحقّق: ${X(sub(ls) + ' = ' + sub(rs))} ⟵ ${X(showP(parseP(sub(ls))) + ' = ' + showP(parseP(sub(rs))))} ✓`; };
/* قراءةُ عددٍ يكتبُه الطالب: عشريٌّ أو كسرٌ أو عددٌ كسريّ */
export function parseRat(raw) {
  let s = toW(String(raw || '')).replace(/[٫,]/g, '.').replace(/[−–—]/g, '-').replace(/[÷]/g, '/').trim(); let m;
  if ((m = s.match(/^(-?)(\d+)\s+(\d+)\s*\/\s*(\d+)$/))) return (m[1] ? -1 : 1) * (+m[2] + +m[3] / +m[4]);
  if ((m = s.match(/^(-?\d+(?:\.\d+)?)\s*\/\s*(\d+(?:\.\d+)?)$/))) return +m[1] / +m[2];
  if ((m = s.match(/^-?\d*\.?\d+$/))) return +s;
  return NaN;
}
const ratJudge = (vals, o = {}) => raw => { const v = parseRat(raw); if (isNaN(v)) return { empty: true, msg: 'اكتبِ عددًا (مثل: ٣ أو −٢٫٥ أو ٢١/٨).' }; return vals.some(w => Math.abs(v - w) < 1e-6 || (o.round && Math.abs(v - w) <= 0.5 * 10 ** -o.round + 1e-9)) ? { ok: true } : { ok: false, msg: o.msg || 'راجعْ خطواتِ الحلّ: العمليّةُ العكسيّةُ بالترتيب، وتحقّقْ بالتعويض.' }; };
const niceNum = v => Math.abs(v * 1000 - Math.round(v * 1000)) < 1e-6;
/* سؤالُ حلِّ معادلةٍ بالترتيب: الجوابُ يُحسَبُ بالكود وتُولَّدُ خطواتُه ويُتحقَّقُ بالتعويض */
export function lq(tag, src, o = {}) {
  const v = solveLin(src), vn = eqVar(src), show = niceNum(v) ? A(v) : (() => { const f = fracOf(v); return f ? `${A(f[0])}/${A(f[1])}` : A(v); })();
  return fnq(tag, (o.t || 'حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:') + ' ' + X(src) + (o.more || ''), ratJudge([v], { round: niceNum(v) ? 0 : 2 }), show + (niceNum(v) && !Number.isInteger(v) ? '' : ''), { kp: 'frac', sol: [...(o.sol || eqSteps(src)), chkLine(src, v)], p: o.p, skill: o.skill || 'eq2', html: o.html, hints: o.hints || ['اعكسِ العمليّاتِ بترتيبٍ معاكس: أزلْ ما يُجمعُ أو يُطرحُ أوّلًا ثمّ ما يضربُ المتغيّرَ أو يقسمُه.'], _eq: src, _val: v, _fnv: String(v) });
}

/* حقولٌ عدديّةٌ تقبلُ أكثرَ من قيمةٍ لكلِّ حقل (اختلافُ قيمةِ ط) */
const numJudge = vals => raw => { raw = String(raw || '').trim(); const v = parseNum(raw); if (!raw || isNaN(v) || /[\/^×÷+]/.test(raw.replace(/^-/, ''))) return { empty: true, msg: 'اكتبِ الناتجَ عددًا واحدًا.' }; return vals.some(w => Math.abs(v - w) < 1e-6) ? { ok: true } : { ok: false, msg: 'راجعِ الحسابَ والتقريب.' }; };
const fldN = (tag, text, specs, o = {}) => fld(tag, text, specs.map(([l, vals, u]) => [l + (u ? ' (' + u + ')' : ''), vals[0], 'fn', { fn: numJudge(vals), show: vals.map(A).join(' أو ') }]), o);
export const varOf = eqVar;

/* ═════════ أنماطٌ خاصّةٌ بأدواتِ هذا الفصل (تُحقَنُ مرّةً واحدة) ═════════ */
function css9() {
  if (typeof document === 'undefined' || document.getElementById('g8c9css')) return;
  const s = document.createElement('style'); s.id = 'g8c9css';
  s.textContent = `.t9{display:flex;flex-direction:column;gap:10px}.t9 .row9{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.t9 button.b9{min-height:44px;min-width:44px;padding:6px 12px;border-radius:12px;border:2px solid #6b4c9a;background:#fff;color:#4a2f78;font:inherit;font-weight:700;cursor:pointer}
.t9 button.b9.on{background:#6b4c9a;color:#fff}.t9 .ax{font-weight:700}
.tg{display:inline-flex;gap:3px;padding:4px 6px;border:2px dashed #b9a6d6;border-radius:10px;margin:3px;background:#faf7ff;align-items:center;flex-wrap:wrap}
.tl{display:inline-flex;align-items:center;justify-content:center;width:30px;height:30px;border-radius:6px;font-style:normal;font-weight:800;font-size:15px;color:#222;border:1.5px solid rgba(0,0,0,.35)}
.tl.x{background:#7ccf8f;width:40px}.tl.p{background:#ffe27a}.tl.n{background:#f08a8a}
.t9 .eqs{font-size:1.15rem;text-align:center;padding:6px;background:#f3eefb;border-radius:10px}
.t9 .chip{min-height:44px;min-width:56px;padding:6px 12px;border-radius:12px;border:2px solid #888;background:#fff;font:inherit;font-size:1.1rem;font-weight:800;cursor:pointer}
.t9 .chip.sel{outline:3px solid #6b4c9a;background:#efe6ff}.t9 .chip.shake{animation:sh9 .3s}
@keyframes sh9{25%{transform:translateX(-5px)}75%{transform:translateX(5px)}}
.t9 input[type=range]{width:min(100%,320px);min-height:44px}.t9 .msg9{min-height:1.4em;font-weight:700;color:#4a2f78}
.t9 svg{max-width:100%;height:auto}`;
  document.head.appendChild(s);
}
const EC = (a, b) => `${a} = ${b}`;
const sgn = (v, first) => first ? (v < 0 ? '−' : '') + A(Math.abs(v)) : (v < 0 ? ' − ' : ' + ') + A(Math.abs(v));

/* ═════════ أداةُ بطاقاتِ الجبر: توزيعُ ك على (س + ج) ═════════ */
function distTool(el) {
  css9(); let k = 2, c = 3, x = 2;
  const tile = t => `<i class="tl ${t}">${t === 'x' ? 'س' : t === 'p' ? '١' : '−١'}</i>`;
  function draw() {
    const cs = c >= 0 ? 'p' : 'n', grp = `<span class="tg">${tile('x')}${tile(cs).repeat(Math.abs(c))}</span>`, kc = k * c;
    const L = `${A(k)}(س ${c < 0 ? '−' : '+'} ${A(Math.abs(c))})`, Rr = `${A(k)}س ${kc < 0 ? '−' : '+'} ${A(Math.abs(kc))}`;
    el.innerHTML = `<div class="t9"><p class="meta">اختر عددَ المجموعات ك وعددَ البطاقاتِ ج، ثمّ شاهدْ كيف تُعادُ كتابةُ العبارةِ بخاصيّةِ التوزيع. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9"><b>ك =</b>${[1, 2, 3, 4, 5].map(v => `<button class="b9 ${v === k ? 'on' : ''}" data-k="${v}">${A(v)}</button>`).join('')}</div>
      <div class="row9"><b>ج =</b>${[-4, -3, -2, -1, 1, 2, 3, 4].map(v => `<button class="b9 ${v === c ? 'on' : ''}" data-c="${v}">${A(v)}</button>`).join('')}</div>
      <div><b>${A(k)} مجموعاتٍ، في كلٍّ منها بطاقةُ (س) و${A(Math.abs(c))} من بطاقاتِ ${c < 0 ? '(−١)' : '(١)'}:</b><div>${grp.repeat(k)}</div></div>
      <div><b>بعد جمعِ البطاقاتِ المتشابهة:</b><div><span class="tg">${tile('x').repeat(k)}</span><span class="tg">${tile(cs).repeat(Math.abs(kc))}</span></div></div>
      <div class="eqs"><span class="ax" dir="rtl">${L} = ${Rr}</span></div>
      <div class="row9"><label>قيمةُ س = <b>${A(x)}</b> <input type="range" min="-6" max="6" step="1" value="${x}" aria-label="قيمة س"></label></div>
      <div class="eqs"><span class="ax" dir="rtl">${A(k)}(${A(x)} ${c < 0 ? '−' : '+'} ${A(Math.abs(c))}) = ${A(k * (x + c))}</span> ، <span class="ax" dir="rtl">${A(k)} × ${A(x)} ${kc < 0 ? '−' : '+'} ${A(Math.abs(kc))} = ${A(k * x + kc)}</span><br>القيمتان متساويتان ✓ فالعبارتان متكافئتان.</div></div>`;
    $$('[data-k]', el).forEach(b => b.onclick = () => { k = +b.dataset.k; draw(); });
    $$('[data-c]', el).forEach(b => b.onclick = () => { c = +b.dataset.c; draw(); });
    $('input[type=range]', el).oninput = e => { x = +e.target.value; draw(); const r = $('input[type=range]', el); r && r.focus(); };
  }
  draw();
}
/* ═════════ أداةُ الحدودِ المتشابهة: انقرْ حدَّين متشابهين لدمجِهما ═════════ */
function likeTool(el, o = {}) {
  css9(); const SETS = o.sets || ['٣س + ٥ + ٢س − ٧', '٤ص − ٢ + ص + ٩', '٦ن + ٢ن² − ن + ٥ن²', '٨أ + ٣ب − ٥أ + ب'];
  let si = 0, terms, msg = '', sel = null;
  const load = () => { terms = termsOf(SETS[si]).map(t => ({ ...t })); sel = null; msg = 'اضغطْ على حدٍّ ثمّ على حدٍّ آخرَ يشبهُه لدمجِهما.'; };
  const lab = t => { const P = new Map([[t.key, t.coef]]); return showP(P, varsIn(SETS[si])); };
  function draw() {
    const done = new Set(terms.map(t => t.key)).size === terms.length;
    el.innerHTML = `<div class="t9"><div class="row9">${SETS.map((s, i) => `<button class="b9 ${i === si ? 'on' : ''}" data-s="${i}">عبارة ${A(i + 1)}</button>`).join('')}</div>
      <div class="eqs"><span class="ax" dir="rtl">${SETS[si]}</span></div>
      <div class="row9" role="group" aria-label="حدود العبارة">${terms.map((t, i) => `<button class="chip ${sel === i ? 'sel' : ''}" data-i="${i}">${t.coef === 0 ? '٠' : lab(t)}</button>`).join('')}</div>
      <div class="msg9" aria-live="polite">${done ? '✅ لا توجدُ حدودٌ متشابهة؛ العبارةُ في أبسطِ صورة: <span class="ax" dir="rtl">' + terms.map((t, i) => (i ? (t.coef < 0 ? ' − ' : ' + ') : (t.coef < 0 ? '−' : '')) + lab({ key: t.key, coef: Math.abs(t.coef) })).join('') + '</span>' : msg}</div>
      <div class="row9"><button class="b9" data-r="1">↺ إعادة</button></div></div>`;
    $$('[data-s]', el).forEach(b => b.onclick = () => { si = +b.dataset.s; load(); draw(); });
    $('[data-r]', el).onclick = () => { load(); draw(); };
    $$('.chip', el).forEach(b => b.onclick = () => {
      const i = +b.dataset.i; if (sel === null) { sel = i; draw(); return; } if (sel === i) { sel = null; draw(); return; }
      if (terms[sel].key === terms[i].key) { const c = terms[sel].coef + terms[i].coef, a = Math.min(sel, i), z = Math.max(sel, i); terms[a] = { ...terms[a], coef: r6(c) }; terms.splice(z, 1); if (terms[a].coef === 0 && terms.length > 1) terms.splice(a, 1); sel = null; msg = 'أحسنت! جُمِعَ المعاملان.'; draw(); }
      else { const j = i; sel = null; msg = 'هذان الحدّان غيرُ متشابهين: المتغيّراتُ أو أسُّها مختلفة.'; draw(); const bb = $$('.chip', el)[j]; bb && bb.classList.add('shake'); }
    });
  }
  load(); draw();
}

/* ═════════ منشئاتُ المسائل المشتركة ═════════ */
const tx = n => AR(String(n)).replace(/,/g, '٫');
function likeSol(src) {
  const T = termsOf(src), by = {}; T.forEach(t => (by[t.key] ||= []).push(t.coef)); const ord = varsIn(src);
  const lines = Object.entries(by).filter(([k, c]) => c.length > 1).map(([k, c]) => `معاملاتُ ${k ? 'الحدودِ المتشابهةِ ' + X(showP(new Map([[k, 1]]), ord)) : 'الثوابت'}: ${X(c.map((v, i) => (i ? (v < 0 ? ' − ' : ' + ') : (v < 0 ? '−' : '')) + Math.abs(v)).join(''))} = ${tx(r6(c.reduce((a, b) => a + b, 0)))}`);
  return [...lines, `${X(src)} = ${X(simp(src))}`];
}
const DQ = (n, src, o = {}) => exQ(n, (o.t || 'استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارةِ الآتية:') + ' ' + X(src), src, { sol: distSteps(src) || [`${X(src)} = ${X(simp(src))}`], p: o.p, skill: 'dist', hints: ['اضربِ العددَ (أو الحدَّ) الذي خارجَ القوسِ في كلِّ حدٍّ داخلَه، وانتبهْ لإشاراتِ الحدود.'] });
const SQ = (n, src, o = {}) => exQ(n, (o.t || 'بسّطِ العبارةَ الآتية:') + ' ' + X(src), src, { sol: o.sol || likeSol(src), p: o.p, skill: 'simp', hints: ['اجمعِ معاملاتِ الحدودِ المتشابهةِ معًا (الحدودُ التي لها المتغيّرُ نفسُه بالقوّةِ نفسِها).'] });
function TQ(tag, src, o = {}) {
  const T = termsOf(src), vt = T.filter(t => !t.isConst), ct = T.filter(t => t.isConst), ord = varsIn(src);
  const lab = t => X(showP(new Map([[t.key, t.coef]]), ord)), gr = {}; vt.forEach(t => (gr[t.key] ||= []).push(t)); const likes = Object.values(gr).filter(g => g.length > 1);
  return fld(tag, `${o.t || 'عيّنِ الحدودَ، والحدودَ المتشابهةَ منها، والمعاملاتِ، والثوابتَ في العبارةِ:'} ${X(src)}`, [['عددُ الحدود', T.length], ['المعاملاتُ (بترتيبِ ظهورِها)', vt.map(t => t.coef), 'list'], [ct.length ? 'الثوابتُ (بترتيبِ ظهورِها)' : 'الثوابتُ (اكتبْ ٠ إنْ لم يوجدْ ثابت)', ct.length ? ct.map(t => t.coef) : [0], 'list']],
    { sol: [`الحدود: ${T.map(lab).join('، ')}`, `الحدودُ المتشابهة: ${likes.length ? likes.map(g => g.map(lab).join(' و ')).join(' ؛ ') : 'لا يوجد'}${ct.length > 1 ? ' ؛ والثوابتُ ' + ct.map(lab).join(' و ') : ''}`, `المعاملات: ${vt.map(t => tx(t.coef)).join('، ')}`, `الثوابت: ${ct.length ? ct.map(t => tx(t.coef)).join('، ') : 'لا يوجد'}`], p: o.p, skill: 'terms' });
}
const tmplDist = (L) => { const k = rnd(2, L ? 9 : 6) * (Math.random() < .35 ? -1 : 1), a = rnd(1, L > 1 ? 5 : 3), b = rnd(1, L ? 12 : 9) * (Math.random() < .5 ? -1 : 1), v = pick(['س', 'ن', 'ص', 'أ', 'ب', 'م']), inner = `${a > 1 ? tx(a) : ''}${v} ${b < 0 ? '−' : '+'} ${tx(Math.abs(b))}`; return Math.random() < .3 ? `(${inner})(${k < 0 ? '−' : ''}${tx(Math.abs(k))})` : `${k < 0 ? '−' : ''}${tx(Math.abs(k))}(${inner})`; };
const tmplLike = (L) => { const v = pick(['س', 'ن', 'ص', 'د', 'ك']), n = L ? 4 : 3, parts = []; for (let i = 0; i < n; i++) { const c = rnd(1, 9) * (Math.random() < .4 ? -1 : 1); parts.push(i % 2 ? `${c < 0 ? '−' : ''}${tx(Math.abs(c))}` : `${c < 0 ? '−' : ''}${tx(Math.abs(c))}${v}`); } return parts.map((p, i) => i ? (p.startsWith('−') ? ' − ' + p.slice(1) : ' + ' + p) : p).join(''); };
Object.assign(G, { dist: L => DQ('', tmplDist(L)), like: L => SQ('', tmplLike(L)) });
Object.assign(GN, { dist: 'خاصيّةُ التوزيع', like: 'تبسيطُ العباراتِ بجمعِ الحدودِ المتشابهة' });

/* ═════════ التهيئة (ص ١٣٧) ═════════ */
units.t9r = { kind: 'test', title: 'التهيئة', idea: 'أتأكّدُ من مهاراتي السابقة: المقارنةُ على خطِّ الأعداد، وكتابةُ المعادلات، وحلُّ معادلاتِ الجمعِ والطرح (من الكتاب، ص ١٣٧).',
  ex: [['📝 اختبارٌ سريع (ص ١٣٧)', 137, [
    cmpQ(1, 10, '>', 4, { p: 137 }), cmpQ(2, 3, '<', -3, { p: 137 }), cmpQ(3, -8, '<', -7, { p: 137 }), cmpQ(4, -1, '>', 0, { p: 137 }),
    ch(5, 'طقس: وصلتْ درجةُ الحرارةِ في أحدِ أيّامِ الشتاءِ في مدينةِ تبوك −٩°س، وفي حائل −٦°س، فأيُّ المدينتين كانتْ درجةُ حرارتِها أعلى؟ وضّحْ إجابتَك. (مهارةٌ سابقة)', ['تبوك', 'حائل'], 1, { sol: ['على خطِّ الأعدادِ يقعُ −٦ على يمينِ −٩؛ فالعددُ −٦ أكبر.', 'درجةُ حرارةِ حائل أعلى.'], p: 137 }),
    eqQ(6, `اكتبْ معادلةً جبريّةً للجملةِ اللفظيّة: أُضيفَ عددٌ ما إلى العددِ ١٠ فأصبحَ الناتجُ −٨. (مهارةٌ سابقة)`, 'س + ١٠ = −٨', { p: 137, sol: ['ليكنْ س العددَ.', `${X('س + ١٠ = −٨')}`] }),
    eqQ(7, `اكتبْ معادلةً جبريّةً: الفرقُ بينَ −٥ و٣س يساوي ٣٢. (مهارةٌ سابقة)`, '−٥ − ٣س = ٣٢', { p: 137, sol: [`${X('−٥ − ٣س = ٣٢')}`] }),
    eqQ(8, `اكتبْ معادلةً جبريّةً: نُقِصَ عددٌ ما بمقدارِ ٤ فبقيَ ٢٦. (مهارةٌ سابقة)`, 'ن − ٤ = ٢٦', { p: 137, sol: [`${X('ن − ٤ = ٢٦')}`] }),
    num(9, 'نقود: مع صلاحٍ مبلغٌ من النقود، يقلُّ عن مثلَي ما مع أخيه مالكٍ بمقدارِ ريالين. فإذا كانَ مع مالكٍ ٥٠ ريالًا، فكم ريالًا مع صلاح؟ (مهارةٌ سابقة)', 98, { unit: 'ريالًا', p: 137, sol: ['مثلا ما مع مالك = ٢ × ٥٠ = ١٠٠', 'ما مع صلاح = ١٠٠ − ٢ = ٩٨'] }),
    ...[[10, 'ن + ٨ = −٩', -17], [11, '٤ = م + ١٩', -15], [12, '−٤ + أ = ١٥', 19], [13, 'ز − ٦ = −١٠', -4]].map(([n, e, v]) => num(n, `حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: ${X(e)} (مهارةٌ سابقة)`, v, { p: 137, sol: [X(e), `الحلُّ = ${tx(v)}`] })),
    num(14, `حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: ${X('٣جـ = −١٨')} (مهارةٌ سابقة)`, -6, { p: 137, sol: ['نقسمُ الطرفين على ٣', 'جـ = −١٨ ÷ ٣ = −٦'] }),
    num(15, `حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: ${X('−٦ب = −٤٢')} (مهارةٌ سابقة)`, 7, { p: 137, sol: ['نقسمُ الطرفين على −٦', 'ب = −٤٢ ÷ (−٦) = ٧'] }),
    num(16, `حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: و ÷ ٤ = −٨ (أي: ${X('و/٤ = −٨')}) (مهارةٌ سابقة)`, -32, { p: 137, sol: ['نضربُ الطرفين في ٤', 'و = −٨ × ٤ = −٣٢'] }),
    num(17, `حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: ر ÷ (−٧) = ١٢ (أي: ${X('ر/(−٧) = ١٢')}) (مهارةٌ سابقة)`, -84, { p: 137, sol: ['نضربُ الطرفين في −٧', 'ر = ١٢ × (−٧) = −٨٤'] })]]],
  gens: [] };

/* ═════════ ٩-١ تبسيط العبارات الجبرية (ص ١٣٨–١٤٣) ═════════ */
units['9-1'] = { kind: 'lesson', title: 'تبسيط العبارات الجبرية',
  idea: 'أستعملُ خاصيّةَ التوزيعِ في تبسيطِ العباراتِ الجبريّة.',
  vocab: [['العبارات المتكافئة', 'عبارتان لهما القيمةُ نفسُها مهما كانتْ قيمةُ المتغيّر.'], ['الحد', 'كلُّ جزءٍ من أجزاءِ العبارةِ الجبريّةِ تفصلُه إشارتا الجمعِ والطرح.'], ['المعامل', 'العاملُ العدديُّ لحدٍّ يشتملُ على متغيّر.'], ['الثابت', 'الحدُّ الذي لا يشتملُ على متغيّر.'], ['الحدود المتشابهة', 'حدودٌ تشتملُ على المتغيّراتِ نفسِها بالقوى نفسِها؛ والحدودُ الثابتةُ متشابهة.'], ['أبسط صورة', 'تكونُ العبارةُ الجبريّةُ في أبسطِ صورةٍ إذا لم تتضمّنْ حدودًا متشابهةً أو أقواسًا.'], ['تبسيط العبارة', 'استعمالُ خاصيّةِ التوزيعِ لتجميعِ الحدودِ المتشابهة.']],
  readyText: 'نشاط (ص ١٣٨): يمكنُك استعمالُ بطاقاتِ الجبرِ لإعادةِ كتابةِ العبارةِ الجبريّةِ ٢(س + ٣).' + fig(138, [165, 305, 700, 480], 'بطاقات الجبر: تمثيل س + ٣ ثم مضاعفته مرتين ثم ترتيب البطاقات المتشابهة معًا', 520),
  ready: [O('١', `اختر قيمتين موجبتين وقيمةً سالبةً لـ (س)، ثمّ أوجدْ قيمةَ ${X('٢(س + ٣)')} وقيمةَ ${X('٢س + ٦')} عندَ تلك القيم. ماذا تلاحظ؟`, 'مثلًا: س = ١ ← ٢(١+٣) = ٨ و٢(١)+٦ = ٨؛ س = ٤ ← ١٤ و١٤؛ س = −٢ ← ٢ و٢. القيمتان متساويتان دائمًا (العبارتان متكافئتان).', { p: 138 }),
    O('٢', `استعملْ بطاقاتِ الجبرِ في إعادةِ كتابةِ العبارةِ ${X('٣(س − ٢)')}. [إرشاد: استعملْ بطاقةً واحدةً خضراءَ (س) وبطاقتين حمراوين (−١) لتمثيلِ س − ٢.]`, 'نرتّبُ ٣ مجموعاتٍ، في كلٍّ منها بطاقةُ س وبطاقتان حمراوان (−١)؛ ثمّ نجمعُ المتشابهَ: ٣ بطاقاتِ س و٦ بطاقاتٍ حمراء، فيكونُ ٣(س − ٢) = ٣س − ٦.', { p: 138 })],
  intro: [
    { h: 'خاصيّةُ التوزيع', p: 138, html: `<p>تعلّمتَ سابقًا أنّه يمكنُ إعادةُ كتابةِ عبارةٍ مثل ${X('٣(٢ + ٧)')} باستعمالِ خاصيّةِ التوزيعِ ثمّ التبسيط:</p><div class="kb">${X('٣(٢ + ٧) = ٣(٢) + ٣(٧) = ٦ + ٢١ = ٢٧')}<br><small>خاصيّةُ التوزيعِ ثمّ الضربُ والجمع</small></div><p>وتُستعملُ خاصيّةُ التوزيعِ أيضًا في تبسيطِ العباراتِ الجبريّةِ، مثل ${X('٢(س + ٣)')}:</p><div class="kb">${X('٢(س + ٣) = ٢(س) + ٢(٣) = ٢س + ٦')}</div><p>وتُسمّى العبارتان ${X('٢(س + ٣)')} ، ${X('٢س + ٦')} <b>عبارتين متكافئتين</b>؛ لأنّه مهما كانتْ قيمةُ س فالعبارتان لهما القيمةُ نفسُها.</p>` },
    { h: '🔍 أداةُ بطاقاتِ الجبر (إثراء)', p: 138, tool: distTool },
    { h: 'الحدودُ والمعاملاتُ والثوابت', p: 139, html: `<p>تُجزّئُ إشارتا الجمعِ والطرحِ العبارةَ الجبريّةَ إلى أجزاءَ يُسمّى كلٌّ منها <b>حدًّا</b>، والعاملُ العدديُّ لحدٍّ يشتملُ على متغيّرٍ يُسمّى <b>معاملَ</b> المتغيّر.</p><div class="kb">${X('−٤س + ١٢ + س')}: ثلاثةُ حدودٍ: ${X('−٤س')} ، ${X('١٢')} ، ${X('س')}. معاملُ ${X('−٤س')} هو ${A(-4)} ، ومعاملُ س هو ١. والحدّان ${X('−٤س')} و${X('س')} متشابهان.</div><p>تشتملُ <b>الحدودُ المتشابهةُ</b> على المتغيّراتِ نفسِها بالقوى نفسِها؛ فمثلًا ${X('٣س²')} ، ${X('−٧س²')} حدّان متشابهان. وكذلك ${X('٨س ص²')} ، ${X('١٢س ص²')}. أمّا الحدّان ${X('١٠س²')} ، ${X('٢٢س ص²')} فغيرُ متشابهين. والحدُّ الذي لا يشتملُ على متغيّرٍ يُسمّى <b>ثابتًا</b>، والحدودُ الثابتةُ متشابهة.</p>` },
    { h: '🔍 أداةُ الحدودِ المتشابهة (إثراء)', p: 139, tool: likeTool },
    { h: 'تبسيطُ العبارة', p: 140, html: `<p>تكونُ العبارةُ الجبريّةُ في <b>أبسطِ صورةٍ</b> إذا لم تتضمّنْ حدودًا متشابهةً أو أقواسًا. ويمكنُك استعمالُ خاصيّةِ التوزيعِ لتجميعِ الحدودِ المتشابهة، وهو ما يُسمّى <b>تبسيطَ العبارة</b>.</p>` }],
  examples: [
    W('مثال ١: كتابةُ عباراتٍ تتضمّنُ عمليّةَ جمع', `استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ ${X('٤(س + ٧)')}.`, [S('خاصيّةُ التوزيع', X('٤(س + ٧) = ٤(س) + ٤(٧)')), S('بسّط', X('= ٤س + ٢٨'))], { p: 138 }),
    cf(DQ('أ', '٦(أ + ٤)', { p: 138, t: 'تحقّقْ (أ): استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة:' })),
    cf(DQ('ب', '(ن + ٣)(٨)', { p: 138, t: 'تحقّقْ (ب): استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة:' })),
    cf(DQ('ج', '−٢(س + ١)', { p: 138, t: 'تحقّقْ (ج): استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة:' })),
    W('مثال ٢: (ص + ٢)(٥)', `استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ ${X('(ص + ٢)(٥)')}.`, [S('خاصيّةُ التوزيع', X('(ص + ٢)(٥) = ص × ٥ + ٢ × ٥')), S('بالضرب', X('= ٥ص + ١٠'))], { p: 138 }),
    W('مثال ٣: كتابةُ عباراتٍ تتضمّنُ عمليّةَ طرح', `استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارةِ ${X('٦(ب − ٥)')}.`, [S('اكتبْ ب − ٥ على صورةِ ب + (−٥)', X('٦(ب − ٥) = ٦[ب + (−٥)]')), S('خاصيّةُ التوزيع', X('= ٦(ب) + ٦(−٥)')), S('بسّط', X('= ٦ب + (−٣٠) = ٦ب − ٣٠'))], { p: 139 }),
    W('مثال ٤: −٢(س − ٨)', `استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارةِ ${X('−٢(س − ٨)')}.`, [S('اكتبْ س − ٨ على صورةِ س + (−٨)', X('−٢(س − ٨) = −٢[س + (−٨)]')), S('خاصيّةُ التوزيع', X('= −٢(س) + (−٢)(−٨)')), S('بسّط', X('= −٢س + ١٦'))], { p: 139 }),
    cf(DQ('د', '٣(ص − ١٠)', { p: 139, t: 'تحقّقْ (د): استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارة:' })),
    cf(DQ('هـ', '−٧(و − ٤)', { p: 139, t: 'تحقّقْ (هـ): استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارة:' })),
    cf(DQ('و', '(ن − ٢)(−٩)', { p: 139, t: 'تحقّقْ (و): استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارة:' })),
    W('مثال ٥: تحديدُ أجزاءِ عبارةٍ جبريّة', `عيّنِ الحدودَ، والحدودَ المتشابهةَ منها، والمعاملاتِ، والثوابتَ في العبارةِ ${X('٦ن − ٧ن − ٤ + ن')}.`, [S('تعريفُ الطرح', X('٦ن − ٧ن − ٤ + ن = ٦ن + (−٧ن) + (−٤) + ن')), S('خاصيّةُ العنصرِ المحايد (ن = ١ن)', X('= ٦ن + (−٧ن) + (−٤) + ١ن')), S('النتيجة', `الحدود: ${X('٦ن')} ، ${X('−٧ن')} ، ${X('−٤')} ، ${X('ن')}.<br>الحدودُ المتشابهة: ${X('٦ن')} ، ${X('−٧ن')} ، ${X('ن')}.<br>المعاملات: ٦ ، −٧ ، ١.<br>الثوابت: −٤.`)], { p: 139 }),
    cf(TQ('ز', '٩ص − ٤ − ١١ص + ٧', { p: 139, t: 'تحقّقْ (ز): عيّنِ الحدودَ، والحدودَ المتشابهةَ، والمعاملاتِ، والثوابتَ في العبارة:' })),
    cf(TQ('ح', '٣س + ٢ − ١٠ − ٣س', { p: 139, t: 'تحقّقْ (ح): عيّنِ الحدودَ، والحدودَ المتشابهةَ، والمعاملاتِ، والثوابتَ في العبارة:' })),
    W('مثال ٦: تبسيطُ عباراتٍ جبريّة', `بسّطِ العبارةَ ${X('٤ص + ص')}.`, [S('٤ص ، ص حدّان متشابهان — خاصيّةُ العنصرِ المحايد', X('٤ص + ص = ٤ص + ١ص')), S('خاصيّةُ التوزيعِ والتبسيط', X('= (٤ + ١)ص = ٥ص'))], { p: 140 }),
    W('مثال ٧: ٧س − ٢ − ٧س + ٦', `بسّطِ العبارةَ ${X('٧س − ٢ − ٧س + ٦')}.`, [S('٧س ، −٧س حدّان متشابهان؛ −٢ ، ٦ حدّان متشابهان', X('٧س − ٢ − ٧س + ٦ = ٧س + (−٢) + (−٧س) + ٦')), S('خاصيّةُ الإبدال', X('= ٧س + (−٧س) + (−٢) + ٦')), S('خاصيّةُ التوزيع', X('= [٧ + (−٧)]س + (−٢) + ٦')), S('بسّط', X('= ٠س + ٤ = ٠ + ٤ = ٤') + ' (لأنّ ٠ × س = ٠)')], { p: 140 }),
    cf(SQ('ط', '٤ز − ز', { p: 140, t: 'تحقّقْ (ط): بسّطْ كلَّ عبارةٍ مما يأتي:' })),
    cf(SQ('ي', '٦ − ٣ن + ٣ن', { p: 140, t: 'تحقّقْ (ي): بسّطْ كلَّ عبارةٍ مما يأتي:' })),
    cf(SQ('ك', '٢م − ٣ + ١١ − ٨م', { p: 140, t: 'تحقّقْ (ك): بسّطْ كلَّ عبارةٍ مما يأتي:' })),
    W('مثال ٨ من واقعِ الحياة: معارض', `اشتريتَ من معرضِ الرياضِ الدوليِّ للكتابِ عددًا من القصصِ بسعرِ ١٢ ريالًا للقصّةِ الواحدة، وعددًا مماثلًا من الأقراصِ التعليميّةِ بسعرِ ٧٫٥ ريالاتٍ للقرصِ الواحد. اكتبْ عبارةً لتمثيلِ المبلغِ الكلّيِّ الذي صرفتَه في أبسطِ صورة.`, [S('التعبيرُ اللفظيّ', '١٢ ريالًا لكلِّ قصّةٍ و٧٫٥ ريالاتٍ لكلِّ قرصٍ تعليميّ.'), S('المتغيّر', 'ليكنْ س يمثّلُ عددَ القصصِ أو عددَ الأقراصِ التعليميّة.'), S('العبارة', X('١٢ × س + ٧٫٥ × س') + ' ← خاصيّةُ التوزيع: ' + X('(١٢ + ٧٫٥)س = ١٩٫٥س')), S('النتيجة', 'العبارةُ ' + X('١٩٫٥س') + ' تمثّلُ المبلغَ الكلّيَّ الذي صرفتَه.')], { p: 140 }),
    cf(exQ('ل', 'تحقّقْ (ل) نقود: إذا كانَ معك مبلغٌ من النقود، ومع شقيقِك مبلغٌ يقلُّ عنه بـ ٥٠ ريالًا، فاكتبْ عبارةً تعبّرُ عن المجموعِ الكلّيِّ للمبلغين في أبسطِ صورة. (اجعلْ س المبلغَ الذي معك)', 'س + (س − ٥٠)', { p: 140, sol: [X('س + (س − ٥٠) = ٢س − ٥٠')] }))],
  ex: [
    ['✅ تأكّدْ (ص ١٤١)', 141, [
      ...[[1, '٥(س + ٤)'], [2, '٢(ن + ٧)'], [3, '(ص + ٦)(٣)'], [4, '(أ + ٩)(٤)'], [5, '٢(ب − ٣)'], [6, '٦(ك − ٤)'], [7, '−٦(م − ٢)'], [8, '−٣(أ + ٩)']].map(([n, e]) => DQ(n, e, { p: 141 })),
      ...[[9, '٥ن − ٢ن − ٣ + ن'], [10, '٨أ + ٤ − ٦أ − ٥أ'], [11, '٧ − ٣د − ٨ + د']].map(([n, e]) => TQ(n, e, { p: 141 })),
      ...[[12, 'ن + ٨ن'], [13, '٧ن − ٥ + ٧ن'], [14, '٤ب − ٧ + ٦ب + ١٠']].map(([n, e]) => SQ(n, e, { p: 141 })),
      exQ(15, 'مبيعات: إذا بعتَ ٣ زجاجاتِ عصيرٍ سعرُ كلِّ واحدةٍ منها س ريالًا، وكيلوغرامًا من التفاحِ بـ ٤٫٥ ريالاتٍ، فاكتبْ عبارةً تعبّرُ عن المبلغِ الذي كسبتَه في أبسطِ صورة.', '٣س + ٤٫٥', { p: 141, sol: [`${X('٣ × س + ٤٫٥')} = ${X('٣س + ٤٫٥')}`] })]],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٤١–١٤٢)', 141, [
      ...[[16, '٣(س + ٨)'], [17, '−٨(أ + ١)'], [18, '(ب + ٨)(٥)'], [19, '(ب + ٧)(−٢)'], [20, '٤(س − ٦)'], [21, '٦(ك − ٥)'], [22, '−٨(جـ − ٨)'], [23, '−٣(ب − ٥)'], [24, '(د + ٢)(−٧)'], [25, '−٤(ن − ٣)'], [26, '(ي − ١٠)(−٩)'], [27, '(ن + ٦)(٣)']].map(([n, e]) => DQ(n, e, { p: 141 })),
      ...[[28, '٢ + ٣أ + ٩أ'], [29, '٧ − ٥س + ١'], [30, '٤ + ٥ي − ٦ي + ي'], [31, 'ن + ٤ن − ٧ن − ١'], [32, '−٣د + ٨ − د − ٢'], [33, '٩ − ز + ٣ − ٢ز']].map(([n, e]) => TQ(n, e, { p: 141 })),
      ...[[34, 'ن + ٥ن'], [35, '١٢جـ − جـ'], [36, '٥س + ٤ + ٩س'], [37, '٢ + ٣د + د'], [38, '−٣ر + ٧ − ٣ر − ١٢'], [39, '−٤م − ١ − ٤م + ٦']].map(([n, e]) => SQ(n, e, { p: 141 })),
      exQ(40, 'قرطاسيّة: اكتبْ عبارةً جبريّةً في أبسطِ صورةٍ تمثّلُ الكمّيّةَ الإجماليّة: اشتريتَ س قلمًا بسعرِ ريالين للقلمِ الواحد، والعددَ نفسَه من المساطرِ بسعرِ ١٫٥ ريالٍ لكلِّ مسطرة، وعلبةَ أدواتٍ هندسيّةً بـ ٩ ريالات.', '٢س + ١٫٥س + ٩', { p: 141, sol: [X('٢ × س + ١٫٥ × س + ٩ = ٣٫٥س + ٩')] }),
      exQ(41, 'قراءة: اكتبْ عبارةً جبريّةً في أبسطِ صورةٍ تمثّلُ الكمّيّةَ الإجماليّة: قرأتَ في كتابٍ س دقيقةً في كلٍّ من يومَي الإثنين والأربعاء، و٣٠ دقيقةً في يومِ الجمعة.', 'س + س + ٣٠', { p: 141, sol: [X('س + س + ٣٠ = ٢س + ٣٠')] }),
      exQ(42, 'لجان: اكتبْ عبارةً جبريّةً في أبسطِ صورةٍ تمثّلُ الكمّيّةَ الإجماليّة: أنتَ عضوٌ في م لجنة، وزميلُك عضوٌ في عددٍ من اللجانِ يقلُّ عنك بمقدارِ لجنتين.', 'م + (م − ٢)', { p: 142, sol: [X('م + (م − ٢) = ٢م − ٢')] }),
      exQ(43, 'أعمار: اكتبْ عبارةً جبريّةً في أبسطِ صورةٍ تمثّلُ الكمّيّةَ الإجماليّة: بلغَ عمرُ أحمدَ اليومَ ص سنة، ويصغرُه أخوه عليٌّ بمقدارِ ٥ سنوات.', 'ص + (ص − ٥)', { p: 142, sol: [X('ص + (ص − ٥) = ٢ص − ٥')] }),
      ...[[44, '٣(٢ص + ١)'], [45, '−٤(٣س + ٥)'], [46, '−٦(٢١ − ٨ن)'], [47, '٤(س − ص)'], [48, '−٢(٣أ − ٢ب)'], [49, '(−٢ − ن)(−٧)'], [50, '٥ص(س − ع)'], [51, '−٦أ(٢ب + ٥جـ)']].map(([n, e]) => DQ(n, e, { p: 142 })),
      ...[[52, '٣س + ١٥', 'اشتريتُ ٣ دفاترَ ثمنُ الواحدِ منها س ريالًا، وقلمًا بـ ١٥ ريالًا؛ فكانَ المبلغُ الذي دفعتُه ٣س + ١٥.'], [53, '٦أ − ١٤', 'ثمنُ ٦ كتبٍ سعرُ الواحدِ منها أ ريالًا، وقد خُصِمَ منه ١٤ ريالًا بقسيمةِ تخفيض؛ فيكونُ المطلوبُ دفعُه ٦أ − ١٤.'], [54, '٧٫٥٠ص + ٩', 'يتقاضى عاملٌ ٧٫٥٠ ريالاتٍ عن كلِّ ساعةٍ يعملُها (ص ساعة) ويُضافُ إليها بدلُ مواصلاتٍ ثابتٌ ٩ ريالات؛ فأجرُه ٧٫٥٠ص + ٩.']].map(([n, e, m]) => O(n, `جبر: اكتبْ جملةً لفظيّةً من واقعِ الحياةِ لكلِّ عبارةٍ جبريّةٍ مما يأتي: ${X(e)}`, 'تختلفُ الإجابات؛ مثلًا: ' + m, { p: 142 })),
      O(55, `قياس: اكتبْ عبارتين جبريّتين متكافئتين لتمثيلِ مساحةِ الشكلِ الآتي (مستطيلٌ بعداه ١٠ و س + ٥).` + fig(142, [525, 520, 635, 595], 'مستطيل بعداه ١٠ و س + ٥', 220), `م = ١٠(س + ٥) = ${simp('١٠(س + ٥)')}`.replace(/^م = /, 'م = '), { p: 142 }),
      O(56, `قياس: اكتبْ عبارتين جبريّتين متكافئتين لتمثيلِ مساحةِ متوازي الأضلاعِ الآتي (القاعدةُ ١٢ والارتفاعُ س − ٧).` + fig(142, [330, 520, 470, 595], 'متوازي أضلاع قاعدته ١٢ وارتفاعه س − ٧', 240), `م = ١٢(س − ٧) = ${simp('١٢(س − ٧)')}`, { p: 142 }),
      O(57, `قياس: اكتبْ عبارتين جبريّتين متكافئتين لتمثيلِ مساحةِ المثلثِ الآتي (القاعدةُ ١٦ والارتفاعُ س + ٤).` + fig(142, [135, 520, 285, 595], 'مثلث قاعدته ١٦ وارتفاعه س + ٤', 240), `م = ½ × ١٦ × (س + ٤) = ٨(س + ٤) = ${simp('٨(س + ٤)')}`, { p: 142 }),
      exQ(58, 'مدرسة: إذا أمضيتَ م دقيقةً في الدراسةِ يومَ الإثنين، و١٥ دقيقةً يومَ الثلاثاءِ زيادةً على يومِ الإثنين، و٣٠ دقيقةً يومَ الأربعاءِ أقلَّ من يومِ الثلاثاء، ويومَ الخميسِ مثلَي عددِ دقائقِ يومِ الإثنين، ويومَ الجمعةِ أقلَّ بـ ٢٠ دقيقةً من يومِ الخميس، فاكتبْ عبارةً في أبسطِ صورةٍ لتمثيلِ عددِ الدقائقِ التي قضيتَها في الدراسةِ في الأيّامِ الخمسة.', 'م + (م + ١٥) + (م + ١٥ − ٣٠) + ٢م + (٢م − ٢٠)', { p: 142, sol: ['الإثنين: م ، الثلاثاء: م + ١٥ ، الأربعاء: م + ١٥ − ٣٠ = م − ١٥ ، الخميس: ٢م ، الجمعة: ٢م − ٢٠', X('م + (م + ١٥) + (م − ١٥) + ٢م + (٢م − ٢٠) = ٧م − ٢٠')] }),
      O(59, `مسألةٌ مفتوحة: اكتبْ عبارةً بثلاثةِ حدود، أبسطُ صورةٍ لها هي: ${X('٤س − ٧')}. عيّنِ المعاملاتِ والثوابتَ فيها.`, 'مثلًا: ٣س + س − ٧ (ثلاثةُ حدود: ٣س ، س ، −٧) وأبسطُ صورةٍ لها ٤س − ٧. في الصورةِ المبسّطةِ: المعاملُ ٤ والثابتُ −٧.', { p: 142 }),
      (() => { const E = ['س − ٢ + ٣س', '٤(س − ٢)', '٧ + ٤س − ٩', '٤س − ٢'], base = simp(E[3]), idx = E.findIndex(e => simp(e) !== base);
        return ch(60, 'اكتشفِ المختلفَ: عيّنِ العبارةَ التي لا تكافئُ العباراتِ الثلاثَ الأخرى. وضّحْ إجابتَك.', E.map(e => X(e)), idx, { p: 142, sol: E.map(e => `${X(e)} = ${X(simp(e))}`), skill: 'simp' }); })(),
      exQ(61, 'تحدٍّ: بسّطِ العبارةَ ٨س² − ٢س + ١٢س − ٣ ، وتحقّقْ من صحّةِ إجابتِك عندما س = ٢.', '٨س² − ٢س + ١٢س − ٣', { p: 142, sup: true, sol: [X('٨س² − ٢س + ١٢س − ٣ = ٨س² + ١٠س − ٣'), `عندَ س = ٢: ${tx(8 * 4 - 2 * 2 + 12 * 2 - 3)} للعبارةِ الأصليّةِ و${tx(8 * 4 + 10 * 2 - 3)} للعبارةِ المبسّطة؛ فالقيمتان متساويتان ✓`] }),
      ch(62, `اكتب: هل العبارةُ الآتيةُ صحيحة؟ ${X('٢(س − ١) + ٣(س − ١) = ٥(س − ١)')} إذا كانتْ كذلك، فاستعملْ خصائصَ العملياتِ في توضيحِ إجابتك، وإذا كانتْ خطأً، فأعطِ مثالًا مضادًّا.`, TF, 0, { p: 142, sol: ['الحدّان ٢(س − ١) و٣(س − ١) متشابهان (العاملُ المشتركُ س − ١)', 'بخاصيّةِ التوزيعِ: ٢(س − ١) + ٣(س − ١) = (٢ + ٣)(س − ١) = ٥(س − ١)'] })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٤٣)', 143, [
      ch(63, `ما الخاصيّةُ المستعملةُ في العبارةِ أدناه؟ ${X('٤(س + ٨) = ٤س + ٣٢')}`, ['خاصيّةُ التجميعِ على الجمع.', 'خاصيّةُ الإبدالِ على الجمع.', 'خاصيّةُ التوزيع.', 'خاصيّةُ الانعكاس.'], 2, { p: 143, sol: ['ضُرِبَ العددُ ٤ في كلٍّ من س و٨ داخلَ القوس: هذه خاصيّةُ التوزيع.'] }),
      (() => { const O4 = ['٥أب', '٥(أ + ب)', '٥أ + ب', 'أ + ٥ب'], t = parseP('٥أ + ٥ب'), idx = O4.findIndex(o => peq(parseP(o), t)); return ch(64, 'أيُّ العباراتِ الآتيةِ تكافئُ ٥أ + ٥ب؟', O4.map(o => X(o)), idx, { p: 143, sol: ['بخاصيّةِ التوزيعِ ٥(أ + ب) = ٥أ + ٥ب'] }); })()]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٤٣)', 143, [
      numA(65, 'أوجدْ مساحةَ المنطقةِ المظلّلةِ في الشكلِ المجاور (مستطيلٌ ١٠ م × ٥ م فيه دائرتان قطرُ كلٍّ منهما ٥ م)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة. (الدرس ٨-١)' + fig(143, [165, 490, 405, 615], 'مستطيل ١٠ × ٥ م فيه دائرتان متماستان', 280), [r6(Math.round((50 - 2 * Math.PI * 6.25) * 10) / 10), r6(Math.round((50 - 2 * 3.14 * 6.25) * 10 + 1e-9) / 10)], { unit: 'م²', p: 143, sol: ['مساحةُ المستطيلِ = ١٠ × ٥ = ٥٠', 'مساحةُ الدائرتين = ٢ × ط × (٢٫٥)² = ١٢٫٥ ط ≈ ٣٩٫٣', '٥٠ − ٣٩٫٣ ≈ ١٠٫٧ م²'] }),
      fld(66, 'أوجدْ المساحةَ الجانبيّةَ والكلّيّةَ للمجسّمِ المجاورِ (مكعّبٌ ضلعُه ٧ سم تعلوه أسطوانةٌ قطرُها ٢ سم وارتفاعُها ٥ سم)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة. (الدرس ٨-٦)' + fig(143, [150, 635, 370, 755], 'مكعب ضلعه ٧ سم تعلوه أسطوانة قطرها ٢ سم وارتفاعها ٥ سم', 240), [['المساحةُ الجانبيّة (سم²)', rd1(4 * 49 + 2 * Math.PI * 1 * 5)], ['المساحةُ الكلّيّة (سم²)', rd1(6 * 49 + 2 * Math.PI * 1 * 5)]], { p: 143, sol: ['الجانبيّةُ: أربعةُ أوجهِ المكعّبِ ٤ × ٤٩ = ١٩٦ + الجانبُ المنحنيُ للأسطوانةِ ٢ ط نق ع = ٢ × ط × ١ × ٥ ≈ ٣١٫٤ ← ٢٢٧٫٤', 'الكلّيّةُ: المكعّبُ ٦ × ٤٩ = ٢٩٤ (قاعدةُ الأسطوانةِ تغطّي جزءًا من الوجهِ العلويّ وغطاؤها يعوّضُه) + ٣١٫٤ ← ٣٢٥٫٤'] }),
      fld(67, 'أوجدْ المساحةَ الجانبيّةَ والكلّيّةَ لسطحِ الهرمِ المنتظمِ الآتي، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة إذا لزمَ الأمر. (الدرس ٨-٧)' + fig(143, [150, 845, 450, 965], 'هرم منتظم قاعدته مثلث متساوي الأضلاع ضلعه ٩ سم وارتفاعه الجانبي ١٠٫٢ سم', 300) + '<p class="meta">(من الشكل: قاعدةٌ مثلثيّةٌ ضلعُها ٩ سم وارتفاعُها ٧٫٨ سم، والارتفاعُ الجانبيُّ للهرمِ ١٠٫٢ سم)</p>', [['المساحةُ الجانبيّة (سم²)', r6(3 * 0.5 * 9 * 10.2)], ['المساحةُ الكلّيّة (سم²)', r6(3 * 0.5 * 9 * 10.2 + 0.5 * 9 * 7.8)]], { p: 143, sol: ['الجانبيّة = ٣ × (½ × ٩ × ١٠٫٢) = ١٣٧٫٧', 'مساحةُ القاعدة = ½ × ٩ × ٧٫٨ = ٣٥٫١', 'الكلّيّة = ١٣٧٫٧ + ٣٥٫١ = ١٧٢٫٨'] }),
      fld(68, 'أوجدْ المساحةَ الجانبيّةَ والكلّيّةَ لسطحِ الهرمِ المنتظمِ الآتي (قاعدةٌ مربّعةٌ ضلعُها ١٫٧٥ قدم، وارتفاعُه الجانبيُّ ٢ قدم)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة إذا لزمَ الأمر. (الدرس ٨-٧)' + fig(143, [500, 845, 740, 965], 'هرم رباعي منتظم ضلع قاعدته ١٫٧٥ قدم وارتفاعه الجانبي ٢ قدم', 260), [['المساحةُ الجانبيّة (قدم²)', 4 * 0.5 * 1.75 * 2], ['المساحةُ الكلّيّة (قدم²)', rd1(4 * 0.5 * 1.75 * 2 + 1.75 * 1.75)]], { p: 143, sol: ['الجانبيّة = ٤ × (½ × ١٫٧٥ × ٢) = ٧', 'القاعدة = ١٫٧٥² = ٣٫٠٦٢٥', 'الكلّيّة = ٧ + ٣٫٠٦٢٥ ≈ ١٠٫١'] }),
      fld(69, 'أوجدْ المساحةَ الجانبيّةَ والكلّيّةَ لسطحِ الهرمِ المنتظمِ الآتي (قاعدةٌ مربّعةٌ ضلعُها ٤¼ بوصات، وارتفاعُه الجانبيُّ ٦ بوصات)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة إذا لزمَ الأمر. (الدرس ٨-٧)' + fig(143, [150, 830, 330, 965], 'هرم رباعي منتظم ضلع قاعدته ٤¼ بوصات وارتفاعه الجانبي ٦ بوصات', 260), [['المساحةُ الجانبيّة (بوصة²)', 4 * 0.5 * 4.25 * 6], ['المساحةُ الكلّيّة (بوصة²)', rd1(4 * 0.5 * 4.25 * 6 + 4.25 * 4.25)]], { p: 143, sol: ['الجانبيّة = ٤ × (½ × ٤٫٢٥ × ٦) = ٥١', 'القاعدة = ٤٫٢٥² = ١٨٫٠٦٢٥', 'الكلّيّة = ٥١ + ١٨٫٠٦٢٥ ≈ ٦٩٫١'] })]],
    ['🔁 الاستعدادُ للدرسِ اللاحق (ص ١٤٣)', 143, [
      ...[[70, 'س + ٨ = ٢', -6], [71, 'ص − ٥ = −٩', -4], [72, '−٤ن = ٣٢', -8], [73, 'أ/٣ = −١٥', -45]].map(([n, e, v]) => num(n, `مهارةٌ سابقة: حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ: ${X(e)}`, v, { p: 143, sol: [X(e), `الحلُّ = ${tx(v)}`] }))]]],
  gens: ['dist', 'like'] };

/* ═════════ أداةُ ميزانِ المعادلة: حلُّ أس + ب = ج بالعمليّاتِ العكسيّة ═════════ */
function balTool(el, o = {}) {
  css9(); const SETS = o.sets || [[3, 1, 7], [2, 5, 13], [4, -3, 9], [5, 2, -8]]; let i = 0, st = 0;
  const u = n => (n < 0 ? '<i class="tl n">−١</i>' : '<i class="tl p">١</i>').repeat(Math.abs(n));
  function draw() {
    const [a, b, c] = SETS[i], c1 = c - b, x = c1 / a, ex = s => `<span class="ax" dir="rtl">${s}</span>`;
    const eq0 = `${A(a)}س ${b < 0 ? '−' : '+'} ${A(Math.abs(b))} = ${A(c)}`;
    let left, right, eq, msg;
    if (st === 0) { left = '<i class="tl x">س</i>'.repeat(a) + u(b); right = u(c); eq = eq0; msg = 'الميزانُ متوازن: في الكفّةِ اليسرى ' + A(a) + ' أكياسٍ مجهولة (س) و' + A(Math.abs(b)) + ' من الوحداتِ ' + (b < 0 ? 'السالبة' : 'الموجبة') + '.'; }
    else if (st === 1) { left = '<i class="tl x">س</i>'.repeat(a); right = u(c1); eq = `${A(a)}س = ${A(c1)}`; msg = (b > 0 ? 'طرحنا ' : 'أضفنا ') + A(Math.abs(b)) + ' ' + (b > 0 ? 'من' : 'إلى') + ' الكفّتين فبقيَ الميزانُ متوازنًا.'; }
    else { left = '<i class="tl x">س</i>'; right = u(x); eq = `س = ${A(x)}`; msg = 'قسّمنا الكفّتين إلى ' + A(a) + ' مجموعاتٍ متساوية؛ فكلُّ كيسٍ (س) يساوي ' + A(x) + '.'; }
    const ok = st === 2 ? `<div class="msg9">تحقّقْ: ${A(a)} × ${A(x)} ${b < 0 ? '−' : '+'} ${A(Math.abs(b))} = ${A(a * x + b)} ✓</div>` : '';
    el.innerHTML = `<div class="t9"><p class="meta">اختر معادلةً ثمّ نفّذِ العمليّاتِ العكسيّةَ على الكفّتين بالترتيب. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9">${SETS.map((s, k) => `<button class="b9 ${k === i ? 'on' : ''}" data-i="${k}">معادلة ${A(k + 1)}</button>`).join('')}</div>
      <div class="eqs">${ex(eq0)} ⟵ ${ex(eq)}</div>
      <div class="row9" style="justify-content:center;align-items:flex-start"><span class="tg" aria-label="الكفة اليسرى">${left}</span><b style="font-size:1.6rem">⚖️</b><span class="tg" aria-label="الكفة اليمنى">${right}</span></div>
      <div class="msg9" aria-live="polite">${msg}</div>${ok}
      <div class="row9"><button class="b9" data-n="1" ${st >= 2 ? 'disabled' : ''}>${st === 0 ? (b > 0 ? `اطرحْ ${A(b)} من الكفّتين` : `أضفْ ${A(-b)} إلى الكفّتين`) : `اقسمْ على ${A(a)}`}</button><button class="b9" data-r="1">↺ من البداية</button></div></div>`;
    $$('[data-i]', el).forEach(b => b.onclick = () => { i = +b.dataset.i; st = 0; draw(); });
    $('[data-n]', el).onclick = () => { st = Math.min(2, st + 1); draw(); };
    $('[data-r]', el).onclick = () => { st = 0; draw(); };
  }
  draw();
}

/* ═════════ ٩-٢ حل معادلات ذات خطوتين (ص ١٤٤–١٤٨) ═════════ */
const LQ = (n, src, o = {}) => lq(n, src, { p: o.p, t: o.t, more: o.more });
const tmplLq = L => { const a = pick([2, 3, 4, 5, 6, 7, 8, 9]) * (Math.random() < .3 ? -1 : 1), v = rnd(-9, 12) || 3, b = rnd(1, L ? 15 : 9) * (Math.random() < .5 ? -1 : 1), c = a * v + b, va = pick(['س', 'ن', 'ص', 'م', 'ك']); const f = Math.random() < .25 ? 1 : 0;
  if (f) { const d = pick([2, 3, 4, 5]), v2 = d * rnd(-6, 8), c2 = v2 / d + b; return `{١/${tx(d)}}${va} ${b < 0 ? '−' : '+'} ${tx(Math.abs(b))} = ${c2 < 0 ? '−' : ''}${tx(Math.abs(c2))}`; }
  return `${a < 0 ? '−' : ''}${tx(Math.abs(a))}${va} ${b < 0 ? '−' : '+'} ${tx(Math.abs(b))} = ${c < 0 ? '−' : ''}${tx(Math.abs(c))}`; };
G.eq2 = L => lq('', tmplLq(L)); GN.eq2 = 'حلُّ معادلةٍ ذاتِ خطوتين';
units['9-2'] = { kind: 'lesson', title: 'حل معادلات ذات خطوتين',
  idea: 'أحلُّ معادلاتٍ ذاتَ خطوتين.',
  vocab: [['معادلة ذات خطوتين', 'معادلةٌ تحتوي على عمليّتين؛ فمثلًا في ٣س + ١ = ٧ ضُرِبَ س في (٣) ثمّ أُضيفَ (١) إلى الناتج. ولحلِّها نحلُّ كلَّ عمليّةٍ بالترتيبِ المعاكس.']],
  readyText: 'حلوى: اشترى زيدٌ ٣ أكياسٍ من الحلوى، وكيسًا واحدًا من البسكويت، ودفعَ ٧ ريالاتٍ ثمنًا لها جميعًا (سعرُ كيسِ البسكويتِ ريالٌ واحد).' + fig(144, [135, 255, 285, 425], 'رف فيه أكياس بسكويت وحلوى، وكيس البسكويت بريال واحد', 260),
  ready: [O('١', 'وضّحْ كيف يمكنُك استعمالُ استراتيجيةِ الحلِّ عكسيًّا لإيجادِ ثمنِ كلِّ كيسٍ من أكياسِ الحلوى التي اشتراها زيد.', 'نبدأُ من المجموع ٧ ريالات: نطرحُ ثمنَ كيسِ البسكويتِ (١) فيبقى ٦ ريالاتٍ للحلوى؛ ثمّ نقسمُ ٦ على عددِ الأكياسِ (٣).', { p: 144 }),
    num('٢', 'أوجدْ ثمنَ كلِّ كيسٍ من الحلوى.', 2, { unit: 'ريالان', p: 144, sol: ['٧ − ١ = ٦', '٦ ÷ ٣ = ٢ ريال'] })],
  intro: [
    { h: 'معادلةٌ ذاتُ خطوتين', p: 144, html: `<p>يمكنُ حلُّ هذه المسألةِ أيضًا من خلالِ حلِّ معادلةٍ ذاتِ خطوتين: ${X('٣س + ١ = ٧')} ، حيثُ يمثّلُ المتغيّرُ س ثمنَ الكيسِ الواحدِ من أكياسِ الحلوى.</p><p>تحتوي <b>المعادلةُ ذاتُ الخطوتين</b> على عمليّتين؛ ففي المعادلة ${X('٣س + ١ = ٧')} ضُرِبَ س في (٣) ثمّ أُضيفَ (١) إلى الناتج. ولحلِّ هذه المعادلاتِ نحلُّ كلَّ عمليّةٍ <b>بالترتيبِ المعاكس</b>.</p>` },
    { h: '🔍 ميزانُ المعادلة (إثراء)', p: 144, tool: balTool },
    { h: 'الطريقتان: النماذجُ والرموز', p: 144, html: `<div class="kb"><b>الطريقةُ ١ — استعمالُ النماذج:</b> احذفْ بطاقةً واحدةً من كلِّ لوحة، ثمّ وزّعِ البطاقاتِ المتبقّيةَ في ثلاثِ مجموعاتٍ متساوية؛ فيكونُ في كلِّ مجموعةٍ بطاقتان، لذا س = ٢.</div><div class="kb"><b>الطريقةُ ٢ — استعمالُ الرموز:</b><br>${X('٣س + ١ = ٧')} (اكتبِ المعادلة)<br>${X('٣س + ١ − ١ = ٧ − ١')} (اطرحْ ١ من كلِّ طرف) ← ${X('٣س = ٦')}<br>${X('٣س ÷ ٣ = ٦ ÷ ٣')} (اقسمْ كلَّ طرفٍ على ٣) ← ${X('س = ٢')}</div>` }],
  examples: [
    W('مثال ١: حلُّ معادلاتٍ ذاتِ خطوتين', `حُلَّ المعادلةَ: ${X('٣س + ١ = ٧')}.`, eqSteps('٣س + ١ = ٧').map((h, k) => S(k === 0 ? 'اكتبِ المعادلة' : 'خطوة ' + A(k), h)).concat([S('التحقّق', chkLine('٣س + ١ = ٧', 2))]), { p: 144 }),
    W('مثال ٢: الأسلوبُ الرأسيُّ والأسلوبُ الأفقيّ', `حُلَّ المعادلةَ: ${X('٢٥ = {١/٤}ن − ٣')}.`, [S('اكتبِ المعادلة', X('٢٥ = {١/٤}ن − ٣')), S('أضفْ ٣ إلى كلِّ طرف', X('٢٥ + ٣ = {١/٤}ن − ٣ + ٣')), S('بسّط', X('٢٨ = {١/٤}ن')), S('اضربْ كلَّ طرفٍ في ٤', X('٢٨ × ٤ = {١/٤}ن × ٤')), S('الحلّ', X('ن = ١١٢'))], { p: 145 }),
    cf(lq('أ', '٣س + ٢ = ٢٠', { p: 145, t: 'اخترْ طريقتَك (أ): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('ب', '٥ + ٢ن = −١', { p: 145, t: 'اخترْ طريقتَك (ب): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('جـ', '−١ = {١/٢}أ + ٩', { p: 145, t: 'اخترْ طريقتَك (جـ): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    W('مثال ٣: معادلاتٌ بمعاملاتٍ سالبة', `حُلَّ المعادلةَ: ${X('٦ − ٣س = ٢١')}. (قد تشتملُ بعضُ المعادلاتِ ذاتِ الخطوتين على حدٍّ معاملُه سالب.)`, [S('اكتبِ المعادلة', X('٦ − ٣س = ٢١')), S('أعدْ كتابةَ الطرفِ الأيمنِ كعمليّةِ جمع', X('٦ + (−٣س) = ٢١')), S('اطرحْ ٦ من كلِّ طرف', X('٦ − ٦ + (−٣س) = ٢١ − ٦')), S('بسّط', X('−٣س = ١٥')), S('اقسمْ كلَّ طرفٍ على −٣', X('{−٣س/−٣} = {١٥/−٣}')), S('الحلّ', X('س = −٥')), S('التحقّق', chkLine('٦ − ٣س = ٢١', -5))], { p: 145 }),
    cf(lq('د', '١٠ − {٢/٣}ب = ٥٢', { p: 145, t: 'تحقّقْ (د): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('هـ', '−١٩ = −٣س + ٢', { p: 145, t: 'تحقّقْ (هـ): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('و', '{ن/−٣} − ٢ = −١٨', { p: 145, t: 'تحقّقْ (و): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    W('مثال ٤: تجميعُ الحدودِ المتشابهةِ أوّلًا', `حُلَّ المعادلةَ: ${X('−٢ص + ص − ٥ = ١١')} ، ثمّ تحقّقْ من صحّةِ الحلّ. (من الضروريّ تجميعُ الحدودِ المتشابهةِ قبلَ حلِّ المعادلة.)`, [S('اكتبِ المعادلة', X('−٢ص + ص − ٥ = ١١')), S('خاصيّةُ العنصرِ المحايد (ص = ١ص)', X('−٢ص + ١ص − ٥ = ١١')), S('جمعُ الحدودِ المتشابهة: −٢ص + ١ص = −ص', X('−ص − ٥ = ١١')), S('أضفْ ٥ إلى كلِّ طرف', X('−ص − ٥ + ٥ = ١١ + ٥')), S('بسّط', X('−ص = ١٦')), S('اقسمْ كلَّ طرفٍ على −١', X('ص = −١٦')), S('التحقّق', chkLine('−٢ص + ص − ٥ = ١١', -16))], { p: 146 }),
    cf(lq('ز', 'س + ٤س = ٤٥', { p: 146, t: 'تحقّقْ (ز): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('ح', '١٠ = ٢أ + ١٣ − أ', { p: 146, t: 'تحقّقْ (ح): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' })),
    cf(lq('ط', '−٣ = ٦ − ٥و + {٥/٢}و', { p: 146, t: 'تحقّقْ (ط): حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:' }))],
  ex: [
    ['✅ تأكّدْ (ص ١٤٦)', 146, [
      ...[[1, '٦س + ٥ = ٢٩'], [2, '−٢ = ٩م − ١١'], [3, '١٠ = {أ/٤} + ٣'], [4, '{٢/٣}س − ٥ = ٧'], [5, '٣ − ٥ص = −٣٧'], [6, '{جـ/−٢} − ٤ = ٣']].map(([n, e]) => LQ(n, e, { p: 146, t: 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ:' })),
      lq(7, '٣٥٧ = ٨١٦ − ٥١م', { p: 146, t: 'إلكترونيّات: اشترى خالدٌ جهازًا إلكترونيًّا بمبلغِ ٨١٦ ريالًا، بحيثُ يدفعُ ٥١ ريالًا شهريًّا. إذا كانَ متبقّيًا عليه ٣٥٧ ريالًا، حُلَّ المعادلةَ لإيجادِ عددِ الدفعاتِ الشهريّةِ التي دفعها خالد:', more: '' }),
      ...[[8, '٦ك − ١٠ك = ١٦'], [9, '٥د + ٤ − ٦د = ١١'], [10, '١ = ⟨٤ ١/٢⟩ − ٢ب + {١٠/٣}ب']].map(([n, e]) => LQ(n, e, { p: 146, t: 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ:' }))]],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٤٧)', 147, [
      ...[[11, '٢هـ + ٩ = ٢١'], [12, '٢ب + ١٧ = ١١'], [13, '−١٧ = ٦ب − ٥'], [14, '٢جـ − ٣ = −١٩'], [15, '{م/٣} + ٤ = ١٣'], [16, '٥ + {ص/٨} = −٣'], [17, '٣ − ٨س = ٣٥'], [18, '{−١/٢}س − ٧ = −١١'], [19, '١٥ − {و/٨} = ٢٨']].map(([n, e]) => LQ(n, e, { p: 147, t: 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ:' })),
      lq(20, '٨ك + ١٠ = ٥٠', { p: 147, t: 'هدايا: أُهديَ لعمرَ بطاقةُ شراءٍ من مكتبةٍ بقيمةِ ٥٠ ريالًا، وأرادَ أن يشتريَ قلمًا بـ ١٠ ريالات، وعددًا من الكتبِ بسعرِ ٨ ريالاتٍ للكتابِ الواحد. حُلَّ المعادلةَ لإيجادِ عددِ الكتبِ التي يستطيعُ شراءَها:', more: '' }),
      ...[[21, '٢٨ = ٣م − ٧م'], [22, '٣ − ٦س + ٨س = ٩'], [23, '−٢١ = ٩أ − ١٥ − ٣أ'], [24, '٤(س + ٢) = ٢٠'], [25, '٦(و − ٢) = ٥٤'], [26, '{(أ − ٤)/٥} = ١٢']].map(([n, e]) => LQ(n, e, { p: 147, t: 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ:' })),
      num(27, 'تزيين المنزل: يريدُ عمادٌ شراءَ سجّادةٍ جديدةٍ للغرفةِ المجاورة (مستطيلٌ: طولُه ١٤ قدمًا، وعرضُه (٦س − ٨) قدم، وأحدُ بُعدَيه الآخرَين (٣س + ٥) قدم). احسبْ مساحةَ السجّادة.' + fig(147, [90, 555, 295, 700], 'غرفة مستطيلة: الطول ١٤ قدمًا والضلعان (٦س − ٨) و(٣س + ٥) قدم', 280), 140, { unit: 'قدم²', p: 147, sol: ['الضلعان المتقابلان متساويان: ٣س + ٥ = ١٤ ← ٣س = ٩ ← س = ٣', 'العرض = ٦ × ٣ − ٨ = ١٠ قدم', 'المساحة = ١٤ × ١٠ = ١٤٠ قدمًا مربّعة'] }),
      ch(28, `حيوانات: حُلَّ المعادلةَ ${X('٤س + ١٢ = ١٧١')} لإيجادِ قيمةِ س التي تمثّلُ عددَ الحيواناتِ في حديقةِ الحيوان، وهل هذا ممكن؟ وضّحْ إجابتَك.`, ['ممكن', 'غيرُ ممكن'], 1, { p: 147, sol: eqSteps('٤س + ١٢ = ١٧١').concat(['س = ٣٩٫٧٥ ليستْ عددًا صحيحًا، وعددُ الحيواناتِ لا يكونُ كسرًا؛ فهذا غيرُ ممكن.']) }),
      lq(29, '٢س + س + ١٣ = ٢٥', { p: 147, t: 'هندسة: اكتبْ معادلةً لتمثيلِ طولِ القطعةِ أب في الشكلِ المجاور (القطعةُ كاملةً ٢٥ وأجزاؤها: ٢س ، س ، ١٣)، ثمّ أوجدْ قيمةَ س. المعادلةُ: ٢س + س + ١٣ = ٢٥.' + fig(147, [88, 715, 330, 790], 'القطعة أب: ٢٥ وأجزاؤها ٢س وس و١٣', 300), more: '' }),
      ch(30, 'اكتشفِ الخطأ: حلَّ كلٌّ من مهند وإياد المعادلةَ ٦س + ٣ = ١٨ على النحوِ الآتي، فأيُّهما على صواب؟ وضّحْ إجابتَك.' + fig(147, [80, 880, 660, 1060], 'حل مهند وحل إياد للمعادلة ٦س + ٣ = ١٨', 460), ['مهند', 'إياد'], 0, { p: 147, sol: ['مهند: ٦س + ٣ − ٣ = ١٨ − ٣ ← ٦س = ١٥ ← س = ٢٫٥ ✓ (يطرحُ ٣ من الطرفين ثمّ يقسمُ)', 'إياد: قسمَ ٦س والعددَ ١٨ فقط على ٦ ولم يقسمِ الحدَّ ٣، فحصلَ على خطأ.', chkLine('٦س + ٣ = ١٨', 2.5)] }),
      lst(31, `تحدٍّ: حُلَّ المعادلةَ ${X('(س + ٥)² = ٤٩')} (إرشاد: للمعادلةِ حلّان). اكتبِ الحلّين مفصولين بفاصلة.`, [-12, 2], { unordered: true, p: 147, sol: ['س + ٥ = ٧ أو س + ٥ = −٧ (لأنّ ٧² = (−٧)² = ٤٩)', 'س = ٢ أو س = −١٢'] }),
      O(32, 'اكتب: وضّحْ كيف يمكنُك استعمالُ استراتيجيةِ «الحلِّ عكسيًّا» في حلِّ معادلةٍ ذاتِ خطوتين.', 'نبدأُ من الناتجِ (الطرفِ الآخر) ونعكسُ العمليّاتِ بترتيبٍ معاكس: نلغي الجمعَ أو الطرحَ أوّلًا ثمّ الضربَ أو القسمة. مثلًا في ٣س + ١ = ٧: نطرحُ ١ فيصيرُ ٦، ثمّ نقسمُ على ٣ فنحصلُ على ٢.', { p: 147 })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٤٨)', 148, [
      ch(33, `أيُّ قيمِ ص الآتيةِ تجعلُ المعادلةَ ${X('{ص/٤} − ٧ = ٣')} صحيحة؟`, ['٣', '١٦', '٤٠', '٨٤'], (() => { const o = [3, 16, 40, 84]; return o.findIndex(y => Math.abs(y / 4 - 7 - 3) < 1e-9); })(), { p: 148, sol: eqSteps('{ص/٤} − ٧ = ٣') }),
      ch(34, `ما قيمةُ م في المعادلةِ ${X('−٦م + ٤ = −٣٢')}؟`, ['٦', '⟨٤ ٢/٣⟩', '⟨٢ ١/٣⟩', '−٦'].map(t => t.startsWith('⟨') ? X(t) : t), 0, { p: 148, sol: eqSteps('−٦م + ٤ = −٣٢') })]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٤٨)', 148, [
      ...[[35, '٦(أ + ٦)'], [36, '−٣(س + ٥)'], [37, '(ص − ٨)(٤)'], [38, '−٨(ي − ٧)']].map(([n, e]) => DQ(n, e, { p: 148, t: 'استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ العبارةِ الآتية: (الدرس ٩-١)' })),
      fldN(39, 'أوجدْ المساحةَ الجانبيّةَ والكلّيّةَ لسطحِ الأسطوانةِ المجاورة (نصفُ قطرِ القاعدةِ ٨ سم، وارتفاعُها ١٤٫٢ سم)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة. (الدرس ٨-٦)' + fig(148, [530, 610, 670, 720], 'أسطوانة نصف قطرها ٨ سم وارتفاعها ١٤٫٢ سم', 200), [['المساحةُ الجانبيّة', [rd1(2 * Math.PI * 8 * 14.2), rd1(2 * 3.14 * 8 * 14.2)], 'سم²'], ['المساحةُ الكلّيّة', [rd1(2 * Math.PI * 8 * 14.2 + 2 * Math.PI * 64), rd1(2 * 3.14 * 8 * 14.2 + 2 * 3.14 * 64)], 'سم²']], { p: 148, sol: ['الجانبيّة = ٢ ط نق ع = ٢ × ط × ٨ × ١٤٫٢ ≈ ٧١٣٫٧', 'الكلّيّة = الجانبيّة + ٢ ط نق² = ٧١٣٫٧ + ٢ × ط × ٦٤ ≈ ١١١٥٫٨ (أو ٧١٣٫٤ و١١١٥٫٣ بـ ط ≈ ٣٫١٤)'] }),
      num(40, 'أوجدْ حجمَ المنشورِ المجاور (قاعدتُه مثلثٌ قائمٌ ضلعاه ١٦ م و٢٤ م، وطولُ المنشورِ ١٥ م). (الدرس ٨-٤)' + fig(148, [175, 580, 295, 700], 'منشور ثلاثي قاعدته مثلث قائم ضلعاه ١٦ و٢٤ م وطوله ١٥ م', 220), 2880, { unit: 'م³', p: 148, sol: ['مساحةُ القاعدة = ½ × ١٦ × ٢٤ = ١٩٢', 'الحجم = ١٩٢ × ١٥ = ٢٨٨٠ م³'] })]],
    ['🔁 الاستعدادُ للدرسِ اللاحق (ص ١٤٨)', 148, [
      eqQ(41, 'مهارةٌ سابقة: حوّلِ الجملةَ الآتيةَ إلى معادلة: أُضيفَ العددُ ٥ إلى عددٍ ما، فكانَ الناتجُ ١٧.', 'س + ٥ = ١٧', { p: 148, sol: [X('س + ٥ = ١٧')] }),
      eqQ(42, 'مهارةٌ سابقة: حوّلِ الجملةَ الآتيةَ إلى معادلة: ناتجُ قسمةِ عددٍ على ٢ يساوي −٢.', '{س/٢} = −٢', { p: 148, sol: [X('{س/٢} = −٢')] })]]],
  gens: ['eq2'] };

/* ═════════ ٩-٣ كتابة معادلات ذات خطوتين (ص ١٤٩–١٥٣) ═════════ */
const EQS = (tag, text, src, o = {}) => { const alts = Array.isArray(src) ? src : [src], v = solveLin(alts[0]), vn = eqVar(alts[0]);
  return fld(tag, text, [eqF('المعادلة', alts), [o.label || `قيمةُ ${dv(vn)}${o.unit ? ' (' + o.unit + ')' : ''}`, v]], { mount: keysMount([...new Set(alts.map(a => eqVar(a)))], ['=']), sol: [...(o.pre || []), ...eqSteps(alts[0]), chkLine(alts[0], v), ...(o.post || [])], p: o.p, skill: 'wr2', html: o.html }); };
/* أداةُ «من جملةٍ إلى معادلة» (إثراء) */
function sentTool(el) {
  css9(); let k = 3, rel = 1, m = 8, r = -23, v = 'ن';
  const sent = () => `${rel ? 'أقلُّ من' : 'أكبرُ من'} ${A(k)} أمثالِ عددٍ بمقدارِ ${A(m)} يساوي ${r < 0 ? '−' : ''}${A(Math.abs(r))}`;
  function draw() {
    const eq = `${A(k)}${v} ${rel ? '−' : '+'} ${A(m)} = ${r < 0 ? '−' : ''}${A(Math.abs(r))}`, sol = (r + (rel ? m : -m)) / k;
    el.innerHTML = `<div class="t9"><p class="meta">ركّبْ جملةً لفظيّةً بالأزرار وشاهدْ معادلتَها وحلَّها. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9"><b>الجملة:</b>${[[1, 'أقلُّ من'], [0, 'أكبرُ من']].map(([x, t]) => `<button class="b9 ${x === rel ? 'on' : ''}" data-rel="${x}">${t}</button>`).join('')}</div>
      <div class="row9"><b>عددُ الأمثال:</b>${[2, 3, 4, 5].map(x => `<button class="b9 ${x === k ? 'on' : ''}" data-k="${x}">${A(x)}</button>`).join('')}</div>
      <div class="row9"><b>المقدار:</b>${[3, 5, 8, 10].map(x => `<button class="b9 ${x === m ? 'on' : ''}" data-m="${x}">${A(x)}</button>`).join('')}</div>
      <div class="row9"><b>الناتج:</b>${[-23, -5, 7, 25].map(x => `<button class="b9 ${x === r ? 'on' : ''}" data-r="${x}">${A(x)}</button>`).join('')}</div>
      <div class="eqs">${sent()}</div><div class="eqs"><span class="ax" dir="rtl">${eq}</span></div>
      <div class="msg9">الحلُّ: ${v} = ${A(r6(sol))}${Number.isInteger(sol) ? '' : ' (ليس عددًا صحيحًا)'}</div></div>`;
    $$('[data-rel]', el).forEach(b => b.onclick = () => { rel = +b.dataset.rel; draw(); }); $$('[data-k]', el).forEach(b => b.onclick = () => { k = +b.dataset.k; draw(); });
    $$('[data-m]', el).forEach(b => b.onclick = () => { m = +b.dataset.m; draw(); }); $$('[data-r]', el).forEach(b => b.onclick = () => { r = +b.dataset.r; draw(); });
  }
  draw();
}
const SENT = (tag, text, src, o = {}) => eqQ(tag, text, src, { p: o.p, sol: [X(Array.isArray(src) ? src[0] : src)] });
G.wr2 = L => { const k = rnd(2, 7), m = rnd(2, L ? 20 : 12), up = Math.random() < .5, v = rnd(-6, 12) || 4, r = k * v + (up ? m : -m), rs = `${r < 0 ? '−' : ''}${tx(Math.abs(r))}`;
  return EQS('', `حوّلِ الجملةَ إلى معادلةٍ ثمّ حُلَّها: ${up ? 'أكبرُ' : 'أصغرُ'} من ${tx(k)} أمثالِ عددٍ بمقدارِ ${tx(m)} يساوي ${rs}.`, `${tx(k)}ن ${up ? '+' : '−'} ${tx(m)} = ${rs}`, { label: 'العدد' }); };
GN.wr2 = 'جملةٌ ← معادلةٌ ← حلّ';
units['9-3'] = { kind: 'lesson', title: 'كتابة معادلات ذات خطوتين',
  idea: 'أكتبُ معادلاتٍ ذاتَ خطوتينِ لحلِّ مسائلَ حياتيّة.',
  vocab: [],
  readyText: 'رياضة: يرغبُ حاتمٌ في المشاركةِ في مركزٍ رياضيٍّ مدةَ أسبوعين، وبتكلفةٍ قدرُها ٧٠٠ ريال، على أن يدفعَ ٤٠٠ ريالٍ مقدَّمًا والباقيَ على دفعاتٍ يوميّةٍ بمقدارِ ٢٠ ريالًا.' + tbl([['الدفعات', 'المبلغُ المدفوع'], ['٠', '٤٠٠ + ٢٠(٠) = ٤٠٠'], ['١', '٤٠٠ + ٢٠(١) = ٤٢٠'], ['٢', '٤٠٠ + ٢٠(٢) = ٤٤٠'], ['٣', '٤٠٠ + ٢٠(٣) = ٤٦٠']], { headRow: true, headCol: false }),
  ready: [exQ('١', 'إذا كانتْ ن تمثّلُ عددَ الدفعات، فاكتبْ عبارةً تمثّلُ تكلفةَ الاشتراكِ في المركزِ الرياضيّ.', '٤٠٠ + ٢٠ن', { p: 149, sol: [X('٤٠٠ + ٢٠ × ن = ٤٠٠ + ٢٠ن')] }),
    EQS('٢', 'اكتبْ معادلةً لإيجادِ عددِ الدفعاتِ المطلوبةِ للمشاركةِ في المركز، ثمّ حلَّها.', '٤٠٠ + ٢٠ن = ٧٠٠', { p: 149, label: 'عددُ الدفعات' }),
    ch('٣', 'ما نوعُ المعادلةِ التي كتبتَها في (٢)؟ وضّحْ إجابتَك.', ['معادلةٌ ذاتُ خطوةٍ واحدة', 'معادلةٌ ذاتُ خطوتين', 'متباينة'], 1, { p: 149, sol: ['فيها عمليّتان: ضربُ ن في ٢٠ ثمّ جمعُ ٤٠٠.'] })],
  intro: [
    { h: 'من جملةٍ إلى معادلة', p: 149, html: `<p>تعلّمتَ سابقًا كيف تكتبُ مسألةً على صورةِ معادلةٍ في خطوةٍ واحدة. بعضُ المسائلِ تتحوّلُ إلى معادلةٍ ذاتِ خطوتين.</p><div class="kb"><b>التعبيرُ اللفظيّ:</b> مجموعُ العددِ ٤٠٠ و٢٠ ضعفًا لعددٍ ما يساوي ٧٠٠.<br><b>المتغيّر:</b> لتكنْ ن تمثّلُ العدد.<br><b>المعادلة:</b> ${X('٤٠٠ + ٢٠ن = ٧٠٠')}</div>` },
    { h: '🔍 من جملةٍ إلى معادلة (إثراء)', p: 149, tool: sentTool }],
  examples: [
    W('مثال ١: تحويلُ جملةٍ إلى معادلة', 'حوّلْ كلَّ جملةٍ فيما يأتي إلى معادلة: أقلُّ من ثلاثةِ أمثالِ عددٍ بمقدارِ ثمانيةٍ يساوي −٢٣.', [S('المتغيّر', 'ليكنْ ن العدد.'), S('المعادلة', X('٣ن − ٨ = −٢٣') + ' (ثلاثةُ أمثالِ العددِ ٣ن ، أقلُّ منه بـ ٨ أي ٣ن − ٨)')], { p: 149 }),
    W('مثال ٢', 'يزيدُ العددُ ثلاثةَ عشرَ على مثلَي ما بمقدارِ ٧.', [S('المتغيّر', 'ليكنْ ن العددَ الذي تتحدّثُ عنه الجملة.'), S('المعادلة', X('١٣ = ٢ن + ٧'))], { p: 149 }),
    W('مثال ٣', 'ناتجُ قسمةِ عددٍ على ٤ مطروحًا منه واحدٌ يساوي ٥.', [S('المتغيّر', 'ليكنْ ن العدد.'), S('المعادلة', X('{ن/٤} − ١ = ٥'))], { p: 149 }),
    cf(eqQ('أ', 'تحقّقْ (أ): حوّلْ إلى معادلة: يزيدُ العددُ خمسةَ عشرَ بمقدارِ ٣ على ستّةِ أمثالِ عددٍ ما.', '١٥ = ٦ن + ٣', { p: 149, sol: [X('١٥ = ٦ن + ٣')] })),
    cf(eqQ('ب', 'تحقّقْ (ب): حوّلْ إلى معادلة: أُضيفَ العددُ ١٠ إلى ناتجِ قسمةِ عددٍ ما على ٦، فكانَ الناتجُ ٥.', '{ن/٦} + ١٠ = ٥', { p: 149, sol: [X('{ن/٦} + ١٠ = ٥')] })),
    cf(eqQ('جـ', 'تحقّقْ (جـ): حوّلْ إلى معادلة: الفرقُ بينَ ١٢ ومثلَي عددٍ ما يساوي ١٨.', '١٢ − ٢ن = ١٨', { p: 149, sol: [X('١٢ − ٢ن = ١٨')] })),
    W('مثال ٤ من واقعِ الحياة: أثقال', 'اشترى مدرّبٌ منصّةَ أثقالٍ بمبلغِ ١٧٥٠ ريالًا، وعددًا من الأثقالِ بقيمةِ ٥٠ ريالًا لكلِّ ثقلٍ منها. فإذا كانتِ التكلفةُ الكليّةُ ٢٩٠٠ ريال، فما عددُ الأثقالِ التي اشتراها؟', [S('التعبيرُ اللفظيّ', 'ثمنُ المنصّةِ زائدَ ٥٠ ريالًا لكلِّ ثقلٍ يساوي ٢٩٠٠ ريال.'), S('المتغيّر', 'لتكنْ س تمثّلُ عددَ الأثقال.'), S('المعادلة', X('١٧٥٠ + ٥٠ × س = ٢٩٠٠')), S('الحلّ', eqSteps('١٧٥٠ + ٥٠س = ٢٩٠٠').slice(1).join('<br>')), S('النتيجة', 'إذن تمَّ شراءُ ٢٣ ثقلًا.')], { p: 150 }),
    cf(EQS('د', 'تحقّقْ (د) أرصادٌ جويّة: افترضْ أنّ درجةَ الحرارةِ الحاليّةَ ٣٥°س، ويُتوقَّعُ أن ترتفعَ بمقدارِ درجتين في كلِّ ساعةٍ من الساعاتِ القادمة، فبعدَ كم ساعةٍ تصبحُ درجةُ الحرارةِ ٤٣°س؟ (اكتبِ المعادلةَ ثمّ حُلَّها)', '٣٥ + ٢س = ٤٣', { p: 150, label: 'عددُ الساعات' })),
    W('مثال ٥: غداء', 'تناولتَ وزميلُك طعامًا بمبلغِ ٩٠ ريالًا، وكانتْ تكلفةُ وجبتِك تزيدُ بمقدارِ ١٠ ريالاتٍ على وجبةِ زميلِك، فما تكلفةُ وجبةِ زميلِك؟', [S('التعبيرُ اللفظيّ', 'تكلفةُ وجبةِ زميلِك زائدَ تكلفةِ وجبتِك تساوي ٩٠ ريالًا.'), S('المتغيّر', 'لتكنْ ص تمثّلُ تكلفةَ وجبةِ زميلِك.'), S('المعادلة', X('ص + ص + ١٠ = ٩٠')), S('الحلّ', eqSteps('ص + ص + ١٠ = ٩٠').slice(1).join('<br>')), S('النتيجة', 'تكلفةُ وجبةِ زميلِك تساوي ٤٠ ريالًا.')], { p: 150 }),
    cf(fld('هـ', 'تحقّقْ (هـ) قياس: محيطُ مستطيلٍ ٤٠ سنتمترًا، ويقلُّ عرضُه عن طولِه بمقدارِ ٨ سنتمترات. اكتبْ معادلةً لإيجادِ بُعدَي المستطيلِ ثمّ حُلَّها. (اجعلْ ع العرض)', [eqF('المعادلة (ع = العرض)', ['٢ع + ٢(ع + ٨) = ٤٠', '٤ع + ١٦ = ٤٠']), ['العرضُ (سم)', 6], ['الطولُ (سم)', 14]], { p: 150, mount: keysMount(['ع'], ['=']), sol: ['الطولُ = ع + ٨', X('٢ع + ٢(ع + ٨) = ٤٠ ← ٤ع + ١٦ = ٤٠ ← ٤ع = ٢٤ ← ع = ٦'), 'العرضُ ٦ سم والطولُ ١٤ سم.'] }))],
  ex: [
    ['✅ تأكّدْ (ص ١٥١)', 151, [
      SENT(1, 'حوّلْ كلَّ جملةٍ مما يأتي إلى معادلة: أكبرُ من ثلاثةِ أمثالِ عددٍ بمقدارِ واحدٍ يساوي ٧.', '٣ن + ١ = ٧', { p: 151 }),
      SENT(2, 'حوّلْ كلَّ جملةٍ مما يأتي إلى معادلة: أصغرُ من مثلَي عددٍ بمقدارِ سبعةٍ يساوي −١.', '٢ن − ٧ = −١', { p: 151 }),
      SENT(3, 'حوّلْ كلَّ جملةٍ مما يأتي إلى معادلة: ناتجُ قسمةِ عددٍ على خمسةٍ، مطروحًا منه عشرةٌ يساوي ٣.', '{ن/٥} − ١٠ = ٣', { p: 151 }),
      EQS(4, 'رسوم: يتطلّبُ تجديدُ رخصةِ القيادةِ دفعَ رسمٍ مقدارُه ٤٠٠ ريال، بالإضافةِ إلى رسمِ مخالفةٍ عن كلِّ سنةِ تأخير. فإذا كانَ مجموعُ ما دفعَه صالحٌ ٦٠٠ ريالٍ بعدَ تأخيرٍ مدّتُه سنتان، فما قيمةُ رسمِ المخالفةِ السنويّة؟ (اكتبْ معادلةً وحلَّها)', '٤٠٠ + ٢س = ٦٠٠', { p: 151, label: 'رسمُ المخالفةِ السنويّة (ريال)' }),
      EQS(5, 'تسوّق: اشترى علاءٌ حقيبةً وآلةً حاسبةً بمبلغِ ١٢١ ريالًا. فإذا كانَ المبلغُ الذي دفعَه ثمنًا للحقيبةِ يزيدُ بمقدارِ ٤٥ ريالًا على ثمنِ الحاسبة، فما ثمنُ الحاسبة؟ (اجعلْ س ثمنَ الحاسبة)', ['س + (س + ٤٥) = ١٢١', '٢س + ٤٥ = ١٢١'], { p: 151, label: 'ثمنُ الحاسبةِ (ريال)' })]],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٥١–١٥٣)', 151, [
      SENT(6, 'حوّلْ كلَّ جملةٍ فيما يأتي إلى معادلة: أصغرُ من خمسةِ أمثالِ عددٍ ما بمقدارِ أربعةٍ يساوي ١١.', '٥ن − ٤ = ١١', { p: 151 }),
      SENT(7, 'حوّلْ كلَّ جملةٍ فيما يأتي إلى معادلة: أكبرُ من مثلَي عددٍ بمقدارِ خمسةَ عشرَ يساوي ٩.', '٢ن + ١٥ = ٩', { p: 151 }),
      SENT(8, 'حوّلْ كلَّ جملةٍ فيما يأتي إلى معادلة: يزيدُ على أربعةِ أمثالِ عددٍ ثمانيةٌ يساوي −١٢.', '٤ن + ٨ = −١٢', { p: 151 }),
      SENT(9, 'حوّلْ كلَّ جملةٍ فيما يأتي إلى معادلة: ناتجُ طرحِ ستّةٍ من سبعةِ أمثالِ عددٍ يساوي −٢٠.', '٧ن − ٦ = −٢٠', { p: 151 }),
      EQS(10, 'كتب: اشتريتَ مجلّةً وثلاثةَ كتبٍ متساويةِ الثمن، ودفعتَ ١٥٧ ريالًا ثمنًا لها جميعًا، وكانَ ثمنُ المجلّةِ وحدَها ٧ ريالات، فما ثمنُ الكتابِ الواحد؟ (اكتبْ معادلةً لكلِّ مسألةٍ ثمّ حُلَّها)', '٣س + ٧ = ١٥٧', { p: 151, label: 'ثمنُ الكتاب (ريال)' }),
      EQS(11, 'مكالماتٌ هاتفيّة: بلغتْ فاتورةُ الهاتفِ النقّالِ لسعدٍ بحسبِ الإعلانِ الموضّحِ جانبًا (٤٥ ريالًا شهريًّا، و٣٠ هللةً للدقيقة) خلالَ شهرٍ واحد ١٣٩٫٨ ريالًا. أوجدْ عددَ الدقائقِ التي استغرقَها سعدٌ في المكالمات.' + fig(151, [100, 880, 275, 1085], 'إعلان هاتف: ٤٥ ريالًا شهريًّا و٣٠ هللة للدقيقة', 220), '٤٥ + ٠٫٣ن = ١٣٩٫٨', { p: 151, label: 'عددُ الدقائق' }),
      fld(12, 'الكعبةُ المشرّفة: طولُ محيطِ بابِ الكعبةِ ٩٫٨ م، ويزيدُ طولُه عن عرضِه ١٫٥ م، اكتبْ معادلةً لإيجادِ بُعدَيِ البابِ، ثمّ حُلَّها. (اجعلْ ع العرض)', [eqF('المعادلة (ع = العرض)', ['٢ع + ٢(ع + ١٫٥) = ٩٫٨', '٤ع + ٣ = ٩٫٨']), ['العرضُ (م)', 1.7], ['الطولُ (م)', 3.2]], { p: 151, mount: keysMount(['ع'], ['=']), sol: ['الطولُ = ع + ١٫٥', X('٢ع + ٢(ع + ١٫٥) = ٩٫٨ ← ٤ع + ٣ = ٩٫٨ ← ٤ع = ٦٫٨ ← ع = ١٫٧'), 'العرضُ ١٫٧ م والطولُ ٣٫٢ م.'] }),
      EQS(13, 'هندسة: أوجدْ قيمةَ س في متوازي الأضلاعِ المرسومِ إلى اليسار (زاويتان قياسُ كلٍّ منهما س° وزاويتان قياسُ كلٍّ منهما ١٣٤°، ومجموعُ زوايا الشكلِ الرباعيِّ ٣٦٠°). اكتبْ معادلةً ثمّ حُلَّها.' + fig(151, [110, 1115, 285, 1175], 'متوازي أضلاع زواياه س° و١٣٤° و١٣٤° و س°', 220), ['٢س + ٢ × ١٣٤ = ٣٦٠', '٢س + ٢٦٨ = ٣٦٠'], { p: 151, label: 'قيمةُ س (درجة)' }),
      lq(14, '٣س − ٢٠ = ١٧٥', { p: 152, t: 'حيوانات: تقلُّ السرعةُ القصوى للصقرِ عن ثلاثةِ أمثالِ سرعةِ الفهدِ القصوى بمقدارِ ٢٠ ميلًا في الساعة. فما سرعةُ الفهدِ في الساعة؟ (سرعةُ الصقرِ الجوّالِ (الشاهين) القصوى ١٧٥ ميلًا في الساعة؛ والمعادلةُ:', more: ')' }),
      num(15, 'حيوانات: تستطيعُ سمكةُ الزعنفةِ الشراعيّةِ السباحةَ بسرعةٍ تقلُّ عن خُمسِ سرعةِ الصقرِ (١٧٥ ميلًا في الساعة) بمقدارِ ميلٍ واحدٍ في الساعة. أوجدْ سرعةَ السمكة.', 34, { unit: 'ميلًا في الساعة', p: 152, sol: ['خُمسُ ١٧٥ = ١٧٥ ÷ ٥ = ٣٥', '٣٥ − ١ = ٣٤'] }),
      lq(16, '٧ح + ١٤ = ١٧٥', { p: 152, t: 'حيوانات: يمكنُ أن تصلَ سرعةُ الصقرِ إلى ما يزيدُ على سبعةِ أمثالِ أسرعِ إنسانٍ بمقدارِ ١٤ ميلًا، فكم تبلغُ سرعةُ أسرعِ إنسانٍ تقريبًا (بالميلِ في الساعة)؟ (المعادلةُ:', more: ')' }),
      lst(17, 'جبر: إذا كانتْ ن ، ن + ٢ ، ن + ٤ تمثّلُ ثلاثةَ أعدادٍ زوجيّةٍ متتالية، وكانَ مجموعُها ٣٦، فما هذه الأعداد؟ (اكتبْها مفصولةً بفاصلةٍ مرتّبةً من الأصغر)', [10, 12, 14], { p: 152, sol: [X('ن + (ن + ٢) + (ن + ٤) = ٣٦'), eqSteps('٣ن + ٦ = ٣٦').slice(1).join('<br>'), 'الأعداد: ١٠ ، ١٢ ، ١٤'] }),
      ch(18, 'ادّخار: يريدُ كلٌّ من ماهرٍ وسيفٍ ادّخارَ مبلغِ ٦٠٠٠ ريالٍ للرحلةِ الصيفيّة؛ لدى ماهرٍ ١٥٠٠ ريال ويوفّرُ ٧٥ ريالًا في اليومِ لقاءَ عملِه، بينما لم يكنْ لدى سيفٍ شيء لكنّه يوفّرُ ١٢٠ ريالًا في اليوم. خمّنْ: أيُّهما سيحتاجُ إلى وقتٍ أطولَ لتوفيرِ المبلغِ المطلوب؟', ['ماهر', 'سيف'], 0, { p: 152, sol: ['ماهر: (٦٠٠٠ − ١٥٠٠) ÷ ٧٥ = ٦٠ يومًا', 'سيف: ٦٠٠٠ ÷ ١٢٠ = ٥٠ يومًا', 'ماهرٌ يحتاجُ وقتًا أطول.'] }),
      fld(19, 'اكتبْ معادلتين للتحقّقِ من تخمينِك في السؤالِ ١٨، وحُلَّهما. (ن = عددُ الأيّام)', [eqF('معادلةُ ماهر', '١٥٠٠ + ٧٥ن = ٦٠٠٠'), ['عددُ أيّامِ ماهر', 60], eqF('معادلةُ سيف', '١٢٠ن = ٦٠٠٠'), ['عددُ أيّامِ سيف', 50]], { p: 152, mount: keysMount(['ن'], ['=']), sol: [X('١٥٠٠ + ٧٥ن = ٦٠٠٠ ← ٧٥ن = ٤٥٠٠ ← ن = ٦٠'), X('١٢٠ن = ٦٠٠٠ ← ن = ٥٠'), 'التخمينُ صحيحٌ إذا كانَ ماهرٌ هو الأطول.'] }),
      O(20, `اكتبْ مسألةً يمكنُ حلُّها باستعمالِ المعادلةِ ${X('٤س + ٢٠ = ٧٠')}.`, 'مثلًا: اشترى أحمدُ ٤ كراريسَ بسعرٍ واحدٍ س ريالًا لكلٍّ منها، ودفعَ ٢٠ ريالًا ثمنَ حقيبةٍ؛ فكانَ المجموعُ ٧٠ ريالًا. (س = ١٢٫٥)', { p: 152 }),
      O(21, `اكتبْ مسألةً يمكنُ حلُّها باستعمالِ المعادلةِ ${X('٢س − ٦ = ٢٥')}.`, 'مثلًا: عددٌ إذا ضُرِبَ في ٢ ثمّ طُرِحَ منه ٦ كانَ الناتجُ ٢٥. (س = ١٥٫٥)', { p: 152 }),
      O(22, 'مسألةٌ مفتوحة: العددُ الذي يجعلُ الجملةَ «يقلُّ العددُ ١٢ عن أربعةِ أمثالِ عددٍ بمقدارِ ٨» جملةً صحيحةً هو ٥؛ اكتبْ جملةً أخرى يكونُ المجهولُ فيها هو ٥.', 'مثلًا: «ثلاثةُ أمثالِ عددٍ مطروحًا منها ٦ يساوي ٩» (٣ × ٥ − ٦ = ٩).', { p: 152 }),
      fld(23, 'تحدٍّ: إذا كانَ مجموعُ أعمارِ ثلاثةِ أشقّاءَ ٢٧ سنة، وكانَ عمرُ أكبرِهم مثلَي عمرِ الأصغر، وعمرُ الأوسطِ يزيدُ على عمرِ الأصغرِ بمقدارِ ٣ سنوات؛ فاكتبْ معادلةً لإيجادِ أعمارِ هؤلاءِ الأشقّاء، ثمّ حُلَّها. (ص = عمرُ الأصغر)', [eqF('المعادلة', ['ص + (ص + ٣) + ٢ص = ٢٧', '٤ص + ٣ = ٢٧']), ['عمرُ الأصغر', 6], ['عمرُ الأوسط', 9], ['عمرُ الأكبر', 12]], { p: 152, mount: keysMount(['ص'], ['=']), sol: [X('ص + (ص + ٣) + ٢ص = ٢٧ ← ٤ص + ٣ = ٢٧ ← ٤ص = ٢٤ ← ص = ٦'), 'الأعمار: ٦ و٩ و١٢ سنة.'] }),
      num(24, 'اخترْ طريقة: يبيعُ سعدٌ كلَّ ٣ علبِ عصيرٍ بمبلغِ ٦٫٥ ريالات، فإذا كانَ ربحُه فيها ٠٫٥ ريال، فأيُّ الطرقِ الآتيةِ (الحسابُ الذهنيّ، التقدير، الورقةُ والقلم) يمكنُك استعمالُها لإيجادِ ثمنِ شراءِ سعدٍ للعلبةِ الواحدة؟ فسّرْ اختيارَك، ثمّ أوجدْ ثمنَ شراءِ كلِّ علبة.', 2, { unit: 'ريال', p: 152, sol: ['(٦٫٥ − ٠٫٥) ÷ ٣ = ٦ ÷ ٣ = ٢ ريالان — يمكنُ بالحسابِ الذهنيّ لأنّ الأعدادَ سهلة.', 'أو بالمعادلة: ٣س + ٠٫٥ = ٦٫٥ ← س = ٢'] }),
      O(25, 'اكتبْ: مسألةً لفظيّةً من الواقعِ تتطلّبُ كتابةَ معادلةٍ ذاتِ خطوتينِ لحلِّها، ثمّ اكتبْ هذه المعادلةَ وحلَّها.', 'مثلًا: يدّخرُ طالبٌ ١٥ ريالًا أسبوعيًّا ولديه ٤٠ ريالًا؛ كم أسبوعًا يحتاجُ ليجمعَ ١٩٠ ريالًا؟ ٤٠ + ١٥ن = ١٩٠ ← ن = ١٠.', { p: 152 })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٥٣)', 153, [
      ch(26, 'لدى شركةٍ ٧٢ موظّفًا، وتخطّطُ إدارةُ الشركةِ لزيادةِ عددِهم بمقدارِ ٦ موظّفين شهريًّا، إلى أن يصبحَ عددُهم ضعفَ العددِ الحالي. إذا كانتْ ش تمثّلُ عددَ الأشهرِ اللازمة، فأيُّ المعادلاتِ الآتيةِ تمثّلُ الموقف؟', ['٦ش + ٧٢ش = ١٤٤', '٢ش + ٧٢ = ١٤٤', '٢(٦ش + ٧٢) = ١٤٤', '٦ش + ٧٢ = ١٤٤'].map(t => X(t)), 3, { p: 153, sol: ['بعدَ ش شهرٍ يصبحُ العددُ ٧٢ + ٦ش، وهو ضعفُ العددِ الحاليِّ ٢ × ٧٢ = ١٤٤.', X('٦ش + ٧٢ = ١٤٤') + ' ← ش = ١٢'] }),
      ch(27, `توفّرُ سمرُ نقودًا لشراءِ لعبةٍ ثمنُها ٤٥ ريالًا، إذا كانتْ قد وفّرتْ حتّى الآنَ ١٣ ريالًا، وستوفّرُ ٨ ريالاتٍ أسبوعيًّا، والمعادلةُ ${X('٨س + ١٣ = ٤٥')} تمثّلُ هذه العلاقة، فكم أسبوعًا تحتاجُ سمرُ حتّى تجمعَ ثمنَ اللعبة؟`, ['٤', '٦', '٧', '٨'], 0, { p: 153, sol: eqSteps('٨س + ١٣ = ٤٥') })]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٥٣)', 153, [
      ...[[28, '٥س + ٢ = ١٧'], [29, '−٧ب + ١٣ = ٢٧'], [30, '−٦ = {ن/٨} + ١'], [31, '−١٥ = −٤ر + ٩']].map(([n, e]) => LQ(n, e, { p: 153, t: 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: (الدرس ٩-٢)' })),
      numA(32, 'أوجدْ حجمَ المخروطِ الآتي (قطرُ قاعدتِه ١٢ سم وارتفاعُه ١٠ سم)، مقرّبًا الإجابةَ إلى أقربِ جزءٍ من عشرةٍ إذا لزمَ ذلك. (الدرس ٨-٥)' + fig(153, [650, 645, 870, 825], 'مخروط قطر قاعدته ١٢ سم وارتفاعه ١٠ سم', 240), [rd1(Math.PI * 36 * 10 / 3), rd1(3.14 * 36 * 10 / 3)], { unit: 'سم³', p: 153, sol: ['نق = ٦ سم', 'ح = ⅓ ط نق² ع = ⅓ × ط × ٣٦ × ١٠ = ١٢٠ ط ≈ ٣٧٧٫٠'] }),
      num(33, 'أوجدْ حجمَ الهرمِ الآتي (قاعدةٌ مربّعةٌ ضلعُها ٢٠ م وارتفاعُه ١٥ م). (الدرس ٨-٥)' + fig(153, [270, 640, 430, 870], 'هرم قاعدته مربعة ضلعها ٢٠ م وارتفاعه ١٥ م', 220), 2000, { unit: 'م³', p: 153, sol: ['ح = ⅓ × مساحةُ القاعدة × الارتفاع = ⅓ × ٢٠ × ٢٠ × ١٥ = ٢٠٠٠'] }),
      O(34, 'أوجدْ حجمَ المجسّمِ المجاور (متوازي مستطيلاتٍ يعلوه جزءٌ أسطوانيّ؛ الأبعادُ المبيّنةُ: ٤ سم ، ٦ سم ، ٢٠ سم ، ١٠ سم). (الدرس ٨-٤)' + fig(153, [330, 900, 540, 985], 'مجسم مركب من متوازي مستطيلات وجزء أسطواني أبعاده ٤ و٦ و٢٠ و١٠ سم', 300), 'نقسمُ المجسّمَ إلى متوازي مستطيلاتٍ (٢٠ × ٤ × ٦ = ٤٨٠ سم³) وجزءٍ أسطوانيٍّ نحسبُ حجمَه (مساحةُ قاعدتِه الدائريّةِ الجزئيّةِ × ٤)، ثمّ نجمعُ الحجمين. (انظرِ الشكلَ في ص ١٥٣ لقراءةِ الأبعادِ بدقّة.)', { p: 153 })]],
    ['🔁 الاستعدادُ للدرسِ اللاحق (ص ١٥٣)', 153, [
      ...[[35, '٢س − ٨ + ٢س'], [36, '−٥ن + ٧ + ٥ن'], [37, '٨ر − ٣ + ٣'], [38, '−٦ − ١٥أ + ٦']].map(([n, e]) => SQ(n, e, { p: 153, t: 'مهارةٌ سابقة: بسّطْ كلَّ عبارةٍ مما يأتي:' }))]]],
  gens: ['wr2', 'eq2'] };

/* ═════════ استكشاف ٩-٤: معمل الجبر — معادلاتٌ تتضمّنُ متغيّراتٍ في طرفيها (ص ١٥٤–١٥٥) ═════════ */
function bal2Tool(el) {
  css9(); const SETS = [[3, 1, 1, 5], [1, -4, 2, 2], [2, 7, 3, 4], [4, 0, 1, -6]]; let i = 0, st = 0;
  const tiles = (a, b) => ('<i class="tl x">س</i>'.repeat(Math.abs(a))).replace(/class="tl x"/g, a < 0 ? 'class="tl n"' : 'class="tl x"') + (b < 0 ? '<i class="tl n">−١</i>' : '<i class="tl p">١</i>').repeat(Math.abs(b));
  const sg = (a, b) => `${a === 0 ? '' : (a === 1 ? '' : a === -1 ? '−' : A(a)) + 'س'}${b === 0 ? (a === 0 ? '٠' : '') : (a === 0 ? '' : b < 0 ? ' − ' : ' + ') + A(Math.abs(b))}`;
  function draw() {
    let [a, b, c, d] = SETS[i], steps = [[a, b, c, d]]; const m = Math.min(a, c);
    let a1 = a - m, c1 = c - m; steps.push([a1, b, c1, d]);
    let b1 = 0, d1 = d - b; steps.push([a1, b1, c1, d1]);
    const k = a1 || c1, rhs = a1 ? d1 : b1 - d1; // مجهولٌ في طرفٍ واحد
    const [A1, B1, C1, D1] = steps[st], ex = s => `<span class="ax" dir="rtl">${s}</span>`;
    const lbl = ['البدايةُ: لوحةُ المعادلة', `احذفْ ${A(m)} من بطاقاتِ (س) من كلٍّ من الطرفين`, `احذفْ ${A(Math.abs(b))} من بطاقاتِ العددِ من كلٍّ من الطرفين (أو أضفْ ما يُصفّرُها)`][st];
    const ans = st === 2 ? `<div class="msg9">كلُّ بطاقةِ (س) = ${A((d - b) / (a - c))} ⟵ التحقّق: ${X(sg(a, b))} = ${X(sg(c, d))} عند س = ${A((d - b) / (a - c))} ✓</div>` : '';
    el.innerHTML = `<div class="t9"><p class="meta">لوحةُ المعادلة: بطاقاتُ (س) وبطاقاتُ الأعداد. نحذفُ العددَ نفسَه من الطرفين فيبقى التساوي. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9">${SETS.map((s, k) => `<button class="b9 ${k === i ? 'on' : ''}" data-i="${k}">معادلة ${A(k + 1)}</button>`).join('')}</div>
      <div class="eqs">${ex(sg(a, b) + ' = ' + sg(c, d))}</div>
      <div class="row9" style="justify-content:center;align-items:flex-start"><span class="tg" aria-label="الطرف الأيمن للوحة">${tiles(A1, B1) || '<small>(فارغ)</small>'}</span><b style="font-size:1.4rem">=</b><span class="tg" aria-label="الطرف الأيسر للوحة">${tiles(C1, D1) || '<small>(فارغ)</small>'}</span></div>
      <div class="msg9" aria-live="polite">${lbl}</div>${ans}
      <div class="row9"><button class="b9" data-n="1" ${st >= 2 ? 'disabled' : ''}>الخطوةُ التالية</button><button class="b9" data-r="1">إعادة</button></div></div>`;
    $$('[data-i]', el).forEach(x => x.onclick = () => { i = +x.dataset.i; st = 0; draw(); });
    $('[data-n]', el).onclick = () => { st = Math.min(2, st + 1); draw(); };
    $('[data-r]', el).onclick = () => { st = 0; draw(); };
  }
  draw();
}
const XQ = (tag, src, p) => lq(tag, src, { p, t: 'حُلَّ المعادلةَ الآتيةَ بالبطاقاتِ أو بالرموز، ثمّ تحقّقْ من صحّةِ الحلّ:' });
units.x9a = { kind: 'explore', title: 'استكشاف ٩-٤: معمل الجبر — معادلات تتضمن متغيرات في طرفيها',
  idea: 'أحلُّ معادلاتٍ تتضمّنُ متغيّراتٍ في طرفيها باستعمالِ بطاقاتِ الجبر.',
  intro: [
    { h: 'نشاط ١: ٣س + ١ = س + ٥', p: 154, html: `<p>لحلِّ ${X('٣س + ١ = س + ٥')} باستعمالِ بطاقاتِ الجبر:</p><ol><li>مثّلِ المعادلةَ على لوحةِ المعادلة: في الطرفِ الأوّلِ ٣ بطاقاتِ (س) وبطاقةُ (١)، وفي الطرفِ الآخرِ بطاقةُ (س) و٥ بطاقاتِ (١).</li><li>احذفْ العددَ نفسَه من بطاقاتِ (س) من كلِّ طرف (بطاقةً واحدة): تبقى ${X('٢س + ١ = ٥')}.</li><li>احذفْ بطاقةَ (١) من كلِّ طرف: تبقى ${X('٢س = ٤')}.</li><li>قسّمِ البطاقاتِ إلى مجموعتين متساويتين: ${X('س = ٢')}.</li></ol><p>تحقّقْ: ${X('٣(٢) + ١ = ٢ + ٥')} ⟵ ٧ = ٧ ✓</p>` + fig(154, [150, 335, 700, 858], 'لوحة المعادلة وبطاقات الجبر لحل ٣س + ١ = س + ٥', 520) },
    { h: 'نشاط ٢: س − ٤ = ٢س + ٢', p: 155, html: `<p>لحلِّ ${X('س − ٤ = ٢س + ٢')}: مثّلْ المعادلةَ (بطاقةُ (س) وأربعُ بطاقاتٍ سالبة في طرف، وبطاقتا (س) وبطاقتان موجبتان في الآخر).</p><ol><li>أضفْ بطاقتين سالبتين (−١) إلى كلِّ طرفٍ ثم كوّنْ أزواجًا صفريّةً.</li><li>احذفْ بطاقةَ (س) من كلِّ طرف.</li><li>تحصلُ على ${X('س = −٦')}.</li></ol><p>تحقّقْ: ${X('−٦ − ٤ = ٢(−٦) + ٢')} ⟵ −١٠ = −١٠ ✓</p>` + fig(155, [60, 160, 940, 700], 'لوحة المعادلة لحل س − ٤ = ٢س + ٢', 520) },
    { h: '🔍 لوحةُ المعادلةِ التفاعليّة (إثراء)', p: 154, tool: bal2Tool }],
  ex: [
    ['✅ نشاط ١ — تحقّقْ (ص ١٥٤)', 154, [XQ('أ', 'س + ٢ = ٢س + ١', 154), XQ('ب', '٢س + ٧ = ٣س + ٤', 154), XQ('جـ', '٢س − ٥ = س − ٧', 154), XQ('د', '٨ + س = ٣س', 154), XQ('هـ', '٤س = س − ٦', 154), XQ('و', '٢س − ٨ = ٤س − ٢', 154)]],
    ['✅ نشاط ٢ — تحقّقْ (ص ١٥٥)', 155, [XQ('ز', 'س + ٦ = ٣س − ٢', 155), XQ('ح', '٣س + ٣ = س − ٥', 155), XQ('ط', 'س − ٤ = ٢س + ٥', 155), XQ('ي', '٣س − ٢ = ٢س + ٣', 155), XQ('ك', '٢س + ١ = س − ٧', 155), XQ('ل', '٢س + ٥ = ٤س − ١', 155)]],
    ['🧠 حلّلِ النتائج (ص ١٥٥)', 155, [
      O('١', 'بيّنْ أيَّ خصائصِ التساوي تستعملُ للتخلّصِ من العددِ نفسِه من بطاقاتِ الجبرِ من كلِّ طرفٍ على لوحةِ المعادلة.', 'خاصيّةَ الطرحِ (أو الجمعِ) للتساوي: إذا طرحنا العددَ نفسَه من طرفي معادلةٍ (أو أضفناه إليهما) بقيَ التساوي صحيحًا.', { p: 155 }),
      O('٢', 'وضّحْ لماذا يمكنُك حذفُ بطاقةِ (س) واحدةٍ من كلِّ طرفٍ في لوحةِ المعادلة.', 'لأنّ طرحَ المقدارِ نفسِه (س) من الطرفين لا يُغيّرُ التساوي، فتبقى المعادلةُ الجديدةُ مكافئةً للأصليّة ولها الحلُّ نفسُه.', { p: 155 }),
      O('٣', `حُلَّ ${X('س + ٤ = ٣س − ٤')} بحذفِ بطاقاتِ العددِ (١) أوّلًا، ثمّ بحذفِ بطاقاتِ (س) أوّلًا. هل يؤثّرُ الترتيبُ في الحلّ؟ وأيُّهما أكثرُ ملاءمةً؟`, `بحذفِ الأعدادِ أوّلًا: س = ٣س − ٨ ثمّ ٢س = ٨ فـ س = ٤. بحذفِ (س) أوّلًا: ٤ = ٢س − ٤ ثمّ ٨ = ٢س فـ س = ٤. الترتيبُ لا يؤثّرُ في الحلّ؛ والأنسبُ حذفُ بطاقاتِ (س) الأقلِّ عددًا أوّلًا لتبقى بطاقاتُ (س) موجبةً.`, { p: 155 }),
      O('٤', `خمّنْ: تُمثَّلُ (−س) بالبطاقةِ الحمراء. وضّحْ كيف تحلُّ ${X('−٣س + ٤ = −٢س − ١')}.`, 'نضيفُ ٣ بطاقاتِ (س) موجبةٍ إلى الطرفين لتكوينِ أزواجٍ صفريّةٍ فيصيرُ ٤ = س − ١، ثمّ نضيفُ (١) إلى الطرفين فيكونُ س = ٥. التحقّق: −٣(٥) + ٤ = −١١ و −٢(٥) − ١ = −١١ ✓.', { p: 155 })]]],
  gens: ['eqv'] };

/* ═════════ ٩-٤ حل معادلات تتضمن متغيرات في طرفيها (ص ١٥٦–١٥٩) ═════════ */
const sgn94 = (n, first) => (n < 0 ? (first ? '−' : ' − ') : (first ? '' : ' + ')) + tx(Math.abs(n));
const termTx = (c, v) => c === 0 ? '' : (c === 1 ? '' : c === -1 ? '−' : (c < 0 ? '−' : '') + tx(Math.abs(c))) + v;
const tmplEqv = L => {
  let a, c; do { a = rnd(1, L ? 9 : 6) * (Math.random() < (L > 1 ? .3 : 0) ? -1 : 1); c = rnd(1, L ? 9 : 6) * (Math.random() < (L > 1 ? .3 : 0) ? -1 : 1); } while (a === c);
  const v = rnd(-9, 12) || 4, b = rnd(-12, 14) || 3, d = a * v + b - c * v, va = pick(['س', 'ن', 'ص', 'م', 'ك', 'ب']);
  const side = (k, e) => termTx(k, va) + (e === 0 ? '' : (k === 0 ? (e < 0 ? '−' : '') + tx(Math.abs(e)) : sgn94(e)));
  const l = Math.random() < .5 ? side(a, b) : (b === 0 ? '' : tx(b < 0 ? b : b)).replace(/^-/, '−') + (a === 0 ? '' : (a < 0 ? ' − ' : ' + ') + termTx(Math.abs(a), va));
  return (Math.random() < .5 ? `${side(a, b)} = ${side(c, d)}` : `${side(c, d)} = ${side(a, b)}`).replace(/−/g, '−');
};
G.eqv = L => lq('', tmplEqv(L)); GN.eqv = 'معادلةٌ تتضمّنُ متغيّراتٍ في طرفيها';
const MQ = (n, src, p, o = {}) => lq(n, src, { p, ...o });
const MT = 'حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ:';
units['9-4'] = { kind: 'lesson', title: 'حل معادلات تتضمن متغيرات في طرفيها',
  idea: 'أحلُّ معادلاتٍ تتضمّنُ متغيّراتٍ في طرفيها.',
  readyText: 'مبيعات: يبيعُ كلٌّ من حمزةَ وهاني ربطاتٍ لتغليفِ الهدايا. فإذا باعَ حمزةُ ٨ رزمٍ من الربطاتِ قبلَ أن يبدأَ هاني بالبيع، ثمّ كان معدّلُ ما باعَه هاني ٥ رزمٍ في اليوم، ومعدّلُ ما باعَته حمزةُ ٤ رزمٍ في اليومِ الواحد، فأجبْ عمّا يأتي:' + fig(156, [138, 218, 392, 365], 'جدول مبيعات حمزة وهاني بحسب الأيام', 320),
  ready: [
    num('١', 'انسخِ الجدولَ أعلاه، ثمّ أكملْ تعبئةَ الصفوفِ لإيجادِ عددِ الأيامِ المطلوبةِ حتّى يتساوى عددُ ما باعَه كلٌّ من هاني وحمزة. (أوجدْ عددَ الأيام)', 8, { unit: 'أيام', p: 156, sol: ['بعد ٧ أيام: حمزة ٨ + ٢٨ = ٣٦ وهاني ٣٥', 'بعد ٨ أيام: حمزة ٨ + ٣٢ = ٤٠ وهاني ٤٠ ✓', 'يتساويان بعد ٨ أيام.'] }),
    exQ('٢', 'اكتبْ عبارةً تمثّلُ مبيعاتِ حمزةَ بعد س يومًا.', '٨ + ٤س', { p: 156, sol: [X('٨ + ٤س')] }),
    exQ('٣', 'اكتبْ عبارةً تمثّلُ مبيعاتِ هاني بعد س يومًا.', '٥س', { p: 156, sol: [X('٥س')] }),
    num('٤', 'أيُّ يومٍ تتجاوزُ فيه مبيعاتُ هاني مبيعاتِ حمزة؟ (اكتبْ رقمَ اليوم)', 9, { p: 156, sol: ['اليومُ التاسع: هاني ٤٥ وحمزة ٤٤.'] }),
    eqQ('٥', 'اكتبْ معادلةً يمكنُ استعمالُها لإيجادِ عددِ الأيامِ المطلوبةِ حتّى يتساوى عددُ ما باعَ كلٌّ من هاني وحمزة.', '٨ + ٤س = ٥س', { p: 156, sol: [X('٨ + ٤س = ٥س')] })],
  intro: [
    { h: 'متغيّراتٌ في طرفَي المعادلة', p: 156, html: `<p>تشتملُ بعضُ المعادلاتِ، مثل ${X('٨ + ٤س = ٥س')}، على متغيّراتٍ في طرفَي المعادلة. ولحلِّ مثلِ هذه المعادلة، نستعملُ <b>خاصيّةَ الجمعِ أو الطرحِ على المساواة</b> لكتابةِ معادلةٍ مكافئةٍ بمتغيّراتٍ في طرفٍ واحد، ثمّ نحلُّها.</p>` },
    { h: '🔍 لوحةُ المعادلة (إثراء)', p: 156, tool: bal2Tool }],
  examples: [
    W('مثال ١: معادلاتٌ تتضمّنُ متغيّراتٍ في طرفَيها', `حُلَّ المعادلةَ ${X('٨ + ٤س = ٥س')} ثمّ تحقّقْ من صحّةِ الحلّ.`, [S('اكتبِ المعادلة', X('٨ + ٤س = ٥س')), S('اطرحْ ٤س من كلِّ طرف (لعزلِ المتغيّرِ في الطرفِ الأيمن، ولموازنةِ المعادلة)', X('٨ + ٤س − ٤س = ٥س − ٤س')), S('بسّطْ بتجميعِ الحدود', X('٨ = س')), S('الحلُّ هو ٨', 'للتحقّقِ عوّضْ عن س بـ ٨ في المعادلةِ الأصليّة: ' + X('٨ + ٤(٨) = ٥(٨)') + ' ⟵ ٤٠ = ٤٠ ✓')]),
    W('مثال ٢: معادلاتٌ تتضمّنُ متغيّراتٍ في طرفَيها', `حُلَّ المعادلةَ ${X('٦ن − ١ = ٤ن − ٥')}.`, [S('اكتبِ المعادلةَ الأصليّة', X('٦ن − ١ = ٤ن − ٥')), S('اطرحْ ٤ن من كلِّ طرف', X('٦ن − ٤ن − ١ = ٤ن − ٤ن − ٥')), S('بسّطْ', X('٢ن − ١ = −٥')), S('أضفْ ١ إلى كلِّ طرف', X('٢ن − ١ + ١ = −٥ + ١')), S('بسّطْ', X('٢ن = −٤')), S('اقسمْ كلَّ طرفٍ ذهنيًّا على ٢', X('ن = −٢')), S('التحقّق', chkLine('٦ن − ١ = ٤ن − ٥', -2))]),
    cf(MQ('أ', '٨أ = ٥أ + ٢١', 157, { t: 'تحقّقْ (أ): ' + MT })),
    cf(MQ('ب', '٣س − ٧ = ٨س + ٢٣', 157, { t: 'تحقّقْ (ب): ' + MT })),
    cf(MQ('جـ', '٧م − ١٢ = ٣ + {٧/٣}م', 157, { t: 'تحقّقْ (جـ): ' + MT })),
    W('مثال ٣ (من واقع الحياة): مكالماتٌ هاتفيّة', `تبلغُ تكلفةُ الاشتراكِ الشهريِّ لأحدِ عروضِ الهواتفِ النقّالةِ ٣٥ ريالًا شهريًّا بالإضافةِ إلى ٠٫٣٥ ريالٍ عن كلِّ دقيقة، والاشتراكُ الشهريُّ لعرضٍ آخرَ ٤٥ ريالًا بالإضافةِ إلى ٠٫٣٠ ريالٍ عن كلِّ دقيقة. فبعدَ كم دقيقةٍ يتساوى العرضان؟`, [S('التعبيرُ اللفظيّ', '٣٥ ريالًا شهريًّا زائد ٠٫٣٥ ريالٍ لكلِّ دقيقة = ٤٥ ريالًا شهريًّا زائد ٠٫٣٠ ريالٍ لكلِّ دقيقة'), S('المتغيّر', 'ليكن د يمثّلُ عددَ الدقائق.'), S('المعادلة', X('٣٥ + ٠٫٣٥د = ٤٥ + ٠٫٣٠د')), S('اطرحْ ٠٫٣٠د من كلِّ طرف', X('٣٥ + ٠٫٠٥د = ٤٥')), S('اطرحْ ٣٥ من كلِّ طرف', X('٠٫٠٥د = ١٠')), S('اقسمْ كلَّ طرفٍ على ٠٫٠٥', X('د = ٢٠٠')), S('التحقّق', chkLine('٣٥ + ٠٫٣٥د = ٤٥ + ٠٫٣٠د', 200))]),
    cf(fld('د', 'تحقّقْ (د) رايات: يقلُّ طولُ نموذجٍ لعلمِ المملكةِ العربيّةِ السعوديّةِ عن مثلَي عرضِه بمقدارِ قدمين، فإذا كانَ طولُ محيطِه يزيدُ على عرضِه بمقدارِ ١١ قدمًا، فأوجدْ بُعدَي النموذج. (عرضُ النموذجِ = س)', [eqF('معادلة', ['٢(٢س − ٢ + س) = س + ١١', '٦س − ٤ = س + ١١']), ['العرضُ (قدم)', 3], ['الطولُ (قدم)', 4]], { p: 157, sol: ['الطولُ = ٢س − ٢، ومحيطُ المستطيلِ = ٢(الطول + العرض) = ٢(٣س − ٢) = ٦س − ٤', X('٦س − ٤ = س + ١١') + ' ⟵ ' + X('٥س = ١٥') + ' ⟵ ' + X('س = ٣'), 'العرضُ ٣ أقدام، والطولُ ٢(٣) − ٢ = ٤ أقدام.'], mount: keysMount(['س'], ['=']) }))],
  ex: [
    ['✅ تأكّدْ (ص ١٥٨)', 158, [
      ...[[1, '٥ن + ٩ = ٢ن'], [2, '٧ي − ٨ = ٦ي + ١'], [3, '٣ك + ١٤ = ك'], [4, '٢أ + ٢١ = ٨أ − ٩'], [5, '١٠س = ٣س − ٢٨'], [6, '−٤ب − ٣ = ٢ + ب']].map(([n, e]) => MQ(n, e, 158, { t: 'حُلَّ كلَّ معادلةٍ مما يأتي، ثمّ تحقّقْ من صحّةِ الحلّ:' })),
      EQS(7, 'تأجيرُ سيّارات: يتقاضى مكتبٌ لتأجيرِ السيّاراتِ ٩٥ ريالًا كأجرةٍ يوميّةٍ على السيّارة، بالإضافةِ إلى ٠٫٢٥ ريالٍ عن كلِّ كيلومترٍ زائدٍ عن الحدِّ اليوميّ، ويتقاضى مكتبٌ آخرُ ٨٠ ريالًا في اليومِ بالإضافةِ إلى ٠٫٤٠ ريالٍ عن كلِّ كيلومترٍ زائد. أوجدْ عددَ الكيلومتراتِ الزائدةِ المقطوعةِ في يومٍ واحدٍ والتي تكونُ تكلفتُها في المكتبين متساوية. (ك = عددُ الكيلومتراتِ الزائدة)', ['٩٥ + ٠٫٢٥ك = ٨٠ + ٠٫٤٠ك'], { p: 158, unit: 'كم' })]],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٥٨)', 158, [
      ...[[8, '٧أ + ١٠ = ٢أ'], [9, '٨س + ٢٤ = ١١س'], [10, 'م − ١٨ = ٣م'], [11, '٥ب + ٢ = ٤ب − ١'], [12, '٨ي − ٣ = ٦ي + ١٧'], [13, '١٥ − ٣ن = ن − ١'], [14, '٣ − ١٠ب = ٢ب − ٩'], [15, '−٦أ + ١٣ = ٢أ − ١١'], [16, '٦٫٢١ − د = ٥د']].map(([n, e]) => MQ(n, e, 158, { t: 'حُلَّ كلَّ معادلةٍ مما يأتي، ثمّ تحقّقْ من صحّةِ الحلّ:' })),
      EQS(17, 'حدّدِ المتغيّرَ لمسألةٍ مما يأتي، ثمّ اكتبِ المعادلةَ وحُلَّها: أقلُّ من ثلاثةِ أمثالِ عددٍ ما بمقدارِ ثمانيةَ عشرَ يساوي مثلَي العدد. (ن = العدد)', ['٣ن − ١٨ = ٢ن'], { p: 158 }),
      EQS(18, 'حدّدِ المتغيّرَ لمسألةٍ مما يأتي، ثمّ اكتبِ المعادلةَ وحُلَّها: أكبرُ من أربعةِ أمثالِ عددٍ بمقدارِ أحدَ عشرَ يساوي هذا العددَ مطروحًا منه سبعة. (ن = العدد)', ['٤ن + ١١ = ن − ٧'], { p: 158 }),
      EQS(19, 'ترفيه: ثمنُ التذكرةِ العاديّةِ للدخولِ إلى مدينةِ ألعابٍ ٦ ريالات، وثمنُ التذكرةِ الذهبيّةِ ٣ ريالاتٍ لمن دفعَ ٣٠ ريالًا رسمَ اشتراك. فكم تذكرةً ذهبيّةً يجبُ شراؤها بحيثُ يكونُ ثمنُها مساويًا ثمنَ التذاكرِ العاديّةِ المساويةِ لها في العدد؟ (ن = عددُ التذاكر)', ['٦ن = ٣ن + ٣٠'], { p: 158, unit: 'تذكرة' }),
      fld(20, 'قياس: اكتبْ معادلةً وحُلَّها لإيجادِ محيطِ المربّعِ المجاورِ ومساحتِه (طولُ ضلعِه (٢س + ٨) وحدةً من جهةٍ و(٤س − ٢) وحدةً من الجهةِ الأخرى).' + fig(158, [188, 855, 345, 930], 'مربع ضلعاه ٢س + ٨ و٤س − ٢', 220), [eqF('المعادلة', ['٢س + ٨ = ٤س − ٢', '٤س − ٢ = ٢س + ٨']), ['قيمةُ س', 5], ['المحيطُ (وحدة)', 72], ['المساحةُ (وحدةٌ مربّعة)', 324]], { p: 158, sol: [X('٢س + ٨ = ٤س − ٢') + ' ⟵ ' + X('١٠ = ٢س') + ' ⟵ ' + X('س = ٥'), 'الضلعُ = ٢(٥) + ٨ = ١٨ وحدة', 'المحيطُ = ٤ × ١٨ = ٧٢ وحدة، المساحةُ = ١٨ × ١٨ = ٣٢٤ وحدةً مربّعة.'], mount: keysMount(['س'], ['=']) }),
      fld(21, 'تحدٍّ: يدفعُ محلُّ بيعِ الذرةِ مبلغَ ٥٠٠ ريالٍ بالإضافةِ إلى ٥٪ من قيمةِ المبيعاتِ إيجارًا شهريًّا للمكان. إذا كان المحلُّ يبيعُ كوبَ الذرةِ الذي يكلّفُه ٢٫٧٥ ريالٍ بـ ٥ ريالات، فاكتبْ معادلةً وحُلَّها لإيجادِ عددِ الأكوابِ التي يلزمُه بيعُها ليوفّرَ قيمةَ الإيجار. (ن = عددُ الأكواب)', [eqF('المعادلة', ['٥ن − ٢٫٧٥ن = ٥٠٠ + ٠٫٠٥(٥ن)', '٢٫٢٥ن = ٥٠٠ + ٠٫٢٥ن', '٥ن = ٢٫٧٥ن + ٥٠٠ + ٠٫٢٥ن']), ['عددُ الأكواب', 250]], { p: 158, sol: ['الربحُ من الكوبِ الواحدِ = ٥ − ٢٫٧٥ = ٢٫٢٥ ريال، والإيجارُ = ٥٠٠ + ٠٫٠٥ × ٥ن = ٥٠٠ + ٠٫٢٥ن', X('٢٫٢٥ن = ٥٠٠ + ٠٫٢٥ن') + ' ⟵ ' + X('٢ن = ٥٠٠') + ' ⟵ ' + X('ن = ٢٥٠'), 'يلزمُه بيعُ ٢٥٠ كوبًا.'], mount: keysMount(['ن'], ['=']) }),
      fldN(22, 'تحدٍّ: أوجدْ مساحةَ المستطيلِ المجاور (أبعادُه: (٢س + ١٧) وحدةً و(٦س + ٩) وحدةً للضلعين المتقابلين، و(٤س − ١) وحدةً للضلعِ الآخر).' + fig(158, [165, 1068, 375, 1160], 'مستطيل أبعاده ٢س+١٧ و٦س+٩ و٤س−١', 320), [['قيمةُ س', [2]], ['المساحة (وحدةٌ مربّعة)', [147]]], { p: 158, sol: [X('٢س + ١٧ = ٦س + ٩') + ' ⟵ ' + X('٨ = ٤س') + ' ⟵ ' + X('س = ٢'), 'الطولُ = ٢(٢) + ١٧ = ٢١، العرضُ = ٤(٢) − ١ = ٧', 'المساحةُ = ٢١ × ٧ = ١٤٧ وحدةً مربّعة.'] }),
      O(23, `اكتبْ: وضّحْ كيف تحلُّ المعادلةَ ${X('٤س − ٢ = ٦س − ٨')}.`, 'نطرحُ ٤س من الطرفين فنحصلُ على −٢ = ٢س − ٨، ثمّ نضيفُ ٨ إلى الطرفين فنحصلُ على ٦ = ٢س، ثمّ نقسمُ على ٢ فيكونُ س = ٣. التحقّق: ٤(٣) − ٢ = ١٠ و٦(٣) − ٨ = ١٠ ✓.', { p: 158 })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٥٩)', 159, [
      ch(24, 'إذا كان عددُ لاعبي فريقِ كرةِ القدمِ في نادٍ رياضيٍّ هو ٤٥ لاعبًا، ويزيدُ بمعدّلِ ٣ لاعبين سنويًّا، وعددُ لاعبي فريقِ ألعابِ القوى في النادي نفسِه ٢١ لاعبًا، ويزيدُ بمقدارِ ٦ لاعبين سنويًّا. أيُّ المعادلاتِ الآتيةِ يمكنُ استعمالُها لإيجادِ بعدَ كم سنةٍ يتساوى عددُ لاعبي الفريقين؟', ['أ) ' + X('٤٥س + ٣ = ٢١س + ٦'), 'ب) ' + X('٤٥س + ٦س = ٢١ + ٣س'), 'جـ) ' + X('٤٥ + ٣س = ٢١ + ٦س'), 'د) ' + X('(٤٥ + ٣)س = (٢١ + ٦)س')], 2, { p: 159, sol: ['بعدَ س سنةٍ: فريقُ كرةِ القدم ٤٥ + ٣س ، وفريقُ ألعابِ القوى ٢١ + ٦س', X('٤٥ + ٣س = ٢١ + ٦س') + ' ⟵ ' + X('٢٤ = ٣س') + ' ⟵ ' + X('س = ٨')] }),
      ch(25, 'ما قيمةُ س التي تجعلُ محيطَي المضلّعين أدناه متساويين؟ (سداسيٌّ منتظمٌ طولُ ضلعِه ٢س، ومثلثٌ أضلاعُه: (س + ٤) و(س + ٤) و(س + ١))' + fig(159, [150, 215, 450, 335], 'مثلث أضلاعه س+٤ و س+٤ و س+١ وسداسي منتظم طول ضلعه ٢س', 300), ['أ) ١', 'ب) ٢', 'جـ) ٣', 'د) ٤'], 0, { p: 159, sol: ['محيطُ السداسيّ = ٦ × ٢س = ١٢س', 'محيطُ المثلث = (س + ٤) + (س + ٤) + (س + ١) = ٣س + ٩', X('١٢س = ٣س + ٩') + ' ⟵ ' + X('٩س = ٩') + ' ⟵ ' + X('س = ١')] })]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٥٩)', 159, [
      EQS(26, 'قرطاسيّة: زارتْ مها المكتبةَ واشترتْ كتابًا و٤ دفاترَ من النوعِ نفسِه، فكان ثمنُ مشترياتِها ٤٩٫٩٥ ريالًا، إذا كانَ ثمنُ الكتابِ ١٨٫٩٥ ريالًا، فما ثمنُ الدفترِ الواحد؟ (الدرس ٩-٣) (د = ثمنُ الدفتر)', ['١٨٫٩٥ + ٤د = ٤٩٫٩٥'], { p: 159, unit: 'ريال' }),
      SQ(27, '٥س + ٦ − س', { p: 159, t: 'بسّطْ كلَّ عبارةٍ مما يأتي: (الدرس ٩-١)' }), SQ(28, '٨ − ٣ن + ٣ن', { p: 159, t: 'بسّطْ كلَّ عبارةٍ مما يأتي: (الدرس ٩-١)' }), SQ(29, '٧أ − ٧أ − ٩', { p: 159, t: 'بسّطْ كلَّ عبارةٍ مما يأتي: (الدرس ٩-١)' }), SQ(30, '٣ − ٤ص + ٩ص', { p: 159, t: 'بسّطْ كلَّ عبارةٍ مما يأتي: (الدرس ٩-١)' }),
      ...[[31, '١٩ = ٥ص + ٩'], [32, '−٦ = ٤ + ٢س'], [33, '١٧ = ٨ − ك'], [34, '٢ = ١٨ − ٤د']].map(([n, e]) => MQ(n, e, 159, { t: 'حُلَّ كلَّ معادلةٍ فيما يأتي ثمّ تحقّقْ من صحّةِ الحلّ: (الدرس ٩-٢)' })),
      numA(35, 'أوجدْ مساحةَ المنطقةِ المظلّلةِ في الشكلِ المجاور (مستطيلٌ ١٨ م × ١٢ م اقتُطِعَ منه نصفُ دائرةٍ قطرُه ١٢ م)، مقرّبًا الجوابَ إلى أقربِ جزءٍ من عشرة. (الدرس ٨-١)' + fig(159, [100, 900, 310, 1040], 'مستطيل ١٨ م × ١٢ م اقتطع منه نصف دائرة', 260), [159.5, 159.4], { unit: 'م²', p: 159, sol: ['مساحةُ المستطيلِ = ١٨ × ١٢ = ٢١٦ م²', 'مساحةُ نصفِ الدائرةِ = ½ × ط × (٦)² ≈ ٥٦٫٥ م²', '٢١٦ − ٥٦٫٥ ≈ ١٥٩٫٥ م²'] })]],
    ['🔁 الاستعدادُ للدرسِ اللاحق (ص ١٥٩)', 159, [
      num(36, 'مهارةٌ سابقة: مع ياسرٍ ١٣٥ ريالًا، يريدُ صرفَها في حضورِ مباراةِ كرةِ قدم، فإذا كان ثمنُ التذكرةِ ٢٥ ريالًا، وثمنُ الوجبةِ ١٥٫٥ ريالًا، وثمنُ العصيرِ ٤٫٥ ريالات، استعملْ «استراتيجيةَ الحلِّ عكسيًّا» لإيجادِ عددِ الأصدقاءِ الذين يمكنُ لياسرٍ دعوتُهم معه لحضورِ المباراة، إذا قامَ بالدفعِ عنه وعن أصدقائِه المدعوّين.', 2, { unit: 'صديقان', p: 159, sol: ['ثمنُ الفردِ الواحد = ٢٥ + ١٥٫٥ + ٤٫٥ = ٤٥ ريالًا', '١٣٥ ÷ ٤٥ = ٣ أشخاص، منهم ياسر', '٣ − ١ = ٢ صديقان.'] })]]],
  gens: ['eqv'] };

/* ═════════ اختبار منتصف الفصل (ص ١٦٠) ═════════ */
const MM = (n, e) => MQ(n, e, 160, { t: 'حُلَّ المعادلةَ الآتيةَ ثمّ تحقّقْ من صحّةِ الحلّ: (الدرس ' + (n <= 13 ? '٩-٢' : '٩-٤') + ')' });
units.t9m = { kind: 'test', title: 'اختبار منتصف الفصل', idea: 'الدروسُ من ٩-١ إلى ٩-٤ (من الكتاب، ص ١٦٠).',
  ex: [['📝 اختبارُ منتصفِ الفصل', 160, [
    ...[[1, '٣(س + ٢)'], [2, '−٢(أ − ٣)'], [3, '٥(٣جـ − ٧)'], [4, '−٤(٢ن + ٣)']].map(([n, e]) => DQ(n, e, { p: 160, t: 'استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ كلِّ عبارةٍ مما يأتي: (الدرس ٩-١)' })),
    ...[[5, '٢أ − ١٣أ'], [6, '٦ب + ٥ − ٦ب'], [7, '٢م + ٥ − ٨م'], [8, '٧س + ٢ − ٨س + ٥']].map(([n, e]) => SQ(n, e, { p: 160, t: 'بسّطْ كلَّ عبارةٍ مما يأتي: (الدرس ٩-١)' })),
    TQ(9, '٥ − ٤س + س − ٣', { p: 160 }),
    ...[[10, '٣م + ٥ = ١٤'], [11, '−٢ك + ٧ = −٣'], [12, '{١/٣}أ + ٢ = ١١'], [13, '−١٥ = −٧ − ي']].map(([n, e]) => MM(n, e)),
    ch(14, 'اختيارٌ من متعدّد: يبيّنُ الشكلُ أدناه مخطّطَ غرفةٍ صفّيّة (عرضُها ص، وطولُها (٢ص + ٣) قدمًا). إذا كان محيطُ الغرفةِ ٧٨ قدمًا، فكم عرضُها؟ (الدرس ٩-٢)' + fig(160, [640, 880, 880, 1010], 'مخطط غرفة صفية عرضها ص وطولها ٢ص+٣', 300), ['أ) ١٢ قدمًا', 'ب) ١٥ قدمًا', 'جـ) ٢٥ قدمًا', 'د) ٢٧ قدمًا'], 0, { p: 160, sol: [X('٢(ص + ٢ص + ٣) = ٧٨') + ' ⟵ ' + X('٦ص + ٦ = ٧٨') + ' ⟵ ' + X('ص = ١٢')] }),
    num(15, 'تدريب: استعدادًا لسباقِ الدرّاجات، يقطعُ سعدٌ بدرّاجتِه المسافةَ نفسَها يومَي الثلاثاءِ والخميس، ويقطعُ مسافةَ ٢٠ كيلومترًا يومَ السبت، وعليه يكونُ مجموعُ المسافةِ التي يقطعُها في الأيامِ الثلاثةِ ٥٠ كيلومترًا. حُلَّ المعادلةَ ٢م + ٢٠ = ٥٠ لإيجادِ المسافةِ التي يقطعُها سعدٌ في كلٍّ من يومَي الثلاثاءِ والخميس. (الدرس ٩-٢)', 15, { unit: 'كم', p: 160, sol: [eqSteps('٢م + ٢٠ = ٥٠').join(' ⟵ ')] }),
    EQS(16, 'حوّلْ جملةً مما يأتي إلى معادلةٍ ثمّ حُلَّها: يزيدُ العددُ ٩ على ناتجِ قسمةِ عددٍ على ٣ بمقدارِ ١٤. (الدرس ٩-٣)', ['٩ = {ن/٣} + ١٤'], { p: 160 }),
    EQS(17, 'حوّلْ جملةً مما يأتي إلى معادلةٍ ثمّ حُلَّها: ناتجُ قسمةِ عددٍ ما على (−٧) مطروحًا منه ٤ يساوي (−١١). (الدرس ٩-٣)', ['{ن/−٧} − ٤ = −١١'], { p: 160 }),
    EQS(18, 'حوّلْ جملةً مما يأتي إلى معادلةٍ ثمّ حُلَّها: الفرقُ بين ١٠ وثلاثةِ أمثالِ عددٍ ما يساوي ١٧ (الأكبرُ مطروحًا منه الأصغر). (الدرس ٩-٣)', ['٣ن − ١٠ = ١٧'], { p: 160, post: ['إثراء: لو قُرئتِ الجملةُ ١٠ − ٣ن = ١٧ لكان الحلُّ −٧/٣ وهو غيرُ مناسبٍ هنا؛ فالمقصودُ الفرقُ الموجب.'] }),
    EQS(19, 'اتصالات: تتقاضى شركةُ اتصالاتٍ ٤٥ ريالًا رسومًا شهريّةً، كما تتقاضى ٠٫١٥ ريالٍ عن كلِّ دقيقةٍ أو جزءٍ منها يتحدّثُها المتّصل. اكتبْ معادلةً وحلَّها لإيجادِ عددِ الدقائقِ التي تحدّثَها متّصلٌ كانتْ فاتورتُه الشهريّةُ ١١٢٫٥ ريالًا. (الدرس ٩-٣) (د = عددُ الدقائق)', ['٤٥ + ٠٫١٥د = ١١٢٫٥'], { p: 160, unit: 'دقيقة' }),
    ...[[20, '٣س + ٧ = ٢س'], [21, '٧ب − ٦ = ٤ب'], [22, '٣ص − ٥ = ٥ص + ٧'], [23, '٤م + ٧ = −٣م + ٤٩']].map(([n, e]) => MM(n, e)),
    fld(24, 'قياس: اكتبْ معادلةً وحُلَّها لإيجادِ قيمةِ س (في الكتابِ المتغيّرُ ن) بحيثُ يكونُ محيطا المضلّعين متساويين. (شبهُ منحرفٍ أضلاعُه: ٢ن، (ن + ٢)، (ن + ٢)، (٤ن + ١)؛ ومثلثٌ أضلاعُه: ٤ن، ٢ن، (٣ن + ٢)) (الدرس ٩-٤)' + fig(160, [126, 1103, 505, 1185], 'شبه منحرف ومثلث بأضلاع جبرية', 420), [eqF('المعادلة', ['٢ن + (ن + ٢) + (ن + ٢) + (٤ن + ١) = ٤ن + ٢ن + (٣ن + ٢)', '٨ن + ٥ = ٩ن + ٢', '٩ن + ٢ = ٨ن + ٥']), ['قيمةُ ن', 3]], { p: 160, sol: ['محيطُ شبهِ المنحرف = ٨ن + ٥ ، ومحيطُ المثلث = ٩ن + ٢', X('٨ن + ٥ = ٩ن + ٢') + ' ⟵ ' + X('٣ = ن'), 'التحقّق: ٨(٣) + ٥ = ٢٩ و٩(٣) + ٢ = ٢٩ ✓'], mount: keysMount(['ن'], ['=']) })]]] };

/* ═════════ ٩-٥ استراتيجية حل المسألة: التخمين والتحقق (ص ١٦١–١٦٢) ═════════ */
function gcTool(el) {
  css9(); let s = 20;
  function draw() {
    const k = 30 - s, tot = 200 * s + 400 * k, st = tot === 6600 ? 'صحيح ✓' : tot > 6600 ? 'مرتفع جدًّا' : 'منخفض جدًّا', ex = t => `<span class="ax" dir="rtl">${t}</span>`;
    el.innerHTML = `<div class="t9"><p class="meta">خمّنْ عددَ الصغارِ (ص) فيُحسبُ عددُ الكبارِ (ك = ٣٠ − ص) والمجموعُ، ثمّ عدّلْ تخمينَك حتّى يصبحَ المجموعُ ٦٬٦٠٠ ريال. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9"><button class="b9" data-d="-1" aria-label="أنقصْ ص">−</button><b>ص = ${A(s)}</b><button class="b9" data-d="1" aria-label="زدْ ص">+</button></div>
      <div class="eqs">${ex(`${A(s)} × ٢٠٠ + ${A(k)} × ٤٠٠ = ${A(tot)}`)}</div>
      <div class="msg9" aria-live="polite">ك = ${A(k)} كبارًا ⟵ المجموعُ ${A(tot)} ريال: <b>${st}</b></div></div>`;
    $$('[data-d]', el).forEach(b => b.onclick = () => { s = Math.max(0, Math.min(30, s + +b.dataset.d)); draw(); });
  }
  draw();
}
const prodFrac = () => { let n = 1n, d = 1n; const g = (a, b) => b ? g(b, a % b) : a; for (let k = 2n; k <= 50n; k++) { n *= k - 1n; d *= k; const q = g(n, d); n /= q; d /= q; } return [Number(n), Number(d)]; };
const coins = (() => { const r = []; for (let c = 0; c <= 2; c++) for (let b = 0; b <= 16; b++) { const a = 16 - b - c; if (a >= 0 && Math.abs(0.5 * a + b + 10 * c - 22.5) < 1e-9) r.push([a, b, c]); } return r; })();
const gifts = (() => { const r = []; for (let d = 0; d <= 8; d++) { const g = 8 - d; if (6 * g + 7 * d === 53) r.push([g, d]); } return r; })();
const dims36 = [1, 2, 3, 4].map(w => [36 / w, w]);
units['9-5'] = { kind: 'lesson', title: 'استراتيجية حل المسألة: التخمين والتحقق',
  idea: 'أحلُّ المسائلَ باستعمالِ استراتيجيةِ «التخمينِ والتحقّق».',
  intro: [
    { h: 'التخمينُ والتحقّق', p: 161, html: `<p><b>محمد:</b> يشاركُ مجموعةٌ من الأشخاصِ في دورةٍ تدريبيّةٍ، ويبلغُ رسمُ الاشتراكِ في الدورةِ ٢٠٠ ريالٍ للصغارِ و٤٠٠ ريالٍ للكبار، وبلغَ ما تمَّ جمعُه من المشاركين ٦٬٦٠٠ ريال، وكان عددُهم ٣٠ شخصًا.</p><p><b>مهمّتك:</b> خمّنْ وتحقّقْ لإيجادِ عددِ كلٍّ من الصغارِ والكبارِ المشاركين في الدورة.</p>` + KB('افهم', 'يدفعُ الصغيرُ ٢٠٠ ريال، ويدفعُ الكبيرُ ٤٠٠ ريال، والعددُ الكلّيُّ ٣٠ شخصًا.') + KB('خطّط', 'خمّنْ، ثمّ تحقّقْ من صحّةِ تخمينِك.') },
    { h: 'حُلّ: جدولُ التخمين', p: 161, html: `<p>ابحثْ عن الحالةِ التي يكونُ فيها المجموعُ ٦٬٦٠٠ ريال. يشيرُ ص إلى عددِ الصغار، وك إلى عددِ الكبار.</p>` + tbl([['ص', 'ك', '٢٠٠ص + ٤٠٠ك', 'التحقّق'], ...[[26, 4], [29, 1], [28, 2], [27, 3]].map(([s, k]) => { const t = 200 * s + 400 * k; return [A(s), A(k), `${A(200)}(${A(s)}) + ${A(400)}(${A(k)}) = ${A(t)}`, t === 6600 ? 'صحيح' : t > 6600 ? 'مرتفع' : 'منخفض']; })]) + `<p>إذن، هناك ٢٧ صغيرًا و٣ كبار يشاركون في الدورة.</p><p><b>تحقّق:</b> مجموعُ ٢٧ و٣ يساوي ٣٠، وبما أنّ ${X('٢٠٠(٢٧) + ٤٠٠(٣) = ٦٦٠٠')}، فالتخمينُ صحيح. ✓</p>` },
    { h: '🔍 أداةُ التخمينِ والتحقّق (إثراء)', p: 161, tool: gcTool }],
  ex: [
    ['🧠 حلُّ الاستراتيجية (ص ١٦١)', 161, [
      O('١', 'في المسألةِ أعلاه، المبلغُ المجموعُ من ٢٣ صغيرًا و٥ كبارٍ يساوي أيضًا ٦٬٦٠٠ ريال. وضّحْ لماذا لا يكونُ هذا هو الجوابَ الصحيح؟', 'لأنّ ٢٣ + ٥ = ٢٨ شخصًا فقط، والعددُ الكلّيُّ المطلوبُ ٣٠ شخصًا؛ فلا يحقّقُ الشرطَ الثاني للمسألة. (٢٠٠ × ٢٣ + ٤٠٠ × ٥ = ٤٦٠٠ + ٢٠٠٠ = ٦٦٠٠ ✓ لكنّ العددَ ٢٨ ≠ ٣٠.)', { p: 161 }),
      O('٢', 'اكتبْ مسألةً يمكنُك حلُّها بالتخمينِ والتحقّق، ثمّ اكتبِ الخطواتِ المطلوبةَ لإيجادِ الحلّ.', 'مثال: عددانِ مجموعُهما ٢٠ وضعفُ الأوّلِ مضافًا إليه الثاني يساوي ٣١. نخمّنُ ٩ و١١: ١٨ + ١١ = ٢٩ (منخفض)، نخمّنُ ١١ و٩: ٢٢ + ٩ = ٣١ ✓. فالعددانِ ١١ و٩. (تختلفُ إجاباتُ الطلاب.)', { p: 161 })]],
    ['🌟 مسائلُ متنوّعة (ص ١٦٢)', 162, [
      numA(3, 'نظريّةُ الأعداد: ناتجُ مربّعِ عددٍ يساوي ٥٧٦، فما العدد؟ (استعملْ استراتيجيةَ التخمينِ والتحقّق؛ ويُقبلُ ٢٤ أو −٢٤)', [24, -24], { p: 162, sol: ['٢٠² = ٤٠٠ (منخفض)، ٢٥² = ٦٢٥ (مرتفع)', '٢٤² = ٥٧٦ ✓ فالعددُ ٢٤ (ويُحقّقُ −٢٤ الشرطَ نفسَه)'] }),
      fldN(4, 'عملة: مع حمدٍ مبلغُ ٢٢٫٥ ريالًا مكوَّنًا من الفئاتِ الآتية: ½ ريال، ١ ريال، ١٠ ريالات. فإذا كان عددُ العملاتِ التي معه ١٦ عملة، فما عددُ كلِّ فئةٍ منها؟', [['عددُ عملاتِ نصفِ الريال', [coins[0][0]]], ['عددُ عملاتِ الريال', [coins[0][1]]], ['عددُ عملاتِ العشرةِ ريالات', [coins[0][2]]]], { p: 162, sol: [`${A(coins[0][0])} × ٠٫٥ + ${A(coins[0][1])} × ١ + ${A(coins[0][2])} × ١٠ = ${A(22.5)} ريال، والعددُ ${A(coins[0][0] + coins[0][1] + coins[0][2])} = ١٦ عملة ✓`] }),
      fldN(5, 'تسوّق: اشترتْ مها هدايا لثمانٍ من بناتِ إخوانها، فإذا اشترتْ خواتمَ بسعرِ ٦ ريالاتٍ للخاتمِ الواحد، ودمًى بسعرِ ٧ ريالاتٍ للدميةِ الواحدة، وأنفقتْ ٥٣ ريالًا، فما عددُ الهدايا التي اشترتْها من كلِّ نوع؟', [['عددُ الخواتم', [gifts[0][0]]], ['عددُ الدمى', [gifts[0][1]]]], { p: 162, sol: [`${A(gifts[0][0])} × ٦ + ${A(gifts[0][1])} × ٧ = ${A(6 * gifts[0][0] + 7 * gifts[0][1])} ✓ ومجموعُ الهدايا ٨`] }),
      fldN(6, 'قياس: إذا كان طولُ المستطيلِ المرسومِ (ل) أطولَ من عرضِه (ض)، فاكتبْ قائمةَ الاحتمالاتِ الممكنةِ لبعدَي المستطيلِ بالأعدادِ الصحيحة، علمًا بأنّ مساحتَه تساوي ٣٦ وحدةً مربّعة. وعيّنْ بُعدَي المستطيلِ الذي له أكبرُ محيط.', [['عددُ الاحتمالات', [dims36.length]], ['الطولُ ل لأكبرِ محيط', [36]], ['العرضُ ض لأكبرِ محيط', [1]], ['أكبرُ محيط', [74]]], { p: 162, sol: ['الاحتمالات (ل × ض): ' + dims36.map(([l, w]) => `${A(l)} × ${A(w)}`).join('، ') + ' (٦ × ٦ مربّعٌ لا يُحقّقُ ل > ض)', 'المحيطات: ' + dims36.map(([l, w]) => A(2 * (l + w))).join('، ') + ' ⟵ الأكبرُ ٧٤ للمستطيلِ ٣٦ × ١'] }),
      O(7, 'أعداد: ثلاثةُ أعدادٍ مجموعُها ٢٣، والعددُ الأكبرُ منها يزيدُ على الأصغرِ بمقدارِ ٩. أوجدِ الأعداد.', 'بالتخمينِ والتحقّقِ (أعدادٌ صحيحةٌ موجبةٌ مرتّبة): (٢، ١٠، ١١) و(٣، ٨، ١٢) و(٤، ٦، ١٣): في كلٍّ منها المجموعُ ٢٣ والفرقُ بين الأكبرِ والأصغرِ ٩. (إثراء: للمسألةِ أكثرُ من حلّ؛ يكفي حلٌّ واحدٌ صحيح.)', { p: 162 }),
      num(8, 'صحيفة: تبيّنُ القائمةُ المجاورةُ عددَ أحرفِ أوّلِ ٢٠ كلمةً في مقالةٍ مكتوبةٍ في إحدى الصحفِ اليوميّة. فأيُّ عددِ الأحرفِ أكثرُ تكرارًا؟' + fig(162, [525, 1010, 665, 1150], 'جدول أعداد الأحرف: ٤ ٧ ٥ ٣ / ٤ ٦ ٧ ٤ / ٦ ٣ ٥ ٥ / ٥ ٥ ٤ ٨ / ٧ ٧ ٥ ٦', 220), 5, { p: 162, sol: ['التكرارات: ٣ ← مرّتان، ٤ ← ٤ مرّات، ٥ ← ٦ مرّات، ٦ ← ٣ مرّات، ٧ ← ٤ مرّات، ٨ ← مرّة', 'الأكثرُ تكرارًا هو العددُ ٥ (٦ مرّات).'] }),
      O(9, 'أقراصٌ مرنة: يريدُ سعدٌ وضعَ ٢٠ قرصًا مرنًا في صندوقٍ واحد. اكتبْ احتمالين لأبعادِ الصندوقِ الذي يتّسعُ لهذه الأقراصِ بلا فراغات.' + fig(162, [100, 118, 264, 278], 'علبة قرص مرن أبعادها ١ و٤ و٥ بوصات', 200), 'حجمُ العلبةِ الواحدةِ ١ × ٤ × ٥ = ٢٠ بوصةً مكعّبة، فحجمُ ٢٠ علبةً ٤٠٠ بوصةٍ مكعّبة. احتمالان: ٢٠ × ٤ × ٥ (تُرصَفُ العلبُ فوقَ بعضِها)، و١٠ × ٨ × ٥ (صفّان متجاوران)، وكلاهما حجمُه ٤٠٠. (تختلفُ الإجابات.)', { p: 162 }),
      O(10, 'مجموعُ أعمارِ ثلاثةِ أشخاصٍ ١٠٨ سنوات، إذا كان عمرُ أكبرِهم يزيدُ ٨ سنواتٍ على عمرِ الأصغر، فما أعمارُ هؤلاءِ الأشخاص؟', 'بالتخمينِ والتحقّق: ٣٢ و٣٦ و٤٠ (المجموعُ ١٠٨ والفرقُ بين الأكبرِ والأصغر ٨ ✓). (إثراء: توجدُ حلولٌ أخرى مثل ٣٠ و٣٨ و٤٠؛ يكفي حلٌّ صحيح.)', { p: 162 }),
      num(11, 'تحليلُ جداول: شاركَ ١١٥ طالبًا في إحدى المدارسِ في دوراتٍ تدريبيّةٍ مهنيّة؛ حيثُ شاركَ ٧٠ طالبًا في دورةِ تمريض، و٣٧ طالبًا في دورةِ مهاراتِ التفكير، و٦٣ طالبًا في دورةِ الإلكترونيّات، وشاركَ بعضُهم في أكثرَ من دورة، كما في الجدول: (جميعُ الدورات ١٥، التمريضُ والتفكير ٢٠، الإلكترونيّاتُ والتمريض ٣٠، التفكيرُ فقط ١٢). فما عددُ الطلابِ الذين شاركوا في دورةِ الإلكترونيّاتِ فقط؟', 28, { unit: 'طالبًا', p: 162, sol: ['الإلكترونيّات ∩ التمريض فقط = ٣٠ − ١٥ = ١٥ ، التمريض ∩ التفكير فقط = ٢٠ − ١٥ = ٥', 'التفكير ∩ الإلكترونيّات فقط = ٣٧ − ١٢ − ٥ − ١٥ = ٥', 'الإلكترونيّات فقط = ٦٣ − ١٥ − ٥ − ١٥ = ٢٨ طالبًا.'] }),
      num(12, 'تحليلُ جداول (المعطياتُ نفسُها): ما عددُ الطلابِ الذين لم يشاركوا في دورةِ التمريض؟', 45, { unit: 'طالبًا', p: 162, sol: ['١١٥ − ٧٠ = ٤٥ طالبًا.'] }),
      fnq(13, `الحسُّ العدديّ: أوجدْ ناتجَ ضربِ ما يأتي: ${X('(١ − {١/٢})')} ، ${X('(١ − {١/٣})')} ، ${X('(١ − {١/٤})')} ، … ، ${X('(١ − {١/٤٨})')} ، ${X('(١ − {١/٤٩})')} ، ${X('(١ − {١/٥٠})')}`, ratJudge([prodFrac()[0] / prodFrac()[1]], { round: 4 }), `${A(prodFrac()[0])}/${A(prodFrac()[1])}`, { kp: 'frac', p: 162, sol: ['كلُّ عاملٍ يساوي: ½ ، ⅔ ، ¾ ، … ، ⁴⁷⁄₄₈ ، ⁴⁸⁄₄₉ ، ⁴⁹⁄₅₀', 'عندَ الضربِ يُختصرُ كلُّ بسطٍ مع المقامِ السابقِ له فيبقى البسطُ ١ والمقامُ ٥٠.', 'الناتجُ = ١/٥٠ = ٠٫٠٢'] })]]],
  gens: [] };

/* ═════════ أدواتُ المتباينات (حلٌّ وحُكمٌ وتمثيلٌ على خطِّ الأعداد) ═════════ */
const FLIP = { '<': '>', '>': '<', '≤': '≥', '≥': '≤' };
const normIq = s => nrm(String(s || '')).replace(/=</g, '≤').replace(/<=/g, '≤').replace(/=>/g, '≥').replace(/>=/g, '≥').replace(/[≦⩽]/g, '≤').replace(/[≧⩾]/g, '≥');
const labN = v => (v < 0 ? '−' : '') + A(Math.abs(r6(v)));
const fracBig = c => { for (let d = 1; d <= 100; d++) { const n = Math.round(c * d); if (Math.abs(c - n / d) < 2e-6) return [n, d]; } return null; };
const showV = v => { if (Math.abs(v * 1000 - Math.round(v * 1000)) < 1e-6) return labN(v); const f = fracBig(v); return f ? `${v < 0 ? '−' : ''}${A(Math.abs(f[0]))}/${A(f[1])}` : labN(v); };
export function solveIq(src) {
  const s = normIq(src), m = s.match(/(≤|≥|<|>)/); if (!m) throw new Error('لا رمز متباينة: ' + src);
  const op = m[1], i = s.indexOf(op), D = eqPoly(s.slice(0, i) + '=' + s.slice(i + 1)), v = varOnly(D);
  if (v.length !== 1) throw new Error('متغيّرٌ واحد: ' + src);
  const a = D.get(v[0] + '1') || 0, b = D.get('') || 0; if (!a) throw new Error('لا حلَّ وحيد: ' + src);
  return { v: v[0], op: a < 0 ? FLIP[op] : op, val: r6(-b / a) };
}
const iqText = (v, op, val) => `${dv(v)} ${op} ${showV(val)}`;
/* قراءةُ ما يكتبُه الطالبُ: «س < ٢٣» أو «٢٣ > س» ويجبُ أن يكونَ المتغيّرُ وحدَه في طرف */
export function readIq(raw) {
  const s = normIq(raw).replace(/\s+/g, ''), m = s.match(/(≤|≥|<|>)/); if (!m) return null;
  const op = m[1], i = s.indexOf(op), L = s.slice(0, i), R = s.slice(i + 1); if (!L || !R) return null;
  const isVar = t => /^[ء-ي]+$/.test(t) || /^[a-z]$/i.test(t);
  if (isVar(L) && !isVar(R)) { const val = parseRat(R); return isNaN(val) ? null : { v: L, op, val }; }
  if (isVar(R) && !isVar(L)) { const val = parseRat(L); return isNaN(val) ? null : { v: R, op: FLIP[op], val }; }
  return null;
}
const sameIq = (a, e, anyVar) => a && (anyVar || a.v === e.v) && a.op === e.op && Math.abs(a.val - e.val) < 1e-5;
const iqJudge = (e, anyVar) => raw => { const a = readIq(raw); if (!String(raw || '').trim()) return { empty: true, msg: 'اكتبِ المتباينةَ (المتغيّرُ في طرفٍ وحدَه).' }; if (!a) return { empty: true, msg: 'اكتبِ الحلَّ بالصورة: س < ٢٣ (المتغيّرُ ثمّ الرمزُ ثمّ العدد).' }; return sameIq(a, e, anyVar) ? { ok: true } : { ok: false, msg: 'راجعْ خطواتِ الحلّ، وانتبهْ: إذا ضربتَ الطرفين أو قسمتَهما على عددٍ سالبٍ فاعكسْ إشارةَ المتباينة.' }; };
const IQK = ['<', '>', '≤', '≥'];
/* خطُّ الأعدادِ كـ SVG */
export function nlSvg(op, val, o = {}) {
  const open = op === '<' || op === '>', right = op === '>' || op === '≥', mag = Math.max(1, Math.abs(val));
  const step = o.step || (mag > 40 ? 10 : mag > 16 ? 5 : mag > 8 ? 2 : 1), c = Math.round(val / step) * step, lo = c - 3 * step, hi = c + 3 * step, W = o.w || 280, pad = 18, H = 52, y = 22;
  const X_ = t => pad + (t - lo) / (hi - lo) * (W - 2 * pad), xv = X_(val); let s = `<svg viewBox="0 0 ${W} ${H}" width="${W}" style="max-width:100%;height:auto;direction:ltr" role="img" aria-label="خطُّ أعدادٍ يمثّلُ المتباينةَ ${iqText(o.v || 'س', op, val)}"><line x1="6" y1="${y}" x2="${W - 6}" y2="${y}" stroke="#333" stroke-width="1.5"/><polygon points="${W - 6},${y} ${W - 13},${y - 4} ${W - 13},${y + 4}" fill="#333"/><polygon points="6,${y} 13,${y - 4} 13,${y + 4}" fill="#333"/>`;
  for (let t = lo; t <= hi + 1e-9; t += step) s += `<line x1="${X_(t)}" y1="${y - 4}" x2="${X_(t)}" y2="${y + 4}" stroke="#333"/><text x="${X_(t)}" y="${y + 19}" font-size="11" text-anchor="middle" fill="#333">${labN(t)}</text>`;
  const x2 = right ? W - 6 : 6; s += `<line x1="${xv}" y1="${y}" x2="${x2}" y2="${y}" stroke="#2a7ab5" stroke-width="5" stroke-linecap="round"/><polygon points="${x2},${y} ${x2 + (right ? -9 : 9)},${y - 6} ${x2 + (right ? -9 : 9)},${y + 6}" fill="#2a7ab5"/>`;
  s += `<circle cx="${xv}" cy="${y}" r="5.5" fill="${open ? '#fff' : '#2a7ab5'}" stroke="#1d4f78" stroke-width="2"/>`; return s + '</svg>';
}
/* أداةُ خطِّ الأعدادِ التفاعليّة (إثراء) */
function nlTool(el) {
  css9(); let op = '<', val = 3, test = 2;
  const NAMES = { '<': 'أصغرُ من', '>': 'أكبرُ من', '≤': 'أصغرُ من أو يساوي', '≥': 'أكبرُ من أو يساوي' };
  function draw() {
    const holds = { '<': test < val, '>': test > val, '≤': test <= val, '≥': test >= val }[op];
    el.innerHTML = `<div class="t9"><p class="meta">اختر الرمزَ والعددَ فتتغيّرُ المتباينةُ ويتلوّنُ خطُّ الأعداد: الدائرةُ المفتوحةُ تعني أنّ العددَ ليس ضمنَ الحلّ، والمغلقةُ تعني أنّه ضمنَ الحلّ. (أداةٌ تفاعليّة — إثراء)</p>
      <div class="row9">${IQK.map(k => `<button class="b9 ${k === op ? 'on' : ''}" data-op="${k}" aria-label="${NAMES[k]}">${NAMES[k]}</button>`).join('')}</div>
      <div class="row9"><button class="b9" data-v="-1" aria-label="أنقصِ العدد">−</button><b>العدد = ${labN(val)}</b><button class="b9" data-v="1" aria-label="زدِ العدد">+</button></div>
      <div class="eqs"><span class="ax" dir="rtl">${X(`س ${op} ${labN(val)}`)}</span></div>
      <div style="text-align:center">${nlSvg(op, val, { step: 1 })}</div>
      <div class="row9"><span>جرّبْ العددَ:</span><button class="b9" data-t="-1" aria-label="أنقصْ عددَ التجربة">−</button><b>${labN(test)}</b><button class="b9" data-t="1" aria-label="زدْ عددَ التجربة">+</button><span class="msg9" aria-live="polite">${holds ? '✓ العددُ ضمنَ الحلّ' : '✗ العددُ ليس ضمنَ الحلّ'}</span></div></div>`;
    $$('[data-op]', el).forEach(b => b.onclick = () => { op = b.dataset.op; draw(); });
    $$('[data-v]', el).forEach(b => b.onclick = () => { val = Math.max(-5, Math.min(7, val + +b.dataset.v)); draw(); });
    $$('[data-t]', el).forEach(b => b.onclick = () => { test = Math.max(-8, Math.min(10, test + +b.dataset.t)); draw(); });
  }
  draw();
}
const IQH = ['اكتبِ الحلَّ على الصورة: س < ٢٣ — أي المتغيّرُ ثمّ رمزُ المتباينةِ ثمّ العدد. إذا ضربتَ طرفَي المتباينةِ أو قسمتَهما على عددٍ سالبٍ فاعكسْ إشارتَها.'];
const iqKeys = (v) => keysMount([v], IQK);
/* خطواتُ الحلِّ نصًّا */
function iqSteps(src) {
  const e = solveIq(src), s = normIq(src), m = s.match(/(≤|≥|<|>)/), op = m[1], i = s.indexOf(op), D = eqPoly(s.slice(0, i) + '=' + s.slice(i + 1));
  const a = D.get(e.v + '1'), b = D.get('') || 0, out = [X(src)];
  if (b) out.push(`${b > 0 ? 'نطرحُ' : 'نضيفُ'} ${A(Math.abs(b))} ${b > 0 ? 'من' : 'إلى'} الطرفين`);
  if (a !== 1) out.push(a < 0 ? `نقسمُ (أو نضربُ) الطرفين على ${labN(a)} ونعكسُ إشارةَ المتباينةِ لأنّه عددٌ سالب` : `نقسمُ (أو نضربُ) الطرفين على ${showV(a)} (عددٌ موجبٌ فتبقى الإشارةُ كما هي)`);
  out.push(X(iqText(e.v, e.op, e.val)), `<div style="text-align:center">${nlSvg(e.op, e.val, { v: e.v })}</div>`); return out;
}
/* حلُّ متباينةٍ: المدخلُ متباينةٌ بالصورةِ المنطقيّةِ (من اليمين) */
export function iq(tag, src, o = {}) {
  const e = solveIq(src);
  return fnq(tag, (o.t || 'حُلَّ المتباينةَ الآتيةَ، ومثّلِ الحلَّ بيانيًّا (يظهرُ التمثيلُ في الحلِّ النموذجيّ)، ثمّ تحقّقْ من صحّةِ الحلّ:') + ' ' + X(src) + (o.more || ''), iqJudge(e), X(iqText(e.v, e.op, e.val)), { kp: 'expr', mount: iqKeys(e.v), ph: 'س < ٢٣', w: '200px', sol: o.sol || iqSteps(src), p: o.p, skill: o.skill || 'iq', hints: o.hints || IQH, _iq: src, _e: e });
}
/* كتابةُ متباينةٍ من جملة: يُقبلُ كلُّ شكلٍ مكافئ */
export function wq(tag, text, typed, o = {}) {
  const e = solveIq(typed), anyV = o.anyVar !== false;
  return fnq(tag, text, raw => { if (!String(raw || '').trim()) return { empty: true, msg: 'اكتبِ المتباينة.' }; let a; try { a = solveIq(raw); } catch (er) { return { empty: true, msg: 'اكتبِ متباينةً صحيحةَ الصياغة، مثل: ع < ١٨ .' }; } return sameIq(a, e, anyV) ? { ok: true } : { ok: false, msg: 'راجعِ الرمزَ المناسب: «يقلّ عن» ← <، «يزيد على» ← >، «على الأقلّ» ← ≥، «على الأكثر» ← ≤.' }; }, X(typed), { kp: 'expr', mount: iqKeys(e.v), ph: 'ع < ١٨', w: '200px', sol: o.sol || [X(typed)], p: o.p, skill: 'wi', hints: ['حدّدِ المتغيّرَ ثمّ اختَرْ رمزَ المتباينةِ من العبارةِ اللفظيّة.'], _iq: typed, _e: e, _wq: true });
}
const evalSide = (str, v, val) => { const P = parseP(str.replace(new RegExp(v, 'g'), `(${val < 0 ? '−' : ''}${Math.abs(val)})`)); return P.get('') || 0; };
/* صحيحةٌ أم خاطئة عند قيمة */
export function tfq(tag, src, val, o = {}) {
  const s = normIq(src), m = s.match(/(≤|≥|<|>)/), op = m[1], i = s.indexOf(op), L = s.slice(0, i), R = s.slice(i + 1), vn = o.v || varsIn(L + '+' + R)[0];
  let l, r; if (o.ev) [l, r] = o.ev(val); else { l = evalSide(L, vn, val); r = evalSide(R, vn, val); }
  const t = { '<': l < r, '>': l > r, '≤': l <= r, '≥': l >= r }[op], opx = { '<': 'أصغرُ من', '>': 'أكبرُ من', '≤': 'أصغرُ من أو يساوي', '≥': 'أكبرُ من أو يساوي' }[op];
  return ch(tag, (o.t || 'بيّنْ ما إذا كانتِ المتباينةُ الآتيةُ صحيحةً أم خاطئةً عند القيمةِ المعطاة:') + ' ' + X(src) + ' ، ' + X(`${vn} = ${labN(val)}`), TF, t ? 0 : 1, { sol: [`نعوّضُ ${X(`${vn} = ${labN(val)}`)}: الطرفُ الأوّلُ = ${showV(l)} والطرفُ الثاني = ${showV(r)}`, `${showV(l)} ${t ? 'يحقّقُ' : 'لا يحقّقُ'} العلاقةَ (${opx}) ${showV(r)} ⟵ المتباينةُ ${t ? 'صحيحة' : 'خاطئة'}.`], p: o.p, skill: 'tfi', _tf: t });
}
/* اختيارُ التمثيلِ البيانيِّ الصحيح */
export function graphQ(tag, src, o = {}) {
  const e = solveIq(src), cand = [[e.op, e.val], [FLIP[e.op], e.val], [{ '<': '≤', '>': '≥', '≤': '<', '≥': '>' }[e.op], e.val], [{ '<': '≥', '>': '≤', '≤': '>', '≥': '<' }[e.op], e.val]];
  const step = Math.max(1, Math.abs(e.val) > 40 ? 10 : Math.abs(e.val) > 16 ? 5 : Math.abs(e.val) > 8 ? 2 : 1), opts = cand.map(([p, q]) => nlSvg(p, q, { step, w: 240, v: e.v })), order = [0, 1, 2, 3], k = (String(tag).charCodeAt(0) + e.val * 3) % 4, ord = order.slice(k).concat(order.slice(0, k));
  return ch(tag, (o.t || 'مثّلْ بيانيًّا المتباينةَ الآتيةَ على خطِّ الأعداد، باختيارِ التمثيلِ الصحيح:') + ' ' + X(src) + (o.more || ''), ord.map(j => opts[j]), ord.indexOf(0), { sol: [`${X(src)}: ${(e.op === '<' || e.op === '>') ? 'دائرةٌ مفتوحةٌ عند ' + labN(e.val) + ' لأنّ العددَ ليس ضمنَ الحلّ' : 'دائرةٌ مغلقةٌ عند ' + labN(e.val) + ' لأنّ العددَ ضمنَ الحلّ'}، وسهمٌ ${(e.op === '>' || e.op === '≥') ? 'باتجاهِ اليمين (القيمُ الأكبر)' : 'باتجاهِ اليسار (القيمُ الأصغر)'}.`, `<div style="text-align:center">${nlSvg(e.op, e.val, { step, v: e.v })}</div>`], p: o.p, skill: 'gi', _graph: true });
}

/* ═════════ ٩-٦ المتباينات (ص ١٦٣–١٦٦) ═════════ */
const GW = (tag, text, typed, p, o = {}) => wq(tag, text + ' (اكتبْ متباينةً)', typed, { p, ...o });
units['9-6'] = { kind: 'lesson', title: 'المتباينات',
  idea: 'أكتبُ متباينات وأمثّلُها.',
  vocab: [['المتباينة', 'جملةٌ رياضيّةٌ تشتملُ على أحدِ الرمزين: أكبرُ من (>)، أو أصغرُ من (<). وعندَ استعمالِها للمقارنةِ بين متغيّرٍ وعدد، فإنّها تصفُ مدًى من القيم.']],
  readyText: 'خدمةُ البريد: ترغبُ هدى في إرسالِ بطاقاتِ دعوةٍ مربّعةِ الشكلِ بالبريد، على أن تكونَ قياساتُ البطاقةِ ٥ بوصات × ٥ بوصات أو أكبر. وستدفعُ رسومًا لكتلةِ كلِّ بطاقةٍ بحسبِ البيانِ الموضحِ أدناه.' + fig(163, [58, 114, 183, 260], 'جدول خدمات البريد: الكتلة القصوى والسعر', 200),
  ready: [O('١', 'حدّدْ ثلاثَ قياساتٍ للبطاقاتِ يمكنُ لهدى استعمالُها.', 'أيُّ قياساتٍ مربّعةٍ لا تقلُّ عن ٥ × ٥ بوصات، مثل: ٥ × ٥ ، ٨ × ٨ ، ١٢ × ١٢ بوصة.', { p: 163 }),
    num('٢', 'كم ستبلغُ تكلفةُ إرسالِ بطاقةٍ كتلتُها ٨٠ جرامًا؟ (بالريال)', 2.75, { unit: 'ريال', p: 163, sol: ['٨٠ جم أكبرُ من ٦٠ جم وأقلُّ من (أو يساوي) ٩٠ جم ⟵ الكتلةُ القصوى المناسبةُ ٩٠ جم', 'سعرُها ٢٫٧٥ ريال.'] })],
  intro: [
    { h: 'المتباينة', p: 163, html: `<p>تُسمّى الجملةُ الرياضيّةُ التي تشتملُ على أحدِ الرمزين: أكبرُ من ( &gt; )، أو أصغرُ من ( &lt; ) <b>متباينة</b>. وعندَ استعمالِها للمقارنةِ بين متغيّرٍ وعدد، فإنّها تصفُ مدًى من القيم.</p><p>ويُستعملُ الرمزان ≤ و ≥ ليجمعا بين الإشارتين &lt; و &gt; مع إشارةِ المساواة =.</p>` + tbl([['الرموز', 'التعبيرُ اللفظيّ'], ['>', 'أكبرُ من ، أكثرُ من'], ['<', 'أصغرُ من ، أقلُّ من'], ['≥', 'أكبرُ من أو يساوي ، على الأقل'], ['≤', 'أصغرُ من أو يساوي ، على الأكثر']]) + `<p class="meta">ملاحظة: رموزُ المتباينةِ في الكتابةِ العربيّةِ (من اليمين) تظهرُ مقلوبةً عمّا اعتدتَه في الكتابةِ الإنجليزيّة؛ والقاعدةُ: رأسُ السهمِ يشيرُ إلى الطرفِ الأصغر.</p>` },
    { h: 'التحقّقُ من صحّةِ المتباينة وتمثيلُها بيانيًّا', p: 164, html: `<p>المتباينةُ التي تشتملُ على متغيّراتٍ هي جملةٌ مفتوحة، وعندَ كتابةِ عددٍ ما مكانَ المتغيّر، فإنّها تكونُ إمّا صحيحةً وإمّا خاطئة.</p><p>يمكنُ تمثيلُ المتباينةِ على خطِّ الأعداد، ولأنّه يصعبُ إظهارُ جميعِ القيمِ التي تجعلُ المتباينةَ صحيحة، يتمُّ وضعُ دائرةٍ <b>مفتوحةٍ</b> أو <b>مغلقةٍ</b> للدلالةِ على بدايةِ القيم، ثمّ سهمٍ إلى اليمينِ أو اليسارِ لإظهارِ الاتجاه.</p>` },
    { h: '🔍 أداةُ خطِّ الأعداد (إثراء)', p: 164, tool: nlTool }],
  examples: [
    W('مثال ١: كتابةُ متباينةٍ باستعمالِ > أو <', `أمتعة: يجبُ أن تقلَّ كتلةُ الحقيبةِ عن ١٨ كيلو جرامًا. اكتبْ متباينةً لهذه الجملة.`, [S('المتغيّر', 'ليكن و = كتلةُ الحقيبة.'), S('المتباينة', X('و < ١٨'))]),
    W('مثال ٢: كتابةُ متباينةٍ باستعمالِ > أو <', `عمر: يجبُ أن يكونَ عمرُك أكبرَ من ١٢ سنةً حتّى تشاركَ في اللعب.`, [S('المتغيّر', 'ليكن ع = عمرُ الفرد.'), S('المتباينة', X('ع > ١٢'))]),
    cf(GW('أ', 'تحقّقْ (أ) قيادة: يجبُ أن يكونَ عمرُك أكبرَ من ١٨ سنةً حتّى تقودَ السيّارة.', 'ع > ١٨', 163)),
    cf(GW('ب', 'تحقّقْ (ب) رياضة: يجبُ أن يكونَ عمرُ اللاعبِ في فريقِ الناشئين أصغرَ من ١٧ سنة.', 'ع < ١٧', 163)),
    W('مثال ٣: كتابةُ متباينةٍ باستعمالِ ≥ أو ≤', `ألعاب: يجبُ ألّا يقلَّ طولُك عن ١٢٠ سم لتمارسَ هذه اللعبة.`, [S('المتغيّر', 'ليكن ط = طولُ الفرد.'), S('المتباينة', X('ط ≥ ١٢٠'))]),
    W('مثال ٤: كتابةُ متباينةٍ باستعمالِ ≥ أو ≤', `الطعام: يجبُ أن يكونَ عمرُك ١٢ سنةً أو أقلَّ لتطلبَ من قائمةِ الأطفال.`, [S('المتغيّر', 'ليكن س = عمرُ الفرد.'), S('المتباينة', X('س ≤ ١٢'))]),
    cf(GW('جـ', 'تحقّقْ (جـ) الهوية: يجبُ أن يكونَ عمرُك ١٠ سنواتٍ أو أكبرَ حتّى يحقَّ لك إصدارُ الهويّةِ الوطنيّة.', 'ع ≥ ١٠', 163)),
    cf(GW('د', 'تحقّقْ (د) سيّارة: يتسعُ خزّانُ الوقودِ لـ ٦٠ لترًا على الأكثر.', 'ل ≤ ٦٠', 163)),
    W('مثال ٥: التحقّقُ من صحّةِ متباينة', `بيّنْ ما إذا كانتِ المتباينةُ ${X('أ + ٢ > ٨')} صحيحةً أم خاطئةً عند أ = ٥.`, [S('اكتبِ المتباينة', X('أ + ٢ > ٨')), S('عوّضْ عن أ بـ ٥', X('٥ + ٢ > ٨ ؟')), S('بسّطْ', X('٧ > ٨ ؟')), S('الحكم', 'بما أنّ ٧ ليستْ أكبرَ من ٨، فإنّ ٧ > ٨ خاطئة؛ والمتباينةُ خاطئةٌ عند أ = ٥.')]),
    W('مثال ٦: التحقّقُ من صحّةِ متباينة', `بيّنْ ما إذا كانتِ المتباينةُ ${X('٧ − س ≥ ١٠')} صحيحةً أم خاطئةً عند س = −٣.`, [S('اكتبِ المتباينة', X('٧ − س ≥ ١٠')), S('عوّضْ عن س بـ (−٣)', X('٧ − (−٣) ≥ ١٠ ؟')), S('بسّطْ', X('١٠ ≥ ١٠ ؟')), S('الحكم', 'بما أنّ ١٠ > ١٠ خاطئة، و ١٠ = ١٠ صحيحة، فإنّ ١٠ ≥ ١٠ صحيحة؛ والمتباينةُ صحيحةٌ عند س = −٣.')]),
    cf(tfq('هـ', 'ن − ٦ < ١٥', 18, { p: 164, t: 'تحقّقْ (هـ):' })), cf(tfq('و', '−٣ب ≥ ٢٤', 8, { p: 164, t: 'تحقّقْ (و):' })), cf(tfq('ز', '٥ص − ٧ > −٢', 1, { p: 164, t: 'تحقّقْ (ز):' })),
    W('مثال ٧: تمثيلُ المتباينةِ بيانيًّا', `مثّلْ بيانيًّا المتباينةَ ${X('ن > ٣')} على خطِّ الأعداد.`, [S('الخطوة ١', 'ضعْ دائرةً غيرَ مظلّلةٍ (مفتوحة) على العدد ٣، لأنّ ٣ ليس ضمنَ الحلّ.'), S('الخطوة ٢', 'ارسمْ سهمًا باتجاهِ اليمين (القيمِ الأكبرَ من ٣).'), S('التمثيل', `<div style="text-align:center">${nlSvg('>', 3, { step: 1, v: 'ن' })}</div>`)]),
    W('مثال ٨: تمثيلُ المتباينةِ بيانيًّا', `مثّلْ بيانيًّا المتباينةَ ${X('ن ≥ ٣')} على خطِّ الأعداد.`, [S('الخطوة ١', 'ضعْ دائرةً مظلّلةً (مغلقة) على العدد ٣، لأنّ ٣ ضمنَ الحلّ.'), S('الخطوة ٢', 'ارسمْ سهمًا باتجاهِ اليمين.'), S('التمثيل', `<div style="text-align:center">${nlSvg('≥', 3, { step: 1, v: 'ن' })}</div>`)]),
    cf(graphQ('ح', 'س > ٢', { p: 164, t: 'تحقّقْ (ح):' })), cf(graphQ('ط', 'س < ١', { p: 164, t: 'تحقّقْ (ط):' })), cf(graphQ('ي', 'س ≤ ٥', { p: 164, t: 'تحقّقْ (ي):' })), cf(graphQ('ك', 'س ≥ −٤', { p: 164, t: 'تحقّقْ (ك):' }))],
  ex: [
    ['✅ تأكّدْ (ص ١٦٥)', 165, [
      GW(1, 'قيادةُ السيّارات: يجبُ ألّا تتجاوزَ سرعةُ سيّارتِك ١٢٠ كلم/ساعة.', 'ع ≤ ١٢٠', 165), GW(2, 'ألعاب: يعرضُ محلٌّ لعبةً إلكترونيّةً للذين تزيدُ أعمارُهم على ٦ سنوات.', 'ع > ٦', 165),
      tfq(3, 'س − ١١ < ٩', 20, { p: 165 }), tfq(4, '٤٢ ≥ ٦أ', 8, { p: 165 }), tfq(5, '{ن/٣} + ١ ≤ ٦', 15, { p: 165 }),
      graphQ(6, 'ن > ٤', { p: 165 }), graphQ(7, 'ب ≤ ٢', { p: 165 }), graphQ(8, 'س ≥ ٠', { p: 165 }), graphQ(9, 'أ < ٧', { p: 165 })]],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٦٥)', 165, [
      GW(10, 'عطور: لا تزيدُ تكلفةُ بعضِ أنواعِ العطورِ على ٥٠ ريالًا.', 'ك ≤ ٥٠', 165), GW(11, 'تسوّق: يجبُ أن تتجاوزَ مشترياتُك ١٠٠ ريالٍ لتحصلَ على خصم.', 'م > ١٠٠', 165), GW(12, 'تبرّع: يمكنُك التبرّعُ بالدمِ إذا كان خضابُ الدمِ لديك ١٢ وحدةً على الأقل.', 'خ ≥ ١٢', 165),
      tfq(13, '١٢ + أ < ٢٠', 9, { p: 165 }), tfq(14, '١٥ − ك > ٦', 8, { p: 165 }), tfq(15, '−٣ص < ٢١', 8, { p: 165 }), tfq(16, '٣٢ ≤ ٢س', 16, { p: 165 }), tfq(17, '{ن/٤} ≥ ٥', 12, { p: 165 }),
      tfq(18, '{−١٨/س} > ٩', -2, { p: 165, v: 'س', ev: x => [-18 / x, 9] }),
      graphQ(19, 'س > ٦', { p: 165 }), graphQ(20, 'ص < ٨', { p: 165 }), graphQ(21, 'ب ≥ ٧', { p: 165 }), graphQ(22, 'ن ≥ ١', { p: 165 }),
      ch(23, 'اكتشفِ الخطأ: كتبَ كلٌّ من ياسرٍ وعزامٍ متباينةً تعبّرُ عن الجملة: «ساعتانِ على الأقلِّ لحلِّ الواجبات»، فأيُّهما على صواب؟ وضّحْ إجابتَك. (ياسر: ن ≤ ٢ ، عزام: ن ≥ ٢)' + fig(165, [140, 920, 1000, 1075], 'ياسر وعزام وكلٌّ منهما يقول متباينة', 340), ['ياسر', 'عزام'], 1, { p: 165, sol: ['«على الأقلّ» تعني: أكبرُ من أو تساوي ٢، أي ن ≥ ٢ ⟵ عزامٌ على صواب.', 'أمّا ن ≤ ٢ فتعني «على الأكثر ساعتان» وهي خاطئة.'] }),
      ch(24, 'تحدٍّ: إذا كانت س = ٣، فهل المتباينةُ الآتيةُ صائبةٌ أم خاطئة؟ برّرْ إجابتَك. ' + X('١٥ − ٤س + ٩ ≤ {١٠٨/١٢} + س'), TF, 0, { p: 165, sol: ['الطرفُ الأيمن: ١٥ − ٤(٣) + ٩ = ١٢ ، والطرفُ الأيسر: ١٠٨ ÷ ١٢ + ٣ = ٩ + ٣ = ١٢', '١٢ ≤ ١٢ صحيحة ⟵ المتباينةُ صائبة.'] }),
      O(25, 'اكتب: إذا كانت أ > ب ، ب > جـ ، فما العلاقةُ الصحيحةُ بين أ و جـ؟ وضّحْ ذلك، وأعطِ أمثلةً تستخدمُ كلًّا من القيمِ الموجبةِ والسالبةِ لـ أ ، ب ، جـ.', 'أ > جـ (خاصيّةُ التعدّي): لأنّ أ أكبرُ من ب، و ب أكبرُ من جـ. مثال موجب: أ = ٩ ، ب = ٥ ، جـ = ٢ ⟵ ٩ > ٢. مثال سالب: أ = −١ ، ب = −٤ ، جـ = −٨ ⟵ −١ > −٨.', { p: 165 })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٦٦)', 166, [
      ch(26, 'لا يستطيعُ حمزةُ السباحةَ في البركةِ أكثرَ من ٤ ساعاتٍ هذا اليوم، أيُّ التمثيلاتِ البيانيّةِ الآتيةِ تمثّلُ الزمنَ الذي يمكنُ أن يقضيَه حمزةُ في البركة؟' + fig(166, [630, 240, 880, 420], 'أربعة تمثيلات بيانية على خط الأعداد (أ، ب، جـ، د)', 320), ['أ', 'ب', 'جـ', 'د'], 3, { p: 166, sol: ['الزمنُ لا يكونُ سالبًا ولا يزيدُ على ٤ ساعات: ٠ ≤ ز ≤ ٤.', 'التمثيلُ الصحيحُ هو الذي فيه دائرتان مغلقتان عند ٠ وعند ٤ (د).', '(إثراء: لو أُهملَ كونُ الزمنِ موجبًا لكانَ الحلُّ ز ≤ ٤ وهو التمثيلُ (أ).)'] }),
      ch(27, 'أيُّ المتباينات الآتيةِ تعبّرُ عن الجملةِ: «للاشتراكِ يشترطُ ألّا يقلَّ عمرُ العضوِ عن ١٨ سنة»؟', ['أ) ' + X('ع > ١٨'), 'ب) ' + X('ع ≥ ١٨'), 'جـ) ' + X('ع < ١٨'), 'د) ' + X('ع ≤ ١٨')], 1, { p: 166, sol: ['«ألّا يقلَّ عن ١٨» تعني ١٨ أو أكثر ⟵ ع ≥ ١٨.'] })]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٦٦)', 166, [
      num(28, 'عمرة: سافرَ ١٦ صديقًا في رحلةِ عمرةٍ إلى مكّةَ المكرّمة، ثمّ توجّهوا إلى الفندق، فوجدوا به نوعين من الغرف: غرفٌ سعتُها ٣ أَسِرّة، وغرفٌ سعتُها ٥ أَسِرّة، فكم غرفةً بالضبطِ تكفيهم لا يستأجرُونَها؟ (الدرس ٩-٥) (اكتبْ مجموعَ عددِ الغرف)', 4, { unit: 'غرف', p: 166, sol: ['نخمّنُ ونتحقّق: غرفتان من ٣ أَسِرّة (٦) وغرفتان من ٥ (١٠) ⟵ ٦ + ١٠ = ١٦ ✓', 'عددُ الغرفِ = ٢ + ٢ = ٤ غرف.'] }),
      EQS(29, 'سيّارات: يقدّمُ أحدُ معارضِ تأجيرِ السيّاراتِ عرضين للمستأجرين؛ الأوّل: ٦٠ ريالًا يوميًّا، إضافةً إلى ٠٫٢٥ ريالٍ عن كلِّ كيلومترٍ تقطعُه السيّارة، والثاني: ٤٥ ريالًا إضافةً إلى ٠٫٤٠ ريالٍ عن كلِّ كيلومترٍ تقطعُه السيّارة. اكتبْ معادلةً وحلَّها لإيجادِ عندَ كم كيلومترًا ستكونُ التكلفةُ نفسَها بكلا العرضين. (الدرس ٩-٤) (ك = عددُ الكيلومترات)', ['٦٠ + ٠٫٢٥ك = ٤٥ + ٠٫٤٠ك'], { p: 166, unit: 'كم' })]],
    ['🔁 الاستعدادُ للدرسِ اللاحق (ص ١٦٦)', 166, [...[[30, 'ص + ١٥ = ٣١'], [31, 'ن + ٤ = −٧'], [32, 'أ − ٨ = ٢٥'], [33, 'س − ٣ = −١٢']].map(([n, e]) => MQ(n, e, 166, { t: 'مهارةٌ سابقة: حُلَّ كلًّا من المعادلاتِ الآتية:' }))]]],
  gens: ['tfi', 'iqs'] };
G.tfi = L => { const a = rnd(2, 9) * (Math.random() < .3 ? -1 : 1), b = rnd(-9, 12) || 3, v = rnd(-6, 9), c = rnd(-20, 30), op = pick(IQK), v2 = pick(['س', 'ن', 'أ', 'ص', 'ك']); return tfq('', `${a < 0 ? '−' : ''}${a === 1 ? '' : tx(Math.abs(a))}${v2}${b < 0 ? ' − ' : ' + '}${tx(Math.abs(b))} ${op} ${c < 0 ? '−' : ''}${tx(Math.abs(c))}`.replace('٠٠', '٠'), v); }; GN.tfi = 'صحيحةٌ أم خاطئةٌ عند قيمة';
G.iqs = L => { const a = pick([2, 3, 4, 5, 6, 7, 8, 9]) * (Math.random() < .35 ? -1 : 1), v = rnd(-9, 12) || 4, op = pick(IQK), b = rnd(-9, 12) || 5, c = a * v + b, va = pick(['س', 'ن', 'ص', 'م', 'ك']), fr = L > 1 && Math.random() < .25; if (fr) { const d = pick([2, 3, 4, 5]); return iq('', `{${va}/${d}} ${op} ${v < 0 ? '−' : ''}${tx(Math.abs(v))}`); } return iq('', `${a < 0 ? '−' : ''}${tx(Math.abs(a))}${va}${L > 0 ? (b < 0 ? ' − ' : ' + ') + tx(Math.abs(b)) : ''} ${op} ${(L > 0 ? c : a * v) < 0 ? '−' : ''}${tx(Math.abs(L > 0 ? c : a * v))}`); }; GN.iqs = 'حلُّ متباينةٍ بخطوةٍ أو خطوتين';

/* ═════════ ٩-٧ حل المتباينات (ص ١٦٧–١٧٢) ═════════ */
const IT = 'حُلَّ كلَّ متباينةٍ مما يأتي، ومثّلِ الحلَّ بيانيًّا، ثمّ تحقّقْ من صحّةِ الحلّ:';
const IQ7 = (rows, p, t = IT) => rows.map(([n, s]) => iq(n, s, { p, t }));
const stepW = (src, lines) => { const e = solveIq(src); return [...lines.map(([a, b]) => S(a, b)), S('الحلّ', `${X(iqText(e.v, e.op, e.val))}`), S('التمثيلُ البيانيّ', `<div style="text-align:center">${nlSvg(e.op, e.val, { v: e.v })}</div>`)]; };
const chkIq = (src, pts) => 'تحقّقْ: ' + pts.map(([x, t]) => `${X(src.replace(new RegExp(solveIq(src).v, 'g'), `(${x < 0 ? '−' : ''}${A(Math.abs(x))})`))} ⟵ ${t ? 'صحيحة ✓' : 'خاطئة ✗'}`).join(' ، ');
units['9-7'] = { kind: 'lesson', title: 'حل المتباينات',
  idea: 'أحلُّ متباينات باستعمالِ خصائصِ الجمعِ أو الطرحِ أو الضربِ أو القسمة.',
  readyText: 'أوراقٌ نقديّة: وضعَ كلٌّ من أحمدَ وخالدٍ ما في جيوبهما على الطاولة: أحمد: ٥٠ ريالًا (ورقة)، ١٠ ريالات (ورقتان)، ١ ريال (٤ قطع)؛ خالد: ١٠ ريالات (٥ أوراق)، ١ ريال (قطعتان).' + fig(167, [90, 305, 335, 435], 'جدول العملات النقدية لأحمد وخالد', 280),
  ready: [
    O('١', 'اكتبْ متباينةً تقارنُ بين نقودِ أحمد وخالد.', 'مع أحمد ٥٠ + ٢٠ + ٤ = ٧٤ ريالًا، ومع خالد ٥٠ + ٢ = ٥٢ ريالًا ⟵ ٧٤ > ٥٢ (نقودُ أحمدَ أكثر).', { p: 167 }),
    ch('٢', 'إذا حصلَ كلٌّ منهما على ١٠ ريالاتٍ إضافيّة، فهل ستبقى المقارنةُ صحيحة؟ اشرحْ.', ['نعم', 'لا'], 0, { p: 167, sol: ['أحمد: ٧٤ + ١٠ = ٨٤ ، خالد: ٥٢ + ١٠ = ٦٢', '٨٤ > ٦٢ ⟵ تبقى صحيحة (إضافةُ العددِ نفسِه إلى الطرفين لا تغيّرُ المتباينة).'] }),
    ch('٣', 'إذا اشترى كلٌّ منهما بقيمةِ ريالين، فهل ستبقى المقارنةُ صحيحة؟ اشرحْ.', ['نعم', 'لا'], 0, { p: 167, sol: ['٧٤ − ٢ = ٧٢ ، ٥٢ − ٢ = ٥٠ ⟵ ٧٢ > ٥٠ ✓'] }),
    ch('٤', 'إذا تبرّعَ كلٌّ منهما بنصفِ مالِه عبرَ المنصّاتِ الرسميّةِ للتبرّع، فهل ستبقى المقارنةُ صحيحة؟ اشرحْ.', ['نعم', 'لا'], 0, { p: 167, sol: ['٧٤ ÷ ٢ = ٣٧ ، ٥٢ ÷ ٢ = ٢٦ ⟵ ٣٧ > ٢٦ ✓ (القسمةُ على عددٍ موجبٍ لا تغيّرُ المتباينة).'] }),
    ch('٥', 'إذا تضاعفَ ما لديهما ثلاثَ مرّات، فهل ستبقى المقارنةُ صحيحة؟ اشرحْ.', ['نعم', 'لا'], 0, { p: 167, sol: ['٧٤ × ٣ = ٢٢٢ ، ٥٢ × ٣ = ١٥٦ ⟵ ٢٢٢ > ١٥٦ ✓'] })],
  intro: [
    { h: 'خصائصُ المتباينة (الجمعُ والطرح)', p: 167, html: KB('مفهومٌ أساسيّ', 'عندَ جمعِ (أو طرحِ) العددِ نفسِه لطرفَي متباينة، فإنّها تبقى صحيحة. لأيِّ ثلاثةِ أعدادٍ أ ، ب ، جـ: إذا كان أ < ب فإنّ أ + جـ < ب + جـ ، أ − جـ < ب − جـ ؛ وإذا كان أ > ب فإنّ أ + جـ > ب + جـ ، أ − جـ > ب − جـ.<br>أمثلة: ٢ < ٧ ⟵ ٢ + ٥ < ٧ + ٥ ؛ ٣ > −١ ⟵ ٣ − ٤ > −١ − ٤.') + '<p>يُقصدُ بحلِّ المتباينةِ إيجادُ قيمِ المتغيّرِ التي تجعلُ المتباينةَ صحيحة.</p>' },
    { h: 'خصائصُ المتباينة (الضربُ والقسمة)', p: 168, html: KB('عددٌ موجب', 'عندَ ضربِ (أو قسمةِ) طرفَي متباينةٍ في عددٍ <b>موجب</b>، فإنّها تبقى صحيحة. مثال: ٥ < ٨ ⟵ ٤(٥) < ٤(٨) ⟵ ٢٠ < ٣٢ ✓') + KB('عددٌ سالب', 'عندَ ضربِ (أو قسمةِ) طرفَي متباينةٍ في عددٍ <b>سالب</b>، فإنّ إشارةَ المتباينةِ تتغيّرُ (تنعكس) حتّى تبقى صحيحة. مثال: ٣ < ٥ ⟵ (−١)(٣) > (−١)(٥) ⟵ −٣ > −٥ ✓') + '<p>خطأٌ شائع: لا تعكسْ إشارةَ المتباينةِ لمجرّدِ أنّها تشتملُ على عددٍ سالب (مثل ٧س > −٤٢)، بل اعكسْها فقط عندَ ضربِ المتباينةِ أو قسمتِها على عددٍ سالب.</p>' + fig(169, [100, 500, 660, 700], 'الأعداد ٣ و٥ ثم −٣ و−٥ على خط الأعداد بعد الضرب في −١', 440) },
    { h: '🔍 أداةُ خطِّ الأعداد (إثراء)', p: 164, tool: nlTool }],
  examples: [
    W('مثال ١: حلُّ المتباينةِ بالجمعِ أو الطرح', `حُلَّ المتباينةَ ${X('ن − ٨ < ١٥')} ثمّ تحقّقْ من صحّةِ الحلّ.`, [...stepW('ن − ٨ < ١٥', [['اكتبِ المتباينة', X('ن − ٨ < ١٥')], ['أضفْ ٨ للطرفين', X('ن − ٨ + ٨ < ١٥ + ٨')], ['بسّطْ', X('ن < ٢٣')]]), S('التحقّق', 'عوّضْ عن ن في المتباينةِ الأصليّةِ بـ ٢٢ أو أيِّ عددٍ أصغرَ منه: ٢٢ − ٨ = ١٤ < ١٥ ✓')]),
    W('مثال ٢: حلُّ المتباينةِ بالجمعِ أو الطرح', `حُلَّ المتباينةَ ${X('−٤ ≥ ل + ٧')} ثمّ تحقّقْ من صحّةِ الحلّ.`, [...stepW('−٤ ≥ ل + ٧', [['اكتبِ المتباينة', X('−٤ ≥ ل + ٧')], ['اطرحْ ٧ من الطرفين', X('−٤ − ٧ ≥ ل + ٧ − ٧')], ['بسّطْ', X('−١١ ≥ ل')]]), S('التحقّق', 'عوّضْ عن ل في المتباينةِ الأصليّةِ بـ −١١ ثمّ بعددٍ أصغرَ منه: −١١ + ٧ = −٤ ✓ (تحقّقُ ≥ لأنّ −٤ = −٤)، −١٢ + ٧ = −٥ ✓.')]),
    cf(iq('أ', 'ت + ٣ > ١٢', { p: 168, t: 'تحقّقْ (أ):' })), cf(iq('ب', 'ن + {١/٢} ≥ ٤', { p: 168, t: 'تحقّقْ (ب):' })), cf(iq('جـ', 'ص − ١٫٥ < ٢', { p: 168, t: 'تحقّقْ (جـ):' })),
    W('مثال ٣: حلُّ المتباينةِ بالقسمةِ على عددٍ موجب', `حُلَّ المتباينةَ ${X('٧ي > −٤٢')} ومثّلِ الحلَّ بيانيًّا.`, stepW('٧ي > −٤٢', [['اكتبِ المتباينة', X('٧ي > −٤٢')], ['اقسمِ الطرفين على ٧ (عددٌ موجبٌ فلا تتغيّرُ الإشارة)', X('{٧ي/٧} > {−٤٢/٧}')], ['بسّطْ', X('ي > −٦')]])),
    W('مثال ٤: حلُّ المتباينةِ بالضربِ في عددٍ موجب', `حُلَّ المتباينةَ ${X('{١/٣}س ≤ ٨')} ومثّلِ الحلَّ بيانيًّا.`, stepW('{١/٣}س ≤ ٨', [['اكتبِ المتباينة', X('{١/٣}س ≤ ٨')], ['اضربِ الطرفين في ٣', X('٣({١/٣}س) ≤ ٣(٨)')], ['بسّطْ', X('س ≤ ٢٤')]])),
    cf(iq('د', '٣أ ≥ ٤٥', { p: 169, t: 'تحقّقْ (د):' })), cf(iq('هـ', '{ن/٤} < −١٦', { p: 169, t: 'تحقّقْ (هـ):' })), cf(iq('و', '٨١ ≤ ٩ب', { p: 169, t: 'تحقّقْ (و):' })),
    W('مثال ٥: الضربُ أو القسمةُ على عددٍ سالب', `حُلَّ المتباينةَ ${X('{أ/−٢} ≥ ٨')} ومثّلِ الحلَّ بيانيًّا.`, stepW('{أ/−٢} ≥ ٨', [['اكتبِ المتباينة', X('{أ/−٢} ≥ ٨')], ['اضربْ في (−٢) واعكسْ إشارةَ المتباينة', X('−٢({أ/−٢}) ≤ −٢(٨)')], ['بسّطْ', X('أ ≤ −١٦')]])),
    W('مثال ٦: الضربُ أو القسمةُ على عددٍ سالب', `حُلَّ المتباينةَ ${X('−٢٤ > −٦ن')} ومثّلِ الحلَّ بيانيًّا.`, stepW('−٢٤ > −٦ن', [['اكتبِ المتباينة', X('−٢٤ > −٦ن')], ['اقسمْ على (−٦) واعكسْ إشارةَ المتباينة', X('{−٢٤/−٦} < {−٦ن/−٦}')], ['بسّطْ', X('٤ < ن')]])),
    cf(iq('ز', '{جـ/−٧} < −١٤', { p: 170, t: 'تحقّقْ (ز):' })), cf(iq('ح', '−٥د ≥ ٣٠', { p: 170, t: 'تحقّقْ (ح):' })), cf(iq('ط', '−٣ ≤ {و/−٨}', { p: 170, t: 'تحقّقْ (ط):' }))],
  ex: [
    ['✅ تأكّدْ (ص ١٧٠)', 170, IQ7([[1, 'ب + ٥ > ٩'], [2, 'ن + ١٢ ≤ ٤'], [3, 'س − ٤ < ١٠'], [4, '٣س > ١٢'], [5, '{٣/٤} < {٧/٩}ص'], [6, '{هـ/٤} ≥ −٦'], [7, '−٤ص > ٣٢'], [8, '−٥٦ ≤ −٧جـ'], [9, '{هـ/−٢} < −٧']], 170)],
    ['✍️ تدرّبْ وحلَّ المسائل (ص ١٧٠–١٧١)', 170, [
      ...IQ7([[10, 'س + ٥ ≤ ١٨'], [11, 'ن + ١٠ ≥ −٢'], [12, 'هـ + ٠٫٨ ≤ −٠٫٥'], [13, 'أ − ٣ ≤ ٥'], [14, 'ب − ٤٫٨ > −٦'], [15, 'د − {٢/٣} ≤ {١/٢}']], 170),
      ...IQ7([[16, '٥س < ١٥'], [17, '٩ن ≤ ٤٥'], [18, '١٤ك ≥ −٨٤'], [19, '−١٢ > ٣جـ'], [20, '−١٠٠ ≤ ٥٠ب'], [21, '٢ص < −٢٢'], [22, '−٤و ≥ ٢٠'], [23, '−٣ر > ٩'], [24, '−٧٢ < −١٢هـ'], [25, '{ف/−٤} > ٤'], [26, '{م/−٢} < −٧'], [27, '{−١/٢}ك > −١٠']], 171),
      wq(28, 'اكتبْ متباينةً لكلِّ مما يأتي وحُلَّها: أكبرُ من عددٍ ما بخمسةٍ يساوي ١٣ على الأقل. (ن = العدد)', 'ن + ٥ ≥ ١٣', { p: 171, sol: [X('ن + ٥ ≥ ١٣') + ' ⟵ ' + X('ن ≥ ٨')] }),
      wq(29, 'اكتبْ متباينةً وحُلَّها: الفرقُ بين عددٍ ما والعدد ١١ أصغرُ من ٨. (ن = العدد)', 'ن − ١١ < ٨', { p: 171, sol: [X('ن − ١١ < ٨') + ' ⟵ ' + X('ن < ١٩')] }),
      wq(30, 'اكتبْ متباينةً وحُلَّها: ناتجُ قسمةِ عددٍ ما على −٥، وإضافةِ أربعةٍ إليه يساوي ٧ على الأكثر. (ن = العدد)', '{ن/−٥} + ٤ ≤ ٧', { p: 171, sol: [X('{ن/−٥} + ٤ ≤ ٧') + ' ⟵ ' + X('{ن/−٥} ≤ ٣') + ' ⟵ ' + X('ن ≥ −١٥') + ' (عُكستِ الإشارةُ عند الضربِ في −٥)'] }),
      wq(31, 'اكتبْ متباينةً وحُلَّها: ناتجُ قسمةِ عددٍ ما على ٣، وطرحِ اثنين منه يساوي −١٢ على الأقل. (ن = العدد)', '{ن/٣} − ٢ ≥ −١٢', { p: 171, sol: [X('{ن/٣} − ٢ ≥ −١٢') + ' ⟵ ' + X('{ن/٣} ≥ −١٠') + ' ⟵ ' + X('ن ≥ −٣٠')] }),
      fld(32, 'كرةُ سلة: يبلغُ عمادٌ من العمرِ ١٥ سنة، ويفكّرُ في الانضمامِ إلى فريقِ كرةِ السلّةِ الممتاز (عمرُ أعضائه ٢٣ سنةً فما فوق؛ الناشئين: ١٢–١٦، الشباب: ١٧–٢٢). اكتبْ متباينةً وحُلَّها لتحديدِ بعدَ كم سنةٍ يمكنُه الانضمامُ إلى الفريق. (س = عددُ السنوات)' + fig(171, [90, 520, 230, 715], 'بطاقة فريق كرة السلة: الناشئين ١٢–١٦، الشباب ١٧–٢٢، الممتاز ٢٣ فما فوق', 220), [['المتباينة (مثلًا ١٥ + س ≥ ٢٣)', 0, 'fn', { kp: 'expr', w: '220px', show: X('١٥ + س ≥ ٢٣'), fn: raw => { let a; try { a = solveIq(raw); } catch (e) { return { empty: true, msg: 'اكتبِ متباينة.' }; } return a.op === '≥' && Math.abs(a.val - 8) < 1e-6 ? { ok: true } : { ok: false, msg: 'عمرُه بعدَ س سنةٍ ١٥ + س ويجبُ ألّا يقلَّ عن ٢٣.' }; } }], ['عددُ السنوات (على الأقل)', 8]], { p: 171, sol: [X('١٥ + س ≥ ٢٣') + ' ⟵ ' + X('س ≥ ٨'), 'يمكنُه الانضمامُ بعدَ ٨ سنواتٍ على الأقل.'], mount: iqKeys('س') }),
      fld(33, 'عمل: يتقاضى سالمٌ ٦٢٫٥ ريالًا عن كلِّ ساعةِ عمل، ويرغبُ في ادّخارِ مبلغٍ يكفي لشراءِ طاولةٍ ثمنُها ٥٠٠ ريال. اكتبْ متباينةً وحُلَّها لإيجادِ عددِ الساعاتِ التي يجبُ أن يعملَها حتّى يتمكّنَ من شراءِ الطاولة. (س = عددُ الساعات)', [['المتباينة (مثلًا ٦٢٫٥س ≥ ٥٠٠)', 0, 'fn', { kp: 'expr', w: '220px', show: X('٦٢٫٥س ≥ ٥٠٠'), fn: raw => { let a; try { a = solveIq(raw); } catch (e) { return { empty: true, msg: 'اكتبِ متباينة.' }; } return a.op === '≥' && Math.abs(a.val - 8) < 1e-6 ? { ok: true } : { ok: false, msg: 'يجبُ أن يكونَ ما يجمعُه ٦٢٫٥ × س ريالًا ٥٠٠ ريالٍ على الأقل.' }; } }], ['عددُ الساعات (على الأقل)', 8]], { p: 171, sol: [X('٦٢٫٥س ≥ ٥٠٠') + ' ⟵ ' + X('س ≥ ٨'), 'يجبُ أن يعملَ ٨ ساعاتٍ على الأقل.'], mount: iqKeys('س') }),
      ch(34, 'تحدٍّ: بيّنْ ما إذا كانتِ المعادلةُ ص − ص = ٠ لها حلٌّ واحد، أو أكثر، أو ليس لها حلّ.', ['حلٌّ واحدٌ فقط', 'أكثرُ من حلّ', 'لا حلَّ لها'], 1, { p: 171, sol: ['ص − ص = ٠ دائمًا لأيِّ عدد ص ⟵ لها عددٌ لا نهائيٌّ من الحلول (كلُّ الأعداد).'] }),
      ch(35, 'تحدٍّ: بيّنْ ما إذا كانتِ المعادلةُ س + ٤ = ٩ لها حلٌّ واحد، أو أكثر، أو ليس لها حلّ.', ['حلٌّ واحدٌ فقط', 'أكثرُ من حلّ', 'لا حلَّ لها'], 0, { p: 171, sol: ['س = ٥ هو الحلُّ الوحيد.'] }),
      ch(36, 'تحدٍّ: بيّنْ ما إذا كانتِ المتباينةُ س + ٤ > ٩ لها حلٌّ واحد، أو أكثر، أو ليس لها حلّ.', ['حلٌّ واحدٌ فقط', 'أكثرُ من حلّ', 'لا حلَّ لها'], 1, { p: 171, sol: ['س > ٥: كلُّ عددٍ أكبرَ من ٥ هو حلّ ⟵ عددٌ لا نهائيٌّ من الحلول.'] }),
      ch(37, 'تحدٍّ: بيّنْ ما إذا كانتِ المتباينةُ ص + ١ < ص لها حلٌّ واحد، أو أكثر، أو ليس لها حلّ.', ['حلٌّ واحدٌ فقط', 'أكثرُ من حلّ', 'لا حلَّ لها'], 2, { p: 171, sol: ['بطرحِ ص من الطرفين نحصلُ على ١ < ٠ وهي خاطئةٌ دائمًا ⟵ لا حلَّ لها.'] }),
      O(38, 'مسألةٌ مفتوحة: اكتبْ متباينتين مختلفتين، على أن يكونَ حلُّ كلٍّ منهما س > ٩، بحيثُ تُحلُّ إحداهما باستعمالِ خصائصِ الجمع، وتُحلُّ الأخرى باستعمالِ خصائصِ الطرح.', 'مثال: س − ٣ > ٦ (تُحلُّ بالجمع: نضيفُ ٣ للطرفين فيكونُ س > ٩)، و س + ٤ > ١٣ (تُحلُّ بالطرح: نطرحُ ٤ من الطرفين فيكونُ س > ٩). (تختلفُ الإجابات.)', { p: 171 }),
      ch(39, 'اكتشفِ الخطأ: حلَّ كلٌّ من أسماءَ وسمية المتباينةَ ٧س ≥ −٤٩ ، فأيُّهما على صواب؟ اشرحْ. (أسماء: س ≤ −٧ ، سمية: س ≥ −٧)' + fig(171, [255, 980, 480, 1110], 'حل أسماء وحل سمية للمتباينة ٧س ≥ −٤٩', 260), ['أسماء', 'سمية'], 1, { p: 171, sol: ['القسمةُ هنا على ٧ وهو عددٌ موجب، فلا تنعكسُ إشارةُ المتباينة: س ≥ −٧.', 'أسماءُ عكستْ الإشارةَ لمجرّدِ وجودِ العددِ السالب (−٤٩) وهذا خطأ؛ فسميّةُ على صواب.'] }),
      O(40, 'اكتبْ مسألةً لفظيّةً يكونُ حلُّها: ص > ٢٠٠.', 'مثال: «يجبُ أن يزيدَ عددُ الصفحاتِ في الكتابِ (ص) على ٢٠٠ صفحةٍ ليُصنَّفَ كتابًا كبيرًا.» (تختلفُ الإجابات.)', { p: 171 })]],
    ['🎯 تدريبٌ على الاختبار (ص ١٧٢)', 172, [
      wq(41, 'إجابةٌ قصيرة: مع أسامةَ ١٨٠ ريالًا، إذا اشترى قميصًا رياضيًّا بـ ٥٥ ريالًا، فاكتبْ متباينةً تمثّلُ كم بقيَ مع أسامةَ من النقودِ يمكنُ صرفُها في شراءِ باقي الملابسِ الرياضيّة. (ص = ما يمكنُ صرفُه)', 'ص ≤ ١٢٥', { p: 172, sol: ['المتبقّي = ١٨٠ − ٥٥ = ١٢٥ ريالًا ⟵ ' + X('ص ≤ ١٢٥') + ' (يمكنُ أن يصرفَ ١٢٥ ريالًا أو أقلَّ).'] }),
      ch(42, 'إذا كانت س + ٤ > ٣١ ، فإنّ س يمكنُ أن تكونَ أيًّا من القيمِ الآتية:', ['أ) ٤٥', 'ب) ١٨', 'جـ) ١٧', 'د) ١٦'], 0, { p: 172, sol: [X('س + ٤ > ٣١') + ' ⟵ ' + X('س > ٢٧') + ' ⟵ القيمةُ الوحيدةُ الأكبرُ من ٢٧ هي ٤٥.'] })]],
    ['🔁 مراجعةٌ تراكميّة (ص ١٧٢)', 172, [
      wq(43, 'سرعة: قد تصلُ سرعةُ الفهدِ إلى ١٤٠ كيلومترًا في الساعة. (ع = السرعة) (الدرس ٩-٦)', 'ع ≤ ١٤٠', { p: 172 }), wq(44, 'خبرة: مطلوبٌ موظّفٌ استقبالٍ بخبرةٍ لا تقلُّ عن ثلاثِ سنوات. (خ = سنواتُ الخبرة) (الدرس ٩-٦)', 'خ ≥ ٣', { p: 172 }),
      tfq(45, '١٨ − ن > ٤', 11, { p: 172 }), tfq(46, '١٣ + س < ٢١', 8, { p: 172 }), tfq(47, '٣٤ < ٥ك', 7, { p: 172 }),
      num(48, 'قياس: رُتّبَ ثلاثةُ صناديقَ متشابهةٍ أحدُها فوقَ الآخر، إذا كانتْ أبعادُ كلِّ صندوقٍ منها ١٢ بوصةً × ١٠ بوصاتٍ × ١٣ بوصة، فما حجمُ المجسّمِ الناتج؟ (الدرس ٨-٤)', 4680, { unit: 'بوصة³', p: 172, sol: ['حجمُ الصندوقِ الواحد = ١٢ × ١٠ × ١٣ = ١٥٦٠ بوصةً مكعّبة', '٣ × ١٥٦٠ = ٤٦٨٠ بوصةً مكعّبة.'] }),
      EQS(49, 'تذكّر: إذا كان ثمنُ التذكرةِ للعبِ أيِّ لعبةٍ في مدينةِ ألعابٍ هو ٦ ريالات، و٣ ريالاتٍ للأعضاءِ الذين يدفعون اشتراكًا قدرُه ٣٠ ريالًا شهريًّا، فاكتبْ معادلةً وحُلَّها لإيجادِ كم تذكرةً للأعضاءِ المشتركين يجبُ شراؤها بحيثُ يكونُ ثمنُها مساويًا ثمنَ العددِ نفسِه من التذاكرِ العاديّة. (الدرس ٩-٣) (ن = عددُ التذاكر)', ['٦ن = ٣ن + ٣٠'], { p: 172, unit: 'تذكرة' }),
      wq(50, 'صحّة: اكتبْ متباينةً تمثّلُ الجملة: «تزيدُ عددُ دقّاتِ قلبِك على ١٠٠٠٠٠ مرّةٍ في اليوم». (د = عددُ الدقّات) (الدرس ٩-٦)', 'د > ١٠٠٠٠٠', { p: 172 }),
      EQS(51, 'تأجيرُ سيّارات: يقدّمُ محلٌّ لتأجيرِ السيّاراتِ عرضين لزبائنه: الأوّلُ يتضمّنُ أجرةً يوميّةً مقدارُها ٦٠ ريالًا مضافًا إليها ٠٫٤ ريالٍ عن كلِّ كيلومترٍ تقطعُه السيّارة، والثاني ٤٠ ريالًا مضافًا إليها ٠٫٦ ريالٍ عن كلِّ كيلومتر. اكتبْ معادلةً وحُلَّها لإيجادِ عددِ الكيلومتراتِ التي تتساوى عندها قيمتا العرضين في اليومِ الواحد. (الدرس ٩-٤) (ك = عددُ الكيلومترات)', ['٦٠ + ٠٫٤ك = ٤٠ + ٠٫٦ك'], { p: 172, unit: 'كم' })]]],
  gens: ['iqs'] };

/* ═════════ اختبار الفصل (ص ١٧٣) ═════════ */
const TC = (n, e) => MQ(n, e, 173, { t: 'حُلَّ كلَّ معادلةٍ مما يأتي، ثمّ تحقّقْ من صحّةِ الحلّ:' });
units.t9c = { kind: 'test', title: 'اختبار الفصل', idea: 'اختبارُ الفصلِ التاسعِ كاملًا (من الكتاب، ص ١٧٣).',
  ex: [['📝 اختبارُ الفصل', 173, [
    DQ(1, '−٧(س − ١٠)', { p: 173, t: 'استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ كلِّ مقدارٍ مما يأتي:' }), DQ(2, '٨(٢ص + ٥)', { p: 173, t: 'استعملْ خاصيّةَ التوزيعِ في إعادةِ كتابةِ كلِّ مقدارٍ مما يأتي:' }),
    SQ(3, '٩أ − أ + ١٥ − ١٠أ − ٦', { p: 173, t: 'بسّطْ كلَّ مقدارٍ مما يأتي:' }), SQ(4, '٢س + ١٧س', { p: 173, t: 'بسّطْ كلَّ مقدارٍ مما يأتي:' }),
    ...[[5, '٣ن + ١٨ = ٦'], [6, '{ك/٢} − ١١ = ٥'], [7, '−٢٣ = ٣ب + ٥ + ب'], [8, '٤س − ٦ = ٥س'], [9, '−٣أ − ٢ = ٢أ + ٣'], [10, '−٢ص + ٥ = ص − ١']].map(([n, e]) => TC(n, e)),
    EQS(11, 'تزلّج: يتقاضى مركزٌ للتزلّجِ ٦ ريالاتٍ عن كلِّ مرّةِ دخول، ويبلغُ الاشتراكُ للأعضاءِ ٢٤ ريالًا تُدفعُ مرّةً واحدة، بالإضافةِ إلى ريالين عن كلِّ مرّةِ دخول. اكتبْ معادلةً وحُلَّها لإيجادِ عددِ المرّاتِ التي يمكنُك الدخولُ فيها، على أن تكونَ التكلفةُ متساويةً سواءٌ بصورةٍ فرديّةٍ أو باشتراكٍ عضويّة. (ن = عددُ المرّات)', ['٦ن = ٢٤ + ٢ن'], { p: 173, unit: 'مرّات' }),
    eqQ(12, 'حوّلْ كلَّ جملةٍ مما يأتي إلى معادلة: يزيدُ على مثلَي عددٍ بمقدارِ ثلاثةٍ ويساوي ١٥. (ن = العدد)', '٢ن + ٣ = ١٥', { p: 173, sol: [X('٢ن + ٣ = ١٥')] }),
    eqQ(13, 'حوّلْ إلى معادلة: ناتجُ قسمةِ عددٍ على ٦، وإضافةِ ٣ إليه يساوي ١١. (ن = العدد)', '{ن/٦} + ٣ = ١١', { p: 173, sol: [X('{ن/٦} + ٣ = ١١')] }),
    eqQ(14, 'حوّلْ إلى معادلة: ناتجُ ضربِ عددٍ في ٥، وطرحِ ٧ منه يساوي ١٨. (ن = العدد)', '٥ن − ٧ = ١٨', { p: 173, sol: [X('٥ن − ٧ = ١٨')] }),
    ...[[15, 'س + ٥ = ٤س + ٢٦'], [16, '٣د = ١٨ − ٣د'], [17, '−٢ص + ١٥ = ٤٥ − ٨ص']].map(([n, e]) => TC(n, e)),
    ch(18, 'اختيارٌ من متعدّد: في المتباينةِ ٣س + ٥٠٠٠ ≤ ٨٠٠٠٠ ريال، تشيرُ س إلى أجرةِ أحدِ العاملين، فأيُّ الجملِ الآتيةِ أكثرُ ملاءمةً لوصفِ أجرةِ العامل؟', ['أ) أقلُّ من ٢٥٠٠٠ ريال', 'ب) أكبرُ من ٢٥٠٠٠ ريال', 'جـ) ٢٥٠٠٠ ريال على الأقل', 'د) ٢٥٠٠٠ ريال على الأكثر'], 3, { p: 173, sol: [X('٣س + ٥٠٠٠ ≤ ٨٠٠٠٠') + ' ⟵ ' + X('٣س ≤ ٧٥٠٠٠') + ' ⟵ ' + X('س ≤ ٢٥٠٠٠'), 'أي ٢٥٠٠٠ ريالٍ على الأكثر.'] }),
    wq(19, 'حواسيب: يتّسعُ قرصٌ مدمجٌ إلى ٤٫٧ جيجابايت من البياناتِ على الأكثر. اكتبْ متباينةً ومثّلْها بيانيًّا على خطِّ الأعداد. (ب = كمّيّةُ البيانات)', 'ب ≤ ٤٫٧', { p: 173, sol: [X('ب ≤ ٤٫٧'), `<div style="text-align:center">${nlSvg('≤', 4.7, { step: 1, v: 'ب' })}</div>`] }),
    wq(20, 'ألعاب: يجبُ أن تحصلَ على عددٍ من النقاطِ يزيدُ على ٥٥٤٠٠ نقطةٍ حتّى تحطّمَ الرقمَ السابق. اكتبْ متباينةً ومثّلْها بيانيًّا على خطِّ الأعداد. (ن = عددُ النقاط)', 'ن > ٥٥٤٠٠', { p: 173, sol: [X('ن > ٥٥٤٠٠'), `<div style="text-align:center">${nlSvg('>', 55400, { step: 10000, v: 'ن' })}</div>`] }),
    iq(21, '−٤ > {جـ/٩}', { p: 173 }), iq(22, '−٢هـ + ١٥ > ٤٥', { p: 173 }),
    ch(23, 'اختيارٌ من متعدّد: يبلغُ محيطُ المستطيلِ المرسومِ ٤٤ سنتمترًا (طولا ضلعيه: (س + ٧) سم و ٤س سم)، فما مساحةُ المستطيل؟' + fig(173, [300, 940, 410, 1010], 'مستطيل ضلعاه س+٧ و ٤س سم', 220), ['أ) ٢٢ سم²', 'ب) ١٢٠ سم²', 'جـ) ٣٩٢ سم²', 'د) ٤٤٠ سم²'], 1, { p: 173, sol: [X('٢(س + ٧ + ٤س) = ٤٤') + ' ⟵ ' + X('٥س + ٧ = ٢٢') + ' ⟵ ' + X('س = ٣'), 'الضلعان: ٣ + ٧ = ١٠ سم و ٤ × ٣ = ١٢ سم ⟵ المساحة = ١٠ × ١٢ = ١٢٠ سم².'] })]]] };

/* ═════════ الاختبار التراكمي (٩) (ص ١٧٤–١٧٥) ═════════ */
const polyArea = pts => { let s = 0; for (let i = 0; i < pts.length; i++) { const [x1, y1] = pts[i], [x2, y2] = pts[(i + 1) % pts.length]; s += x1 * y2 - x2 * y1; } return Math.abs(s) / 2; };
const STAIR = [[0, 0], [6, 0], [6, 2], [9, 2], [9, 4], [13, 4], [13, 7], [7, 7], [7, 5], [3, 5], [3, 3], [0, 3]];
units.t9x = { kind: 'test', title: 'الاختبار التراكمي (٩)', idea: 'اختبارٌ تراكميٌّ على الفصل التاسع (من الكتاب، ص ١٧٤–١٧٥). جدولُ الكتابِ للمراجعة: س١←٩-١، س٢←٩-٣، س٣←٩-٣، س٤←٩-٦، س٥←٨-٣، س٦←٨-٣، س٧←٨-٧، س٨←٨-١، س٩←٨-٤، س١٠←٩-١، س١١←٨-٦، س١٢←٩-٢، س١٣←٨-١، س١٤←٩-٦، س١٥←٩-٤.',
  ex: [
    ['القسم ١: اختيارٌ من متعدّد (ص ١٧٤–١٧٥)', 174, [
      ch(1, 'ما الخاصيّةُ المستعملةُ في العبارةِ الآتية؟ ' + X('٥(س − ٢) = ٥س − ١٠'), ['أ) خاصيّةُ التجميعِ على الجمع', 'ب) خاصيّةُ الإبدالِ على الجمع', 'جـ) خاصيّةُ التوزيع', 'د) خاصيّةُ الانعكاس'], 2, { p: 174, sol: ['ضُربَ العددُ ٥ في كلِّ حدٍّ داخلَ القوس ⟵ خاصيّةُ التوزيع.'] }),
      ch(2, 'يعبّئُ مزارعٌ الطماطمَ في صناديق، كتلةُ كلِّ صندوقٍ فارغٍ ٠٫٤ كجم، ومعدّلُ كتلةِ حبّةِ الطماطمِ الواحدةِ ٠٫٢ كجم، وكتلةُ الصندوقِ الكلّيّةِ وهو مملوءٌ بالطماطمِ ١٠ كجم. ما عددُ الحبّاتِ التي يمكنُ وضعُها في الصندوقِ الواحد؟', ['أ) ٥٠', 'ب) ٤٨', 'جـ) ٢٥', 'د) ١٦٫٧'], 1, { p: 174, sol: [X('٠٫٤ + ٠٫٢ن = ١٠') + ' ⟵ ' + X('٠٫٢ن = ٩٫٦') + ' ⟵ ' + X('ن = ٤٨')] }),
      ch(3, 'المعادلةُ التي تمثّلُ الجملة: «أقلُّ من أربعةِ أمثالِ عددٍ ما بمقدارِ ٩ يساوي −١٢» هي:', ['أ) ' + X('٤ن − ٩ = −١٢'), 'ب) ' + X('٩ − ٤ن = −١٢'), 'جـ) ' + X('٤ن − (−١٢) = ٩'), 'د) ' + X('٩ − ٤ن = ٤ن')], 0, { p: 174, sol: ['الأقلُّ من أربعةِ أمثالِ العددِ بمقدارِ ٩ يعني: ٤ن − ٩ ، ويساوي −١٢.'] }),
      ch(4, 'ما المتباينةُ التي يمثّلُها الشكلُ أدناه؟ (خطُّ أعدادٍ دائرتُه مغلقةٌ عند −١ والتظليلُ باتجاهِ اليمين)' + fig(174, [600, 980, 860, 1030], 'خط أعداد دائرة مغلقة عند −١ وتظليل نحو اليمين', 300), ['أ) ' + X('س < −١'), 'ب) ' + X('س ≤ −١'), 'جـ) ' + X('س > −١'), 'د) ' + X('س ≥ −١')], 3, { p: 174, sol: ['الدائرةُ مغلقةٌ (العددُ −١ ضمنَ الحلّ) والتظليلُ نحو اليمين (القيمُ الأكبر) ⟵ س ≥ −١.'] }),
      ch(5, 'ما قيمةُ س الممكنة، إذا كانت مساحةُ شبهِ المنحرفِ في الشكلِ أدناه أقلَّ من ٢٥٦ قدمًا مربّعةً؟ (القاعدتان: ١٦٫٥ قدم و٢٠ قدمًا، والارتفاعُ س قدم)' + fig(174, [130, 300, 500, 440], 'شبه منحرف قاعدتاه ١٦٫٥ و٢٠ قدمًا وارتفاعه س', 300), ['أ) ١٤', 'ب) ١٥', 'جـ) ١٦', 'د) ١٧'], 0, { p: 174, sol: ['المساحةُ = ½ × س × (١٦٫٥ + ٢٠) = ١٨٫٢٥س < ٢٥٦ ⟵ س < ١٤٫٠٣', 'من الخياراتِ لا يحقّقُ ذلك إلا ١٤ (١٨٫٢٥ × ١٤ = ٢٥٥٫٥ < ٢٥٦).'] }),
      ch(6, 'ما حجمُ المنشورِ المجاور؟ (قاعدتُه مثلثٌ قائمُ الزاويةِ ضلعاه ٩ سم و٦ سم، وارتفاعُ المنشورِ ١٥ سم)' + fig(174, [150, 480, 360, 620], 'منشور ثلاثي بأبعاد ١٥ و٦ و٩ سم', 260), ['أ) ٨١٠ سم³', 'ب) ٤٠٥ سم³', 'جـ) ٦٤٨ سم³', 'د) ٣٢٤ سم³'], 1, { p: 174, sol: ['مساحةُ القاعدة = ½ × ٩ × ٦ = ٢٧ سم²', 'الحجمُ = ٢٧ × ١٥ = ٤٠٥ سم³.'] }),
      ch(7, 'يمثّلُ الشكلُ أدناه مخطّطًا لهرمٍ منتظم (قاعدتُه مربّعٌ وأوجهُه مثلثاتٌ متطابقةٌ طولُ ضلعِها ١٠ م)، فما مساحةُ الهرمِ الكلّيّة؟' + fig(174, [270, 690, 500, 830], 'مخطط هرم منتظم: مربع وأربعة مثلثات طول ضلعها ١٠ م', 280), ['أ) ١٢٠ م²', 'ب) ٢٠٠ م²', 'جـ) ٢٧٣ م²', 'د) ٤٣٣ م²'], 2, { p: 174, sol: ['مساحةُ القاعدةِ = ١٠ × ١٠ = ١٠٠ م²', 'ارتفاعُ المثلثِ المتطابقِ الأضلاعِ = √(١٠² − ٥²) ≈ ٨٫٦٦ ⟵ مساحتُه ½ × ١٠ × ٨٫٦٦ ≈ ٤٣٫٣ م²', 'المساحةُ الكلّيّةُ ≈ ١٠٠ + ٤ × ٤٣٫٣ ≈ ٢٧٣ م².'] }),
      ch(8, 'لوحٌ خشبيٌّ مربّعُ الشكلِ طولُ ضلعِه مترانِ، قصَّ نجّارٌ دائرةً منه كما هو مبيَّنٌ في الشكلِ أدناه (أكبرُ دائرةٍ ممكنة). فما مساحةُ الجزءِ المتبقّي؟ (استعملْ ط ≈ ٣٫١٤)' + fig(174, [150, 1040, 300, 1190], 'مربع طول ضلعه ٢ متر بداخله دائرة مماسة لأضلاعه', 200), ['أ) ٨٫٥٦', 'ب) ٠٫٨٦', 'جـ) ٢٫٢٨', 'د) ٣٫١٤'], 1, { p: 174, sol: ['مساحةُ المربّعِ = ٢ × ٢ = ٤ م²', 'نصفُ قطرِ الدائرةِ = ١ م ⟵ مساحتُها ≈ ٣٫١٤ × ١² = ٣٫١٤ م²', '٤ − ٣٫١٤ = ٠٫٨٦ م².'] }),
      ch(9, 'منشورٌ مستطيليٌّ (متوازي مستطيلات) طولُه ٧٫٥ سم، وعرضُه ١٫٤ سم، وحجمُه ٨٦٫٤ سم³، فما ارتفاعُه؟ (قرّبِ الإجابةَ إلى أقربِ جزءٍ من عشرة)' + fig(175, [490, 225, 880, 410], 'الخيارات: أ) ٠٫١ ب) ٨٫٢ جـ) ٩٦٢٫٤ د) ٩٠٧٫٢ (كما في الكتاب)', 380), ['أ', 'ب', 'جـ', 'د'], 1, { p: 175, sol: ['الارتفاعُ = الحجمُ ÷ (الطول × العرض) = ٨٦٫٤ ÷ (٧٫٥ × ١٫٤) = ٨٦٫٤ ÷ ١٠٫٥ ≈ ٨٫٢ سم ⟵ الخيار (ب) ٨٫٢.'] }),
      ch(10, 'أيُّ العباراتِ الآتيةِ تكافئُ ٢أب + ٤أجـ؟', ['أ) ٦أبجـ', 'ب) أب + أجـ', 'جـ) ٢أ(ب + جـ)', 'د) ٢أ(ب + ٢جـ)'], 3, { p: 175, sol: ['باستعمالِ خاصيّةِ التوزيعِ عكسيًّا: ٢أب + ٤أجـ = ٢أ(ب + ٢جـ).'] }),
      ch(11, 'ما مساحةُ المُلصقِ الورقيِّ اللازمِ لتغطيةِ السطحِ الجانبيِّ للأسطوانةِ الموضّحةِ إلى أقربِ سنتمترٍ مربّع؟ (نصفُ قطرِ القاعدة ٢ سم، والارتفاع ٥ سم)' + fig(175, [490, 590, 600, 730], 'أسطوانة نصف قطرها ٢ سم وارتفاعها ٥ سم', 220), ['أ) ٣١ سم²', 'ب) ٦٣ سم²', 'جـ) ٦٢ سم²', 'د) ٧٢ سم²'], 1, { p: 175, sol: ['المساحةُ الجانبيّة = ٢ ط نق ع = ٢ × ط × ٢ × ٥ = ٢٠ ط ≈ ٦٢٫٨ ≈ ٦٣ سم².'] }),
      ch(12, 'حلُّ المعادلةِ: ' + X('−٥س − ٤ = −٣٤') + ' هو:', ['أ) −٧', 'ب) −٦', 'جـ) ٦', 'د) ٧'], 2, { p: 175, sol: eqSteps('−٥س − ٤ = −٣٤') })]],
    ['القسم ٢: الإجابةُ القصيرة (ص ١٧٥)', 175, [
      num(13, 'إذا علمتَ أنّ جميعَ الزوايا في الشكلِ أدناه قوائم، فما مساحتُه بالوحداتِ المربّعة؟' + fig(175, [530, 955, 800, 1115], 'شكل درجي جميع زواياه قوائم وأطوال أضلاعه ٦ ، ٣ ، ٢ ، ٣ ، ٤ ، ٢ ، ٣ ، ٤ ، ٢ ، ٣ ، ٦', 300), polyArea(STAIR), { unit: 'وحدة مربّعة', p: 175, sol: ['نقسمُ الشكلَ إلى شرائحَ أفقيّةٍ مستطيلة (من الأعلى): ٦ × ٢ = ١٢ ، ثمّ ٩ × ١ = ٩ ، ثمّ ٦ × ١ = ٦ ، ثمّ ١٠ × ١ = ١٠ ، ثمّ ٦ × ٢ = ١٢', '١٢ + ٩ + ٦ + ١٠ + ١٢ = ' + A(polyArea(STAIR)) + ' وحدةً مربّعة.'] }),
      fld(14, 'مجموعُ كتلةِ خمسةِ أشخاصٍ هو ٥٠٠ كجم، إذا تساوتْ كتلتا شخصينِ منهم، وكانتْ كتلُ الأشخاصِ الثلاثةِ الآخرينَ هي: ٨٢ كجم، ٩٦ كجم، ١١٠ كجم، فاكتبْ متباينةً وحلَّها لإيجادِ الكتلةِ الممكنةِ لكلٍّ من الشخصين. (ن = كتلةُ كلٍّ من الشخصين؛ ولأنّ المجموعَ معلومٌ بدقّةٍ فاكتبْ علاقتَك بالإشارة =)', [eqF('المعادلة / المتباينة', ['٢ن + ٨٢ + ٩٦ + ١١٠ = ٥٠٠', '٢ن + ٢٨٨ = ٥٠٠']), ['كتلةُ كلٍّ من الشخصين (كجم)', 106]], { p: 175, sol: ['مجموعُ كتلِ الثلاثةِ الآخرين = ٨٢ + ٩٦ + ١١٠ = ٢٨٨ كجم', X('٢ن + ٢٨٨ = ٥٠٠') + ' ⟵ ' + X('٢ن = ٢١٢') + ' ⟵ ' + X('ن = ١٠٦'), 'كتلةُ كلٍّ من الشخصينِ ١٠٦ كجم (إذا قُرئَ الشرطُ على أنّ المجموعَ لا يزيدُ على ٥٠٠ كانتْ ن ≤ ١٠٦).', 'التحقّق: ٢ × ١٠٦ + ٢٨٨ = ٥٠٠ ✓'], unit: 'كجم', mount: keysMount(['ن'], ['=']) })]],
    ['القسم ٣: الإجابةُ المطوّلة (ص ١٧٥)', 175, [
      fld(15, 'يرغبُ كلٌّ من إبراهيمَ ومحمدٍ في المشاركةِ في رحلة، فإذا كان لدى إبراهيمَ ١٠ ريالاتٍ ويدّخرُ ٧ ريالاتٍ أسبوعيًّا، في حينِ أنّ محمدًا يدّخرُ ١٢ ريالًا أسبوعيًّا: (أ) اكتبْ معادلةً لإيجادِ عددِ الأسابيعِ التي يصبحُ عندها لدى كلٍّ منهما المبلغُ نفسُه. (ب) أوجدْ عددَ هذه الأسابيع. (س = عددُ الأسابيع)', [eqF('المعادلة (أ)', ['١٠ + ٧س = ١٢س', '١٢س = ١٠ + ٧س']), ['عددُ الأسابيع (ب)', 2]], { p: 175, sol: [X('١٠ + ٧س = ١٢س') + ' ⟵ ' + X('١٠ = ٥س') + ' ⟵ ' + X('س = ٢'), 'التحقّق: ١٠ + ٧(٢) = ٢٤ و ١٢(٢) = ٢٤ ✓ بعدَ أسبوعين.'], mount: keysMount(['س'], ['=']) })]]] };

export default { units, gens: G, gnames: GN, skills: GN };
