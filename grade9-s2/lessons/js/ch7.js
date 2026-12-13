// الفصل 7 — التحليل والمعادلات التربيعية — الصف الثالث المتوسط (الجزء الثاني)
import { AR, fmt, toW, parseNum, parseList, rnd, pick, shuf, ansInput } from './mathkit.js';
import { R, evalExpr, parseFrac, fr } from './algebra.js';
import { $, $$, star, toast, num, lst, mcq, ch, open, fld, fnq, exq, frq, tbl, txt } from './engine.js';
import { Q, helpCard, plane, stepTbl } from './kit9.js';

/* ═════════ ١) المحرّك الرمزيّ ═════════
   الصيغة: أرقامٌ لاتينيّة، متغيّراتٌ حروفٌ عربيّة مفردة، ^ للأسّ (يقبلُ ^-٢ و^(-٢))، {ب;م} كسرٌ مُكدَّس، ضربٌ ضمنيّ، «/» تقسيمٌ على ما يليه ملاصقًا */
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
const Fr = (n, d = 1) => { if (d < 0) { n = -n; d = -d; } const g = gcd(n, d) || 1; return { n: n / g, d: d / g }; };
const fadd = (a, b) => Fr(a.n * b.d + b.n * a.d, a.d * b.d), fmul = (a, b) => Fr(a.n * b.n, a.d * b.d), fdiv = (a, b) => Fr(a.n * b.d, a.d * b.n);
const mkey = o => Object.keys(o).filter(k => o[k]).sort().map(k => k + ':' + o[k]).join(',');
const mobj = k => { const o = {}; if (k) k.split(',').forEach(s => { const [v, e] = s.split(':'); o[v] = +e; }); return o; };
const P0 = () => new Map();
const pconst = f => { const p = P0(); if (f.n) p.set('', f); return p; };
const pvar = v => { const p = P0(); p.set(v + ':1', Fr(1)); return p; };
function padd(a, b, sg = 1) { const r = new Map(a); b.forEach((c, k) => { const x = r.get(k), y = sg < 0 ? Fr(-c.n, c.d) : c, s = x ? fadd(x, y) : y; if (s.n) r.set(k, s); else r.delete(k); }); return r; }
function pmul(a, b) { const r = P0(); a.forEach((ca, ka) => b.forEach((cb, kb) => { const o = mobj(ka), q = mobj(kb); Object.keys(q).forEach(v => o[v] = (o[v] || 0) + q[v]); const k = mkey(o), c = fmul(ca, cb), x = r.get(k), s = x ? fadd(x, c) : c; if (s.n) r.set(k, s); else r.delete(k); })); return r; }
const isMono = p => p.size === 1;
function pinv(p) { if (!isMono(p)) throw new Error('قسمةٌ على كثيرةِ حدود'); const [[k, c]] = [...p]; const o = mobj(k); Object.keys(o).forEach(v => o[v] = -o[v]); const r = P0(); r.set(mkey(o), Fr(c.d, c.n)); return r; }
function ppow(p, n) { if (n < 0) { if (p.size === 0) throw new Error('0'); return ppow(pinv(p), -n); } let r = pconst(Fr(1)); for (let i = 0; i < n; i++) r = pmul(r, p); return r; }
const peq = (a, b) => { if (a.size !== b.size) return false; for (const [k, c] of a) { const d = b.get(k); if (!d || d.n !== c.n || d.d !== c.d) return false; } return true; };
function parse(src) {
  const s = toW(String(src)).replace(/[−–—]/g, '-').replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/[٫]/g, '.').replace(/[\[]/g, '(').replace(/[\]]/g, ')').replace(/ـ/g, '').replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/g, m => '^' + [...m].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'.indexOf(c)).join(''));
  const T = []; for (let i = 0; i < s.length;) { const c = s[i]; if (/\s/.test(c)) { i++; continue; } if (/[\d.]/.test(c)) { let j = i; while (j < s.length && /[\d.]/.test(s[j])) j++; T.push({ t: 'n', v: s.slice(i, j) }); i = j; } else if (/[ء-ي]/.test(c)) { T.push({ t: 'v', v: c }); i++; } else if ('+-*/^(){};'.includes(c)) { T.push({ t: c }); i++; } else throw new Error('رمزٌ غيرُ معروف'); }
  let i = 0; const pk = () => T[i], nx = () => T[i++];
  const startsAtom = t => t && (t.t === 'n' || t.t === 'v' || t.t === '(' || t.t === '{');
  function expr() { let r = term(); while (pk() && (pk().t === '+' || pk().t === '-')) { const o = nx().t; r = padd(r, term(), o === '-' ? -1 : 1); } return r; }
  function term() { let r = factor(); while (pk() && (pk().t === '*' || pk().t === '/')) { const o = nx().t; const f = factor(); r = o === '*' ? pmul(r, f) : pmul(r, pinv(f)); } return r; }
  function factor() { let r = unary(); while (startsAtom(pk())) r = pmul(r, power()); return r; }
  function unary() { if (pk() && pk().t === '-') { nx(); return padd(P0(), unary(), -1); } if (pk() && pk().t === '+') { nx(); return unary(); } return power(); }
  function power() { let b = atom(); while (pk() && pk().t === '^') { nx(); let sg = 1, par = false; if (pk() && pk().t === '(') { nx(); par = true; } if (pk() && pk().t === '-') { nx(); sg = -1; } const e = nx(); if (!e || e.t !== 'n' || !/^\d+$/.test(e.v)) throw new Error('أسٌّ غيرُ صحيح'); if (par) { if (!pk() || pk().t !== ')') throw new Error('قوس'); nx(); } b = ppow(b, sg * +e.v); } return b; }
  function atom() { const t = nx(); if (!t) throw new Error('عبارةٌ ناقصة'); if (t.t === 'n') { const x = +t.v; if (Number.isInteger(x)) return pconst(Fr(x)); const dec = t.v.split('.')[1].length, d = 10 ** dec; return pconst(Fr(Math.round(x * d), d)); }
    if (t.t === 'v') return pvar(t.v); if (t.t === '(') { const r = expr(); if (!pk() || pk().t !== ')') throw new Error('قوسٌ ناقص'); nx(); return r; }
    if (t.t === '{') { const a = expr(); if (!pk() || pk().t !== ';') throw new Error('كسر'); nx(); const b = expr(); if (!pk() || pk().t !== '}') throw new Error('كسر'); nx(); return pmul(a, pinv(b)); } throw new Error('رمزٌ في غيرِ موضعِه'); }
  const r = expr(); if (i < T.length) throw new Error('بقيّةٌ غيرُ مفهومة'); return r;
}
/* ترتيبُ الحدود: تنازليًّا بالدرجةِ الكليّةِ ثم بالحرف */
const mdeg = k => Object.values(mobj(k)).reduce((a, b) => a + b, 0);
const sortKeys = p => [...p.keys()].sort((a, b) => mdeg(b) - mdeg(a) || (a < b ? -1 : 1));
const sortKeysBy = (p, v) => [...p.keys()].sort((a, b) => (mobj(b)[v] || 0) - (mobj(a)[v] || 0) || mdeg(b) - mdeg(a) || (a < b ? -1 : 1));
const pdeg = p => p.size ? Math.max(...[...p.keys()].map(mdeg)) : -Infinity;
const fstr = f => f.d === 1 ? String(Math.abs(f.n)) : `{${Math.abs(f.n)};${f.d}}`;
function termStr(k, c, first = true) {
  const o = mobj(k), vs = Object.keys(o).sort(), ex = e => e === 1 ? '' : '^' + e;
  const nb = vs.filter(v => o[v] > 0).map(v => v + ex(o[v])).join(''), db = vs.filter(v => o[v] < 0).map(v => v + ex(-o[v])).join('');
  const a = Math.abs(c.n), nu = (a === 1 && nb) ? nb : String(a) + nb, de = (c.d > 1 ? String(c.d) : '') + db;
  return (c.n < 0 ? '-' : first ? '' : '+') + (de ? `{${nu};${de}}` : nu);
}
/** كثيرةُ الحدودِ نصًّا بصيغتِنا (مرتّبةً تنازليًّا) */
function pstr(p, v) { if (!p.size) return '0'; const ks = v ? sortKeysBy(p, v) : sortKeys(p); return ks.map((k, i) => termStr(k, p.get(k), i === 0)).join(''); }
const S = s => pstr(parse(s));            // تبسيطٌ رمزيّ نصّيّ
const eqx = (a, b) => peq(parse(a), parse(b));
/* ═════════ ٢) العرض ═════════ */
const SUPN = n => n < 0 ? `<sup>⁦−${AR(-n)}⁩</sup>` : `<sup>${AR(n)}</sup>`;
const inn = h => h.replace(/^<span class="mx">/, '').replace(/<\/span>$/, '');
function PQ(s) {
  s = String(s).replace(/<=/g, '≤').replace(/>=/g, '≥');
  const OPS = { '+': '+', '-': '−', '−': '−', '*': '×', '×': '×', '·': '×', '/': '÷', '÷': '÷', '=': '=', '<': '<', '>': '>', '≤': '≤', '≥': '≥', '≠': '≠' };
  const re = /\s*(\d+(?:\.\d+)?|[ء-ي]ـ?|[+\-−*×·/÷=<>≤≥≠]|[()\[\]]|\^\(-?\d+\)|\^-?\d+)/gy;
  const segs = []; { let i = 0, buf = ''; while (i < s.length) { if (s[i] === '{') { let d = 1, j = i + 1; while (j < s.length && d) { if (s[j] === '{') d++; else if (s[j] === '}') d--; j++; } const inner = s.slice(i + 1, j - 1); let k = 0, dd = 0, cut = -1; for (; k < inner.length; k++) { if (inner[k] === '{') dd++; else if (inner[k] === '}') dd--; else if (inner[k] === ';' && !dd) { cut = k; break; } } if (buf) { segs.push(['t', buf]); buf = ''; } segs.push(cut < 0 ? ['t', inner] : ['f', inner.slice(0, cut), inner.slice(cut + 1)]); i = j; } else { buf += s[i]; i++; } } if (buf) segs.push(['t', buf]); }
  let h = '', prev = '', m;
  segs.forEach(sg => { if (sg[0] === 'f') { h += `<span class="fr"><b>${inn(PQ(sg[1]))}</b><b>${inn(PQ(sg[2]))}</b></span>`; prev = 'x'; return; }
    re.lastIndex = 0; while ((m = re.exec(sg[1]))) { const t = m[1];
      if (/^\d/.test(t)) h += `<b class="n">${AR(t)}</b>`;
      else if (/^[ء-ي]/.test(t)) h += `<b class="n v">${t[0] === 'ج' ? 'جـ' : t[0] === 'ه' ? 'هـ' : t[0]}</b>`;
      else if (t[0] === '^') h += SUPN(+t.replace(/[^\d-]/g, ''));
      else if (t === '(' || t === ')' || t === '[' || t === ']') h += `<i class="pr">${t === '[' ? '(' : t === ']' ? ')' : t}</i>`;
      else if ((t === '-' || t === '−') && (prev === '' || /^[-−+*×·\/÷=<>≤≥≠(\[]$/.test(prev))) h += '<i class="op neg">−</i>';
      else if (OPS[t]) h += `<i class="op">${OPS[t]}</i>`;
      prev = t; } });
  return `<span class="mx" style="max-width:100%;overflow-x:auto;overflow-y:hidden;vertical-align:middle">${h}</span>`;
}
const AS = s => PQ(S(s));   // العبارةُ المبسّطةُ معروضة
/* ═════════ ٣) فحصُ إجاباتِ الطلاب ═════════ */
const normIn = raw => toW(String(raw || '')).replace(/[−–—]/g, '-').replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/[٫]/g, '.').replace(/،/g, ',').trim();
function splitTerms(raw) { const s = normIn(raw).replace(/\s+/g, ''); const T = []; let cur = '', d = 0; for (let i = 0; i < s.length; i++) { const c = s[i]; if (c === '(' || c === '{') d++; if (c === ')' || c === '}') d--; if ((c === '+' || c === '-') && !d && cur && !/[\^*\/(]$/.test(cur)) { T.push(cur); cur = c === '-' ? '-' : ''; } else cur += c; } if (cur) T.push(cur); return T; }
/** يفحصُ أنّ الإجابةَ مكتوبةٌ في أبسطِ صورة: بلا أقواس، بلا أسسٍ سالبة، كلُّ متغيّرٍ مرّةً واحدةً في الحدّ، وبلا حدودٍ متشابهة */
function simplestForm(raw, want, o = {}) {
  const s = normIn(raw); if (/[()\[\]{}]/.test(s) && !o.paren) return 'القيمةُ صحيحةٌ لكنّ المطلوبَ كتابتُها في أبسطِ صورةٍ <b>بلا أقواس</b>.';
  if (/\^\s*\(?\s*-/.test(s) && !o.negExp) return 'القيمةُ صحيحةٌ لكنّ المطلوبَ أبسطُ صورةٍ بأسسٍ <b>موجبةٍ فقط</b> (انقلْ ما أسُّه سالبٌ إلى الطرفِ الآخرِ من الكسر).';
  const T = splitTerms(s); const w = parse(want);
  for (const t of T) { const vs = (t.match(/[ء-ي]/g) || []); if (new Set(vs).size !== vs.length) return 'القيمةُ صحيحةٌ لكنّ بعضَ المتغيّراتِ تتكرّرُ في الحدِّ الواحد؛ اجمعْ أسسَها لتحصلَ على أبسطِ صورة.'; const nums = t.replace(/\^-?\d+/g, '').match(/\d+(\.\d+)?/g) || []; if (nums.length > 1 && !/\//.test(t)) return 'القيمةُ صحيحةٌ لكنّ العواملَ العدديّةَ لم تُضرَبْ بعدُ في حدٍّ واحد.'; }
  if (T.length !== w.size) return 'القيمةُ صحيحةٌ لكنّ في إجابتِك حدودًا متشابهةً لم تُجمَعْ بعد.';
  if (o.desc) { const v = o.desc, ex = t => { const m = t.match(new RegExp(v + '(?:\\^(\\d+))?')); return m ? (m[1] ? +m[1] : 1) : 0; }; for (let i = 1; i < T.length; i++) if (ex(T[i]) > ex(T[i - 1])) return 'القيمةُ صحيحةٌ لكنّ المطلوبَ كتابتُها <b>بالصورةِ القياسيّة</b>: رتّبِ الحدودَ تنازليًّا بحسبِ أسِّ المتغيّر.'; }
  return null;
}
/** حَكَمٌ لإجابةٍ كثيرةِ حدودٍ مقارنةً بالنصِّ المطلوب */
const judgeP = (want, o = {}) => raw => {
  const s = normIn(raw); if (!s) return { empty: true };
  let p; try { p = parse(s); } catch (e) { return { empty: true, msg: 'تأكّدْ من كتابةِ العبارةِ (استعملْ ^ للأسّ).' }; }
  if (!peq(p, parse(want))) return { ok: false, msg: o.wrong || '' };
  if (o.free) return { ok: true };
  const m = simplestForm(s, want, o); return m ? { ok: false, msg: m } : { ok: true };
};
/** لوحةُ الإدخالِ تضيفُ حروفَ المتغيّراتِ الواردةِ في نصِّ المسألةِ إلى مفاتيحِ العبارات */
if (typeof document !== 'undefined' && !window.__g9ch6kp) { window.__g9ch6kp = 1;
  document.addEventListener('focusin', e => { const t = e.target; if (!t.matches || !t.matches('input.ans[data-kp="expr"]')) return; const pc = t.closest('.pc'); const kx = document.querySelector('#kp .kx'); if (!pc || !kx) return;
    const have = new Set([...kx.querySelectorAll('button')].map(b => b.dataset.k)); const L = new Set(); pc.querySelectorAll('.ptext .v, .ptext .vv').forEach(b => { const c = b.textContent.replace('ـ', ''); if (c && !have.has(c)) L.add(c); }); const extra = pc.dataset.vars ? pc.dataset.vars.split('') : [];
    [...L, ...extra].forEach(c => { if (!have.has(c)) { have.add(c); kx.insertAdjacentHTML('afterbegin', `<button type="button" data-k="${c}">${c}</button>`); } }); });
}

/* ═════════ ٤) بُناةُ المسائلِ (الإجاباتُ تُحسبُ بالمحرّكِ لا باليد) ═════════ */
const EX = (tag, p, text, ws, o = {}) => ({ tag, p, text, ws, ans: { type: 'open', v: '' }, ...o });
const CF = (q, o = {}) => ({ ...q, tag: o.tag || (q.tag ? 'تحقّق ' + q.tag : 'تحقّق من فهمك'), cfu: true, p: o.p });
const rr = (a, b) => rnd(a, b), nz = (a, b) => { let v = 0; while (!v) v = rnd(a, b); return v; };
const sgn = v => v < 0 ? '−' + AR(-v) : AR(v);
/** عبارةٌ ← نصُّ حلٍّ سطريّ: «العبارة = الناتج» */
const EQL = (a, b) => `${PQ(a)} = ${PQ(b)}`;
/** سؤالُ تبسيط: يُحسَبُ الناتجُ آليًّا؛ o.ans يفرضُ نصًّا آخر؛ o.pre بدايةُ السؤال */
function SX(tag, q, o0 = {}) {
  const { ans: ans0, ...o } = o0; const ans = ans0 || S(q); const text = o.text || `${o.pre || 'بسِّطْ'}: ${PQ(o.disp || q)}${o.post || ''}`;
  const P = fnq(tag, text, judgeP(ans, o), PQ(ans), { kp: 'expr', hints: o.hints || ['طبّقْ قوانينَ الأسسِ خطوةً خطوة: القوّةُ على القوّةِ أوّلًا، ثم ضربُ القوى المتشابهةِ بجمعِ أسسِها.'], sol: o.sol || [EQL(q, ans)], ...o });
  P.ans.w = '230px'; P._x = { q: o.disp || q, a: ans }; return P;
}
/** إجابةٌ عباريّةٌ بنصٍّ مخصَّص */
function XA(tag, text, ans, o0 = {}) { const { q: qq, ...o } = o0; o.q = qq; const P = fnq(tag, text, judgeP(ans, o), PQ(ans), { kp: 'expr', sol: o.sol || [PQ(ans)], ...o }); P.ans.w = '230px'; P._x = { q: o.q || null, a: ans }; return P; }
/** قيمةٌ عدديّةٌ لعبارة (تقبلُ كتابتَها عددًا أو عبارةً مثل 2^5) */
function VQ(tag, q, o = {}) {
  const val = o.val !== undefined ? o.val : (() => { const p = parse(q); return p.size ? p.get('').n / p.get('').d : 0; })();
  const text = o.text || `${o.pre || 'أوجدْ قيمةَ'}: ${PQ(o.disp || q)}`;
  const judge = raw => { const s = normIn(raw); if (!s) return { empty: true }; let p; try { p = parse(s); } catch (e) { return { empty: true, msg: 'اكتبِ العددَ (أو الكسرَ مثل ١/٨).' }; } if (p.size > 1 || (p.size === 1 && !p.has(''))) return { empty: true, msg: 'اكتبِ عددًا لا يحتوي متغيّرات.' }; const v = p.size ? p.get('').n / p.get('').d : 0; const ok = Math.abs(v - val) <= 1e-9 * Math.max(1, Math.abs(val)); return { ok, msg: ok || o.free ? '' : '' }; };
  const show = o.show || (Number.isInteger(val) ? AR(val < 0 ? '−' + (-val) : String(val)) : fracShow(val));
  const P = fnq(tag, text, judge, show, { kp: 'frac', hints: o.hints || ['اكتبِ القوّةَ في صورةِ حاصلِ ضربٍ ثم احسبْ، أو طبّقْ قوانينَ الأسس.'], sol: o.sol || [`${PQ(o.disp || q)} = ${show}`], ...o }); P._v = { q, val }; return P;
}
const fracShow = v => { for (let d = 2; d <= 4096; d++) { const n = Math.round(v * d); if (Math.abs(n / d - v) < 1e-12) { const g = gcd(n, d); return (n < 0 ? '−' : '') + `<span class="fr"><b>${AR(Math.abs(n) / g)}</b><b>${AR(d / g)}</b></span>`; } } return fmt(v); };
/** هل العبارةُ وحيدةُ حد؟ تُحسبُ آليًّا من الصورةِ الرمزيّة */
const NEGP = v => v < 0 ? `(${v})` : `${v}`;
/** المخطّطُ الرمزيُّ للمولّدات */
const LET = [['س', 'ص', 'ع'], ['أ', 'ب', 'ج'], ['ك', 'ل', 'م'], ['ن', 'ر', 'ف'], ['د', 'ه', 'و']];
const letters = k => pick(LET).slice(0, k);
const tm = (vs, mx, cm = 9, opt = {}) => { const c = opt.noCoef ? 1 : nz(-cm, cm); let s = c === 1 ? '' : c === -1 ? '-' : String(c); vs.forEach(v => { const e = rr(opt.min ?? 1, mx); s += e === 1 ? v : v + '^' + e; }); return s === '' ? '1' : s === '-' ? '-1' : s; };
const par = s => '(' + s + ')';


/* ═════════ ٥) فحصُ التحليل: يُقارَنُ بالضربِ العكسيّ وبعواملِ الجوابِ النموذجيّ ═════════ */
const gcdN = (...a) => a.reduce((x, y) => gcd(x, y), 0);
/** يقسمُ النصَّ إلى جزءٍ خارجَ الأقواس (pre) ومجموعةِ أقواسٍ بأسسِها */
function splitFac(raw) {
  const s = normIn(raw).replace(/\s+/g, '').replace(/\[/g, '(').replace(/\]/g, ')'); let i = 0, pre = ''; const groups = [];
  while (i < s.length) { const c = s[i];
    if (c === '(') { let d = 1, j = i + 1; while (j < s.length && d) { if (s[j] === '(') d++; else if (s[j] === ')') d--; j++; } if (d) throw new Error('قوس'); const body = s.slice(i + 1, j - 1); let e = 1; if (s[j] === '^') { const m = s.slice(j + 1).match(/^\(?(\d+)\)?/); if (m) { e = +m[1]; j += 1 + m[0].length; } } groups.push({ body, e }); i = j; }
    else { pre += c; i++; } }
  return { pre, groups };
}
function groupKey(body) {
  const p = parse(body); if (p.size <= 1) return { mono: true };
  const co = [...p.values()]; if (co.some(c => c.d !== 1)) return { frac: true };
  const g = gcdN(...co.map(c => Math.abs(c.n))); const ks = [...p.keys()]; const vars = new Set(ks.flatMap(k => Object.keys(mobj(k))));
  let common = false; vars.forEach(v => { if (ks.every(k => (mobj(k)[v] || 0) > 0)) common = true; });
  const sk = sortKeys(p), lead = p.get(sk[0]), sign = lead.n < 0 ? -1 : 1; const q = new Map(); p.forEach((c, k) => q.set(k, Fr(c.n * sign / g, 1)));
  return { key: pstr(q), content: g, common };
}
function analyzeFac(raw) {
  const { pre, groups } = splitFac(raw); const keys = []; let gcfLeft = false;
  const notProduct = /[+\-]/.test(pre.replace(/^-/, '').replace(/\^-/g, '^')) ;
  for (const gr of groups) { const k = groupKey(gr.body); if (k.mono) continue; if (k.frac) { gcfLeft = true; continue; } if (k.content > 1 || k.common) gcfLeft = true; for (let n = 0; n < gr.e; n++) keys.push(k.key); }
  return { keys: keys.sort(), notProduct, gcfLeft, ngroups: groups.length };
}
/** حَكَمُ التحليل: wants = أشكالٌ مقبولةٌ ('PRIME' = أوليّة) */
const judgeFac = (orig, wants, o = {}) => raw => {
  const s = normIn(raw); if (!s) return { empty: true };
  if (/[اأإ]ولي/.test(String(raw))) return wants.includes('PRIME') ? { ok: true } : { ok: false, msg: 'يمكنُ تحليلُ هذه الكثيرةِ؛ ابحثْ عن عاملٍ مشتركٍ أو عن عاملين.' };
  let p; try { p = parse(s); } catch (e) { return { empty: true, msg: 'تأكّدْ من كتابةِ العبارةِ (استعملِ الأقواسَ و ^ للأسّ).' }; }
  if (!peq(p, parse(orig))) return { ok: false, msg: o.wrong || 'عندَ ضربِ العواملِ في إجابتِك لا تحصلُ على الكثيرةِ الأصليّة؛ راجعْ حلَّك.' };
  let a; try { a = analyzeFac(s); } catch (e) { return { empty: true, msg: 'تأكّدْ من الأقواس.' }; }
  if (a.notProduct) return { ok: false, msg: 'هذه الكثيرةُ نفسُها بصورةٍ أخرى؛ المطلوبُ كتابتُها على صورةِ <b>حاصلِ ضربِ عوامل</b>.' };
  if (wants.includes('PRIME') && wants.length === 1) return { ok: false, msg: 'هذه الكثيرةُ أوّليّةٌ ولا تُحلَّل.' };
  if (a.gcfLeft) return { ok: false, msg: 'ما زالَ في أحدِ الأقواسِ عاملٌ مشتركٌ يمكنُ إخراجُه؛ أكملِ التحليلَ.' };
  const forms = wants.filter(w => w !== 'PRIME').map(w => analyzeFac(w).keys.join('|'));
  if (forms.includes(a.keys.join('|'))) return { ok: true };
  return { ok: false, msg: 'ضربُ عواملِك يعطي الكثيرةَ الأصليّة لكنّ التحليلَ لم يكتملْ: يمكنُ تحليلُ أحدِ الأقواسِ أكثر.' };
};
/* ═════════ جداولُ الأجوبةِ المحسوبةِ بـ sympy (تُولَّدُ عندَ البناء) ═════════ */
const FZ = {"f": {"(4ص-5)^2+3(4ص-5)-70": "4(ص-3)(4ص+5)", "-12س^2+س+20": "-(3س-4)(4س+5)", "-16ن^2+200ن": "-8ن(2ن-25)", "-4س^2+5س-12": "PRIME", "-4س^2-15س-14": "-(س+2)(4س+7)", "-5س^2+18س+8": "-(س-4)(5س+2)", "-5ن^2+5ن": "-5ن(ن-1)", "-6س^2+31س-35": "-(2س-7)(3س-5)", "-6س^2-23س-20": "-(2س+5)(3س+4)", "1-ص^4": "-(ص-1)(ص+1)(ص^2+1)", "100ل^2-1": "(10ل-1)(10ل+1)", "10أ^2-50أ-أ+5": "(أ-5)(10أ-1)", "10س^2-20س ص+10ص^2": "10(س-ص)^2", "10س^2-س-3": "(2س+1)(5س-3)", "10ص^2-35ص+30": "5(ص-2)(2ص-3)", "10ك^3-1210ك": "10ك(ك-11)(ك+11)", "12س^2+5س-25": "(3س+5)(4س-5)", "12س^2+69س+45": "3(س+5)(4س+3)", "12ل ك^2+6ل^2 ك+2ل^2 ك^2": "2لك(لك+3ل+6ك)", "12ل^3-3ل": "3ل(2ل-1)(2ل+1)", "12م^3-22م^2-70م": "2م(2م-7)(3م+5)", "14ج^2+2ج": "2ج(7ج+1)", "15س^2+7س-2": "(3س+2)(5س-1)", "15م^3+12م^2-375م-300": "3(م-5)(م+5)(5م+4)", "15و-3ف": "3(5و-ف)", "16أ^2-121ب^2": "(4أ-11ب)(4أ+11ب)", "16ج ه+24ج-2ه-3": "(2ه+3)(8ج-1)", "16س^2+40س+25": "(4س+5)^2", "16س^2-56س+49": "(4س-7)^2", "16ك^3-48ك^2+36ك": "4ك(2ك-3)^2", "16ن-40ص": "8(2ن-5ص)", "18ر^3 ن^2+12ر^2 ن^2-6ر ن^2": "6رن^2(ر+1)(3ر-1)", "20ر^4-45ن^4": "5(2ر^2-3ن^2)(2ر^2+3ن^2)", "21ب-15أ": "3(7ب-5أ)", "21ن ه-3ن-35ه+5": "(7ه-1)(3ن-5)", "24د^2+39د-18": "3(د+2)(8د-3)", "24ن ص-18ن+4ص-3": "(6ن+1)(4ص-3)", "256ن^4-ج^4": "(4ن-ج)(4ن+ج)(16ن^2+ج^2)", "25س^2+60س+36": "(5س+6)^2", "25ن^2-1": "(5ن-1)(5ن+1)", "2أ س+6س ج+ب أ+3ب ج": "(2س+ب)(أ+3ج)", "2أ^2 ب^2-2أ^2-2أ ب^3+2أ ب": "2أ(ب-1)(ب+1)(أ-ب)", "2ب^2+12ب-24": "2(ب^2+6ب-12)", "2ج^2-32د^2": "2(ج-4د)(ج+4د)", "2ج^3+3ج^2-2ج-3": "(ج-1)(ج+1)(2ج+3)", "2د^2 ج+2ف ج+4د^2 ه+4ف ه": "2(د^2+ف)(ج+2ه)", "2د^4-32ف^4": "2(د-2ف)(د+2ف)(د^2+4ف^2)", "2ر^3-ر^2-72ر+36": "(ر-6)(ر+6)(2ر-1)", "2س^2+22س+56": "2(س+4)(س+7)", "2س^2+3س+6": "PRIME", "2س^2+3س-5": "(س-1)(2س+5)", "2س^2-32": "2(س-4)(س+4)", "2س^2-3س-9": "(س-3)(2س+3)", "2س^2-س-28": "(س-4)(2س+7)", "2ص^4-50": "2(ص^2-5)(ص^2+5)", "2ك^2+4ك": "2ك(ك+2)", "2ل^3-162ل": "2ل(ل-9)(ل+9)", "2م^3 ل^2-16م ل^2+8م ل": "2مل(م^2ل-8ل+4)", "2م^3+م^2-50م-25": "(م-5)(م+5)(2م+1)", "2ن و-8و+3ن-12": "(2و+3)(ن-4)", "2ن^2-ن-1": "(ن-1)(2ن+1)", "2ن^3-ن^2-162ن+81": "(ن-9)(ن+9)(2ن-1)", "30ف+50س": "10(3ف+5س)", "3أ س-6ب س+8ب-4أ": "(3س-4)(أ-2ب)", "3أ^2-20": "PRIME", "3ب ج-2ب-10+15ج": "(3ج-2)(ب+5)", "3د ن-21د+35-5ن": "(ن-7)(3د-5)", "3ر^3-192ر": "3ر(ر-8)(ر+8)", "3س ص-9س": "3س(ص-3)", "3س ن^4-27س^3": "-3س(3س-ن^2)(3س+ن^2)", "3س^2+6س+س+2": "(س+2)(3س+1)", "3س^2-11س-20": "(س-5)(3س+4)", "3س^2-8س+15": "PRIME", "3ف-2ف^2-18ف+27": "-(ف+9)(2ف-3)", "3ك^3-24ك^2+48ك": "3ك(ك-4)^2", "3م^4+243": "3(م^4+81)", "3ن ك+15ك-4ن-20": "(ن+5)(3ك-4)", "3ن^3+2ن^2-48ن-32": "(ن-4)(ن+4)(3ن+2)", "3ن^3-7ن^2-3ن+7": "(ن-1)(ن+1)(3ن-7)", "4أ^2 ب^2+2أ^2 ب-10أ ب^2": "2أب(2أب+أ-5ب)", "4أ^2-25": "(2أ-5)(2أ+5)", "4أ^4-ب^4": "(2أ^2-ب^2)(2أ^2+ب^2)", "4ر^2-ر+7": "PRIME", "4س^2+38س+70": "2(س+7)(2س+5)", "4س^2+64": "4(س^2+16)", "4س^2+8س+س+2": "(س+2)(4س+1)", "4س^2+9س-16": "PRIME", "4س^2-13س+10": "(س-2)(4س-5)", "4س^2-5س+7": "PRIME", "4س^2-81": "(2س-9)(2س+9)", "4س^2-81ص^2": "(2س-9ص)(2س+9ص)", "4م^3+9م^2-36م-81": "(م-3)(م+3)(4م+9)", "4ن^3+10ن^2-84ن": "2ن(ن+6)(2ن-7)", "5أ^2-3أ+15": "PRIME", "5ب ر-25ب+2ر-10": "(ر-5)(5ب+2)", "5ب^2-25ب-ب+5": "(ب-5)(5ب-1)", "5ج ف^2+ج^2 ف+15ج ف": "جف(ج+5ف+15)", "5ج^2 ف-15ج^2 ف^2+5ج^2 ف^3": "5ج^2ف(ف^2-3ف+1)", "5س ص-10س": "5س(ص-2)", "5س^2+13س+6": "(س+2)(5س+3)", "5س^2+34س+24": "(س+6)(5س+4)", "5س^2-17س+14": "(س-2)(5س-7)", "5س^2-3س+4": "PRIME", "5ع^2+10ع": "5ع(ع+2)", "5ه+40ج": "5(ه+8ج)", "5ه^3-20ه": "5ه(ه-2)(ه+2)", "64ج^2-ه^2": "(8ج-ه)(8ج+ه)", "6ب ج+12ب ج^2+18ج": "6ج(2بج+ب+3)", "6س^2+22س-8": "2(س+4)(3س-1)", "6س^2+23س+24": "PRIME", "6س^4-96": "6(س-2)(س+2)(س^2+4)", "6ك^2 ه^4-54ك^4": "-6ك^2(3ك-ه^2)(3ك+ه^2)", "6م س-4م+3ر س-2ر": "(3س-2)(2م+ر)", "6ن^4-6": "6(ن-1)(ن+1)(ن^2+1)", "7أ ب+14أ ب^2+21أ^2 ب": "7أب(3أ+2ب+1)", "7ل^2 ن^2+21ل ن^2-ل ن": "لن(7لن+21ن-1)", "7ه^4-7ل^4": "7(ه-ل)(ه+ل)(ه^2+ل^2)", "81-ج^2": "-(ج-9)(ج+9)", "81-س^4": "-(س-3)(س+3)(س^2+9)", "81-و^4": "-(و-3)(و+3)(و^2+9)", "81س^2-90س+25": "(9س-5)^2", "8ج^2-88ج+242": "2(2ج-11)^2", "8ج^3-8ج": "8ج(ج-1)(ج+1)", "8ر^2+12ر": "4ر(2ر+3)", "8س^2+10س-21": "PRIME", "8ص^2-200ع^2": "8(ص-5ع)(ص+5ع)", "9-(ك+3)^2": "-ك(ك+6)", "9س^2-12س+4": "(3س-2)^2", "9س^3-4س": "س(3س-2)(3س+2)", "9ص-4ص^3": "-ص(2ص-3)(2ص+3)", "9ص^2+24ص+16": "(3ص+4)^2", "أ^2+10أ ب-39ب^2": "(أ-3ب)(أ+13ب)", "أ^2+8أ-48": "(أ-4)(أ+12)", "أ^2-4أ-24+6أ": "(أ-4)(أ+6)", "ج-2ج د+8د-4": "-(2د-1)(ج-4)", "ج^2+2ج-3ه^2+4ه": "PRIME", "د^2+11د+24": "(د+3)(د+8)", "ر ف-9ر+9ف-81": "(ف-9)(ر+9)", "ر ن+5ن-ر-5": "(ن-1)(ر+5)", "ر^2-2ر-24": "(ر-6)(ر+4)", "ر^2-9ن^2": "(ر-3ن)(ر+3ن)", "ر^3+6ر^2+11ر+66": "(ر+6)(ر^2+11)", "ر^3-5ر^2-100ر+500": "(ر-10)(ر-5)(ر+10)", "ر^4-ك^4": "(ر-ك)(ر+ك)(ر^2+ك^2)", "س ص-2س-2+ص": "(ص-2)(س+1)", "س ص-7س+7ص-49": "(ص-7)(س+7)", "س^16-81": "(س^4-3)(س^4+3)(س^8+9)", "س^2+14س+24": "(س+2)(س+12)", "س^2+17س+42": "(س+3)(س+14)", "س^2+3س+2": "(س+1)(س+2)", "س^2+3س+6": "PRIME", "س^2+3س-4": "(س-1)(س+4)", "س^2+4س+3": "(س+1)(س+3)", "س^2+4س-21": "(س-3)(س+7)", "س^2+6س+8": "(س+2)(س+4)", "س^2+7س+6": "(س+1)(س+6)", "س^2+8س+12": "(س+2)(س+6)", "س^2-10س+24": "(س-6)(س-4)", "س^2-22س+40": "(س-20)(س-2)", "س^2-25": "(س-5)(س+5)", "س^2-3س-28": "(س-7)(س+4)", "س^2-4": "(س-2)(س+2)", "س^2-4س-21": "(س-7)(س+3)", "س^2-4س-5": "(س-5)(س+1)", "س^2-4ص^2": "(س-2ص)(س+2ص)", "س^2-5س+6": "(س-3)(س-2)", "س^2-5س-24": "(س-8)(س+3)", "س^2-5س-6": "(س-6)(س+1)", "س^2-6س ص+5ص^2": "(س-5ص)(س-ص)", "س^2-7س+12": "(س-4)(س-3)", "س^2-9": "(س-3)(س+3)", "س^2-9س+14": "(س-7)(س-2)", "س^2-س ص-س ص+ص^2": "(س-ص)^2", "س^2-س-4": "PRIME", "س^4+6س^3-36س^2-216س": "س(س-6)(س+6)^2", "ص^2+13ص-48": "(ص-3)(ص+16)", "ص^2-17ص+72": "(ص-9)(ص-8)", "ص^2-7ص-30": "(ص-10)(ص+3)", "ع^2+15ع+36": "(ع+3)(ع+12)", "ف^3+2ف^2-64ف-128": "(ف-8)(ف+2)(ف+8)", "ك^2+11ك ر+18ر^2": "(ك+2ر)(ك+9ر)", "ل ف+12ل+8ف+96": "(ل+8)(ف+12)", "ل^2-121": "(ل-11)(ل+11)", "ل^3 ر^5-ل ر^3": "لر^3(لر-1)(لر+1)", "م^2-15م+50": "(م-10)(م-5)", "م^2-22م+21": "(م-21)(م-1)", "ن م+2ن+8م+16": "(ن+8)(م+2)", "ن^2+10ن+9": "(ن+1)(ن+9)", "ن^2+4ن-21": "(ن-3)(ن+7)", "ن^2-2ن-35": "(ن-7)(ن+5)", "ه ل-2ه+5ل-10": "(ه+5)(ل-2)", "ه^2+15ه+44": "(ه+4)(ه+11)", "ه^3-100ه": "ه(ه-10)(ه+10)", "ه^4-256": "(ه-4)(ه+4)(ه^2+16)", "و^2-11و+28": "(و-7)(و-4)", "و^2-و^4": "-و^2(و-1)(و+1)"}, "g": {"10أ^2-50أ-أ+5": "(أ-5)(10أ-1)", "12ل ك^2+6ل^2 ك+2ل^2 ك^2": "2لك(لك+3ل+6ك)", "14ج^2+2ج": "2ج(7ج+1)", "15و-3ف": "3(5و-ف)", "16ج ه+24ج-2ه-3": "(2ه+3)(8ج-1)", "16ن-40ص": "8(2ن-5ص)", "18ر^3 ن^2+12ر^2 ن^2-6ر ن^2": "6رن^2(3ر^2+2ر-1)", "21ب-15أ": "3(7ب-5أ)", "21ن ه-3ن-35ه+5": "(7ه-1)(3ن-5)", "24ن ص-18ن+4ص-3": "(6ن+1)(4ص-3)", "2أ س+6س ج+ب أ+3ب ج": "(2س+ب)(أ+3ج)", "2د^2 ج+2ف ج+4د^2 ه+4ف ه": "2(د^2ج+2د^2ه+جف+2فه)", "2ك^2+4ك": "2ك(ك+2)", "2م^3 ل^2-16م ل^2+8م ل": "2مل(م^2ل-8ل+4)", "2ن و-8و+3ن-12": "(2و+3)(ن-4)", "30ف+50س": "10(3ف+5س)", "3أ س-6ب س+8ب-4أ": "(3س-4)(أ-2ب)", "3ب ج-2ب-10+15ج": "(3ج-2)(ب+5)", "3د ن-21د+35-5ن": "(ن-7)(3د-5)", "3س ص-9س": "3س(ص-3)", "3س^2+6س+س+2": "(س+2)(3س+1)", "3ف-2ف^2-18ف+27": "-(ف+9)(2ف-3)", "3ن ك+15ك-4ن-20": "(ن+5)(3ك-4)", "4أ^2 ب^2+2أ^2 ب-10أ ب^2": "2أب(2أب+أ-5ب)", "4س^2+8س+س+2": "(س+2)(4س+1)", "5ب ر-25ب+2ر-10": "(ر-5)(5ب+2)", "5ب^2-25ب-ب+5": "(ب-5)(5ب-1)", "5ج ف^2+ج^2 ف+15ج ف": "جف(ج+5ف+15)", "5ج^2 ف-15ج^2 ف^2+5ج^2 ف^3": "5ج^2ف(ف^2-3ف+1)", "5س ص-10س": "5س(ص-2)", "5ع^2+10ع": "5ع(ع+2)", "5ه+40ج": "5(ه+8ج)", "6ب ج+12ب ج^2+18ج": "6ج(2بج+ب+3)", "6م س-4م+3ر س-2ر": "(3س-2)(2م+ر)", "7أ ب+14أ ب^2+21أ^2 ب": "7أب(3أ+2ب+1)", "7ل^2 ن^2+21ل ن^2-ل ن": "لن(7لن+21ن-1)", "8ر^2+12ر": "4ر(2ر+3)", "أ^2-4أ-24+6أ": "(أ-4)(أ+6)", "ج-2ج د+8د-4": "-(2د-1)(ج-4)", "ر ف-9ر+9ف-81": "(ف-9)(ر+9)", "ر ن+5ن-ر-5": "(ن-1)(ر+5)", "س ص-2س-2+ص": "(ص-2)(س+1)", "س ص-7س+7ص-49": "(ص-7)(س+7)", "س^2-س ص-س ص+ص^2": "(س-ص)^2", "ل ف+12ل+8ف+96": "(ل+8)(ف+12)", "ن م+2ن+8م+16": "(ن+8)(م+2)", "ه ل-2ه+5ل-10": "(ه+5)(ل-2)"}, "r": {"(2ص+6)(ص-1)=0": ["-3", "1"], "(4م+2)(3م-9)=0": ["-1/2", "3"], "(7س+3)(2س-6)=0": ["-3/7", "3"], "(8ع+4)(5ع+10)=0": ["-2", "-1/2"], "(أ-10)^2=121": ["-1", "21"], "-2س^2+13س=15": ["3/2", "5"], "-3س^2+26س=16": ["2/3", "8"], "-3س^2+5س=-2": ["-1/3", "2"], "-4س^2+19س=-30": ["-5/4", "6"], "10س^2-20س=0": ["0", "2"], "14س^2+14س=28": ["-2", "1"], "22س-س^2=96": ["6", "16"], "25س^2=100": ["-2", "2"], "2س(س-5)=0": ["0", "5"], "2س^2+9س+9=0": ["-3", "-3/2"], "2س^2-10س=48": ["-3", "8"], "2س^2-13س+20=0": ["5/2", "4"], "2س^2-17س+30=0": ["5/2", "6"], "2س^2-9س-18=0": ["-3/2", "6"], "2ن(3ن+3)=0": ["-1", "0"], "36ل^2=121": ["-11/6", "11/6"], "3ب(9ب-27)=0": ["0", "3"], "3س(س+6)=0": ["-6", "0"], "3س^2-10س+8=0": ["4/3", "2"], "3ك(ك+10)=0": ["-10", "0"], "3ن(ن+2)=0": ["-2", "0"], "4أ^2=أ": ["0", "1/4"], "4س^2+17س+15=0": ["-3", "-5/4"], "4س^2=36": ["-3", "3"], "4س^2=80س-400": ["10"], "4ص^2-{9;16}=0": ["-3/8", "3/8"], "4م^2-24م+36=0": ["3"], "5س^2-60س=-180": ["6"], "64ص^2-48ص+18=9": ["3/8"], "6ب^2-3ب=0": ["0", "1/2"], "6س^2+11س=2": ["-2", "1/6"], "6س^2-48س+90=0": ["3", "5"], "6س^2-5س-6=0": ["-2/3", "3/2"], "81-{1;25}س^2=0": ["-45", "45"], "8ب^2-40ب=0": ["0", "5"], "9-54س=-81س^2": ["1/3"], "9د^2-81=0": ["-3", "3"], "{1;4}ب^2=16": ["-8", "8"], "أ(أ-9)=0": ["0", "9"], "أ^2+10=-7أ": ["-5", "-2"], "أ^2+12أ+36=0": ["-6"], "أ^2+{10;7}أ+{25;49}=0": ["-6433713753386423/9007199254740992"], "أ^2=12أ": ["0", "12"], "ب^2=-3ب": ["-3", "0"], "ج^2+10ج+9=0": ["-9", "-1"], "ج^2=15ج": ["0", "15"], "ر^2=14ر": ["0", "14"], "س^2+12س=-32": ["-8", "-4"], "س^2+24=10س": ["4", "6"], "س^2+3س-18=0": ["-6", "3"], "س^2+8س+16=25": ["-9", "1"], "س^2-10س=-24": ["4", "6"], "س^2-15س+54=0": ["6", "9"], "س^2-2س-24=0": ["-4", "6"], "س^2-3س-18=0": ["-3", "6"], "س^2-4س-21=0": ["-3", "7"], "س^2-4س=21": ["-3", "7"], "س^2-5س=14": ["-2", "7"], "س^2-6س=27": ["-3", "9"], "س^2-7س+12=0": ["3", "4"], "س^2-{3;2}س+{9;16}=0": ["3/4"], "س^2-س-72=0": ["-8", "9"], "س^2=-10س": ["-10", "0"], "ص(ص-14)=0": ["0", "14"], "ص^2+ص=20": ["-5", "4"], "ص^2-{4;3}ص+{4;9}=0": ["6004799503160661/9007199254740992"], "ع^2-3ع=70": ["-7", "10"], "ن^2-120=7ن": ["-8", "15"], "ن^2-3ن+2=0": ["1", "2"], "ن^2-9ن=-18": ["3", "6"], "ه^2+48=16ه": ["4", "12"]}, "ff": {"(2ص+6)(ص-1)=0": "2(ص-1)(ص+3)", "(4م+2)(3م-9)=0": "6(م-3)(2م+1)", "(7س+3)(2س-6)=0": "2(س-3)(7س+3)", "(8ع+4)(5ع+10)=0": "20(ع+2)(2ع+1)", "(أ-10)^2=121": "(أ-21)(أ+1)", "-2س^2+13س=15": "-(س-5)(2س-3)", "-3س^2+26س=16": "-(س-8)(3س-2)", "-3س^2+5س=-2": "-(س-2)(3س+1)", "-4س^2+19س=-30": "-(س-6)(4س+5)", "10س^2-20س=0": "10س(س-2)", "14س^2+14س=28": "14(س-1)(س+2)", "22س-س^2=96": "-(س-16)(س-6)", "25س^2=100": "25(س-2)(س+2)", "2س(س-5)=0": "2س(س-5)", "2س^2+9س+9=0": "(س+3)(2س+3)", "2س^2-10س=48": "2(س-8)(س+3)", "2س^2-13س+20=0": "(س-4)(2س-5)", "2س^2-17س+30=0": "(س-6)(2س-5)", "2س^2-9س-18=0": "(س-6)(2س+3)", "2ن(3ن+3)=0": "6ن(ن+1)", "36ل^2=121": "(6ل-11)(6ل+11)", "3ب(9ب-27)=0": "27ب(ب-3)", "3س(س+6)=0": "3س(س+6)", "3س^2-10س+8=0": "(س-2)(3س-4)", "3ك(ك+10)=0": "3ك(ك+10)", "3ن(ن+2)=0": "3ن(ن+2)", "4أ^2=أ": "أ(4أ-1)", "4س^2+17س+15=0": "(س+3)(4س+5)", "4س^2=36": "4(س-3)(س+3)", "4س^2=80س-400": "4(س-10)^2", "4ص^2-{9;16}=0": "4(ص-{3;8})(ص+{3;8})", "4م^2-24م+36=0": "4(م-3)^2", "5س^2-60س=-180": "5(س-6)^2", "64ص^2-48ص+18=9": "(8ص-3)^2", "6ب^2-3ب=0": "3ب(2ب-1)", "6س^2+11س=2": "(س+2)(6س-1)", "6س^2-48س+90=0": "6(س-5)(س-3)", "6س^2-5س-6=0": "(2س-3)(3س+2)", "81-{1;25}س^2=0": "-81({6405119470038039;288230376151711744}س-1)({6405119470038039;288230376151711744}س+1)", "8ب^2-40ب=0": "8ب(ب-5)", "9-54س=-81س^2": "9(3س-1)^2", "9د^2-81=0": "9(د-3)(د+3)", "{1;4}ب^2=16": "16({1;8}ب-1)({1;8}ب+1)", "أ(أ-9)=0": "أ(أ-9)", "أ^2+10=-7أ": "(أ+2)(أ+5)", "أ^2+12أ+36=0": "(أ+6)^2", "أ^2+{10;7}أ+{25;49}=0": "(أ+{6433713753386423;9007199254740992})^2", "أ^2=12أ": "أ(أ-12)", "ب^2=-3ب": "ب(ب+3)", "ج^2+10ج+9=0": "(ج+1)(ج+9)", "ج^2=15ج": "ج(ج-15)", "ر^2=14ر": "ر(ر-14)", "س^2+12س=-32": "(س+4)(س+8)", "س^2+24=10س": "(س-6)(س-4)", "س^2+3س-18=0": "(س-3)(س+6)", "س^2+8س+16=25": "(س-1)(س+9)", "س^2-10س=-24": "(س-6)(س-4)", "س^2-15س+54=0": "(س-9)(س-6)", "س^2-2س-24=0": "(س-6)(س+4)", "س^2-3س-18=0": "(س-6)(س+3)", "س^2-4س-21=0": "(س-7)(س+3)", "س^2-4س=21": "(س-7)(س+3)", "س^2-5س=14": "(س-7)(س+2)", "س^2-6س=27": "(س-9)(س+3)", "س^2-7س+12=0": "(س-4)(س-3)", "س^2-{3;2}س+{9;16}=0": "(س-{3;4})^2", "س^2-س-72=0": "(س-9)(س+8)", "س^2=-10س": "س(س+10)", "ص(ص-14)=0": "ص(ص-14)", "ص^2+ص=20": "(ص-4)(ص+5)", "ص^2-{4;3}ص+{4;9}=0": "(ص-{6004799503160661;9007199254740992})^2", "ع^2-3ع=70": "(ع-10)(ع+7)", "ن^2-120=7ن": "(ن-15)(ن+8)", "ن^2-3ن+2=0": "(ن-2)(ن-1)", "ن^2-9ن=-18": "(ن-6)(ن-3)", "ه^2+48=16ه": "(ه-12)(ه-4)"}};
const need = (t, k) => { if (FZ[t][k] === undefined) throw new Error('ناقص ' + t + ': ' + k); return FZ[t][k]; };
const uniq = a => [...new Set(a)];
const PRIMEKEY = '<span data-prime></span>';
const FACHINT = ['ابدأْ بإخراجِ العاملِ المشتركِ الأكبر إن وُجد، ثم انظرْ هل يمكنُ تحليلُ ما بين القوسين.', 'تحقّقْ من إجابتِك بضربِ العواملِ للحصولِ على الكثيرةِ الأصليّة.'];
/** سؤالُ تحليلٍ تامّ: الجوابُ يُحسَبُ ويُتحقَّقُ منه بالضربِ العكسيّ */
function FAC(tag, orig, o0 = {}) {
  const { want: w0, ...o } = o0; const f = need('f', orig); const wants = w0 || [f]; const prime = f === 'PRIME';
  const text = o.text || `${o.pre || 'حلِّلْ كثيرةَ الحدودِ تحليلًا تامًّا'}${o.prime || prime ? '، وإذا لم يمكنْ تحليلُها فاكتبْ «أوّليّة»' : ''}: ${PQ(o.disp || orig)}`;
  const shown = prime ? 'أوّليّة' : PQ(f);
  const sol = o.sol || [prime ? `${PQ(orig)} كثيرةُ حدودٍ أوّليّة (لا يوجدُ عاملٌ مشتركٌ ولا عاملان صحيحان).` : `${PQ(orig)} = ${PQ(f)}`, ...(prime ? [] : ['التحقّق بالضربِ: ' + PQ(f) + ' = ' + PQ(S(orig))])];
  const P = fnq(tag, text, judgeFac(orig, wants, o), shown, { kp: 'expr', hints: o.hints || FACHINT, sol, ...o, html: (o.html || '') + ((o.prime || prime) ? PRIMEKEY : '') });
  P.ans.w = '260px'; P._f = { orig, wants, prime }; return P;
}
/** تحليلٌ بإخراجِ العاملِ المشتركِ الأكبر فقط (الدرس ٧-٢) أو بالتجميع */
function GFAC(tag, orig, o0 = {}) {
  const g = need('g', orig), f = need('f', orig); const wants = uniq([g, f]);
  return FAC(tag, orig, { ...o0, want: wants, sol: o0.sol || [`${PQ(orig)} = ${PQ(g)}`, 'التحقّق بالضربِ: ' + PQ(g) + ' = ' + PQ(S(orig))] });
}
/** هل تقبلُ التحليل؟ */
function QYN(tag, orig, o = {}) {
  const f = need('f', orig), yes = f !== 'PRIME';
  const P = mcq(tag, `${o.pre || 'هل يمكنُ تحليلُ كثيرةِ الحدودِ'}${o.pre ? ':' : ''} ${PQ(orig)}${o.pre ? '' : ' بأعدادٍ صحيحة؟'}`, ['نعم، قابلةٌ للتحليل', 'لا، أوّليّة (غيرُ قابلةٍ للتحليل)'], yes ? 0 : 1, { sol: [yes ? `نعم: ${PQ(orig)} = ${PQ(f)}` : 'لا؛ لا يوجدُ عددان صحيحان يحقّقان شرطَ المجموعِ والضرب، فهي كثيرةُ حدودٍ أوّليّة.'], ...o });
  P._q = { orig, yes }; return P;
}
/** كتابةُ الجذور: «٣ ، −٢» أو كسورٌ مثل ١/٢ */
const rn = r => { const [a, b] = String(r).split('/'); return b ? +a / +b : +a; };
const rootVal = t => { const s = normIn(t).replace(/^[ء-ي]\s*=\s*/, '').replace(/\s+/g, ''); const m = s.match(/^(-?\d+(?:\.\d+)?)(?:\/(\d+))?$/); if (!m) return NaN; return m[2] ? +m[1] / +m[2] : +m[1]; };
const rootsJudge = (rs, o = {}) => raw => {
  const s = normIn(raw); if (!s) return { empty: true };
  const toks = s.split(/[,;؛]|(?:\s+و\s+)/).map(x => x.trim()).filter(Boolean); const vals = toks.map(rootVal);
  if (!vals.length || vals.some(isNaN)) return { empty: true, msg: 'اكتبِ الجذورَ أعدادًا مفصولةً بالفاصلة «،» (والكسرَ هكذا ١/٢).' };
  const want = uniq(rs.map(rn)).sort((a, b) => a - b), got = uniq(vals.map(v => Math.round(v * 1e9) / 1e9)).sort((a, b) => a - b);
  const ok = want.length === got.length && want.every((v, i) => Math.abs(v - got[i]) < 1e-9);
  return { ok, msg: ok ? '' : got.length !== want.length ? `عددُ الجذورِ المطلوبِ ${AR(want.length)}؛ ${want.length > got.length ? 'ينقصُك جذر.' : 'راجعْ جذورَك.'}` : 'عوِّضْ كلَّ جذرٍ في المعادلةِ الأصليّةِ للتحقّق.' };
};
const rootShow = r => { const v = rn(r); return Number.isInteger(v) ? sgn(v) : fracShow(v); };
const rootsShow = (rs, v = 'س') => rs.length === 1 ? `${PQ(v)} = ${rootShow(rs[0])} (جذرٌ واحد)` : `${PQ(v)} = ${rs.map(rootShow).join(' ، ')}`;
/** حلُّ معادلةٍ بالتحليل: الجذورُ من sympy، والتحقّقُ بالتعويض في سكربتِ الاختبار */
function RTS(tag, eq, o = {}) {
  const rs = need('r', eq), ff = FZ.ff[eq]; const v = o.v || 'س';
  const text = o.text || `${o.pre || 'حُلَّ المعادلةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ'}: ${PQ(o.disp || eq)}${o.post || ''}`;
  const sol = o.sol || [ff ? `${PQ(ff)} = ${PQ('0')}` : '', ...rs.map(r => `${PQ(v)} = ${rootShow(r)} ← عوِّضْ في المعادلةِ الأصليّةِ للتحقّق`), ''].filter(Boolean).slice(0, 1 + rs.length);
  const P = fnq(tag, text, rootsJudge(rs, o), rootsShow(rs, v), { kp: 'roots', hints: o.hints || ['انقلْ كلَّ الحدودِ إلى طرفٍ واحدٍ بحيثُ يصبحُ الطرفُ الآخرُ صفرًا، ثم حلِّلْ واستعملْ خاصيّةَ الضربِ الصفريّ.'], sol, ...o });
  P.ans.w = '240px'; P._r = { eq, rs }; return P;
}
/** حَكَمٌ لتحليلِ وحيدةِ حدٍّ تحليلًا تامًّا (عواملُ أوّليّةٌ ومتغيّراتٌ بأسّ ١) */
function pfmWant(mono) { const p = parse(mono); const [[k, c]] = [...p]; const o = mobj(k); const T = []; if (c.n < 0) T.push('-1'); let m = Math.abs(c.n); for (let d = 2; d * d <= m; d++) while (m % d === 0) { T.push(String(d)); m /= d; } if (m > 1 || (Math.abs(c.n) === 1 && !T.length && !Object.keys(o).length)) T.push(String(m)); Object.keys(o).forEach(v => { for (let i = 0; i < o[v]; i++) T.push(v); }); return T; }
const isPrimeN = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
function PFM(tag, mono, o = {}) {
  const want = pfmWant(mono), text = `${o.pre || 'حلِّلْ وحيدةَ الحدِّ تحليلًا تامًّا'}: ${PQ(mono)}`;
  const judge = raw => { const s = normIn(raw).replace(/\s+/g, ''); if (!s) return { empty: true };
    let toks = s.split(/[*·x]/).filter(Boolean); const T = []; for (const t of toks) { if (/^-\d+$/.test(t) && t !== '-1') { T.push('-1'); T.push(t.slice(1)); } else T.push(t); }
    if (T.some(t => !/^(-1|\d+|[ء-ي])$/.test(t))) return { empty: true, msg: 'اكتبْ كلَّ عاملٍ على حدة: أعدادًا أوّليّةً ومتغيّراتٍ مفصولةً بـ ×، وكرِّرِ المتغيّرَ بعددِ أسِّه (س × س × س).' };
    let prod; try { prod = parse(T.join('*')); } catch (e) { return { empty: true, msg: 'تأكّدْ من الكتابة.' }; }
    if (!peq(prod, parse(mono))) return { ok: false, msg: 'حاصلُ ضربِ العواملِ ليس وحيدةَ الحدِّ المطلوبة؛ راجعْ حلَّك.' };
    if (T.some(t => /^\d+$/.test(t) && !isPrimeN(+t))) return { ok: false, msg: 'حاصلُ الضربِ صحيحٌ لكنّ بعضَ العواملِ الأعدادِ ليستْ أوّليّة؛ حلِّلْها أكثر.' };
    const a = [...T].sort().join(','), b = [...want].sort().join(','); return { ok: a === b, msg: a === b ? '' : 'اكتبْ كلَّ متغيّرٍ بعددِ مرّاتِ تكرارِه، والإشارةَ السالبةَ على صورةِ العاملِ −١.' }; };
  const shown = PQ(want.join('×'));
  const P = fnq(tag, text, judge, shown, { kp: 'expr', hints: ['حلِّلِ العددَ إلى عواملِه الأوّليّة، واكتبِ المتغيّراتِ مكرَّرةً بعددِ أسِّها. إن كان المعاملُ سالبًا فاكتبْ −١ عاملًا.'], sol: [`${PQ(mono)} = ${shown}`], ...o });
  P.ans.w = '280px'; P._p = { mono, want }; return P;
}
/** ق.م.أ لوحيداتِ حد (الجوابُ يُحسَبُ بالمحرّك) */
function gcfMono(list) { const ps = list.map(parse).map(p => { const [[k, c]] = [...p]; return [Math.abs(c.n), mobj(k)]; }); const g = gcdN(...ps.map(x => x[0])); const vars = Object.keys(ps[0][1]).filter(v => ps.every(x => x[1][v])); const o = {}; vars.forEach(v => o[v] = Math.min(...ps.map(x => x[1][v]))); return (g === 1 && vars.length ? '' : String(g)) + vars.map(v => o[v] > 1 ? v + '^' + o[v] : v).join(''); }
function GCFQ(tag, list, o = {}) {
  const want = gcfMono(list) || '1'; const items = list.map(x => PQ(x)).join(' ، ');
  const P = fnq(tag, `${o.pre || 'أوجدْ (ق.م.أ) لكلِّ مجموعةِ وحيداتِ حدٍّ مما يأتي'}: ${items}`, judgeP(want, { free: true }), PQ(want), { kp: 'expr', hints: ['حلِّلْ كلَّ وحيدةِ حدٍّ تحليلًا تامًّا، ثم اضربِ العواملَ الأوّليّةَ المشتركةَ بينها.'], sol: o.sol || [`(ق.م.أ) = ${PQ(want)}`], ...o });
  P.ans.w = '200px'; P._g = { list, want }; return P;
}
/** لوحةُ الإدخالِ: حروفُ المتغيّراتِ من نصِّ المسألة + «أوّليّة» + الفاصلةُ والكسر */
if (typeof document !== 'undefined' && !window.__g9ch7kp) { window.__g9ch7kp = 1;
  document.addEventListener('focusin', e => { const t = e.target; if (!t.matches || !t.matches('input.ans')) return; const kx = document.querySelector('#kp .kx'); if (!kx) return; const pc = t.closest('.pc'); const have = new Set([...kx.querySelectorAll('button')].map(b => b.dataset.k));
    const add = k => { if (!have.has(k)) { have.add(k); kx.insertAdjacentHTML('afterbegin', `<button type="button" data-k="${k}">${k}</button>`); } };
    if (t.dataset.kp === 'roots') { ['/', '،'].forEach(add); return; }
    if (t.dataset.kp !== 'expr' || !pc) return;
    if (pc.querySelector('[data-prime]')) add('أولية');
    pc.querySelectorAll('.ptext .v, .ptext .vv').forEach(b => { const c = b.textContent.replace('ـ', ''); if (c) add(c); }); });
}


/* ═════════ أدواتٌ عامّة للفصل ═════════ */
const units = {};
const G = {}, GN = {};
const at = (p, list) => list.map(P => ({ ...P, p: P.p || p }));
const gcdPair = (a, b) => gcd(a, b);
const divisors = n => { const d = []; for (let i = 1; i <= n; i++) if (n % i === 0) d.push(i); return d; };
/** سلّمُ التحليلِ إلى العواملِ الأوّليّة (إثراء) */
function ladderTool(el, n0 = 60) {
  el.innerHTML = `<div class="row c"><label>اكتبْ عددًا كلّيًّا <input class="ans lin" type="number" min="2" max="9999" value="${n0}" style="width:110px" aria-label="العدد"></label></div><div class="card lout" style="text-align:center;line-height:2"></div>`;
  const draw = () => { let n = +toW($('.lin', el).value), o = $('.lout', el); if (!Number.isInteger(n) || n < 2 || n > 9999) { o.textContent = 'اكتبْ عددًا كلّيًّا بين ٢ و ٩٩٩٩.'; return; }
    const rows = []; let m = n, f = []; for (let d = 2; m > 1;) { if (m % d === 0) { rows.push([d, m]); f.push(d); m /= d; } else d++; }
    o.innerHTML = `<table style="margin:auto;border-collapse:collapse">${rows.map(([d, v]) => `<tr><td style="padding:2px 12px;border-left:2px solid #444"><b>${AR(d)}</b></td><td style="padding:2px 12px">${AR(v)}</td></tr>`).join('')}<tr><td style="border-left:2px solid #444"></td><td style="padding:2px 12px">١</td></tr></table><div>${AR(n)} = ${PQ(f.join('×'))}${isPrimeN(n) ? ' (عددٌ أوّليّ)' : ''}</div>`; };
  $('.lin', el).oninput = draw; draw();
}
/** ق.م.أ لوحيدتَيْ حدّ بالتحليل (إثراء) */
function gcfTool(el, a0 = '12أ^2 ب^2 ج', b0 = '18أ ب^3') {
  el.innerHTML = `<div class="row c"><label>وحيدةُ الحدِّ الأولى <input class="ans ga" data-kp="expr" dir="rtl" value="${a0}" style="width:170px"></label><label>الثانية <input class="ans gb" data-kp="expr" dir="rtl" value="${b0}" style="width:170px"></label></div><div class="card gout" style="line-height:2.1"></div>`;
  const draw = () => { const o = $('.gout', el); let A, B; try { A = $('.ga', el).value; B = $('.gb', el).value; if (parse(A).size !== 1 || parse(B).size !== 1) throw 0; pfmWant(A); pfmWant(B); } catch (e) { o.textContent = 'اكتبْ وحيدتَيْ حدٍّ مثل ١٢أ^٢ ب^٢ ج و ١٨أ ب^٣.'; return; }
    const fa = pfmWant(A), fb = pfmWant(B), rest = fb.slice(), common = []; fa.forEach(t => { const i = rest.indexOf(t); if (i >= 0) { common.push(t); rest.splice(i, 1); } });
    o.innerHTML = `<div>${PQ(A)} = ${PQ(fa.join('×'))}</div><div>${PQ(B)} = ${PQ(fb.join('×'))}</div><div>العواملُ المشتركةُ: <b>${common.length ? PQ(common.join('×')) : 'لا يوجد'}</b></div><div>(ق.م.أ) = <b>${PQ(gcfMono([A, B]) || '1')}</b></div>`; };
  ['.ga', '.gb'].forEach(s => $(s, el).oninput = draw); draw();
}
/** مولّدات «بلا حدود» للدرس ٧-١ */
const VARS7 = ['س', 'ص', 'ع', 'أ', 'ب', 'ج', 'ك', 'ل', 'م', 'ن', 'ر', 'ف', 'د', 'ه'];
const pickV = k => shuf(VARS7).slice(0, k);
const rmono = (vs, mx = 3, cm = 60) => { let s = String(rr(2, cm)); vs.forEach(v => { const e = rr(1, mx); s += e === 1 ? v : v + '^' + e; }); return s; };
GN.pfm = 'تحليلُ وحيدةِ حدٍّ تحليلًا تامًّا'; GN.gcfm = 'ق.م.أ لوحيداتِ الحدّ';
G.pfm = () => { const vs = pickV(rr(1, 3)); const m = (rr(0, 3) ? '' : '-') + rmono(vs, 3, 120); return PFM('', m, { skill: 'pfm' }); };
G.gcfm = () => { const vs = pickV(3), k = rr(2, 3), base = rr(1, 9) * rr(1, 4); const L = Array.from({ length: k }, () => { let s = String(base * rr(1, 6)); vs.forEach(v => { const e = rr(0, 3); if (e) s += e === 1 ? v : v + '^' + e; }); return s; }); if (L.some(x => !/[ء-ي]/.test(x))) L[0] += vs[0]; return GCFQ('', L, { skill: 'gcfm' }); };

/* ═════════ ٧-١ تحليل وحيدات الحد (ص ٦٢–٦٥) ═════════ */
units['7-1'] = { kind: 'lesson', title: 'تحليلُ وحيداتِ الحدّ', gens: ['pfm', 'gcfm'], idea: 'أحلّلُ وحيدةَ الحدِّ إلى عواملِها الأوّليّة، وأجدُ القاسمَ المشتركَ الأكبرَ لوحيداتِ الحدّ.',
  vocab: [['الصيغة التحليلية', 'تكونُ وحيدةُ الحدِّ بالصيغةِ التحليليّةِ إذا عُبِّر عنها بحاصلِ ضربِ أعدادٍ أوّليّةٍ ومتغيّراتٍ بأسِّ ١.'], ['القاسم المشترك الأكبر (ق.م.أ)', 'أكبرُ عددٍ (أو وحيدةِ حدٍّ) يكونُ عاملًا لكلٍّ من عددين أو أكثر؛ وهو حاصلُ ضربِ العواملِ الأوّليّةِ المشتركة.']],
  intro: [{ h: 'لماذا؟ قلائدُ هند', p: 62, html: '<p>تعملُ هندُ قلائدَ خرز، ولديها ٦٠ خرزةً فضيّةَ اللونِ و١٥ خرزةً ذهبيّة، وترغبُ أن تحتوي القلادةُ الواحدةُ على نوعٍ واحدٍ من الخرز، وفي كلٍّ منها العددُ نفسُه، وتحوي كلٌّ منها أكبرَ عددٍ من الخرز؛ فستحتاجُ هندُ إلى تحديدِ <b>القاسمِ المشتركِ الأكبر</b> للعددين ٦٠ و١٥.</p>' },
    { h: 'تحليلُ وحيداتِ الحدّ', p: 62, html: `<p>تحليلُ وحيداتِ الحدِّ يشبهُ تحليلَ الأعدادِ الكلّيّة. وتكونُ وحيدةُ الحدِّ <b>بالصيغةِ التحليليّةِ</b> إذا عُبِّر عنها بحاصلِ ضربِ أعدادٍ أوّليّةٍ ومتغيّراتٍ بأسِّ ١. وعندَ كتابتِها بهذه الصيغةِ نقولُ إنّنا حلّلنا وحيدةَ الحدِّ <b>تحليلًا تامًّا</b>.</p><p>مثال: ${PQ('-20س^3ص^2=-1×2×2×5×س×س×س×ص×ص')}</p>` },
    { h: 'القاسمُ المشتركُ الأكبر', p: 62, html: '<p>قد يكونُ لعددين كلّيّين أو أكثرَ بعضُ العواملِ الأوّليّةِ المشتركة. ويُسمّى حاصلُ ضربِ العواملِ الأوّليّةِ المشتركةِ القاسمَ (العاملَ) المشتركَ الأكبرَ لها. ويمكنُ إيجادُ (ق.م.أ) لوحيدتَيْ حدٍّ أو أكثرَ بطريقةٍ مشابهة.</p>' },
    { h: '🔧 جرّبْ: ق.م.أ لوحيدتَيْ حدّ (إثراء)', tool: el => gcfTool(el) },
    { h: '🪜 جرّبْ: سلّمُ التحليلِ للأعداد (إثراء)', tool: el => ladderTool(el) }],
  examples: [
    EX('مثال ١', 62, `حلِّلْ ${PQ('-20س^3ص^2')} تحليلًا تامًّا.`, [['العاملُ العدديّ', PQ('-20=-1×20') + '، ' + PQ('20=2×10=2×2×5')], ['القوى', PQ('س^3=س×س×س') + '، ' + PQ('ص^2=ص×ص')], ['التحليلُ التامّ', PQ('-20س^3ص^2=-1×2×2×5×س×س×س×ص×ص')]]),
    CF(PFM('١ (أ)', '34س^4ص^3'), { p: 62 }), CF(PFM('١ (ب)', '-52أ^2ب'), { p: 62 }),
    EX('مثال ٢', 62, `أوجدْ (ق.م.أ) لوحيدتَيِ الحدِّ ${PQ('12أ^2ب^2ج')} ، ${PQ('18أ ب^3')}.`, [['حلِّلْ كلَّ وحيدةِ حدٍّ', PQ('12أ^2ب^2ج=2×2×3×أ×أ×ب×ب×ج') + '<br>' + PQ('18أ ب^3=2×3×3×أ×ب×ب×ب')], ['ضعْ دائرةً حولَ العواملِ المشتركة', '٢ ، ٣ ، أ ، ب ، ب'], ['(ق.م.أ)', PQ('2×3×أ×ب×ب=6أ ب^2')]]),
    CF(GCFQ('٢ (أ)', ['6س ص^3', '18ص ع'])), CF(GCFQ('٢ (ب)', ['11أ^2 ب', '21أ ب^2'])), CF(GCFQ('٢ (جـ)', ['30ك^3 ر^2 ن', '50ك^2 ر ن'])),
    EX('مثال ٣ (زهور)', 63, 'لدى نورةَ ٢٠ وردةً و٣٠ زنبقةً لعملِ باقاتِ زهور. ما أكبرُ عددٍ من الباقاتِ المتماثلةِ يمكنُ عملُها دونَ ترك أيِّ زهرة؟ وما عددُ زهورِ كلِّ نوعٍ في كلِّ باقة؟', [['حلِّلِ العددين', PQ('20=2×2×5') + '، ' + PQ('30=2×3×5')], ['(ق.م.أ)', '٢ × ٥ = ١٠ ← يمكنُ عملُ ١٠ باقات'], ['في كلِّ باقة', '٢٠ ÷ ١٠ = ٢ وردتان ، ٣٠ ÷ ١٠ = ٣ زنابق']]),
    CF(num('٣', 'ما أكبرُ قيمةٍ يمكنُ أن تمثّلَ الطولَ المشتركَ لكلٍّ من المستطيلين اللذين مساحتاهما ٨٤ سم² و٧٠ سم²، علمًا بأنّ بُعدَيْ كلٍّ منهما عددان كلّيّان؟', gcd(84, 70), { unit: 'سم', sol: ['٨٤ = ٢ × ٢ × ٣ × ٧ ، ٧٠ = ٢ × ٥ × ٧ ← (ق.م.أ) = ٢ × ٧ = ١٤ سم'] }), { p: 63 })],
  ex: [
    ['✅ تأكّد', 63, at(63, [
      PFM('١ (مثال ١)', '12ج^2 ه^4'), PFM('٢ (مثال ١)', '-38ر ب^2 ن^2'), PFM('٣ (مثال ١)', '-17س^3 ص^2 ع'), PFM('٤ (مثال ١)', '23أ ب^3'),
      GCFQ('٥ (المثالان ٢، ٣)', ['24ج د^3', '48ج^2 د']), GCFQ('٦', ['7ج ه', '11م ب']), GCFQ('٧', ['8س^2 ص^5', '31س ص^3']), GCFQ('٨', ['10أ ب', '25أ']),
      num('٩ (هندسة)', 'ما أكبرُ قيمةٍ يمكنُ أن تمثّلَ العرضَ المشتركَ لكلٍّ من المستطيلين اللذين مساحتاهما ١٥ سم² و١٦ سم²، علمًا بأنّ بُعدَيْ كلٍّ منهما عددان كلّيّان؟', 1, { unit: 'سم', sol: ['١٥ = ٣ × ٥ ، ١٦ = ٢ × ٢ × ٢ × ٢ ← لا عواملَ أوّليّةً مشتركةً فـ (ق.م.أ) = ١ سم'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 63, at(63, [
      PFM('١٠ (مثال ١)', '95س ص^2'), PFM('١١', '-35أ^3 ج^2'), PFM('١٢', '42ج^3 ه^3'), PFM('١٣', '81ن^5 ب'), PFM('١٤', '-100ك^4 ر'), PFM('١٥', '121أ ب ج^3'),
      GCFQ('١٦ (المثالان ٢، ٣)', ['25س^3', '45س^4', '65س^2']), GCFQ('١٧', ['26ع^2', '32ع', '44ع^4']), GCFQ('١٨', ['30ج ه^2', '42ج^2 ه', '66ج']), GCFQ('١٩', ['12ك ر', '8ر^2', '16ر ن']), GCFQ('٢٠', ['42أ^2 ب', '6أ^2', '18أ^3']), GCFQ('٢١', ['15ر^2 ن', '35ن^2', '70ر ن']),
      num('٢٢ (كعك)', 'يريدُ حامدُ وضعَ العددِ نفسِه من كلِّ نوعٍ من الكعكِ في كلِّ كيس، بحيثُ يحتوي الكيسُ على أنواعِ الكعكِ جميعِها: ٥٤ برقائقِ الشوكولاتة، ٤٠ بالشوفانِ والزبيب، ٣٠ بزبدةِ الفولِ السوداني. ما أكبرُ عددٍ ممكنٍ من الأكياسِ يلزمُه؟', gcdN(54, 40, 30), { sol: ['(ق.م.أ) للأعداد ٥٤ و٤٠ و٣٠ = ٢ ← يلزمُه ٢ كيس'] }),
      open('٢٣ (هندسة)', 'مساحةُ مثلثٍ ٢٨ سم²، كم يمكنُ أن يكونَ طولُ كلٍّ من قاعدتِه وارتفاعِه بالأعدادِ الكلّيّة؟', 'قاعدةٌ × ارتفاعٌ = ٥٦، فالأزواجُ الممكنةُ (قاعدة، ارتفاع): ' + divisors(56).map(d => `(${AR(d)}، ${AR(56 / d)})`).join(' '), { sol: ['ق × ع ÷ ٢ = ٢٨ ← ق × ع = ٥٦'] }),
      num('٢٤ (كتب)', `بكم طريقةٍ تستطيعُ أسماءُ تنظيمَ ٣٦ كتابًا على رفّين على الأقل، بحيثُ يوضعُ على كلِّ رفٍّ العددُ نفسُه من الكتب، ولا يقلُّ عن ٤؟`, divisors(36).filter(d => d >= 4 && 36 / d >= 2).length, { sol: ['عددُ الكتبِ على الرفِّ يقسمُ ٣٦ ولا يقلُّ عن ٤ والرفوفُ لا تقلُّ عن ٢: ' + divisors(36).filter(d => d >= 4 && 36 / d >= 2).map(AR).join('، ') + ' ← ' + AR(divisors(36).filter(d => d >= 4 && 36 / d >= 2).length) + ' طرق'] }),
      num('٢٥ (معلّبات)', `بكم طريقةٍ يستطيعُ سعيدٌ ترتيبَ ٨٠ علبةً على أربعةِ رفوفٍ على الأقلّ، بحيثُ يكونُ عددُ العلبِ متساويًا على كلِّ رفٍّ ولا يقلُّ عن ٥؟`, divisors(80).filter(n => n >= 4 && 80 / n >= 5).length, { sol: ['عددُ الرفوفِ يقسمُ ٨٠ ولا يقلُّ عن ٤ وعددُ العلبِ على الرفِّ لا يقلُّ عن ٥: ' + divisors(80).filter(n => n >= 4 && 80 / n >= 5).map(AR).join('، ') + ' رفوف ← ' + AR(divisors(80).filter(n => n >= 4 && 80 / n >= 5).length) + ' طرق'] }),
      fld('٢٦ (تبرّع)', 'اشترى صقرٌ مجموعةَ اللوازمِ المدرسيّةِ التالية: ٢٠ قلمَ رصاص، ١٥٠ ورقةً ملوّنة، ١٢٠ ملفَّ أوراق، ويريدُ وضعَها في حزمٍ متماثلةٍ ليتبرّعَ بها لأكبرِ عددٍ ممكنٍ من الطلاب. كم حزمةً يمكنُه عملُها؟ وكم قطعةً من كلِّ نوعٍ ستكونُ في كلِّ حزمة؟', [['عددُ الحزم', gcdN(20, 150, 120)], ['أقلام الرصاص في الحزمة', 20 / gcdN(20, 150, 120)], ['الأوراق الملوّنة في الحزمة', 150 / gcdN(20, 150, 120)], ['ملفات الأوراق في الحزمة', 120 / gcdN(20, 150, 120)]], { sol: ['(ق.م.أ) للأعداد ٢٠ و١٥٠ و١٢٠ = ١٠ حزم؛ في كلِّ حزمةٍ ٢ قلم، ١٥ ورقة، ١٢ ملف'] }),
      fnq('٢٧ (نظريّة الأعداد)', 'العددان الأوّليّان التوأمان هما عددان أوّليّان فرديّان متتاليان؛ أوّلُ زوجين منهما (٣، ٥) و(٥، ٧). اكتبْ أصغرَ العددين في كلِّ زوجٍ من الأزواجِ الخمسةِ التاليةِ لهما (مفصولةً بالفاصلة).', raw => { const L = parseList(raw); const want = (() => { const r = []; for (let n = 8; r.length < 5; n++) if (isPrimeN(n) && isPrimeN(n + 2)) r.push(n); return r; })(); const ok = L.length === 5 && L.every((x, i) => x === want[i]); return L.some(isNaN) || !L.length ? { empty: true, msg: 'اكتبْ خمسةَ أعدادٍ مفصولةً بفاصلة.' } : { ok, msg: ok ? '' : 'تأكّدْ أنّ العددَ وما يزيدُ عليه ٢ أوّليّان.' }; }, '١١ ، ١٧ ، ٢٩ ، ٤١ ، ٥٩', { kp: 'list', sol: ['الأزواجُ: (١١، ١٣) ، (١٧، ١٩) ، (٢٩، ٣١) ، (٤١، ٤٣) ، (٥٩، ٦١)'] }),
      open('٢٨ (تمثيلاتٌ متعدّدة: سلّمُ التحليل)', 'ستكتشفُ طريقةَ تحليلِ عددٍ إلى عواملِه الأوّليّة. (أ) تحليليًّا: انسخْ مخطّطَ السلّمِ المبيَّنَ في الكتابِ ٦ مرّاتٍ، وسجِّلْ في الجزءِ العلويِّ الأيمنِ عددًا كلّيًّا بحيثُ يكونُ اثنان منها أوّليّين. (ب) تحليليًّا: اختر عاملًا أوّليًّا لأحدِ الأعدادِ وسجِّلْه إلى يسارِ الشكل، ثم اقسمِ العددَ واكتبِ الناتجَ تحتَه، وكرّرِ الخطواتِ حتى يصبحَ ناتجُ القسمةِ ١. (جـ) لفظيًّا: ما التحليلُ للعواملِ الأوّليّةِ لكلِّ عددٍ من الأعدادِ الستة؟ (جرّبْ أداةَ «سلّمِ التحليل» في فقرةِ التعلّم).', 'مثال: ١٢ ← ٢ | ١٢ ثم ٢ | ٦ ثم ٣ | ٣ ثم ١؛ فالتحليلُ ٢ × ٢ × ٣. والعددُ الأوّليُّ تحليلُه العددُ نفسُه.', { sol: ['تُستعملُ أداةُ سلّمِ التحليلِ للتجريب (إثراء)'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 64, at(64, [
      (() => { let best = null; for (let a = 1; a < 40 && !best; a++) for (let b = a + 1; b < 40 && !best; b++) { const x = 11 * a, y = 11 * b; if (gcd(a, b) === 1 && (x % 2) !== (y % 2) && x % y && y % x) best = [x, y]; } return fld('٢٩ (تحدٍّ)', 'أوجدْ أصغرَ زوجٍ من الأعدادِ يحقّقُ الشروطَ الآتية: (ق.م.أ) للعددين يساوي ١١، أحدُهما زوجيٌّ والآخرُ فرديّ، وأحدُهما ليس من مضاعفاتِ الآخر.', [['العددُ الأصغر', best[0]], ['العددُ الأكبر', best[1]]], { sol: ['العددان مضاعفان للعددِ ١١ بمعاملين أوّليّين فيما بينهما: ١١ × ٢ = ٢٢ و١١ × ٣ = ٣٣؛ ولا يصلحُ ١١ × ١ لأنّ ٢٢ من مضاعفاتِه'] }); })(),
      open('٣٠ (تبرير)', 'المضاعفُ المشتركُ الأصغرُ (م.م.أ) لعددين أو أكثرَ هو أصغرُ عددٍ يكونُ مضاعفًا لكلٍّ منها. اكتبْ أوجهَ الشبهِ والاختلافِ بين (ق.م.أ) و(م.م.أ) لعددين أو أكثر.', 'الشبه: كلاهما يُوجدُ بتحليلِ الأعدادِ إلى عواملِها الأوّليّة. الاختلاف: (ق.م.أ) أكبرُ عددٍ يقسمُ الأعداد (لا يزيدُ عن أصغرِها) بينما (م.م.أ) أصغرُ عددٍ تقسمُه الأعداد (لا يقلُّ عن أكبرِها)؛ ويُؤخذُ في (ق.م.أ) العواملُ المشتركةُ فقط وفي (م.م.أ) جميعُ العوامل.'),
      open('٣١ (تبرير)', 'هل العبارةُ «القاسمُ المشتركُ الأكبرُ لأيِّ وحيدتَيْ حدٍّ لا يساوي ١ أبدًا» صحيحةٌ أم خاطئة؟ ادعمْ إجابتَك بمثالٍ أو مثالٍ مضاد.', 'خاطئة. مثالٌ مضادّ: (ق.م.أ) للوحيدتين ٣س و٥ص يساوي ١ لأنّه لا عواملَ أوّليّةً مشتركةً بينهما.'),
      fld('٣٢ (تحدٍّ: أوّليّان فيما بينهما)', 'يُسمّى العددان الصحيحان أو وحيدتا الحدِّ أوّليّين فيما بينهما إذا كان (ق.م.أ) لهما هو العدد ١. أيُّ وحيدتَيْ حدٍّ من الجدولِ (١٥أ²ب جـ³ ، ٦ب³جـ³د ، ١٢جـ د²ف ، ٢٢د³ف ل² ، ٣٠ف²ل²هـ) أوّليّتان فيما بينهما؟ اكتبْ رقمَيْهما (الأولى = ١ ... الخامسة = ٥) بترتيبٍ تصاعديّ.', (() => { const L = ['15أ^2 ب ج^3', '6ب^3 ج^3 د', '12ج د^2 ف', '22د^3 ف ل^2', '30ف^2 ل^2 ه'], pr = []; for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) if (!gcfMono([L[i], L[j]]).length || gcfMono([L[i], L[j]]) === '1') pr.push([i + 1, j + 1]); return [['الوحيدةُ الأولى', pr[0][0]], ['الوحيدةُ الثانية', pr[0][1]], ['عددُ الأزواجِ التي تحقّق الشرط', pr.length]]; })(), { sol: ['(١٥أ²بجـ³ ، ٢٢د³فل²): لا عاملَ أوّليًّا ولا متغيّرًا مشتركًا؛ وكلُّ الأزواجِ الأخرى لها عاملٌ مشتركٌ (عددٌ أو متغيّر)'] }),
      open('٣٣ (مسألة مفتوحة)', 'اكتبْ ثلاثَ وحيداتِ حدٍّ على أن يكونَ (ق.م.أ) لها ٦ص³. فسّرْ إجابتَك.', 'مثال: ١٢ص³ ، ١٨ص⁴ ، ٣٠ص³س؛ لأنّ العاملَ المشتركَ الأكبرَ للمعاملاتِ ٦ وأصغرَ أسٍّ للمتغيّرِ ص هو ٣.'),
      open('٣٤ (اكتب)', 'عرِّفِ التحليلَ إلى العواملِ الأوّليّةِ بكلماتِك الخاصّة، وفسِّرْ كيف تحلِّلُ وحيدةَ الحدِّ إلى عواملِها الأوّليّة، وكيف يساعدُك هذا التحليلُ على تحديدِ (ق.م.أ) لوحيدتَيْ حدٍّ أو أكثر.', 'التحليلُ إلى العواملِ الأوّليّةِ كتابةُ العددِ بصورةِ حاصلِ ضربِ أعدادٍ أوّليّة، ونكتبُ كلَّ متغيّرٍ بعددِ مرّاتِ تكرارِه. وبعدَ تحليلِ كلِّ وحيدةِ حدٍّ نضربُ العواملَ المشتركةَ لنحصلَ على (ق.م.أ).')])],
    ['📝 تدريبٌ على اختبار', 65, at(65, [
      mcq('٣٥', 'ما قيمةُ هـ في المعادلةِ ٤هـ − ٢٧ = ١٩ + ٢هـ؟', ['−٤', '٤', '٢٣', '٤٦'], 2, { sol: ['٤هـ − ٢هـ = ١٩ + ٢٧ ← ٢هـ = ٤٦ ← هـ = ٢٣'] }),
      frq('٣٦ (إجابة قصيرة)', 'أوجدْ ميلَ المستقيمِ المارِّ بالنقطتين (٢ ، −١) و(−٥ ، ١).', '-2/7', { sol: ['الميلُ = (١ − (−١)) ÷ (−٥ − ٢) = ٢ ÷ (−٧) = −٢/٧'] }),
      mcq('٣٧', 'ما معادلةُ المستقيمِ الذي يوازي المستقيمَ المبيَّنَ في الشكل (مستقيمٌ ميلُه −٢ كما في صفحةِ الكتاب)؟', ['ص = ٢س + ٤', 'ص = −٢س − ٥', 'ص = −½س − ٦', 'ص = −½س + ٣'], 1, { sol: ['المستقيمان المتوازيان لهما الميلُ نفسُه؛ ميلُ المستقيمِ المرسومِ −٢ فالجوابُ ص = −٢س − ٥'] })])],
    ['📚 مراجعةٌ تراكميّة (الدرسان ٦-٦ و٦-٧)', 65, at(65, [
      SX('٣٨ (الدرس ٦-٧)', '(4-أ)^2', { pre: 'أوجدْ ناتجَ' }), SX('٣٩', '(ج+6)^2', { pre: 'أوجدْ ناتجَ' }), SX('٤٠', '(ع-5)^2', { pre: 'أوجدْ ناتجَ' }), SX('٤١', '(ن+3)(ن-3)', { pre: 'أوجدْ ناتجَ' }), SX('٤٢', '(ص+2)^2', { pre: 'أوجدْ ناتجَ' }), SX('٤٣', '(د-7)(د+7)', { pre: 'أوجدْ ناتجَ' }),
      SX('٤٤ (الدرس ٦-٦)', '(م+4)(2م-3)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('٤٥', '(ه-2)(3ه-5)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('٤٦', '(ن+2)(ن+9)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('٤٧', '(ر-6)(8ر-1)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('٤٨', '(ف+3ك)(ف+ك)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('٤٩', '(ن-4)(ن+2)(ن+1)', { pre: 'أوجدْ ناتجَ الضرب' })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارة سابقة: خاصيّةُ التوزيع)', 65, at(65, [
      SX('٥٠', '2(4س-7)', { pre: 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة' }), SX('٥١', '{1;2}د(2د+6)', { pre: 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة' }), SX('٥٢', '-ه(6ه-1)', { pre: 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارة' }),
      XA('٥٣', 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ ٩م − ٩ب.', '9(م-ب)', { free: true, paren: true, sol: [PQ('9م-9ب=9(م-ب)')] }),
      XA('٥٤', 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ ٥ص − ١٠.', '5(ص-2)', { free: true, paren: true, sol: [PQ('5ص-10=5(ص-2)')] }),
      XA('٥٥', 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ ٣ع − ٦س.', '3(ع-2س)', { free: true, paren: true, sol: [PQ('3ع-6س=3(ع-2س)')] })])]] };


/** حلُّ معادلةٍ بجذورٍ معلومةٍ يدويًّا (جذورٌ بصورةِ نصوصٍ ككسور) */
function RTSM(tag, text, roots, o = {}) { const P = fnq(tag, text, rootsJudge(roots, o), rootsShow(roots, o.v || 'س'), { kp: 'roots', ...o }); P.ans.w = '240px'; P._r = { eq: o.eq || null, rs: roots }; return P; }
/** أداةُ إخراجِ العاملِ المشتركِ الأكبر من كثيرةِ حدود (إثراء): تحسبُ بالمحرّك */
function gcfPolyTool(el, init = '27ص^2+18ص') {
  el.innerHTML = `<div class="row c"><label>اكتبْ كثيرةَ حدودٍ <input class="ans gpi" data-kp="expr" dir="rtl" value="${init}" style="width:260px" aria-label="كثيرة الحدود"></label></div><div class="card gpo" style="line-height:2.1"></div>`;
  const draw = () => { const o = $('.gpo', el); let p; try { p = parse($('.gpi', el).value); if (p.size < 2 || [...p.keys()].some(k => Object.values(mobj(k)).some(e => e < 0))) throw 0; if ([...p.values()].some(c => c.d !== 1)) throw 0; } catch (e) { o.textContent = 'اكتبْ كثيرةَ حدودٍ بمعاملاتٍ صحيحةٍ وحدَّين أو أكثر مثل 27ص^2+18ص.'; return; }
    const ks = [...p.keys()], co = [...p.values()].map(c => Math.abs(c.n)); const g = gcdN(...co); const vars = [...new Set(ks.flatMap(k => Object.keys(mobj(k))))]; const mins = {}; vars.forEach(v => { const m = Math.min(...ks.map(k => mobj(k)[v] || 0)); if (m) mins[v] = m; });
    const G0 = (g > 1 ? String(g) : '') + Object.keys(mins).map(v => mins[v] > 1 ? v + '^' + mins[v] : v).join(''); if (!G0) { o.innerHTML = 'لا يوجدُ عاملٌ مشتركٌ أكبرُ من ١ بين حدودِ هذه الكثيرة، فلا يمكنُ إخراجُه.'; return; }
    const q = pdivMono(p, G0); o.innerHTML = `<div>الحدودُ: ${sortKeys(p).map(k => PQ(termStr(k, p.get(k), true).replace(/^\+/, ''))).join(' ، ')}</div><div>(ق.م.أ) لحدودِها = <b>${PQ(G0)}</b></div><div>بقسمةِ كلِّ حدٍّ على (ق.م.أ): ${PQ(pstr(q))}</div><div>إذن: ${PQ(pstr(p))} = <b>${PQ(G0 + '(' + pstr(q) + ')')}</b></div>`; };
  $('.gpi', el).oninput = draw; draw();
}
function pdivMono(p, mstr) { const m = parse(mstr), inv = pinv(m); return pmul(p, inv); }
/** أداةُ الضربِ الصفريّ: جذرا (أس + ب)(جـ س + د) = 0 (إثراء) */
function zeroProdTool(el) {
  el.innerHTML = `<div class="row c"><b>(</b><input class="ans za" type="number" value="2" style="width:64px" aria-label="أ"><b>س +</b><input class="ans zb" type="number" value="6" style="width:64px" aria-label="ب"><b>) (</b><input class="ans zc" type="number" value="3" style="width:64px" aria-label="جـ"><b>س +</b><input class="ans zd" type="number" value="-15" style="width:64px" aria-label="د"><b>) = ٠</b></div><div class="card zo" style="line-height:2.1"></div>`;
  const draw = () => { const [a, b, c, d] = ['.za', '.zb', '.zc', '.zd'].map(s => +toW($(s, el).value)); const o = $('.zo', el); if ([a, b, c, d].some(x => !Number.isFinite(x)) || !a || !c) { o.textContent = 'اكتبْ أعدادًا صحيحةً غيرَ صفريّةٍ للمعاملين أ وَ جـ.'; return; }
    const r1 = -b / a, r2 = -d / c; const f = x => Number.isInteger(x) ? sgn(x) : fracShow(x); const lin = (m, k) => `${m === 1 ? '' : m === -1 ? '-' : m}س${k ? (k > 0 ? '+' : '') + k : ''}`;
    o.innerHTML = `<div>حاصلُ الضربِ يساوي صفرًا ← أحدُ العاملين على الأقلّ يساوي صفرًا:</div><div>${PQ(lin(a, b) + '=0')} ← ${PQ('س')} = ${f(r1)}</div><div>${PQ(lin(c, d) + '=0')} ← ${PQ('س')} = ${f(r2)}</div><div>جذرا المعادلة: <b>${f(r1)}</b> ، <b>${f(r2)}</b></div>`; };
  $$('input', el).forEach(i => i.oninput = draw); draw();
}
GN.gfac = 'التحليلُ بإخراجِ العاملِ المشترك'; GN.zprod = 'حلُّ معادلةٍ بالضربِ الصفريّ'; GN.grp = 'التحليلُ بتجميعِ الحدود';
G.gfac = () => { const [v, w] = pickV(2); let a, b; do { a = rr(1, 7); b = nz(-7, 7); } while (gcd(a, Math.abs(b)) !== 1); const e = rr(1, 2), M = String(rr(2, 9)) + v + (rr(0, 1) ? w : ''); const Q = `${a === 1 ? '' : a}${v}${e > 1 ? '^' + e : ''}${b > 0 ? '+' : ''}${b}`; const orig = pstr(pmul(parse(M), parse(Q))); return genFac('', orig, `${M}(${Q})`, { skill: 'gfac' }); };
/** مسألةُ تحليلٍ مولَّدة: الجوابُ يُبنى مع التحقّقِ بالضربِ */
function genFac(tag, orig, want, o = {}) {
  if (!peq(parse(orig), parse(want))) throw new Error('توليد غير مطابق ' + orig + ' ' + want);
  const text = `حلِّلْ كثيرةَ الحدودِ تحليلًا تامًّا: ${PQ(orig)}`; const P = fnq(tag, text, judgeFac(orig, [want], o), PQ(want), { kp: 'expr', hints: FACHINT, sol: [`${PQ(orig)} = ${PQ(want)}`], ...o }); P.ans.w = '260px'; P._f = { orig, wants: [want], prime: false }; return P; }
G.zprod = () => { const a = pick([1, 2, 3, 4, 5]), c = pick([1, 2, 3, 5]), r1 = rr(-9, 9), r2 = rr(-9, 9); const b = -a * r1, d = -c * r2; const lin = (m, k) => `${m === 1 ? '' : m}س${k ? (k > 0 ? '+' : '') + k : ''}`; const eq = `(${lin(a, b)})(${lin(c, d)})=0`; const rs = [r1 + '', r2 + '']; return RTSM('', `حُلَّ المعادلةَ: ${PQ(eq)}`, uniq(rs), { skill: 'zprod', eq }); };
G.grp = () => { const [v, w] = pickV(2); let a, b, c, d; do { a = rr(1, 5); b = rr(1, 5) * pick([1, -1]); c = rr(2, 5); d = rr(1, 5) * pick([1, -1]); } while (gcd(a, Math.abs(b)) !== 1 || gcd(c, Math.abs(d)) !== 1);
  const orig = pstr(pmul(parse(`${a === 1 ? '' : a}${v}+(${b})`), parse(`${c}${w}+(${d})`))); const want = `(${a === 1 ? '' : a}${v}${b > 0 ? '+' : ''}${b})(${c}${w}${d > 0 ? '+' : ''}${d})`; return genFac('', orig, want, { skill: 'grp' }); };

/* ═════════ ٧-٢ استعمال خاصيّة التوزيع (ص ٦٦–٧٢) ═════════ */
units['7-2'] = { kind: 'lesson', title: 'استعمالُ خاصيّةِ التوزيع', gens: ['gfac', 'grp', 'zprod'], idea: 'أستعملُ خاصيّةَ التوزيعِ لتحليلِ كثيرةِ الحدود، وأحلُّ معادلاتٍ تربيعيّةً على الصورةِ أس² + بس = ٠.',
  vocab: [['تحليل كثيرة الحدود', 'كتابتُها على صورةِ حاصلِ ضربِ عواملَ (وحيدةِ حدٍّ وكثيرةِ حدود، أو كثيراتِ حدود)؛ ويشملُ تحليلَ حدودِها إلى عواملِها الأوّليّة.'], ['التحليل بتجميع الحدود', 'طريقةٌ لتحليلِ كثيرةِ حدودٍ من أربعةِ حدودٍ أو أكثرَ بتجميعِ الحدودِ ذاتِ العواملِ المشتركة ثم إخراجِ العاملِ المشتركِ.'], ['خاصية الضرب الصفري', 'إذا كان حاصلُ ضربِ عاملين يساوي صفرًا فيجبُ أن يكونَ أحدُهما على الأقلِّ صفرًا.']],
  intro: [{ h: 'لماذا؟ أجرةُ المتجر', p: 66, html: `<p>تُحدَّدُ أجرةُ متجرٍ حسبَ مساحتِه، ويمكنُ تمثيلُ مساحةِ المتجرِ بالمعادلةِ ${PQ('م=6.1ض^2+6ض')}، حيثُ ض عرضُ المتجرِ بالأمتار. ويمكنُنا استعمالُ التحليلِ إلى العواملِ وخاصيّةِ الضربِ الصفريّ لإيجادِ أبعادِ المتجرِ الممكنة.</p>` },
    { h: 'استعمالُ خاصيّةِ التوزيعِ في التحليل', p: 66, html: `<p>استعملتَ في الفصلِ السابقِ خاصيّةَ التوزيعِ لضربِ وحيدةِ حدٍّ في كثيرةِ حدود: ${PQ('ع(4ع+7)=ع(4ع)+ع(7)=4ع^2+7ع')}. ويمكنُ العملُ عكسيًّا للتعبيرِ عن كثيرةِ حدودٍ بصورةِ حاصلِ ضربِ عاملين: وحيدةِ حدٍّ وكثيرةِ حدود: ${PQ('4ع^2+7ع=ع(4ع+7)')}. ويشتملُ تحليلُ كثيرةِ الحدودِ تحليلُ حدودِها إلى عواملِها الأوّليّة.</p>` },
    { h: '🔧 جرّبْ: إخراجُ العاملِ المشتركِ (إثراء)', tool: el => gcfPolyTool(el) },
    { h: 'التحليلُ بتجميعِ الحدود', p: 67, html: '<p>تُسمّى الطريقةُ التي تُستعملُ فيها خاصيّةُ التوزيعِ لتحليلِ كثيرةِ حدودٍ تتكوّنُ من أربعةِ حدودٍ أو أكثرَ <b>التحليلَ بتجميعِ الحدود</b>؛ لأنّ الحدودَ تُجمَّعُ بطريقةٍ معيّنة، ثم يُحلَّلُ كلُّ تجميعٍ، ثم تُطبَّقُ خاصيّةُ التوزيعِ لإخراجِ عاملٍ مشترك.</p><div class="card" style="background:#f6f9ff"><b>مفهومٌ أساسيّ: التحليلُ بتجميعِ الحدود</b><br>يمكنُ تحليلُ كثيرةِ الحدودِ بتجميعِ الحدودِ إذا تحقّقتْ جميعُ الشروطِ: (١) تتكوّنُ من أربعةِ حدودٍ أو أكثر. (٢) يوجدُ للحدودِ التي يمكنُ تجميعُها معًا عواملُ مشتركة. (٣) يوجدُ عاملان مشتركان متساويان أو أحدُهما نظيرٌ جمعيٌّ للآخر.<br>' + PQ('أس+ب س+أ ص+ب ص=س(أ+ب)+ص(أ+ب)=(س+ص)(أ+ب)') + '</div><p class="meta">من المفيدِ معرفةُ متى تكونُ إحدى ثنائيّتَيِ الحدِّ نظيرًا جمعيًّا للأخرى؛ فمثلًا ' + PQ('6-أ=-1(أ-6)') + '. وللتحقّقِ من صحّةِ التحليلِ اضربِ العواملَ الناتجةَ بعضَها في بعضٍ للحصولِ على العبارةِ الأصليّة.</p>' },
    { h: '🔧 جرّبْ: حلُّ معادلةٍ بالضربِ الصفريّ (إثراء)', tool: el => zeroProdTool(el) },
    { h: 'حلُّ المعادلاتِ بالتحليل', p: 68, html: `<p>يمكنُك حلُّ بعضِ المعادلاتِ بالتحليل. لاحظْ أنّ أحدَ العاملين على الأقلِّ في كلِّ حالةٍ يساوي صفرًا: ${PQ('3(0)=0')} ، ${PQ('(0)(25)=0')}. وتبيّنُ هذه الأمثلةُ <b>خاصيّةَ الضربِ الصفريّ</b>.</p><div class="card" style="background:#f6f9ff"><b>مفهومٌ أساسيّ: خاصيّةُ الضربِ الصفريّ</b><br>إذا كان حاصلُ ضربِ عاملين يساوي صفرًا فيجبُ أن يكونَ أحدُهما على الأقلِّ صفرًا. بالرموز: لأيِّ عددين حقيقيّين أ ، ب، إذا كان أ ب = ٠ فإنّ أ = ٠ ، أو ب = ٠ ، أو أنّ كليهما يساوي صفرًا.</div><p class="meta">سبقَ أن تعلّمتَ أنّ حلَّ المعادلةِ أو جذرَها هو أيُّ قيمةٍ للمتغيّرِ تجعلُها صحيحة. تنبيه: قيمةٌ غيرُ معرَّفة: قد تجدُ أنّه من الأسهلِ حلُّ معادلةٍ بقسمةِ كلِّ طرفٍ منها على متغيّر؛ وبما أنّ قيمةَ المتغيّرِ غيرُ معروفةٍ فقد تقسمُ في هذه الحالةِ على صفر، والقسمةُ على صفرٍ غيرُ معرَّفة.</p>` }],
  examples: [
    EX('مثال ١ (أ)', 66, `استعملْ خاصيّةَ التوزيعِ لتحليلِ ${PQ('27ص^2+18ص')}.`, [['حلِّلْ كلَّ حدّ', PQ('27ص^2=3×3×3×ص×ص') + '<br>' + PQ('18ص=2×3×3×ص')], ['(ق.م.أ)', PQ('3×3×ص=9ص')], ['أعدْ كتابةَ كلِّ حدٍّ باستعمالِ (ق.م.أ)', PQ('27ص^2+18ص=9ص(3ص)+9ص(2)')], ['خاصيّةُ التوزيع', PQ('9ص(3ص+2)')]]),
    EX('مثال ١ (ب)', 66, `استعملْ خاصيّةَ التوزيعِ لتحليلِ ${PQ('-4أ^2ب-8أ ب^2+2أ ب')}.`, [['(ق.م.أ)', PQ('2أ ب')], ['أعدْ كتابةَ كلِّ حدٍّ', PQ('2أ ب(-2أ)-2أ ب(4ب)+2أ ب(1)')], ['خاصيّةُ التوزيع', PQ('2أ ب(-2أ-4ب+1)')]]),
    CF(GFAC('١ (أ)', '15و-3ف')), CF(GFAC('١ (ب)', '7ل^2 ن^2+21ل ن^2-ل ن')),
    EX('مثال ٢ (التحليلُ بتجميعِ الحدود)', 67, `حلِّلْ ${PQ('4ك ر+8ر+3ك+6')}.`, [['العبارةُ الأصليّة', PQ('4ك ر+8ر+3ك+6')], ['جمعُ الحدودِ ذاتِ العواملِ المشتركة', PQ('(4ك ر+8ر)+(3ك+6)')], ['حلِّلْ كلَّ تجميعٍ بإخراجِ (ق.م.أ)', PQ('4ر(ك+2)+3(ك+2)')], ['خاصيّةُ التوزيع (ك + ٢ عاملٌ مشترك)', PQ('(ك+2)(4ر+3)')]]),
    CF(GFAC('٢ (أ)', 'ر ن+5ن-ر-5')), CF(GFAC('٢ (ب)', '3ن ك+15ك-4ن-20')),
    EX('مثال ٣ (العواملُ نظائرُ جمعيّة)', 67, `حلِّلْ ${PQ('2م ك-12م+42-7ك')}.`, [['العبارةُ الأصليّة', PQ('2م ك-12م+42-7ك')], ['جمعُ الحدودِ ذاتِ العواملِ المشتركة', PQ('(2م ك-12م)+(42-7ك)')], ['حلِّلْ كلَّ تجميعٍ بإخراجِ (ق.م.أ)', PQ('2م(ك-6)+7(6-ك)')], ['خاصيّةُ التجميع: ٦ − ك = −١(ك − ٦)', PQ('2م(ك-6)+7[(-1)(ك-6)]')], ['خاصيّةُ التوزيع', PQ('(2م-7)(ك-6)')]]),
    CF(GFAC('٣ (أ)', 'ج-2ج د+8د-4')), CF(GFAC('٣ (ب)', '3ف-2ف^2-18ف+27')),
    EX('مثال ٤ (أ)', 68, `حُلَّ المعادلةَ ${PQ('(2د+6)(3د-15)=0')} وتحقّقْ من صحّةِ الحلّ.`, [['المعادلةُ الأصليّة', PQ('(2د+6)(3د-15)=0')], ['خاصيّةُ الضربِ الصفريّ', PQ('2د+6=0') + ' أو ' + PQ('3د-15=0')], ['حُلَّ كلَّ معادلة', PQ('2د=-6') + ' ← ' + PQ('د=-3') + '؛ ' + PQ('3د=15') + ' ← ' + PQ('د=5')], ['الجذران', '−٣ ، ٥ (تحقّقْ بالتعويضِ في المعادلةِ الأصليّة)']]),
    EX('مثال ٤ (ب)', 68, `حُلَّ المعادلةَ ${PQ('ج^2=3ج')} وتحقّقْ من صحّةِ الحلّ.`, [['المعادلةُ الأصليّة', PQ('ج^2=3ج')], ['اطرحْ ٣ج من الطرفين', PQ('ج^2-3ج=0')], ['حلِّلْ بإخراجِ (ق.م.أ)', PQ('ج(ج-3)=0')], ['خاصيّةُ الضربِ الصفريّ', PQ('ج=0') + ' أو ' + PQ('ج-3=0')], ['الجذران', '٠ ، ٣']]),
    CF(RTS('٤ (أ)', '3ن(ن+2)=0', { v: 'ن' })), CF(RTS('٤ (ب)', '8ب^2-40ب=0', { v: 'ب' })), CF(RTS('٤ (جـ)', 'س^2=-10س')),
    EX('مثال ٥ (رمي السهم)', 69, `يمكنُ تمثيلُ ارتفاعِ سهمٍ بالمعادلةِ ${PQ('ع=-5ن^2+20ن')} حيثُ ع الارتفاعُ بالأمتار، ن الزمنُ بالثواني. إذا أهملنا ارتفاعَ رامي السهم، فبعدَ كم ثانيةٍ يصلُ السهمُ إلى الأرضِ بعدَ إطلاقِه؟`, [['عوِّضْ عن ع بـ ٠', PQ('0=-5ن^2+20ن')], ['حلِّلْ بإخراجِ (ق.م.أ)', PQ('0=-5ن(ن-4)')], ['خاصيّةُ الضربِ الصفريّ', PQ('-5ن=0') + ' أو ' + PQ('ن-4=0')], ['حُلَّ كلَّ معادلة', PQ('ن=0') + ' أو ' + PQ('ن=4')], ['الجواب', 'يصلُ السهمُ إلى الأرضِ بعدَ ٤ ثوانٍ (ن = ٠ لحظةُ الإطلاق).']]),
    CF(RTSM('٥ (قفزُ الأرنب)', `يمكنُ تمثيلُ قفزةِ الأرنبِ بالمعادلةِ ${PQ('ع=5.2ن-5ن^2')} حيثُ ع ارتفاعُ القفزةِ بالمتر، ن الزمنُ بالثواني. أوجدْ قيمةَ ن عندما ع = صفرًا (اكتبْ القيمتين مفصولتين بفاصلة؛ الثانيةُ كسرٌ عشريٌّ أو كسر).`, ['0', '26/25'], { v: 'ن', eq: '5.2ن-5ن^2=0', sol: [PQ('5.2ن-5ن^2=ن(5.2-5ن)=0') + ' ← ن = ٠ أو ن = ٥٫٢ ÷ ٥ = ١٫٠٤ ثانية'] }), { p: 69 })],
  ex: [
    ['✅ تأكّد', 69, at(69, [
      GFAC('١ (مثال ١)', '21ب-15أ'), GFAC('٢', '14ج^2+2ج'), GFAC('٣', '12ل ك^2+6ل^2 ك+2ل^2 ك^2'),
      GFAC('٤ (المثالان ٢، ٣)', 'ن م+2ن+8م+16'), GFAC('٥', 'س ص-7س+7ص-49'), GFAC('٦', '3ب ج-2ب-10+15ج'),
      RTS('٧ (مثال ٤)', '3ك(ك+10)=0', { v: 'ك' }), RTS('٨', '(4م+2)(3م-9)=0', { v: 'م' }), RTS('٩', 'ر^2=14ر', { v: 'ر' }),
      fld('١٠ (مثال ٥، صواريخ)', 'أُطلقَ صاروخٌ إلى أعلى بشكلٍ مستقيمٍ بسرعةٍ ابتدائيّةٍ مقدارُها ٤٢ م/ث، وتمثّلُ المعادلةُ ع = ٤٢ن − ٥ن² ارتفاعَ الصاروخِ (ع) بالأمتارِ فوقَ مستوى سطحِ الأرضِ بعدَ ن ثانية. (أ) ما ارتفاعُ الصاروخِ عندَ عودتِه إلى الأرض؟ (ب) حُلَّ المعادلةَ ٤٢ن − ٥ن² = ٠ (اكتبِ القيمةَ الأكبرَ لـ ن عددًا عشريًّا). (جـ) كم ثانيةً يحتاجُ إليها الصاروخُ كي يعودَ إلى الأرض؟', [['(أ) الارتفاع (م)', 0], ['(ب) قيمتا ن: الصغرى', 0], ['(ب) قيمتا ن: الكبرى', 8.4], ['(جـ) الزمنُ (ث)', 8.4]], { sol: ['عندَ عودتِه إلى الأرضِ ع = ٠', '٤٢ن − ٥ن² = ن(٤٢ − ٥ن) = ٠ ← ن = ٠ أو ن = ٤٢ ÷ ٥ = ٨٫٤', 'يحتاجُ إلى ٨٫٤ ثانية'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 70, at(70, [
      GFAC('١١ (مثال ١)', '16ن-40ص'), GFAC('١٢', '30ف+50س'), GFAC('١٣', '2ك^2+4ك'), GFAC('١٤', '5ع^2+10ع'), GFAC('١٥', '4أ^2 ب^2+2أ^2 ب-10أ ب^2'), GFAC('١٦', '5ج^2 ف-15ج^2 ف^2+5ج^2 ف^3'),
      GFAC('١٧ (المثالان ٢، ٣)', 'أ^2-4أ-24+6أ'), GFAC('١٨', 'ه ل-2ه+5ل-10'), GFAC('١٩', 'س ص-2س-2+ص'), GFAC('٢٠', '24ن ص-18ن+4ص-3'), GFAC('٢١', '3د ن-21د+35-5ن'), GFAC('٢٢', '8ر^2+12ر'), GFAC('٢٣', '21ن ه-3ن-35ه+5'), GFAC('٢٤', 'ل ف+12ل+8ف+96'), GFAC('٢٥', '5ب ر-25ب+2ر-10'), GFAC('٢٦', '2ن و-8و+3ن-12'),
      GFAC('٢٧', '5ج ف^2+ج^2 ف+15ج ف'), GFAC('٢٨', 'ر ف-9ر+9ف-81'), GFAC('٢٩', '18ر^3 ن^2+12ر^2 ن^2-6ر ن^2'), GFAC('٣٠', '16ج ه+24ج-2ه-3'),
      RTS('٣١ (مثال ٤)', '3ب(9ب-27)=0', { v: 'ب' }), RTS('٣٢', '2ن(3ن+3)=0', { v: 'ن' }), RTS('٣٣', '(8ع+4)(5ع+10)=0', { v: 'ع' }), RTS('٣٤', '(7س+3)(2س-6)=0'), RTS('٣٥', 'ب^2=-3ب', { v: 'ب' }), RTS('٣٦', '4أ^2=أ', { v: 'أ' }),
      FAC('٣٧ (أ) (فروسيّة، مثال ٥)', '-5ن^2+5ن', { pre: 'يمكنُ تمثيلُ ارتفاعِ قفزةِ فرسٍ في سباقِ الحواجزِ بالمعادلةِ ع = −٥ن² + ٥ن؛ حيثُ ن الزمنُ بالثواني. اكتبْ عبارةً تمثّلُ الارتفاعَ على صورةِ حاصلِ ضربِ عوامل' }),
      fld('٣٧ (ب، جـ)', 'بالنسبةِ إلى المعادلةِ ع = −٥ن² + ٥ن: (ب) أوجدْ قيمَ ن عندما ع = ٠. (جـ) ما الارتفاعُ الذي يكونُ عليه الفارسُ بعدَ ٣ ثوانٍ من بدايةِ القفز؟ وهل هذا ممكن؟ (اكتبْ الارتفاعَ بالأمتار).', [['(ب) ن الصغرى', 0], ['(ب) ن الكبرى', 1], ['(جـ) الارتفاعُ بعدَ ٣ ثوانٍ (م)', -5 * 9 + 15]], { sol: ['ع = −٥ن(ن − ١) = ٠ ← ن = ٠ أو ن = ١', 'ع(٣) = −٥ × ٩ + ٥ × ٣ = −٣٠ م؛ ارتفاعٌ سالبٌ فهذا غيرُ ممكن، لأنّ القفزةَ تنتهي بعدَ ثانيةٍ واحدة'] }),
      (() => { const h = x => -0.1 * x * x + 12 * x; return fld('٣٨ (هندسةُ عمارة)', 'يمكنُ تمثيلُ إطارِ بوابةِ قوسٍ بالمعادلةِ ص = −٠٫١س² + ١٢س؛ حيثُ س ، ص بالسنتيمتر، ومحورُ السيناتِ يمرُّ بطرفَيِ القوسِ على الأرض. (أ) كوِّنْ جدولًا لارتفاعِ القوسِ إذا كان س = ٠ ، ٢٠ ، ٤٠ ، ٦٠ ، ٨٠ ، ١٠٠ سم (أدخلِ الارتفاعاتِ بالترتيب). (ب) مثِّلْ نقاطَ الجدولِ في المستوى الإحداثيّ ووصلْ بينها لتكوّنَ منحنى يمثّلُ القوس. (جـ) ما أقصى ارتفاعٍ لقوسِ البوابة؟', [['ص عند س = ٢٠', h(20)], ['ص عند س = ٤٠', h(40)], ['ص عند س = ٦٠', h(60)], ['ص عند س = ٨٠', h(80)], ['ص عند س = ١٠٠', h(100)], ['(جـ) أقصى ارتفاع (سم)', h(60)]], { sol: ['ص(٠) = ٠ ، ص(٢٠) = ٢٠٠ ، ص(٤٠) = ٣٢٠ ، ص(٦٠) = ٣٦٠ ، ص(٨٠) = ٣٢٠ ، ص(١٠٠) = ٢٠٠', 'المنحنى متماثلٌ حولَ س = ٦٠ (منتصفِ القوسِ) وأعلى نقطةٍ ص = ٣٦٠ سم؛ ارسمْه بوصلِ النقاط'] }); })(),
      fld('٣٩ (تمثيلاتٌ متعدّدة: طريقةُ الصندوق)', 'لتحليلِ س² + س − ٦: (أ) تحليليًّا: حدِّدْ عددين ناتجُ ضربِهما −٦ وناتجُ جمعِهما ١ (اكتبِ الأكبرَ ثم الأصغر). (جـ) تحليليًّا: بعدَ ملءِ الصندوقِ أوجدْ عواملَ س² + س − ٦: اكتبْ ثابتَ كلٍّ من العاملين (س + ... )(س − ...). (د) لفظيًّا: طبّقِ الطريقةَ نفسَها على س² − ٣س − ٤٠ فاكتبِ الثابتَ الموجبَ ثم السالب.', [['(أ) العددُ الأكبر', 3], ['(أ) العددُ الأصغر', -2], ['(جـ) العاملُ الأوّل س + ...', 3], ['(جـ) العاملُ الثاني س − ...', 2], ['(د) الثابتُ الموجب', 5], ['(د) الثابتُ السالب', -8]], { sol: ['−٦ = ٣ × (−٢) و ٣ + (−٢) = ١ ← س² + س − ٦ = (س + ٣)(س − ٢)', 'س² − ٣س − ٤٠: العددان ٥ و −٨ (ضربُهما −٤٠ ومجموعُهما −٣) ← (س + ٥)(س − ٨)'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 71, at(71, [
      mcq('٤٠ (اكتشفِ الخطأ)', 'يحلُّ كلٌّ من حمد وراشد المعادلةَ ٢م² = ٤م. حمد: قسمَ الطرفين على ٢م فحصلَ على م = ٢. راشد: ٢م² − ٤م = ٠ ← ٢م(م − ٢) = ٠ ← م = ٠ أو م = ٢. أيُّهما إجابتُه صحيحة؟', ['حمد', 'راشد', 'كلاهما', 'ليس أيٌّ منهما'], 1, { sol: ['راشد؛ لأنّ حمدًا قسمَ على م وقد تكونُ م = ٠ فيفقدُ أحدَ الجذرين (م = ٠)'] }),
      open('٤١ (مسألة مفتوحة)', 'اكتبْ كثيرةَ حدودٍ بأربعةِ حدودٍ يمكنُ تحليلُها بتجميعِ الحدود، ثم حلِّلْها.', 'مثال: ' + PQ('س^2+3س+2س+6=(س^2+3س)+(2س+6)=س(س+3)+2(س+3)=(س+2)(س+3)')),
      open('٤٢ (تبرير)', 'في المعادلةِ جـ = أ² − أب، ما قيمُ أ ، ب التي تجعلُ جـ = ٠؟', 'جـ = أ(أ − ب) = ٠ ← أ = ٠ (لأيِّ قيمةٍ لـ ب) أو أ = ب.'),
      open('٤٣ (اكتب)', 'وضِّحْ كيف تحلُّ معادلةً تربيعيّةً باستعمالِ خاصيّةِ الضربِ الصفريّ.', 'أنقلُ كلَّ الحدودِ إلى طرفٍ واحدٍ بحيثُ يصبحُ الطرفُ الآخرُ صفرًا، ثم أحلّلُ الكثيرةَ إلى عوامل، ثم أساوي كلَّ عاملٍ بالصفرِ وأحلُّ كلَّ معادلةٍ على حدة، وأتحقّقُ بالتعويضِ.')])],
    ['📝 تدريبٌ على اختبار', 71, at(71, [
      mcq('٤٤', 'أيُّ مما يأتي يمثّلُ عاملًا لكثيرةِ الحدود ٦ع² − ٣ع − ٢ + ٤ع؟', ['٢ع + ١', '٣ع − ٢', 'ع + ٢', '٢ع − ١'], 3, { sol: ['٦ع² + ع − ٢ = (٢ع − ١)(٣ع + ٢)'] }),
      mcq('٤٥ (هندسة)', 'إذا كانت مساحةُ المثلثِ القائمِ الزاويةِ المبيَّنِ (طولا ضلعَيِ القائمةِ س و٢س) ٥س سم²، فما ارتفاعُه؟', ['٢ سم', '٥ سم', '٨ سم', '١٠ سم'], 3, { sol: ['½ × س × ٢س = س² = ٥س ← س = ٥؛ الارتفاعُ ٢س = ١٠ سم'] })])],
    ['📚 مراجعةٌ تراكميّة (الدرس ٧-١)', 72, at(72, [
      GCFQ('٤٦', ['30أ^2', '50أ ب^2']), GCFQ('٤٧', ['8ج^2 د^3', '16ج^3 د']), GCFQ('٤٨', ['4ص', '18ص^2', '6ص^3']),
      SX('٤٩ (الدرس ٦-١)', '(أ ب^2)(أ^4 ب)', { pre: 'بسِّطْ' }), SX('٥٠', '(-7ج^3 د^4)(4ج د^3)', { pre: 'بسِّطْ' }), SX('٥١', '(9س ص^7)^2', { pre: 'بسِّطْ' }), SX('٥٢', '[(4^2)^3]^2', { pre: 'بسِّطْ' }),
      fnq('٥٣ (مهارة سابقة)', 'حُلَّ المتباينةَ ٣ص − ٤ < −٣٧ وتحقّقْ من صحّةِ الحلّ (اكتبْ ص < عددٍ؛ اكتبِ العددَ فقط).', raw => { const v = parseNum(raw); return isNaN(v) ? { empty: true, msg: 'اكتبِ العدد.' } : { ok: Math.abs(v + 11) < 1e-9 }; }, 'ص < −١١', { kp: 'num', sol: ['٣ص < −٣٣ ← ص < −١١'] })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارة سابقة: ضربُ ثنائيّتَيْ حدّ)', 72, at(72, [
      SX('٥٤', '(ب+5)(ب+2)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٥٥', '(د+4)(د+10)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٥٦', '(ع-1)(ع-8)', { pre: 'أوجدْ ناتجَ الضربِ' }),
      SX('٥٧', '(ج-3)(ج+9)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٥٨', '(س-7)(س-6)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٥٩', '(ه+11)(ه-2)', { pre: 'أوجدْ ناتجَ الضربِ' })])]] };


/* ═════════ معمل الجبر ٧-٣: تحليل ثلاثيّة الحدود ببطاقاتِ الجبر (ص ٧٣–٧٤) ═════════ */
/** أداةُ بطاقاتِ الجبرِ لتحليلِ س² + ب س + جـ: تبحثُ عن مستطيلٍ أبعادُه (س+م) و(س+ن) */
function tilesFactorTool(el, b0 = 4, c0 = 3) {
  let st = { b: b0, c: c0, show: false };
  const u = 20, S = 3 * u;
  const pair = (b, c) => { for (let p = -40; p <= 40; p++) { const q = b - p; if (p * q === c && p <= q) return [p, q]; } return null; };
  const T = (w, h, neg, label, color) => `<span style="display:inline-flex;align-items:center;justify-content:center;box-sizing:border-box;width:${w}px;height:${h}px;border:1px solid #fff;background:${neg ? '#c0392b' : color};color:${color === '#e0b020' && !neg ? '#3a2a00' : '#fff'};font-size:${w > 40 ? 14 : 10}px;font-weight:800">${label}</span>`;
  el.innerHTML = `<div class="row c"><span>الحدُّ الأوسط (ب): <button class="btn s sm" data-d="b-">−</button> <b class="vb"></b> <button class="btn s sm" data-d="b+">+</button></span><span>الحدُّ الثابت (جـ): <button class="btn s sm" data-d="c-">−</button> <b class="vc"></b> <button class="btn s sm" data-d="c+">+</button></span></div><div class="row c"><b class="vp" dir="rtl"></b></div><div class="card tfm" style="min-height:120px;text-align:center;overflow:auto"></div><div class="row c"><button class="btn sm tmk">ركِّبِ المستطيل</button></div><div class="tfx fb" style="text-align:center"></div>`;
  const draw = () => { $('.vb', el).textContent = AR(st.b).replace('-', '−'); $('.vc', el).textContent = AR(st.c).replace('-', '−'); $('.vp', el).innerHTML = PQ(`س^2${st.b ? (st.b > 0 ? '+' : '') + (st.b === 1 ? '' : st.b === -1 ? '-' : st.b) + 'س' : ''}${st.c ? (st.c > 0 ? '+' : '') + st.c : ''}`);
    const out = $('.tfm', el), msg = $('.tfx', el);
    const pile = () => `${T(S, S, false, 'س²', '#2f5d8a')}${Array.from({ length: Math.abs(st.b) }, () => T(u, S, st.b < 0, st.b < 0 ? '−س' : 'س', '#2f8f4a')).join('')}${Array.from({ length: Math.abs(st.c) }, () => T(u, u, st.c < 0, st.c < 0 ? '−١' : '١', '#e0b020')).join('')}`;
    if (!st.show) { out.innerHTML = `<div style="display:flex;flex-wrap:wrap;gap:2px;justify-content:center">${pile()}</div>`; msg.textContent = ''; return; }
    const pr = pair(st.b, st.c);
    if (!pr) { out.innerHTML = `<div style="display:flex;flex-wrap:wrap;gap:2px;justify-content:center">${pile()}</div>`; msg.innerHTML = '✗ لا يمكنُ ترتيبُ البطاقاتِ في مستطيلٍ؛ فثلاثيّةُ الحدودِ هذه <b>غيرُ قابلةٍ للتحليل</b> (أوّليّة).'; return; }
    const [p, q] = pr, np = Math.abs(p), nq = Math.abs(q);
    const cols = `${S}px ${Array.from({ length: np }, () => u + 'px').join(' ')}`, rows = `${S}px ${Array.from({ length: nq }, () => u + 'px').join(' ')}`;
    let cells = T(S, S, false, 'س²', '#2f5d8a'); for (let j = 0; j < np; j++) cells += T(u, S, p < 0, p < 0 ? '−س' : 'س', '#2f8f4a');
    for (let i = 0; i < nq; i++) { cells += T(S, u, q < 0, q < 0 ? '−س' : 'س', '#2f8f4a'); for (let j = 0; j < np; j++) cells += T(u, u, (p < 0) !== (q < 0), (p < 0) !== (q < 0) ? '−١' : '١', '#e0b020'); }
    const pos = (p > 0 ? p : 0) + (q > 0 ? q : 0), neg = (p < 0 ? -p : 0) + (q < 0 ? -q : 0), z = Math.min(pos, neg);
    out.innerHTML = `<div style="display:inline-block;direction:ltr"><div class="meta">${PQ('س' + (p ? (p > 0 ? '+' : '') + p : ''))}</div><div style="display:grid;grid-template-columns:${cols};grid-template-rows:${rows};gap:0;width:max-content;margin:auto">${cells}</div><div class="meta">${PQ('س' + (q ? (q > 0 ? '+' : '') + q : ''))} (الارتفاع)</div></div>`;
    msg.innerHTML = `✓ تكوّنَ مستطيلٌ بُعداهُ ${PQ('س' + (p > 0 ? '+' : '') + p)} و${PQ('س' + (q > 0 ? '+' : '') + q)}${z ? ` (حُذفَ ${AR(z)} من الأزواجِ الصفريّةِ من بطاقاتِ س)` : ''}.<br><b>${PQ(`س^2${st.b ? (st.b > 0 ? '+' : '') + (st.b === 1 ? '' : st.b === -1 ? '-' : st.b) + 'س' : ''}${st.c ? (st.c > 0 ? '+' : '') + st.c : ''}=(س${p > 0 ? '+' : ''}${p})(س${q > 0 ? '+' : ''}${q})`)}</b>`; };
  el.onclick = e => { const b = e.target.closest('button'); if (!b) return; if (b.classList.contains('tmk')) { st.show = true; star(1, 'استعملتَ بطاقاتِ الجبر'); draw(); return; } const d = b.dataset.d; if (!d) return; if (d[0] === 'b') st.b = Math.max(-12, Math.min(12, st.b + (d[1] === '+' ? 1 : -1))); else st.c = Math.max(-12, Math.min(12, st.c + (d[1] === '+' ? 1 : -1))); st.show = false; draw(); };
  draw();
}
units.x7a = { kind: 'lab', title: 'معمل الجبر: تحليل ثلاثيّة الحدود', idea: 'أستعملُ بطاقاتِ الجبرِ لتحليلِ ثلاثيّاتِ الحدودِ على الصورةِ س² + ب س + جـ.',
  vocab: [['بطاقات الجبر', 'بطاقةٌ مربّعةٌ كبيرةٌ تمثّلُ س²، ومستطيلةٌ تمثّلُ س، وصغيرةٌ تمثّلُ ١؛ واللونُ المختلفُ للسالب.']],
  intro: [{ h: 'فكرةُ التحليلِ ببطاقاتِ الجبر', p: 73, html: '<p>يمكنُك استعمالُ بطاقاتِ الجبرِ لتحليلِ ثلاثيّاتِ الحدود. فإذا مثّلتَ كثيرةَ الحدودِ مساحةَ مستطيلٍ مكوَّنٍ من بطاقاتِ الجبر، فإنّ بُعديه يمثّلان عاملين لكثيرةِ الحدود، أمّا إذا لم يكنْ بالإمكانِ تكوينُ مستطيلٍ يمثّلُ ثلاثيّةَ الحدودِ فإنّ ثلاثيّةَ الحدودِ تكونُ غيرَ قابلةٍ للتحليل.</p>' },
    { h: '🧩 جرّبْ بطاقاتِ الجبرِ لتحليلِ ثلاثيّةِ حدود (إثراء)', tool: el => tilesFactorTool(el) }],
  examples: [
    EX('نشاط ١: تحليلُ س² + ٤س + ٣', 73, `استعملْ بطاقاتِ الجبرِ لتحليلِ ${PQ('س^2+4س+3')}.`, [['الخطوة ١', 'مثّلْ س² + ٤س + ٣ ببطاقاتِ الجبر: بطاقةُ س² و٤ بطاقاتِ س و٣ بطاقاتِ ١.'], ['الخطوة ٢', 'ضعْ بطاقةَ س² في زاويةِ لوحةِ الضرب، ورتِّبْ بطاقاتِ العددِ ١ لتكوِّنَ مستطيلًا. بما أنّ ٣ عددٌ أوّليّ فيمكنُ ترتيبُ البطاقاتِ الثلاثِ بمستطيلٍ بطريقةٍ واحدةٍ هي ١ في ٣.'], ['الخطوة ٣', 'أكملْ تكوينَ المستطيلِ ببطاقاتِ س؛ فيكونُ عرضُ المستطيلِ س + ١ وطولُه س + ٣.'], ['الناتج', PQ('س^2+4س+3=(س+1)(س+3)')]]),
    FAC('نشاط ١ (تحقّق)', 'س^2+4س+3', { p: 73 }),
    EX('نشاط ٢: تحليلُ س² + ٨س + ١٢', 73, `استعملْ بطاقاتِ الجبرِ لتحليلِ ${PQ('س^2+8س+12')}.`, [['الخطوة ١', 'مثّلْ س² + ٨س + ١٢ ببطاقاتِ الجبر.'], ['الخطوة ٢', 'ضعْ بطاقةَ س² في زاويةِ لوحةِ الضربِ ورتِّبْ بطاقاتِ العددِ ١ لتكوّنَ مستطيلًا. بما أنّ ١٢ = ٣ × ٤ فحاولْ إنشاءَ مستطيلٍ أبعادُه ٣ و٤، وحاولْ إكمالَ الشكلِ العامِّ لمستطيلٍ باستعمالِ بطاقاتِ س؛ ثم لاحظْ أنّ هناك بطاقاتٍ إضافيّة.'], ['الخطوة ٣', 'رتِّبْ بطاقاتِ العددِ ١ بمستطيلٍ أبعادُه ٢ و٦ ثم أكملِ المستطيل؛ وفي هذه الحالةِ تكونُ قد استعملتَ جميعَ بطاقاتِ س لتكوينِ المستطيل. ويكونُ عرضُ المستطيلِ س + ٢ وطولُه س + ٦.'], ['الناتج', PQ('س^2+8س+12=(س+2)(س+6)')]]),
    FAC('نشاط ٢ (تحقّق)', 'س^2+8س+12', { p: 73 }),
    EX('نشاط ٣: تحليلُ س² − ٥س + ٦', 74, `استعملْ بطاقاتِ الجبرِ لتحليلِ ${PQ('س^2-5س+6')}.`, [['الخطوة ١', 'مثّلْ س² − ٥س + ٦: بطاقةُ س² و٥ بطاقاتِ (−س) و٦ بطاقاتِ ١.'], ['الخطوة ٢', 'ضعْ بطاقةَ س² في زاويةِ لوحةِ الضرب، ورتِّبْ بطاقاتِ العددِ ١ لتكوّنَ مستطيلًا أبعادُه ٢ و٣.'], ['الخطوة ٣', 'أكملْ تكوينَ المستطيلِ ببطاقاتِ −س؛ فيكونُ عرضُه س − ٢ وطولُه س − ٣.'], ['الناتج', PQ('س^2-5س+6=(س-2)(س-3)')]]),
    FAC('نشاط ٣ (تحقّق)', 'س^2-5س+6', { p: 74 }),
    EX('نشاط ٤: تحليلُ س² − ٤س − ٥', 74, `استعملْ بطاقاتِ الجبرِ لتحليلِ ${PQ('س^2-4س-5')}.`, [['الخطوة ١', 'مثّلْ س² − ٤س − ٥: بطاقةُ س² و٤ بطاقاتِ (−س) و٥ بطاقاتِ (−١).'], ['الخطوة ٢', 'ضعْ بطاقةَ س² في زاويةِ لوحةِ الضرب، ورتِّبْ بطاقاتِ العددِ −١ لتكوّنَ مستطيلًا أبعادُه ١ و٥.'], ['الخطوة ٣', 'ضعْ بطاقاتِ −س كما في الشكل. وتذكّرْ أنّه يمكنُ إضافةُ أزواجٍ صفريّةٍ دونَ تغييرِ قيمةِ كثيرةِ الحدود؛ وفي هذه الحالةِ أضفْ زوجًا صفريًّا من البطاقاتِ −س ، س.'], ['الناتج', PQ('س^2-4س-5=(س+1)(س-5)')]]),
    FAC('نشاط ٤ (تحقّق)', 'س^2-4س-5', { p: 74 })],
  ex: [['التمثيلُ والتحليل', 74, at(74, [
    FAC('١', 'س^2+3س+2'), FAC('٢', 'س^2+6س+8'), FAC('٣', 'س^2+3س-4'), FAC('٤', 'س^2-7س+12'),
    QYN('٥', 'س^2+3س+6', { pre: 'استعملِ الرسمَ بمخطّطٍ لتبيّنَ إذا كانتْ ثلاثيّةُ الحدودِ قابلةً للتحليلِ أم لا' }), QYN('٦', 'س^2-5س-6', { pre: 'استعملِ الرسمَ بمخطّطٍ لتبيّنَ إذا كانتْ ثلاثيّةُ الحدودِ قابلةً للتحليلِ أم لا' }), QYN('٧', 'س^2-4', { pre: 'استعملِ الرسمَ بمخطّطٍ لتبيّنَ إذا كانتْ ثلاثيّةُ الحدودِ قابلةً للتحليلِ أم لا' }), QYN('٨', 'س^2-س-4', { pre: 'استعملِ الرسمَ بمخطّطٍ لتبيّنَ إذا كانتْ ثلاثيّةُ الحدودِ قابلةً للتحليلِ أم لا' }),
    open('٩ (اكتب)', 'كيف يمكنُك استعمالُ بطاقاتِ الجبرِ لتحديدِ إذا كانتْ ثلاثيّةُ الحدودِ قابلةً للتحليل؟', 'أمثّلُ ثلاثيّةَ الحدودِ ببطاقاتِ الجبرِ ثم أحاولُ ترتيبَ جميعِ البطاقاتِ (مع إمكانِ إضافةِ أزواجٍ صفريّةٍ) في مستطيلٍ؛ فإن أمكنَ تكوينُ مستطيلٍ فإنّ بُعديه عاملان للثلاثيّة، وإن لم يمكنْ فهي غيرُ قابلةٍ للتحليل.')]) ]] };


/** أداةُ البحثِ عن العددين م، ن: م + ن = ب ، م × ن = جـ (إثراء) */
function mnTool(el, b0 = 7, c0 = 12) {
  let st = { b: b0, c: c0 };
  el.innerHTML = `<div class="row c"><span>ب: <button class="btn s sm" data-d="b-">−</button> <b class="vb"></b> <button class="btn s sm" data-d="b+">+</button></span><span>جـ: <button class="btn s sm" data-d="c-">−</button> <b class="vc"></b> <button class="btn s sm" data-d="c+">+</button></span></div><div class="card mno" style="line-height:2;overflow:auto"></div>`;
  const draw = () => { $('.vb', el).textContent = AR(st.b).replace('-', '−'); $('.vc', el).textContent = AR(st.c).replace('-', '−'); const c = st.c, b = st.b, o = $('.mno', el); if (!c) { o.innerHTML = 'اختر جـ ≠ ٠.'; return; }
    const rows = []; for (let m = 1; m <= Math.abs(c); m++) if (Math.abs(c) % m === 0) { for (const sg of (c > 0 ? [1, -1] : [1])) { const p = c > 0 ? sg * m : m, q = c / p; if (c > 0 || true) rows.push([p, q]); } if (c < 0) rows.push([-m, -c / -m]); }
    const seen = new Set(), R2 = []; rows.forEach(([p, q]) => { const k = [p, q].sort().join(); if (!seen.has(k) && p * q === c) { seen.add(k); R2.push([Math.min(p, q), Math.max(p, q)]); } });
    const hit = R2.find(([p, q]) => p + q === b);
    o.innerHTML = `<table style="margin:auto;border-collapse:collapse"><tr><th style="padding:2px 12px">عاملا ${AR(c).replace('-', '−')}</th><th style="padding:2px 12px">مجموعُهما</th></tr>${R2.map(([p, q]) => `<tr style="${p + q === b ? 'background:#e4f4e4;font-weight:700' : ''}"><td style="padding:2px 12px">${sgn(p)} ، ${sgn(q)}</td><td style="padding:2px 12px">${sgn(p + q)}</td></tr>`).join('')}</table>${hit ? `<div>✓ العددان <b>${sgn(hit[0])}</b> و<b>${sgn(hit[1])}</b> ← ${PQ(`س^2${b ? (b > 0 ? '+' : '') + (b === 1 ? '' : b === -1 ? '-' : b) + 'س' : ''}+(${c})`.replace('+(-', '-').replace('+(', '+').replace(')', ''))} = ${PQ(`(س${hit[0] > 0 ? '+' : ''}${hit[0]})(س${hit[1] > 0 ? '+' : ''}${hit[1]})`)}</div>` : '<div>✗ لا يوجدُ عددان مجموعُهما ب وناتجُ ضربِهما جـ ← الثلاثيّةُ غيرُ قابلةٍ للتحليل (أوّليّة).</div>'}`; };
  el.onclick = e => { const b = e.target.closest('button[data-d]'); if (!b) return; const d = b.dataset.d; if (d[0] === 'b') st.b = Math.max(-30, Math.min(30, st.b + (d[1] === '+' ? 1 : -1))); else { st.c += d[1] === '+' ? 1 : -1; if (!st.c) st.c += d[1] === '+' ? 1 : -1; st.c = Math.max(-48, Math.min(48, st.c)); } draw(); };
  draw();
}
GN.tri1 = 'تحليلُ س² + ب س + جـ'; GN.triq = 'حلُّ معادلةٍ تربيعيّةٍ بالتحليل';
/** يبني (س+م)(س+ن) مع أمثلةٍ بعواملَ صحيحةٍ مختلفةِ الإشارات */
const monic = (m, n, v = 'س') => { const o = pstr(pmul(parse(`${v}+(${m})`), parse(`${v}+(${n})`))); return o; };
G.tri1 = () => { const m = nz(-9, 9), n = nz(-9, 9), v = pick(['س', 'ص', 'ن', 'م', 'ك']); const orig = monic(m, n, v); const want = `(${v}${m > 0 ? '+' : ''}${m})(${v}${n > 0 ? '+' : ''}${n})`; return genFac('', orig, want, { skill: 'tri1' }); };
G.triq = () => { const m = nz(-9, 9), n = nz(-9, 9), v = pick(['س', 'ص', 'ن', 'م']); const orig = monic(m, n, v) + '=0'; return RTSM('', `حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ: ${PQ(orig)}`, uniq([String(-m), String(-n)]), { v, eq: orig, skill: 'triq' }); };

/* ═════════ ٧-٣ المعادلات التربيعيّة: س² + ب س + جـ = ٠ (ص ٧٥–٨١) ═════════ */
units['7-3'] = { kind: 'lesson', title: 'المعادلاتُ التربيعيّة: س² + ب س + جـ = ٠', gens: ['tri1', 'triq'], idea: 'أحلّلُ ثلاثيّاتِ الحدودِ على الصورةِ س² + ب س + جـ، وأحلُّ المعادلاتِ التربيعيّةَ على الصورةِ س² + ب س + جـ = ٠.',
  vocab: [['المعادلة التربيعية', 'معادلةٌ يمكنُ كتابتُها على الصورةِ القياسيّةِ أ س² + ب س + جـ = ٠ حيثُ أ ≠ ٠.']],
  intro: [{ h: 'لماذا؟ بركةُ السباحة', p: 75, html: '<p>بركةُ سباحةٍ سطحُها مستطيلٌ، يُرادُ وضعُ سياجٍ حولَها طولُه ٢٤ م. إذا كانتْ مساحةُ سطحِ البركةِ ٣٦ م²، فما بُعداها؟ لحلِّ هذه المسألةِ يجبُ إيجادُ عددين حاصلُ ضربِهما ٣٦ ومجموعُهما ١٢ (نصفُ محيطِ البركة).</p>' },
    { h: 'تحليلُ س² + ب س + جـ', p: 75, html: `<p>تعلّمتَ كيف تضربُ ثنائيّتَيِ حدٍّ باستعمالِ طريقةِ التوزيعِ بالترتيب، على أن تكونَ كلُّ ثنائيّةِ حدٍّ منهما عاملًا لناتجِ الضرب. ويمكنُ استعمالُ نمطِ ضربِ ثنائيّتَيِ الحدِّ لتحليلِ أنواعٍ معيّنةٍ من ثلاثيّاتِ الحدود:</p><p>${PQ('(س+3)(س+4)=س^2+4س+3س+12=س^2+7س+12')}</p><p>لاحظْ أنّ معاملَ الحدِّ الأوسطِ ٧ هو مجموعُ العددين ٣ و٤، والحدَّ الأخيرَ ١٢ هو ناتجُ ضربِهما. وبصورةٍ عامّة: ${PQ('(س+م)(س+ن)=س^2+(م+ن)س+م ن')}، أي ب = م + ن ، جـ = م ن.</p><div class="card" style="background:#f6f9ff"><b>مفهومٌ أساسيّ: تحليلُ س² + ب س + جـ</b><br>لتحليلِ ثلاثيّةِ حدودٍ على الصورةِ س² + ب س + جـ، أوجدْ عددين صحيحين م ، ن مجموعُهما ب وناتجُ ضربِهما جـ، ثم اكتبْ س² + ب س + جـ على الصورةِ (س + م)(س + ن). مثال: ${PQ('س^2+6س+8=(س+2)(س+4)')} لأنّ ٢ + ٤ = ٦ ، ٢ × ٤ = ٨.</div><p class="meta">يكونُ لعاملَيْ جـ الإشارةُ نفسُها عندما تكونُ جـ موجبة، ويعتمدُ كونُ العاملين موجبين أو سالبين على إشارةِ ب؛ فإذا كانتْ ب موجبةً فالعاملان موجبان، وإذا كانتْ سالبةً فالعاملان سالبان. وعندما تكونُ جـ سالبةً يكونُ لعاملَيْها إشارتان مختلفتان، والعاملُ ذو القيمةِ المطلقةِ الأكبر له إشارةُ ب نفسِها.</p>` },
    { h: '🔧 جرّبْ: ابحثْ عن م ، ن (إثراء)', tool: el => mnTool(el) },
    { h: 'حلُّ المعادلاتِ بالتحليل', p: 77, html: `<p>يمكنُ كتابةُ المعادلاتِ التربيعيّةِ على الصورةِ القياسيّةِ ${PQ('أس^2+ب س+ج=0')} حيثُ أ ≠ ٠، ويمكنُ حلُّ بعضِ هذه المعادلاتِ بالتحليلِ ثم استعمالِ خاصيّةِ الضربِ الصفريّ.</p>` }],
  examples: [
    EX('مثال ١ (ب وجـ موجبتان)', 76, `حلِّلْ ${PQ('س^2+9س+20')}.`, [['اختر العاملين', 'بما أنّ جـ = ٢٠ ، ب = ٩ موجبان فالعاملان موجبان مجموعُهما ٩ وناتجُ ضربِهما ٢٠. عواملُ ٢٠: (١، ٢٠) مجموعُهما ٢١؛ (٢، ١٠) مجموعُهما ١٢؛ (٤، ٥) مجموعُهما ٩.'], ['اكتبِ القاعدة', 'م = ٤ ، ن = ٥ ← ' + PQ('س^2+9س+20=(س+4)(س+5)')], ['تحقّقْ بالضرب', PQ('(س+4)(س+5)=س^2+5س+4س+20=س^2+9س+20')]]),
    CF(FAC('١ (أ)', 'د^2+11د+24'), { p: 76 }), CF(FAC('١ (ب)', 'ن^2+10ن+9'), { p: 76 }),
    EX('مثال ٢ (ب سالبة، جـ موجبة)', 76, `حلِّلْ ${PQ('س^2-8س+12')}.`, [['اختر العاملين', 'بما أنّ جـ = ١٢ موجبةٌ وب = −٨ سالبة فيجبُ إيجادُ عاملين سالبين مجموعُهما −٨ وحاصلُ ضربِهما ١٢: (−١، −١٢) مجموعُهما −١٣؛ (−٢، −٦) مجموعُهما −٨؛ (−٣، −٤) مجموعُهما −٧.'], ['اكتبِ القاعدة', 'م = −٢ ، ن = −٦ ← ' + PQ('س^2-8س+12=(س-2)(س-6)')]]),
    CF(FAC('٢ (أ)', 'م^2-22م+21'), { p: 76 }), CF(FAC('٢ (ب)', 'و^2-11و+28'), { p: 76 }),
    EX('مثال ٣ (أ) (جـ سالبة)', 77, `حلِّلْ ${PQ('س^2+2س-15')}.`, [['اختر العاملين', 'جـ = −١٥ سالبةٌ فالعاملان مختلفا الإشارة، وب = ٢ موجبةٌ فالعاملُ ذو القيمةِ المطلقةِ الأكبرِ موجب. عواملُ −١٥: (−١، ١٥) مجموعُهما ١٤؛ (−٣، ٥) مجموعُهما ٢.'], ['اكتبِ القاعدة', 'م = −٣ ، ن = ٥ ← ' + PQ('س^2+2س-15=(س-3)(س+5)')]]),
    EX('مثال ٣ (ب)', 77, `حلِّلْ ${PQ('س^2-7س-18')}.`, [['اختر العاملين', 'جـ = −١٨ ، ب = −٧: العاملان مختلفا الإشارة والأكبرُ قيمةً مطلقةً سالب. عواملُ −١٨: (١، −١٨) مجموعُهما −١٧؛ (٢، −٩) مجموعُهما −٧ ✓؛ (٣، −٦) مجموعُهما −٣.'], ['اكتبِ القاعدة', 'م = ٢ ، ن = −٩ ← ' + PQ('س^2-7س-18=(س+2)(س-9)')]]),
    CF(FAC('٣ (أ)', 'ص^2+13ص-48'), { p: 77 }), CF(FAC('٣ (ب)', 'ر^2-2ر-24'), { p: 77 }),
    EX('مثال ٤ (حلُّ المعادلةِ بالتحليل)', 78, `حُلَّ المعادلةَ ${PQ('س^2+6س=27')} وتحقّقْ من صحّةِ الحلّ.`, [['اطرحْ ٢٧ من الطرفين', PQ('س^2+6س-27=0')], ['حلِّلْ إلى العوامل', PQ('(س-3)(س+9)=0')], ['خاصيّةُ الضربِ الصفريّ', PQ('س-3=0') + ' أو ' + PQ('س+9=0')], ['حُلَّ كلَّ معادلة', PQ('س=3') + ' أو ' + PQ('س=-9')], ['تحقّقْ', 'بالتعويضِ: ٣² + ٦ × ٣ = ٩ + ١٨ = ٢٧ ✓ ، (−٩)² + ٦ × (−٩) = ٨١ − ٥٤ = ٢٧ ✓']]),
    CF(RTS('٤ (أ)', 'ع^2-3ع=70', { v: 'ع' }), { p: 78 }), CF(RTS('٤ (ب)', 'س^2+3س-18=0'), { p: 78 }),
    EX('مثال ٥ (تصميم: حلُّ المسألةِ بالتحليل)', 78, 'يصمّمُ سعيدٌ لوحةَ إعلانٍ لبيعِ أقراصٍ مدمجةٍ لتعلّمِ الرياضيّات. إذا كان ارتفاعُ الجزءِ العلويِّ من اللوحةِ ٤ بوصات، ويزيدُ طولُ باقي اللوحةِ عن عرضِها بـ ٢ بوصة، ومساحةُ اللوحةِ ٦١٦ بوصةً مربّعة، فأوجدْ عرضَ اللوحة.', [['افهم', 'يجبُ إيجادُ عرضِ اللوحة.'], ['خطِّطْ', 'المساحةُ = العرضُ × الطول.'], ['حُلَّ', 'عرضُ اللوحة = ص ، الطولُ = ص + ٢ + ٤ = ص + ٦.<br>' + PQ('ص(ص+6)=616') + ' ← ' + PQ('ص^2+6ص-616=0') + ' ← ' + PQ('(ص+28)(ص-22)=0') + ' ← ص = −٢٨ أو ص = ٢٢. بما أنّ الأبعادَ لا يمكنُ أن تكونَ سالبةً فالعرضُ = ٢٢ بوصة.'], ['تحقّقْ', '٢٢ × (٢٢ + ٦) = ٢٢ × ٢٨ = ٦١٦ بوصةً مربّعة ✓']]),
    CF(num('٥ (هندسة)', 'متوازي أضلاعٍ ارتفاعُه أقلُّ من قاعدتِه بـ ١٨ سم، ومساحتُه ١٧٥ سم². فما ارتفاعُه؟', 7, { unit: 'سم', sol: ['ع(ع + ١٨) = ١٧٥ ← ع² + ١٨ع − ١٧٥ = ٠ ← (ع + ٢٥)(ع − ٧) = ٠ ← ع = ٧ سم (يُرفضُ −٢٥)'] }), { p: 78 })],
  ex: [
    ['✅ تأكّد', 79, at(79, [
      FAC('١ (الأمثلة ١-٣)', 'س^2+14س+24'), FAC('٢', 'ص^2-7ص-30'), FAC('٣', 'ن^2+4ن-21'), FAC('٤', 'م^2-15م+50'),
      RTS('٥ (مثال ٤)', 'س^2-4س-21=0'), RTS('٦', 'ن^2-3ن+2=0', { v: 'ن' }), RTS('٧', 'س^2-15س+54=0'), RTS('٨', 'س^2+12س=-32'), RTS('٩', 'س^2-س-72=0'), RTS('١٠', 'س^2-10س=-24'),
      fld('١١ (مثال ٥، إطارُ صورة)', 'اشترتْ لطيفةُ إطارًا لصورة، إلا أنّ الصورةَ كانتْ أكبرَ من الإطار، لذا فإنّها بحاجةٍ إلى تصغيرِ طولِ الصورةِ وعرضِها بالمقدارِ نفسِه على أن تصبحَ مساحتُها نصفَ مساحتِها الأصليّة. فإذا كان بُعدا الصورةِ الأصليّةِ ١٢ ، ١٦ سم، فما بُعدا الصورةِ المصغَّرة؟ (اكتبِ البُعدَ الأصغرَ ثم الأكبر).', [['البُعدُ الأصغر (سم)', 8], ['البُعدُ الأكبر (سم)', 12]], { sol: ['(١٢ − س)(١٦ − س) = ٩٦ ← س² − ٢٨س + ٩٦ = ٠ ← (س − ٤)(س − ٢٤) = ٠ ← س = ٤ (يُرفضُ ٢٤)', 'البُعدان: ١٢ − ٤ = ٨ سم ، ١٦ − ٤ = ١٢ سم'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 79, at(79, [
      FAC('١٢ (الأمثلة ١-٣)', 'س^2+17س+42'), FAC('١٣', 'ص^2-17ص+72'), FAC('١٤', 'أ^2+8أ-48'), FAC('١٥', 'ن^2-2ن-35'), FAC('١٦', 'ه^2+15ه+44'), FAC('١٧', 'س^2-22س+40'),
      RTS('١٨ (مثال ٤)', 'س^2-7س+12=0'), RTS('١٩', 'ص^2+ص=20', { v: 'ص' }), RTS('٢٠', 'س^2-6س=27'), RTS('٢١', 'ج^2+10ج+9=0', { v: 'ج' }), RTS('٢٢', 'ن^2-120=7ن', { v: 'ن' }), RTS('٢٣', 'ه^2+48=16ه', { v: 'ه' }),
      fld('٢٤ (هندسة، مثال ٥)', 'مساحةُ مثلثٍ ٣٦ سم²، ويزيدُ ارتفاعُه ٦ سم على طولِ قاعدتِه. فما ارتفاعُه؟ وما طولُ قاعدتِه؟', [['طولُ القاعدة (سم)', 6], ['الارتفاعُ (سم)', 12]], { sol: ['½ ق (ق + ٦) = ٣٦ ← ق² + ٦ق − ٧٢ = ٠ ← (ق + ١٢)(ق − ٦) = ٠ ← ق = ٦ سم (يُرفضُ −١٢) والارتفاعُ ١٢ سم'] }),
      XA('٢٥ (هندسة)', 'تمثّلُ العبارةُ (س² − ٤س − ١٢) سم² مساحةَ مستطيلٍ طولُه (س + ٢) سم. فما عرضُه؟ (اكتبْ عبارةً بدلالةِ س).', 'س-6', { free: true, paren: true, sol: [PQ('س^2-4س-12=(س+2)(س-6)') + ' ← العرضُ س − ٦ سم'] }),
      FAC('٢٦', 'ك^2+11ك ر+18ر^2'), FAC('٢٧', 'س^2-6س ص+5ص^2'), FAC('٢٨', 'أ^2+10أ ب-39ب^2'),
      fld('٢٩ (سباحة)', 'يزيدُ طولُ حوضِ سباحةٍ دوليٍّ مستطيلِ الشكلِ ٢٩ مترًا عن عرضِه، ومساحةُ سطحِه ١٠٥٠ م². (أ) عرِّفْ متغيّرًا، واكتبْ معادلةً تمثّلُ مساحةَ سطحِه: العرضُ = ع، فالمعادلةُ ع(ع + ٢٩) = ١٠٥٠ وهي ع² + ٢٩ع − ١٠٥٠ = ٠ (اكتبْ معاملَ الحدِّ الثابت). (ب) حُلَّ المعادلةَ (اكتبِ الجذرَ الموجبَ ثم السالب). (جـ) فسّرِ الإجابتين وهل هناك معنًى لكلٍّ منهما؟ (اكتبْ طولَ الحوض).', [['(أ) الحدُّ الثابتُ في المعادلةِ القياسيّة', -1050], ['(ب) الجذرُ الموجب', 21], ['(ب) الجذرُ السالب', -50], ['(جـ) طولُ الحوضِ (م)', 50]], { sol: ['ع² + ٢٩ع − ١٠٥٠ = (ع + ٥٠)(ع − ٢١) = ٠ ← ع = ٢١ أو ع = −٥٠', 'العرضُ ٢١ م فالطولُ ٥٠ م. الجذرُ −٥٠ لا معنى له هنا لأنّ الطولَ لا يكونُ سالبًا'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 80, at(80, [
      XA('٣٠ (هندسة)', 'اكتبْ عبارةً تمثّلُ محيطَ المستطيلِ الذي مساحتُه م = س² + ١٣س − ٩٠.', '4س+26', { sol: ['م = (س + ١٨)(س − ٥) ← المحيطُ = ٢[(س + ١٨) + (س − ٥)] = ٢(٢س + ١٣) = ٤س + ٢٦'] }),
      ...(() => { const rows = [['(٢س + ٣)(س + ٤)', [2, 3], [1, 4]], ['(٣س + ٥)(س + ١)', [3, 5], [1, 1]], ['(٢س − ١)(٤س + ١)', [2, -1], [4, 1]], ['(٣س − ٢)(٤س + ٥)', [3, -2], [4, 5]]]; return [fld('٣١ (تمثيلاتٌ متعدّدة: جدوليًّا)', 'انقلِ الجدولَ ثم أكملْه: لكلِّ حاصلِ ضربِ ثنائيّتَيْ حدٍّ ' + rows.map(r => r[0]).join('، ') + ' أوجدْ أ × جـ للصورةِ أس² + ب س + جـ بعدَ الضرب. (اكتبْ ناتجَ أ × جـ لكلِّ صفٍّ بالترتيب)', rows.map(([t, [a1, b1], [a2, b2]], i) => [`أ × جـ للصفّ ${AR(i + 1)}`, a1 * a2 * b1 * b2]), { sol: rows.map(([t, [a1, b1], [a2, b2]]) => `${t} = ${a1 * a2}س² + ${a1 * b2 + a2 * b1}س + ${b1 * b2}`.replace('+ -', '− ') + ` ← أ × جـ = ${a1 * a2 * b1 * b2} ، م + ن = ${a1 * b2 + a2 * b1} ، م × ن = ${a1 * a2 * b1 * b2}`) }), open('٣١ (ب، جـ، د)', 'تحليليًّا: كيف يرتبطُ العددان م ، ن بالعددين أ ، جـ؟ وكيف يرتبطان بالعددِ ب؟ لفظيًّا: صفْ إجراءً يمكنُ استعمالُه لتحليلِ كثيرةِ حدودٍ على الصورةِ أس² + ب س + جـ.', 'م × ن = أ × جـ ، وم + ن = ب. الإجراء: أضربُ أ في جـ، وأبحثُ عن عددين ناتجُ ضربِهما أ × جـ ومجموعُهما ب، ثم أكتبُ الحدَّ الأوسطَ مجموعًا لحدّين معاملاهما م ، ن وأحلّلُ بالتجميع.')]; })(),
      mcq('٣٢ (اكتشفِ الخطأ)', 'حلّلَ كلٌّ من ماجد وخليل العبارةَ س² + ٦س − ١٦: ماجد: (س + ٢)(س − ٨) ، خليل: (س − ٢)(س + ٨). أيُّهما إجابتُه صحيحة؟', ['ماجد', 'خليل', 'كلاهما', 'لا أحد'], 1, { sol: ['(س − ٢)(س + ٨) = س² + ٨س − ٢س − ١٦ = س² + ٦س − ١٦ ✓؛ أمّا (س + ٢)(س − ٨) = س² − ٦س − ١٦ فلا'] }),
      ...[['٣٣ (تحدٍّ)', 'س^2+هـ س-19', 'س^2+ه س-19', c => [].concat(...[1, -1, 19, -19].filter(p => p !== 0).map(p => [p + c / p]))], ['٣٤', 'س^2+ه س+14', 'س^2+ه س+14', c => [].concat(...[1, 2, 7, 14, -1, -2, -7, -14].map(p => [p + c / p]))]].map(([tag, shown, key, f], k) => { const c = k === 0 ? -19 : 14; const vals = uniq(f(c)).sort((a, b) => a - b); return lst(tag, `أوجدْ جميعَ قيمِ هـ التي تجعلُ كثيرةَ الحدودِ ${PQ(shown.replace('هـ', 'ه'))} قابلةً للتحليلِ باستعمالِ الأعدادِ الصحيحة (اكتبْ القيمَ مفصولةً بفاصلةٍ بأيِّ ترتيب).`, vals, { unordered: true, sol: ['القيمُ هي مجاميعُ أزواجِ عواملِ ' + AR(c).replace('-', '−') + ': ' + vals.map(v => sgn(v)).join('، ')] }); }),
      (() => { const vals = []; for (let m = 1; m <= 40; m++) for (let n = m; n <= 40; n++) if (m + n === 8 && m * n > 0) vals.push(m * n); const hs = uniq(vals).sort((a, b) => a - b); return lst('٣٥ (تحدٍّ)', 'أوجدْ جميعَ قيمِ هـ (هـ > ٠) التي تجعلُ كثيرةَ الحدودِ س² − ٨س + هـ قابلةً للتحليلِ باستعمالِ الأعدادِ الصحيحة (اكتبْها مفصولةً بفاصلةٍ بأيِّ ترتيب).', hs, { unordered: true, sol: ['العاملان سالبان مجموعُهما −٨: (−١، −٧) ← ٧ ؛ (−٢، −٦) ← ١٢ ؛ (−٣، −٥) ← ١٥ ؛ (−٤، −٤) ← ١٦'] }); })(),
      FAC('٣٦ (تحدٍّ)', '(4ص-5)^2+3(4ص-5)-70', { sol: ['افرضْ ع = ٤ص − ٥: ع² + ٣ع − ٧٠ = (ع + ١٠)(ع − ٧) ← (٤ص + ٥)(٤ص − ١٢) = ٤(٤ص + ٥)(ص − ٣)'] })])],
    ['📝 تدريبٌ على اختبار', 80, at(80, [
      mcq('٣٧ (هندسة)', 'ما العبارةُ التي تمثّلُ طولَ المستطيلِ المجاورِ إذا كانتْ مساحتُه س² − ٣س − ١٨ وعرضُه س + ٣؟', ['س + ٥', 'س + ٦', 'س − ٦', 'س − ٥'], 2, { sol: ['س² − ٣س − ١٨ = (س + ٣)(س − ٦) ← الطولُ س − ٦'] }),
      mcq('٣٨', 'إذا كان الفرقُ بين ٢١ والعددِ ن هو ٦، فما المعادلةُ التي تبيّنُ هذه العلاقة؟', ['٢١ − ن = ٦', '٢١ن = ٦', '٢١ + ن = ٦', 'ن − ٦ = ٢١'], 0, { sol: ['الفرقُ بين ٢١ والعددِ ن: ٢١ − ن = ٦'] })])],
    ['📚 مراجعةٌ تراكميّة (الدرس ٧-٢)', 81, at(81, [
      GFAC('٣٩', '2م^3 ل^2-16م ل^2+8م ل'), GFAC('٤٠', '2أ س+6س ج+ب أ+3ب ج'), GFAC('٤١', 'س^2-س ص-س ص+ص^2'),
      (() => { const ok = [[20, 20], [30, 20], [30, 30], [20, 15], [22, 30]].map(([a, b], i) => [i + 1, [[a, b], [b, a]].some(([x, y]) => 420 % x === 0 && 330 % y === 0)]).filter(x => x[1]).map(x => x[0]); return lst('٤٢ (تبليط)', 'يريدُ خالدٌ تبليطَ غرفةِ معيشةٍ بُعداها ٤٢٠ سم و٣٣٠ سم، ولديه قطعُ بلاطٍ أبعادُها: ٢٠×٢٠ (١) ، ٣٠×٢٠ (٢) ، ٣٠×٣٠ (٣) ، ٢٠×١٥ (٤) ، ٢٢×٣٠ (٥) سم. فأيُّ الأنواعِ يمكنُ استعمالُها دونَ قصِّ أيِّ قطعة؟ (اكتبْ أرقامَها مفصولةً بفاصلة).', ok, { unordered: true, sol: ['يلزمُ أن يقسمَ بُعدا البلاطةِ (بترتيبٍ ما) بُعدَيِ الغرفةِ ٤٢٠ و٣٣٠: ٢٠×٢٠ لا يصلحُ (٣٣٠ ÷ ٢٠ ليس عددًا صحيحًا)؛ والباقي يصلح'] }); })()])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارة سابقة: التحليلُ بالتجميع)', 81, at(81, [GFAC('٤٣', '6م س-4م+3ر س-2ر'), GFAC('٤٤', '3أ س-6ب س+8ب-4أ'), GFAC('٤٥', '2د^2 ج+2ف ج+4د^2 ه+4ف ه')])]] };


/* ═════════ اختبار منتصف الفصل (ص ٨٢) ═════════ */
units.t7m = { kind: 'test', title: 'اختبار منتصف الفصل', idea: 'الدروسُ من ٧-١ إلى ٧-٣.',
  ex: [['📝 اختبارُ منتصفِ الفصل', 82, at(82, [
    PFM('١ (الدرس ٧-١)', '16س^3 ص^2'), PFM('٢', '35ب ج^4'), PFM('٣', '-20م^5 ن^2'), PFM('٤', '-13س ص^3'),
    num('٥ (مساحةُ ممرّ)', 'تبلغُ مساحةُ ممرٍّ ١٢ م². أوجدْ عددَ أزواجِ الأعدادِ الكلّيّةِ (الطول، العرض) التي يمكنُ أن تمثّلَ طولًا وعرضًا للممرّ (لا تعدَّ الزوجَ نفسَه مرّتين).', divisors(12).filter(d => d <= 12 / d).length, { sol: ['(١٢، ١) ، (٦، ٢) ، (٤، ٣) ← ٣ أزواج'] }),
    GCFQ('٦', ['10ب', '20ب^2', '25ب']), GCFQ('٧', ['13ج', '25د']), GCFQ('٨', ['21ب ج', '35ب', '56ب ج^3']),
    lst('٩ (ترتيب)', 'يريدُ عاملٌ ترتيبَ ٢٤ زوجًا من الأحذيةِ على أرففِ محلٍّ، بحيثُ يضعُ نفسَ عددِ الأزواجِ على كلِّ رفٍّ، ويضعُ على الأقلِّ ٤ أزواجٍ على كلِّ رفّ، ويستخدمُ رفّين على الأقل. اكتبْ أعدادَ الأزواجِ الممكنةِ على الرفِّ الواحد (مفصولةً بفاصلة).', divisors(24).filter(d => d >= 4 && 24 / d >= 2), { unordered: true, sol: ['عددُ الأزواجِ على الرفِّ يقسمُ ٢٤ ولا يقلُّ عن ٤ والرفوفُ ٢٤ ÷ ذلك ≥ ٢: ٤ (٦ رفوف)، ٦ (٤ رفوف)، ٨ (٣ رفوف)، ١٢ (رفّان)'] }),
    GFAC('١٠ (الدرس ٧-٢)', '3س ص-9س'), GFAC('١١', '6ب ج+12ب ج^2+18ج'),
    mcq('١٢ (اختيار من متعدّد)', 'إذا كانتْ مساحةُ المستطيلِ أدناه (طولُه س² + ٢س − ٤) تساوي ٣س² + ٦س − ١٢ وحدةً مربّعة، فكم وحدةً عرضُه؟', ['وحدتان', '٣ وحدات', '٤ وحدات', '٦ وحدات'], 1, { sol: ['٣س² + ٦س − ١٢ = ٣(س² + ٢س − ٤) ← العرضُ ٣ وحدات'] }),
    GFAC('١٣', '5ه+40ج'), GFAC('١٤', '3س^2+6س+س+2'), GFAC('١٥', '5ب^2-25ب-ب+5'),
    RTS('١٦ (الدرس ٧-٣)', '2س(س-5)=0'), RTS('١٧', '6ب^2-3ب=0', { v: 'ب' }), RTS('١٨', 'ج^2=15ج', { v: 'ج' }),
    FAC('١٩', 'س^2-4س-21'), FAC('٢٠', 'س^2-10س+24'), FAC('٢١', 'س^2+4س-21'),
    RTS('٢٢', 'س^2-5س=14'), RTS('٢٣', 'س^2-3س-18=0'), RTS('٢٤', 'س^2+24=10س'),
    mcq('٢٥ (اختيار من متعدّد)', 'يزيدُ طولُ مستطيلٍ على عرضِه بمقدارِ ٢ سم، فما طولُ المستطيلِ إذا كانتْ مساحتُه ٤٨ سم²؟', ['٤٨ سم', '٨ سم', '٦ سم', '٢ سم'], 1, { sol: ['ع(ع + ٢) = ٤٨ ← ع² + ٢ع − ٤٨ = ٠ ← (ع + ٨)(ع − ٦) = ٠ ← العرضُ ٦ والطولُ ٨ سم'] })])]] };


/* ═════════ ٧-٤ المعادلات التربيعيّة: أ س² + ب س + جـ = ٠ (ص ٨٣–٨٨) ═════════ */
GN.tri2 = 'تحليلُ أ س² + ب س + جـ (أ ≠ ١)'; GN.tri2q = 'حلُّ معادلةٍ تربيعيّةٍ أ ≠ ١ بالتحليل';
const lin2 = (p, m, v) => `${p === 1 ? '' : p}${v}${m > 0 ? '+' : ''}${m}`;
const binom2 = () => { let p, q, m, n; do { p = rr(1, 5); q = rr(1, 5); m = nz(-9, 9); n = nz(-9, 9); } while (p * q === 1 || p === 1 && q === 1 || gcd(p, Math.abs(m)) !== 1 || gcd(q, Math.abs(n)) !== 1 || p * n + q * m === 0); return [p, m, q, n]; };
G.tri2 = () => { const [p, m, q, n] = binom2(), v = pick(['س', 'ص', 'ن', 'م']); const a = lin2(p, m, v), b = lin2(q, n, v); const orig = pstr(pmul(parse(`(${a})`), parse(`(${b})`))); return genFac('', orig, `(${a})(${b})`, { skill: 'tri2' }); };
G.tri2q = () => { const [p, m, q, n] = binom2(), v = pick(['س', 'ص', 'ن', 'م']); const orig = pstr(pmul(parse(`(${lin2(p, m, v)})`), parse(`(${lin2(q, n, v)})`))) + '=0'; const fr = (a, b) => { const g = gcd(Math.abs(a), b); a /= g; b /= g; return b === 1 ? String(a) : `${a}/${b}`; }; return RTSM('', `حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ: ${PQ(orig)}`, uniq([fr(-m, p), fr(-n, q)]), { v, eq: orig, skill: 'tri2q' }); };
const lst2 = (...a) => a;
units['7-4'] = { kind: 'lesson', title: 'المعادلاتُ التربيعيّة: أ س² + ب س + جـ = ٠', gens: ['tri2', 'tri2q'], idea: 'أحلّلُ ثلاثيّاتِ الحدودِ التي معاملُ س² فيها لا يساوي ١، وأحلُّ المعادلاتِ التربيعيّةَ بالتحليل.',
  vocab: [['كثيرة الحدود الأوّلية', 'كثيرةُ الحدودِ التي لا يمكنُ كتابتُها على صورةِ ناتجِ ضربِ كثيرتَي حدودٍ بمعاملاتٍ صحيحة.']],
  intro: [{ h: 'لماذا؟ مسارُ الأرجوحة', p: 83, html: `<p>يمكنُ تمثيلُ مسارِ الأرجوحةِ في مدينةِ الألعابِ بالعبارةِ ${PQ('5ن^2-2ن+30')} حيثُ (ن) زمنُ الحركة. وتحليلُ هذه العبارةِ إلى عواملِها يساعدُ المسؤولَ عن التشغيلِ على معرفةِ الوقتِ الذي تستغرقُه أرجحتُها في المرّةِ الأولى.</p><p>في الدرسِ السابقِ حلّلتَ ${PQ('س^2+ب س+ج')}؛ وفي هذا الدرسِ تحلّلُ عباراتٍ تربيعيّةً فيها أ ≠ ١.</p>` },
    { h: 'تحليلُ أ س² + ب س + جـ', p: 83, html: `<p>لتحليلِ ثلاثيِّ حدودٍ على الصورةِ ${PQ('أس^2+ب س+ج')} أوجدْ عددين صحيحين م ، ن مجموعُهما يساوي ب، وناتجُ ضربِهما يساوي أ × جـ، ثم اكتبْ أ س² + م س + ن س + جـ، وحلِّلْ بتجميعِ الحدود.</p><p><b>مثال (خطوات):</b> ${PQ('2س^2+5س+3')}: أ × جـ = ٦ ، ب = ٥ ← م = ٢ ، ن = ٣ ← ${PQ('2س^2+2س+3س+3=2س(س+1)+3(س+1)=(2س+3)(س+1)')}</p><p><b>مفهوم أساسيّ:</b> ${PQ('5س^2-13س+6=5س^2-10س-3س+6=5س(س-2)-3(س-2)=(5س-3)(س-2)')} (م = −١٠ ، ن = −٣).</p>` },
    { h: '🔧 جرّبْ: ابحثْ عن م ، ن (إثراء)', p: 83, html: '<p>في هذه الأداةِ اجعلْ «جـ» تساوي حاصلَ الضربِ <b>أ × جـ</b> ، و«ب» معاملَ س.</p>', tool: el => mnTool(el, 5, 6) },
    { h: 'كثيراتُ الحدودِ الأوّليّة', p: 85, html: '<p>تُسمّى كثيرةُ الحدودِ التي لا يمكنُ كتابتُها على صورةِ ناتجِ ضربِ كثيرتَي حدودٍ بمعاملاتٍ صحيحةٍ <b>كثيرةَ حدودٍ أوّليّة</b>.</p>' },
    { h: 'حلُّ المعادلاتِ بالتحليلِ إلى العوامل', p: 85, html: `<p>يمكنُ كتابةُ المعادلةِ التربيعيّةِ على الصورةِ ${PQ('أس^2+ب س+ج=0')} ثم التحليلُ واستعمالُ خاصيّةِ الضربِ الصفريّ.</p><p>تلميح: عند تحليلِ عبارةٍ معاملُ س² فيها سالب، احرصْ على إخراجِ العاملِ (−١) أولًا، أو اضربْ الطرفين في (−١).</p>` }],
  examples: [
    EX('مثال ١ (أ)', 84, `حلِّلْ ${PQ('7س^2+29س+4')}.`, [['أ × جـ = ٢٨ ، ب = ٢٩', 'م = ١ ، ن = ٢٨ لأنّ ١ × ٢٨ = ٢٨ و ١ + ٢٨ = ٢٩.'], ['اكتبْ ثم جمِّع', PQ('7س^2+س+28س+4=س(7س+1)+4(7س+1)=(7س+1)(س+4)')]]),
    CF(FAC('١ (أ)', '5س^2+13س+6'), { p: 84 }),
    EX('مثال ١ (ب)', 84, `حلِّلْ ${PQ('3س^2+15س+18')}.`, [['أخرجْ (ق.م.أ) = ٣', PQ('3(س^2+5س+6)')], ['حلِّلْ ما بين القوسين', PQ('3(س+2)(س+3)')]]),
    CF(FAC('١ (ب)', '6س^2+22س-8'), { p: 84 }),
    EX('مثال ٢ (جـ موجبة، ب سالبة)', 84, `حلِّلْ ${PQ('3س^2-17س+20')}.`, [['أ × جـ = ٦٠ ، ب = −١٧', 'العاملان سالبان: م = −٥ ، ن = −١٢ (−٥ + −١٢ = −١٧ ، −٥ × −١٢ = ٦٠).'], ['جمِّع', PQ('3س^2-5س-12س+20=س(3س-5)-4(3س-5)=(3س-5)(س-4)')]]),
    CF(FAC('٢ (أ)', '2ن^2-ن-1'), { p: 84 }), CF(FAC('٢ (ب)', '10ص^2-35ص+30'), { p: 84 }),
    EX('مثال ٣ (كثيرةُ حدودٍ أوّليّة)', 85, `حلِّلِ العبارةَ ${PQ('4س^2-3س+5')} إن أمكنَ ذلك باستعمالِ الأعدادِ الصحيحة، وإن لم يكنْ ممكنًا فاكتبْ «أوّليّة».`, [['أ × جـ = ٢٠ ، ب = −٣', 'ب سالبة وجـ موجبة فالعاملان سالبان. أزواجُ عواملِ ٢٠ السالبة: (−١ ، −٢٠) مجموعُهما −٢١ ؛ (−٤ ، −٥) مجموعُهما −٩ ؛ (−٢ ، −١٠) مجموعُهما −١٢.'], ['النتيجة', 'لا يوجدُ عاملان مجموعُهما −٣، لذا فالعبارةُ ٤س² − ٣س + ٥ أوّليّة.']]),
    CF(FAC('٣ (أ)', '4ر^2-ر+7'), { p: 85 }), CF(FAC('٣ (ب)', '2س^2+3س-5'), { p: 85 }),
    EX('مثال ٤ (حياةٌ برّيّة: فهد)', 85, 'يقفزُ فهدٌ نحو فريسته بسرعةٍ ابتدائيّةٍ رأسيّةٍ ١١ م/ث. فكم يبقى الفهدُ في الهواءِ قبل وصولِه إلى فريستِه التي ترتفعُ عن الأرضِ ٢ م؟ (المعادلة: ل = −٥ن² + ع ن + ل₀)', [['عوِّضْ', PQ('2=-5ن^2+11ن+0')], ['اطرحْ ٢ من الطرفين', PQ('0=-5ن^2+11ن-2')], ['اضربْ في −١', PQ('5ن^2-11ن+2=0')], ['حلِّلْ', PQ('(5ن-1)(ن-2)=0')], ['الجذران', 'ن = ١/٥ أو ن = ٢. يحتاجُ الفهدُ إلى ١/٥ ثانيةٍ للوصولِ إلى ارتفاعِ ٢ م أثناءَ صعودِه، وإلى ثانيتين في أثناءِ هبوطِه إلى الفريسة.']]),
    CF(num('٤ (فيزياء)', 'قذفَ شخصٌ كرةً إلى الأعلى من سطحِ بنايةٍ ارتفاعُها ٢٠ م، والمعادلةُ ع = −٥ن² + ١٦ن + ٢٠ تمثّلُ ارتفاعَ الكرةِ (ع) بالأمتار بعد (ن) ثانية. فإذا سقطتِ الكرةُ على شرفةٍ ارتفاعُها ٤ م عن الأرض، فكم ثانيةً بقيتِ الكرةُ في الهواء؟', 4, { unit: 'ث', sol: ['٤ = −٥ن² + ١٦ن + ٢٠ ← ٥ن² − ١٦ن − ١٦ = ٠', '(٥ن + ٤)(ن − ٤) = ٠ ← ن = −٤/٥ (مرفوض) أو ن = ٤', 'بقيتِ الكرةُ في الهواءِ ٤ ثوانٍ.'] }), { p: 85 })],
  ex: [
    ['✅ تأكّد', 86, at(86, [
      FAC('١ (الأمثلة ١-٣)', '2س^2+22س+56'), FAC('٢', '5س^2-3س+4'), FAC('٣', '3س^2-11س-20'),
      RTS('٤ (مثال ٤)', '2س^2+9س+9=0'), RTS('٥', '3س^2-10س+8=0'), RTS('٦', '2س^2-17س+30=0'),
      num('٧ (رميُ القرص)', 'يرمي خالدٌ القرصَ المعدنيَّ، وارتفاعُه ع = −٥ن² + ٢٥ن + ٢٠ بالأمتارِ بعد (ن) ثانية. (أ) ما الارتفاعُ الابتدائيُّ للقرص؟ (بالمتر)', 20, { unit: 'م', sol: ['عند ن = ٠ : ع = ٢٠ م'] }),
      num('٧ (ب)', 'بعد كم ثانيةٍ يصلُ القرصُ إلى الارتفاعِ نفسِه الذي قُذفَ منه؟', 5, { unit: 'ث', sol: ['٢٠ = −٥ن² + ٢٥ن + ٢٠ ← −٥ن² + ٢٥ن = ٠ ← −٥ن(ن − ٥) = ٠ ← ن = ٠ أو ن = ٥', 'يعودُ إلى الارتفاعِ نفسِه بعد ٥ ثوانٍ.'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 86, at(86, [
      FAC('٨', '5س^2+34س+24'), FAC('٩', '4س^2+38س+70'), FAC('١٠', '2س^2-3س-9'), FAC('١١', '4س^2-13س+10'), FAC('١٢', '2س^2+3س+6'), FAC('١٣', '12س^2+69س+45'), FAC('١٤', '4س^2-5س+7'), FAC('١٥', '6س^2+23س+24'), FAC('١٦', '3س^2-8س+15'),
      num('١٧ (صيّاد، مثال ٤)', 'أطلقَ صيّادٌ طلقةً نارية ارتفاعُها تمثّلُه المعادلةُ ع = −٥ن² + ٩ن + ٢. بعد كم ثانيةٍ تصلُ الطلقةُ إلى الأرض؟ (ع = ٠)', 2, { unit: 'ث', sol: ['−٥ن² + ٩ن + ٢ = ٠ ← ٥ن² − ٩ن − ٢ = ٠ ← (٥ن + ١)(ن − ٢) = ٠', 'ن = −١/٥ (مرفوض) أو ن = ٢ ← تصلُ الطلقةُ بعد ثانيتين.'] }),
      RTS('١٨', '2س^2-9س-18=0'), RTS('١٩', '4س^2+17س+15=0'), RTS('٢٠', '-3س^2+26س=16'), RTS('٢١', '-2س^2+13س=15'), RTS('٢٢', '-3س^2+5س=-2'), RTS('٢٣', '-4س^2+19س=-30'),
      RTS('٢٤ (نظريّةُ الأعداد)', '6س^2+11س=2', { pre: 'ستةُ أمثالِ مربّعِ العددِ س مضافًا إليها ١١ مِثْلًا للعددِ يساوي ٢. ما القيمُ الممكنةُ لـ س؟ حُلَّ المعادلةَ' }),
      FAC('٢٥', '-6س^2-23س-20'), FAC('٢٦', '-4س^2-15س-14'), FAC('٢٧', '-5س^2+18س+8'), FAC('٢٨', '-6س^2+31س-35'), FAC('٢٩', '-4س^2+5س-12'), FAC('٣٠', '-12س^2+س+20')])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 87, at(87, [
      (() => { const f = '660س^2+524س+85'; const F = '(22س+5)(30س+17)'; if (!peq(parse(f), parse(F))) throw new Error('Q31'); return fld('٣١ (تخطيط)', `خطّطتْ بلديةٌ لبناءِ متنزّهٍ مستطيلِ الشكلِ مساحتُه ${PQ(f)}. حلِّلِ العبارةَ لإيجادِ ثنائيّتَي حدٍّ بمعاملاتٍ صحيحة تمثّلان البُعدين، وإذا كانتْ س = ٨ فما محيطُ المتنزّه؟`, [['محيطُ المتنزّه', 876]], { sol: [`${PQ(f)} = ${PQ(F)}`, 'عند س = ٨ : (٢٢×٨+٥) = ١٨١ ، (٣٠×٨+١٧) = ٢٥٧', 'المحيطُ = ٢(١٨١ + ٢٥٧) = ٨٧٦'] }); })(),
      open('٣٢ (تمثيلاتٌ متعدّدة)', 'أ) ارسمْ مربّعًا طولُ ضلعِه أ، ثم ارسمْ داخلَه مربّعًا أصغرَ طولُ ضلعِه ب يشتركُ معه في أحدِ الرؤوس. ما مساحةُ كلٍّ من المربّعين؟ ب) قُصَّ المربّعَ الصغير؛ ما مساحةُ المنطقةِ الباقية؟ جـ) ارسمْ خطًّا قطريًّا بين رأسِ المربّعِ الكبيرِ ورأسِ المربّعِ الصغيرِ، وقُصَّ على طولِه لتحصلَ على قطعتين متطابقتين، ثم أعدْ ترتيبَهما لتشكّلا مستطيلًا؛ ما بُعدا المستطيل؟ د) اكتبْ مساحةَ المستطيلِ على صورةِ ناتجِ ضربِ ثنائيّتَي حدّ. هـ) أكملِ العبارة: أ² − ب² = ..... لماذا هذه العبارةُ صحيحة؟', 'أ) أ² ، ب² ب) أ² − ب² جـ) (أ + ب) و (أ − ب) د) (أ + ب)(أ − ب) هـ) أ² − ب² = (أ + ب)(أ − ب) لأنّ مساحةَ المنطقةِ الباقيةِ لا تتغيّرُ عند إعادةِ ترتيبِ القطعتين.'),
      mcq('٣٣ (اكتشفِ الخطأ)', 'حلَّ كلٌّ من زكريا وسامي المعادلةَ ٦س² − س = ١٢. زكريا: ٦س² − س − ١٢ = ٠ ، (٢س − ٣)(٣س + ٤) = ٠ ، س = ٣/٢ أو س = −٤/٣. سامي: س(٦س − ١) = ١٢ ، س = ١٢ أو ٦س − ١ = ١٢ ، س = ١٣/٦. أيُّهما إجابتُه صحيحة؟', ['زكريا', 'سامي'], 0, { sol: ['خاصيّةُ الضربِ الصفريّ تُستعمَلُ فقط عندما يكونُ حاصلُ الضربِ صفرًا، وسامي ساوى الحاصلَ بـ ١٢. إجابةُ زكريا صحيحةٌ لأنّه نقلَ ١٢ أولًا فصارَ الطرفُ الآخرُ صفرًا.'] }),
      open('٣٤ (مسألةٌ مفتوحة)', 'اكتبْ معادلةً تربيعيّةً معاملاتُ حدودِها أعدادٌ صحيحةٌ على أن يكونَ ١/٢ ، −٣/٥ حلَّين لها. فسِّرْ ذلك.', '(٢س − ١)(٥س + ٣) = ٠ ← ١٠س² + س − ٣ = ٠. لأنّ ٢س − ١ = ٠ ← س = ١/٢ ، و ٥س + ٣ = ٠ ← س = −٣/٥.'),
      open('٣٥ (اكتب)', 'فسِّرْ كيف تحدّدُ القيمَ التي يجبُ اختيارُها لِـ م و ن عند تحليلِ كثيرةِ الحدودِ على الصورةِ أ س² + ب س + جـ.', 'أجدُ عددين صحيحين م ، ن مجموعُهما ب وناتجُ ضربِهما أ × جـ، ثم أكتبُ الحدَّ الأوسطَ م س + ن س وأحلّلُ بالتجميع.')])],
    ['📝 تدريبٌ على اختبار', 88, at(88, [
      num('٣٦ (إجابةٌ قصيرة)', 'لدى سلمى أختان: إحداهما أكبرُ منها بـ ٨ سنوات، والأخرى أصغرُ منها بسنتين، وناتجُ ضربِ عمري أختيها ٥٦. فكم سنةً عمرُ سلمى؟', 6, { unit: 'سنوات', sol: ['(س + ٨)(س − ٢) = ٥٦ ← س² + ٦س − ٧٢ = ٠ ← (س + ١٢)(س − ٦) = ٠ ← س = ٦', 'التحقّق: ١٤ × ٤ = ٥٦ ✓'] }),
      mcq('٣٧', 'ما مجموعةُ حلِّ المعادلةِ س² + ٢س − ٢٤ = ٠؟', ['{−٤ ، ٦}', '{−٨ ، ٣}', '{−٣ ، ٨}', '{−٦ ، ٤}'], 3, { sol: ['(س + ٦)(س − ٤) = ٠ ← س = −٦ أو س = ٤'] })])],
    ['📚 مراجعةٌ تراكميّة', 88, at(88, [
      FAC('٣٨ (الدرس ٧-٣)', 'س^2-9س+14'), FAC('٣٩', 'س^2-5س-24'), FAC('٤٠', 'ع^2+15ع+36'),
      RTS('٤١ (الدرس ٧-٢)', 'أ(أ-9)=0', { v: 'أ' }), RTS('٤٢', '(2ص+6)(ص-1)=0', { v: 'ص' }), RTS('٤٣', '10س^2-20س=0'),
      open('٤٤ (مهارةٌ سابقة)', 'حُلَّ المتباينةَ المركّبةَ ١٢ < ك + ٢ و ك + ٢ ≤ ١٨ ، ثم مثِّلْ مجموعةَ الحلِّ على خطِّ الأعداد.', '١٠ < ك و ك ≤ ١٦ ← ١٠ < ك ≤ ١٦ (يتحقّقُ الشرطان معًا). تمثيلُها: دائرةٌ مفتوحةٌ عند ١٠ ودائرةٌ مصمتةٌ عند ١٦ وتظليلُ ما بينهما.')])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 88, at(88, [num('٤٥', 'أوجدْ ناتجَ √١٦', 4), num('٤٦', 'أوجدْ ناتجَ √٦٤', 8), num('٤٧', 'أوجدْ ناتجَ √١٢١', 11), num('٤٨', 'أوجدْ ناتجَ √١٠٠', 10)])]] };


/** أداةُ الفرق بين مربعين: أ² − ب² = (أ + ب)(أ − ب) (إثراء) */
function dsqTool(el, a0 = 7, b0 = 3) {
  let st = { a: a0, b: b0 };
  el.innerHTML = `<div class="row c"><span>أ: <button class="btn s sm" data-d="a-">−</button> <b class="va"></b> <button class="btn s sm" data-d="a+">+</button></span><span>ب: <button class="btn s sm" data-d="b-">−</button> <b class="vb"></b> <button class="btn s sm" data-d="b+">+</button></span></div><div class="dsvg" style="text-align:center"></div><div class="card dtx" style="text-align:center;line-height:2"></div>`;
  const draw = () => { const { a, b } = st; $('.va', el).textContent = AR(a); $('.vb', el).textContent = AR(b); const u = 14, W = (a + a + b) * u + 40, H = a * u + 30;
    let s = `<svg viewBox="0 0 ${W} ${H}" style="max-width:100%;height:auto;width:${Math.min(W, 420)}px" role="img" aria-label="مساحةُ الفرقِ بين مربّعين وإعادةُ ترتيبِها في مستطيل">`;
    s += `<rect x="10" y="10" width="${a * u}" height="${a * u}" fill="#cfe8e2" stroke="#2a7a6c"/><rect x="${10 + (a - b) * u}" y="10" width="${b * u}" height="${b * u}" fill="#fff" stroke="#c0392b" stroke-dasharray="3"/>`;
    s += `<rect x="${30 + a * u}" y="10" width="${(a + b) * u}" height="${(a - b) * u}" fill="#cfe8e2" stroke="#2a7a6c"/>`;
    el.querySelector('.dsvg').innerHTML = s + '</svg>';
    $('.dtx', el).innerHTML = `${AR(a)}² − ${AR(b)}² = ${AR(a * a)} − ${AR(b * b)} = <b>${AR(a * a - b * b)}</b><br>(${AR(a)} + ${AR(b)})(${AR(a)} − ${AR(b)}) = ${AR(a + b)} × ${AR(a - b)} = <b>${AR((a + b) * (a - b))}</b>`; };
  el.onclick = e => { const x = e.target.closest('button[data-d]'); if (!x) return; const d = x.dataset.d; if (d[0] === 'a') st.a = Math.max(st.b + 1, Math.min(14, st.a + (d[1] === '+' ? 1 : -1))); else st.b = Math.max(1, Math.min(st.a - 1, st.b + (d[1] === '+' ? 1 : -1))); draw(); };
  draw();
}
GN.dsq = 'تحليلُ الفرقِ بين مربعين'; GN.dsqq = 'حلُّ معادلةٍ بالفرقِ بين مربعين';
G.dsq = () => { const v = pick(['س', 'ص', 'ن', 'م', 'ك']); let p, q; do { p = rr(1, 6); q = rr(1, 9); } while (gcd(p, q) !== 1); const k = pick([1, 1, 2, 3, 5]); const A = `${p === 1 ? '' : p}${v}`; const orig = pstr(pmul(parse(String(k)), pmul(parse(`(${A}+${q})`), parse(`(${A}-${q})`)))); const want = `${k === 1 ? '' : k}(${A}+${q})(${A}-${q})`; return genFac('', orig, want, { skill: 'dsq' }); };
G.dsqq = () => { const v = pick(['س', 'ص', 'ن', 'م']), p = rr(1, 6), q = rr(1, 9), g = gcd(p, q), pp = p / g, qq = q / g; const orig = `${p * p}${v}^2-${q * q}=0`; return RTSM('', `حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ: ${PQ(orig)}`, uniq([`${-qq}/${pp}`.replace(/\/1$/, ''), `${qq}/${pp}`.replace(/\/1$/, '')]), { v, eq: orig, skill: 'dsqq' }); };
units['7-5'] = { kind: 'lesson', title: 'المعادلاتُ التربيعيّة: الفرقُ بين مربعين', gens: ['dsq', 'dsqq'], idea: 'أحلّلُ ثنائيّةَ حدٍّ على صورةِ فرقٍ بين مربعين، وأحلُّ معادلاتٍ باستعمالِ ذلك.',
  vocab: [['الفرق بين مربعين', 'ناتجُ ضربِ مجموعِ وحيدتَي حدٍّ في الفرقِ بينهما؛ فالصورةُ المحلَّلةُ للفرقِ بين مربعين هي ناتجُ ضربِ مجموعِ حدّين في الفرقِ بينهما.']],
  intro: [{ h: 'لماذا؟ مصمّمو الجرافيك', p: 89, html: '<p>يستعملُ مصمّمو الجرافيك الفنَّ والرياضيّاتِ لتصميمِ صورٍ وأشرطةِ فيديو. ويستعملون المعادلاتِ لتكوينِ أشكالٍ وخطوطٍ على الحاسوب. ويساعدُ التحليلُ إلى العواملِ على تحديدِ أبعادِ الأشكالِ وطريقةِ ظهورِها.</p>' },
    { h: 'تحليلُ الفرقِ بين مربعين', p: 89, html: `<p>تذكّرْ أنّك تعلّمتَ ناتجَ ضربِ مجموعِ وحيدتَي حدٍّ في الفرقِ بينهما. لذا فالصورةُ المحلَّلةُ للفرقِ بين مربعين هي ناتجُ ضربِ مجموعِ حدّين في الفرقِ بينهما.</p><p><b>مفهومٌ أساسيّ:</b> ${PQ('أ^2-ب^2=(أ+ب)(أ-ب)')} أو ${PQ('(أ-ب)(أ+ب)')}</p><p>أمثلة: ${PQ('س^2-25=(س+5)(س-5)')} ، ${PQ('ن^2-64=(ن+8)(ن-8)')}</p>` },
    { h: '🔧 جرّبْ: الفرقُ بين مربعين (إثراء)', tool: el => dsqTool(el) },
    { h: 'تنبيه', p: 90, html: '<p>مجموعُ مربعين: لا يمكنُ تحليلُ المجموعِ المربّعِ ' + PQ('أ^2+ب^2') + ' إلى (أ + ب)(أ + ب)، فمجموعُ المربعين كثيرةُ حدودٍ أوّليّة لا يمكنُ تحليلُها.</p>' },
    { h: 'حلُّ المعادلاتِ بالتحليل', p: 91, html: '<p>يمكنُك بعد التحليلِ تطبيقُ خاصيّةِ الضربِ الصفريّ على المعادلةِ المكتوبةِ على صورةِ ناتجِ ضربِ عدّةِ عواملَ يساوي صفرًا. وإرشادٌ للدراسة: يمكنُ استعمالُ طريقةٍ أخرى للحلّ بتعويضِ البدائلِ في المعادلة.</p>' }],
  examples: [
    EX('مثال ١ (أ)', 89, `حلِّلْ ${PQ('16ه^2-9أ^2')}.`, [['اكتبْ على صورة أ² − ب²', PQ('(4ه)^2-(3أ)^2')], ['حلِّلْ الفرقَ بين مربعين', PQ('(4ه+3أ)(4ه-3أ)')]]),
    EX('مثال ١ (ب)', 89, `حلِّلْ ${PQ('4ب^2-121')}.`, [['اكتبْ على صورة أ² − ب²', PQ('(2ب)^2-(11)^2')], ['حلِّلْ', PQ('(2ب+11)(2ب-11)')]]),
    EX('مثال ١ (جـ)', 89, `حلِّلْ ${PQ('27ج-3ج^3')}.`, [['حلِّلْ بإخراجِ (ق.م.أ) = ٣ج', PQ('3ج(9-ج^2)')], ['اكتبْ على صورة أ² − ب²', PQ('3ج[(3)^2-(ج)^2]')], ['حلِّلْ', PQ('3ج(3+ج)(3-ج)')]]),
    CF(FAC('١ (أ)', '81-ج^2'), { p: 89 }), CF(FAC('١ (ب)', '64ج^2-ه^2'), { p: 89 }), CF(FAC('١ (جـ)', '9س^3-4س'), { p: 89 }), CF(FAC('١ (د)', '9ص-4ص^3'), { p: 89 }),
    EX('مثال ٢ (أ): التحليلُ أكثرَ من مرّة', 90, `حلِّلْ ${PQ('ب^4-16')}.`, [['اكتبْ على صورة أ² − ب²', PQ('(ب^2)^2-(4)^2')], ['حلِّلْ', PQ('(ب^2+4)(ب^2-4)')], ['لاحظْ أنّ ب² − ٤ فرقٌ بين مربعين أيضًا', PQ('(ب^2+4)(ب+2)(ب-2)')]]),
    EX('مثال ٢ (ب)', 90, `حلِّلْ ${PQ('625-س^4')}.`, [['اكتبْ', PQ('(25)^2-(س^2)^2')], ['حلِّلْ', PQ('(25+س^2)(25-س^2)')], ['حلِّلْ ٢٥ − س²', PQ('(25+س^2)(5+س)(5-س)')]]),
    CF(FAC('٢ (أ)', '1-ص^4'), { p: 90 }), CF(FAC('٢ (ب)', '4أ^4-ب^4'), { p: 90 }), CF(FAC('٢ (جـ)', '81-س^4'), { p: 90 }),
    EX('مثال ٣ (أ): تطبيقُ طرقٍ مختلفة', 90, `حلِّلْ ${PQ('5س^5-45س')}.`, [['حلِّلْ بإخراجِ (ق.م.أ)', PQ('5س(س^4-9)')], ['اكتبْ س⁴ − ٩ على صورة أ² − ب²', PQ('5س[(س^2)^2-(3)^2]')], ['حلِّلْ الفرقَ بين مربعين', PQ('5س(س^2+3)(س^2-3)')], ['لاحظْ أنّ س² − ٣ ليس فرقًا بين مربعين لأنّ ٣ ليس مربّعًا كاملًا.', '']]),
    EX('مثال ٣ (ب)', 90, `حلِّلْ ${PQ('7س^3+21س^2-7س-21')}.`, [['(ق.م.أ) = ٧', PQ('7(س^3+3س^2-س-3)')], ['اجمعِ الحدودَ ذاتَ العواملِ المشتركة', PQ('7[(س^3+3س^2)-(س+3)]')], ['حلِّلْ كلَّ تجمّع', PQ('7[س^2(س+3)-(س+3)]')], ['(س + ٣) عاملٌ مشترك', PQ('7(س+3)(س^2-1)')], ['حلِّلْ الفرقَ بين مربعين', PQ('7(س+3)(س+1)(س-1)')]]),
    CF(FAC('٣ (أ)', '2ص^4-50'), { p: 91 }), CF(FAC('٣ (ب)', '6س^4-96'), { p: 91 }), CF(FAC('٣ (جـ)', '2م^3+م^2-50م-25'), { p: 91 }), CF(FAC('٣ (د)', 'ر^3+6ر^2+11ر+66'), { p: 91 }),
    EX('مثال ٤ من اختبار', 91, `ما القيمةُ الموجبةُ لـ س التي تحقّقُ المعادلةَ ${PQ('ص=س^2-{9;16}')} إذا كانت ص = ٠؟`, [['عوِّضْ عن ص بصفر', PQ('0=س^2-{9;16}')], ['اكتبْ على صورة أ² − ب²', PQ('0=س^2-({3;4})^2')], ['حلِّلْ', PQ('0=(س+{3;4})(س-{3;4})')], ['خاصيّةُ الضربِ الصفريّ', 'س = −٣/٤ أو س = ٣/٤، والقيمةُ الموجبةُ ٣/٤ (الإجابةُ جـ).']]),
    CF(mcq('٤', 'حُلَّ المعادلةَ: ١٨س³ = ٥٠س', ['٠ ، ٥/٣', '−٥/٣ ، ٥/٣', '٠ ، −٥/٣ ، ٥/٣', '١ ، −٥/٣ ، ٥/٣'], 2, { sol: ['١٨س³ − ٥٠س = ٠ ← ٢س(٣س − ٥)(٣س + ٥) = ٠ ← س = ٠ أو ٥/٣ أو −٥/٣'] }), { p: 91 })],
  ex: [
    ['✅ تأكّد', 91, at(91, [
      FAC('١ (الأمثلة ١-٣)', 'س^2-9'), FAC('٢', '4أ^2-25'), FAC('٣', '2ل^3-162ل'), FAC('٤', '81-و^4'), FAC('٥', '2د^4-32ف^4'), FAC('٦', '20ر^4-45ن^4'), FAC('٧', '256ن^4-ج^4'), FAC('٨', '2ج^3+3ج^2-2ج-3'), FAC('٩', '3ن^3+2ن^2-48ن-32'),
      num('١٠ (سيّارات)', 'قد يكونُ الأثرُ الذي تتركُه عجلاتُ السيارةِ ناجمًا عن وقوفِها المفاجئ. والمعادلةُ ف = ع²/٢٤ تعبّرُ عن سرعةِ السيارةِ التقريبيّة (ع) بالميل/ساعة، علمًا بأنّ (ف) هو طولُ الأثرِ الذي تتركُه العجلاتُ بالقدمِ على سطحٍ جافّ. إذا كان طولُ أثرِ العجلاتِ ٥٤ قدمًا، فكم كانت سرعةُ السيارة؟', 36, { unit: 'ميل/ساعة', sol: ['٥٤ = ع²/٢٤ ← ع² = ١٢٩٦ ← ع² − ١٢٩٦ = ٠ ← (ع − ٣٦)(ع + ٣٦) = ٠', 'ع = ٣٦ (تُهمَلُ القيمةُ السالبة) ← ٣٦ ميل/ساعة.'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 92, at(92, [
      FAC('١١ (الأمثلة ١-٣)', 'ل^2-121'), FAC('١٢', 'ر^4-ك^4'), FAC('١٣', '6ن^4-6'), FAC('١٤', 'ر^2-9ن^2'), FAC('١٥', '2ج^2-32د^2'), FAC('١٦', 'ه^3-100ه'), FAC('١٧', 'ه^4-256'), FAC('١٨', '2ن^3-ن^2-162ن+81'), FAC('١٩', 'س^2-4ص^2'), FAC('٢٠', '7ه^4-7ل^4'), FAC('٢١', '6ك^2 ه^4-54ك^4'), FAC('٢٢', '5ه^3-20ه'), FAC('٢٣', 'ف^3+2ف^2-64ف-128'), FAC('٢٤', '3ر^3-192ر'), FAC('٢٥', '10ك^3-1210ك'), FAC('٢٦', '3س ن^4-27س^3'), FAC('٢٧', 'ل^3 ر^5-ل ر^3'), FAC('٢٨', '8ج^3-8ج'), FAC('٢٩', 'ر^3-5ر^2-100ر+500'), FAC('٣٠', '3ن^3-7ن^2-3ن+7'), FAC('٣١', '4م^3+9م^2-36م-81'), FAC('٣٢', '3م^4+243'), FAC('٣٣', 'س^4+6س^3-36س^2-216س'), FAC('٣٤', '15م^3+12م^2-375م-300'),
      XA('٣٥ (هندسة، مثال ٤) (أ)', 'يمثّلُ الشكلُ المجاورُ مربّعًا طولُ ضلعِه (٤ن + ١) سم قُطعَ منه مربّعٌ آخرُ طولُ ضلعِه ٥ سم. اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلة (بعد التبسيط).', '16ن^2+8ن-24', { free: true, sol: ['(٤ن + ١)² − ٥² = ١٦ن² + ٨ن + ١ − ٢٥ = ١٦ن² + ٨ن − ٢٤'] }),
      (() => { const P = XA('٣٥ (ب)', 'أوجدْ بُعدَي مستطيلٍ له مساحةُ المنطقةِ المظلّلةِ نفسُها، مفترضًا أنّهما يُمثّلان بثنائيّتَي حدّ: حلِّلْ (٤ن + ١)² − ٢٥ إلى ثنائيّتَي حدّ.', '(4ن-4)(4ن+6)', { free: true, paren: true, sol: ['(٤ن + ١)² − ٥² = (٤ن + ١ − ٥)(٤ن + ١ + ٥) = (٤ن − ٤)(٤ن + ٦)', 'ويمكنُ إخراجُ ٨ لتصبحَ ٨(ن − ١)(٢ن + ٣).'] }); const f0 = P.ans.fn; P.ans.fn = raw => { const r = f0(raw); if (r && r.ok && !/\)\s*\(/.test(normIn(raw))) return { ok: false, msg: 'اكتبْ الناتجَ حاصلَ ضربِ ثنائيّتَي حدّ (قوسين).' }; return r; }; return P; })(),

      fld('٣٦ (مباني)', 'أرادَ زيادٌ بناءَ ملحقٍ في باحةِ منزلِه الخلفيّة، بُعداه ٨ م ، ٨ م. ثم قرّرَ تقليلَ طولِ أحدِ البعدين وزيادةَ البُعدِ الآخرِ بالعددِ نفسِه من الأمتار. فإذا كانتْ مساحةُ الملحقِ بعد تقليصِه تساوي ٦٠ م²، فما بُعداه؟', [['البُعدُ الأقصر (م)', 6], ['البُعدُ الأطول (م)', 10]], { sol: ['(٨ − س)(٨ + س) = ٦٠ ← ٦٤ − س² = ٦٠ ← س² = ٤ ← س = ٢', 'البُعدان: ٦ م ، ١٠ م (التحقّق: ٦ × ١٠ = ٦٠ ✓).'] }),
      fld('٣٧ (كتابة)', 'نشرتْ إحدى دورِ النشرِ كتابًا جديدًا، وتمثّلُ المعادلةُ ع = −٢٥م² + ١٢٥م مبيعاتِ الكتاب، حيثُ (ع) تمثّلُ عددَ النسخِ المبيعة، و (م) عددُ الأشهرِ التي بيعَ فيها الكتاب. (أ) في أيِّ شهرٍ يُتوقَّعُ أن تنفدَ النسخُ المعروضةُ من الكتاب؟ (ب) متى وصلتِ المبيعاتُ إلى ذروتِها؟ (جـ) ما عددُ النسخِ المبيعةِ في الذروة؟', [['(أ) الشهر', 5], ['(ب) الذروةُ عند م =', 2.5], ['(جـ) المبيعاتُ في الذروة', 156.25]], { sol: ['ع = ٠: −٢٥م(م − ٥) = ٠ ← م = ٠ أو م = ٥ ← تنفدُ بعد ٥ أشهر.', 'الذروةُ في منتصفِ الجذرين: م = ٢٫٥ شهر.', 'ع = −٢٥(٦٫٢٥) + ١٢٥(٢٫٥) = ١٥٦٫٢٥ (كما تعطيه المعادلة).'] })])],
    ['✍️ حلُّ المعادلاتِ بالتحليل', 93, at(93, [
      RTS('٣٨', '36ل^2=121', { v: 'ل' }), RTS('٣٩', '25س^2=100'), RTS('٤٠', '4ص^2-{9;16}=0', { v: 'ص' }), RTS('٤١', '{1;4}ب^2=16', { v: 'ب', sol: ['(١/٤)ب² − ١٦ = ٠ ← ب² = ٦٤ ← (ب − ٨)(ب + ٨) = ٠', 'ب = ٨ أو ب = −٨'] }), RTS('٤٢', '81-{1;25}س^2=0', { sol: ['٨١ − (١/٢٥)س² = (٩ − س/٥)(٩ + س/٥) = ٠', 'س = ٤٥ أو س = −٤٥'] }), RTS('٤٣', '9د^2-81=0', { v: 'د' })])],
    ['🧩 تمثيلاتٌ متعدّدة', 93, at(93, [
      ...[['٤٤ (أ) الصفُّ ٢: ٩س² − ٢٤س + ١٦', 3, 4, -24], ['٤٤ (أ) الصفُّ ٣: ٤س² − ٢٠س + ٢٥', 2, 5, -20], ['٤٤ (أ) الصفُّ ٤: ١٦س² + ٢٤س + ٩', 4, 3, 24]].flatMap(([t, a, b, mid]) => [
        XA(t + ' (جذرُ الحدّ الأول)', 'اكتبْ جذرَ الحدِّ الأوّلِ التربيعيّ (مثلُ الصفِّ الأول: ٤س² = (٢س)² فالجذرُ ٢س).', `${a}س`, { free: true, sol: [`الجذرُ التربيعيُّ للحدِّ الأول = ${a}س`] }),
        XA(t + ' (جذرُ الحدّ الأخير)', 'اكتبْ جذرَ الحدِّ الأخيرِ (مثلُ الصفِّ الأول: ٩ = ٣² فالجذرُ ٣).', String(b), { free: true, sol: [`الجذرُ = ${b}`] }),
        XA(t + ' (الحدُّ الأوسط)', 'اكتبْ الحدَّ الأوسطَ، وقارِنْه بـ ٢ × (جذرِ الأول) × (جذرِ الأخير).', `${mid}س`, { free: true, sol: [`٢ × ${a}س × ${b} = ${Math.abs(mid)}س، والإشارةُ كإشارةِ الحدِّ الأوسط: ${mid}س`] })]),
      open('٤٤ (ب) تحليليًّا', 'اكتبِ الحدَّ الأوسطَ في كلِّ كثيرةِ حدودٍ باستعمالِ الجذورِ التربيعيّةِ للمربّعاتِ الكاملةِ للحدّين الأولِ والأخير.', 'الحدُّ الأوسط = ٢ × (جذرِ الحدِّ الأول) × (جذرِ الحدِّ الأخير) بإشارةِ الحدِّ الأوسط.'),
      open('٤٤ (جـ) جبريًّا', 'اكتبْ قاعدةً لثلاثيّاتِ الحدودِ التي تمثّلُ مربّعًا كاملًا.', 'أ² + ٢أب + ب² = (أ + ب)² ، و أ² − ٢أب + ب² = (أ − ب)².'),
      open('٤٤ (د) لفظيًّا', 'ما الشروطُ الواجبُ توافرُها في ثلاثيّةِ حدودٍ لتصنَّفَ على أنّها مربّعٌ كامل؟', 'الحدُّ الأولُ والأخيرُ مربّعان كاملان، والحدُّ الأوسطُ يساوي ضعفَ حاصلِ ضربِ جذريهما (موجبًا أو سالبًا).')])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 93, at(93, [
      mcq('٤٥ (اكتشفِ الخطأ)', 'حلّلتْ كلٌّ من هلا ومنى العبارةَ ١٦س⁴ − ٢٥ص². هلا: (٤س − ٥ص)(٤س + ٥ص). منى: (٤س² − ٥ص)(٤س² + ٥ص). أيّهما إجابتُها صحيحة؟', ['هلا', 'منى'], 1, { sol: ['(٤س²)² = ١٦س⁴ و (٥ص)² = ٢٥ص² ← ١٦س⁴ − ٢٥ص² = (٤س² − ٥ص)(٤س² + ٥ص). هلا نسيتْ أنّ (٤س)² = ١٦س² وليس ١٦س⁴.'] }),
      FAC('٤٦ (تحدٍّ)', '9-(ك+3)^2', { pre: 'بسِّطِ العبارةَ ٩ − (ك + ٣)² بتحليلِها بالفرقِ بين مربعين' }), FAC('٤٧ (تحدٍّ)', 'س^16-81'),
      open('٤٨ (تبرير)', 'حدِّدْ إذا كانتِ العبارةُ الآتيةُ صحيحةً أم خاطئة، وأعطِ مثالًا مضادًّا للتحقّقِ من إجابتِك: «أيُّ ثنائيّةِ حدٍّ جميعُ حدودِها مربّعاتٌ كاملةٌ قابلةٌ للتحليل».', 'خاطئة؛ مثالٌ مضادّ: س² + ٤ مجموعُ مربعين وهي كثيرةُ حدودٍ أوّليّة لا تُحلَّل.'),
      open('٤٩ (مسألةٌ مفتوحة)', 'أعطِ مثالًا لثنائيّةِ حدٍّ نحتاجُ عند تحليلِها تحليلًا تامًّا إلى تكرارِ قاعدةِ الفرقِ بين مربعين، ثم حلِّلْها.', 'مثال: س⁴ − ٨١ = (س² + ٩)(س² − ٩) = (س² + ٩)(س + ٣)(س − ٣).'),
      open('٥٠ (اكتب)', 'لماذا لا تتضمّنُ قاعدةُ الفرقِ بين مربعين حدًّا متغيّرًا في الوسط؟', 'لأنّ (أ + ب)(أ − ب) = أ² − أب + أب − ب²، والحدّان الأوسطان −أب و +أب متعاكسان فيحذفُ كلٌّ منهما الآخر.')])],
    ['📝 تدريبٌ على اختبار', 94, at(94, [
      mcq('٥١', 'إذا كان أحدُ جذرَي المعادلةِ ٢س² + ١٣س = ٢٤ هو −٨ ، فما الجذرُ الآخر؟', ['−٣/٢', '٣/٢', '٢/٣', '−٢/٣'], 1, { sol: ['٢س² + ١٣س − ٢٤ = (٢س − ٣)(س + ٨) = ٠ ← س = ٣/٢ أو س = −٨'] }),
      mcq('٥٢', 'أيٌّ مما يأتي يمثّلُ مجموعَ حلَّي المعادلةِ س² + ٣س = ٥٤؟', ['−٣', '−٢١', '٣', '٢١'], 0, { sol: ['(س + ٩)(س − ٦) = ٠ ← الحلّان −٩ و ٦ ومجموعُهما −٣'] })])],
    ['📚 مراجعةٌ تراكميّة', 94, at(94, [
      FAC('٥٣ (الدرس ٧-٤)', '5س^2-17س+14'), FAC('٥٤', '5أ^2-3أ+15'), FAC('٥٥', '10س^2-20س ص+10ص^2'),
      RTS('٥٦ (الدرس ٧-٣)', 'ن^2-9ن=-18', { v: 'ن' }), RTS('٥٧', 'أ^2+10=-7أ', { v: 'أ' }), RTS('٥٨', '22س-س^2=96'),
      ...[['٥٩ (الدرس ٦-٧)', '(س+3)(س+3)'], ['٦٠', '(2س-5)^2'], ['٦١', '(6س-1)^2'], ['٦٢', '(4س+5)(4س+5)']].map(([t, e]) => XA(t, `أوجدْ ناتجَ ${PQ(e)}`, pstr(parse(e)), { free: true, sol: [`${PQ(e)} = ${PQ(pstr(parse(e)))}`] }))])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 94, at(94, [
      ...[['٦٣', '(س-6)^2'], ['٦٤', '(س-2)(س-2)'], ['٦٥', '(س+3)(س+3)'], ['٦٦', '(2س-5)^2'], ['٦٧', '(6س-1)^2'], ['٦٨', '(4س+5)(4س+5)']].map(([t, e]) => XA(t, `أوجدْ ناتجَ الضربِ: ${PQ(e)}`, pstr(parse(e)), { free: true, sol: [`${PQ(e)} = ${PQ(pstr(parse(e)))}`] }))])]] };


/* ═════════ ٧-٦ المربّعاتُ الكاملة (ص ٩٥–١٠٢) ═════════ */
/** حلُّ معادلةٍ بخاصيّةِ الجذرِ التربيعيّ: (أ v + ب)² = ن ؛ الجذورُ تُحسَبُ في الكود والتحقّقُ بالتعويض */
const sqRoots = (a, b, n) => n === 0 ? [-b / a] : [(-b - Math.sqrt(n)) / a, (-b + Math.sqrt(n)) / a].sort((x, y) => x - y);
const sqEval = s => { let t = s.replace(/\s+/g, '').replace(/^[ء-ي]=/, ''); const alts = t.includes('±') ? (t.startsWith('±') ? [t.replace('±', '+'), t.replace('±', '-')] : [t.replace('±', '+'), t.replace('±', '-')]) : [t];
  return alts.map(x => { let y = x.replace(/√\(([^)]*)\)/g, 'Math.sqrt($1)').replace(/√(\d+(?:\.\d+)?)/g, 'Math.sqrt($1)'); if (!/^[0-9.+\-*\/()]*$/.test(y.replace(/Math\.sqrt/g, ''))) return NaN; try { return Function('return ' + y)(); } catch (e) { return NaN; } }); };
const sqJudge = rs => raw => { const s = normIn(raw); if (!s) return { empty: true };
  const vals = [].concat(...s.split(/[,;]/).map(x => x.trim()).filter(Boolean).map(sqEval)); if (!vals.length || vals.some(v => !isFinite(v))) return { empty: true, msg: 'اكتبِ الجذورَ أعدادًا (أو بالصيغةِ −٦ ± √١٢) مفصولةً بالفاصلة؛ يمكنُ التقريبُ إلى أقربِ جزءٍ من مئة.' };
  const w = uniq(rs.map(r => Math.round(r * 1e9) / 1e9)).sort((x, y) => x - y), g = uniq(vals.map(v => Math.round(v * 1e9) / 1e9)).sort((x, y) => x - y);
  const ok = w.length === g.length && w.every((x, i) => Math.abs(x - g[i]) < 0.0105); return { ok, msg: ok ? '' : g.length !== w.length ? `عددُ الجذورِ المختلفةِ ${AR(w.length)}؛ راجعْ ±.` : 'عوِّضْ في المعادلةِ الأصليّةِ للتحقّق؛ وقرِّبْ إلى أقربِ جزءٍ من مئة.' }; };
const sgnS = (v, d = 2) => { const x = Math.abs(v - Math.round(v)) < 1e-9 ? String(Math.round(v)) : v.toFixed(d); return AR(x).replace('-', '−').replace('.', '٫'); };
function SQ(tag, v, a, b, n, o = {}) {
  const rs = sqRoots(a, b, n), lin = `${a === 1 ? '' : a}${v}${b > 0 ? '+' : ''}${b ? b : ''}`; const eq = o.eq || `(${lin})^2=${n}`;
  const isq = Number.isInteger(Math.sqrt(n)); const exact = isq ? rs.map(x => sgnS(x)).join(' ، ') : `${a === 1 ? '' : '('}${b ? sgnS(-b) + ' ' : ''}± √${AR(n)}${a === 1 ? '' : ')/' + AR(a)} ≈ ${rs.map(x => sgnS(x)).join(' ، ')}`;
  const P = fnq(tag, o.text || `${o.pre || 'حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ (قرِّبْ إلى أقربِ جزءٍ من مئةٍ إن لزم)'}: ${PQ(eq)}`, sqJudge(rs), `${PQ(v)} = ${exact}`, { kp: 'sqr', hints: ['استعملْ خاصيّةَ الجذرِ التربيعيّ: خُذِ الجذرَ التربيعيَّ لكلِّ طرفٍ (±)، ثم أَضِفْ أو اطرحْ لتحصلَ على المتغيّر.'], sol: o.sol || [`${PQ(lin)} = ± √${AR(n)}`, `${PQ(v)} = ${exact}`], ...o });
  P.ans.w = '260px'; P._sq = { a, b, n, rs, eq }; return P; }
if (typeof document !== 'undefined' && !window.__g9ch7kp2) { window.__g9ch7kp2 = 1; document.addEventListener('focusin', e => { const t = e.target; if (!t.matches || !t.matches('input.ans') || t.dataset.kp !== 'sqr') return; const kx = document.querySelector('#kp .kx'); if (!kx) return; const have = new Set([...kx.querySelectorAll('button')].map(b => b.dataset.k)); ['√', '±', '/', '،'].forEach(k => { if (!have.has(k)) { have.add(k); kx.insertAdjacentHTML('afterbegin', `<button type="button" data-k="${k}">${k}</button>`); } }); }); }
GN.psq = 'تحليلُ المربّعِ الكاملِ لثلاثيّةِ حدود'; GN.sqq = 'حلُّ معادلةِ مربّعٍ كاملٍ بالجذرِ التربيعيّ'; GN.sqi = 'خاصيّةُ الجذرِ التربيعيّ (جذورٌ غيرُ نسبيّة)';
G.psq = () => { const v = pick(['س', 'ص', 'ن', 'م', 'ك']), sg = pick([1, -1]); let a, b; do { a = rr(1, 7); b = rr(1, 9); } while (gcd(a, b) !== 1); const A = `${a === 1 ? '' : a}${v}`; const orig = pstr(pmul(parse(`(${A}${sg > 0 ? '+' : '-'}${b})`), parse(`(${A}${sg > 0 ? '+' : '-'}${b})`))); return genFac('', orig, `(${A}${sg > 0 ? '+' : '-'}${b})^2`, { skill: 'psq' }); };
G.sqq = () => { const v = pick(['س', 'ص', 'ن', 'م']), a = pick([1, 1, 2, 3]), b = a * nz(-6, 6), k = rr(1, 9); const n = (k * a) * (k * a); const eq = `(${a === 1 ? '' : a}${v}${b > 0 ? '+' : ''}${b})^2=${n}`; const rs = uniq([(-b - k * a) / a, (-b + k * a) / a].map(x => Number.isInteger(x) ? String(x) : null).filter(x => x !== null)); return RTSM('', `حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ: ${PQ(eq)}`, rs, { v, eq, skill: 'sqq' }); };
G.sqi = () => { const v = pick(['س', 'ص', 'ن', 'م']), a = pick([1, 1, 2]), b = nz(-9, 9); let n; do n = rr(2, 40); while (Number.isInteger(Math.sqrt(n))); const P = SQ('', v, a, b, n, { skill: 'sqi' }); return P; };
units['7-6'] = { kind: 'lesson', title: 'المعادلاتُ التربيعيّة: المربّعاتُ الكاملة', gens: ['psq', 'sqq', 'sqi'], idea: 'أميّزُ ثلاثيّاتِ الحدودِ التي تشكّلُ مربّعًا كاملًا وأحلّلُها، وأحلُّ معادلاتٍ تتضمّنُ مربّعاتٍ كاملة.',
  vocab: [['المربع الكامل لثلاثية حدود', 'ثلاثيّةُ حدودٍ يكونُ حدُّها الأولُ والأخيرُ مربّعين كاملين وحدُّها الأوسطُ ضعفَ ناتجِ ضربِ الجذرِ التربيعيّ للحدّين الأولِ والأخير بإشارةٍ موجبةٍ أو سالبة.']],
  intro: [{ h: 'لماذا؟ سقوطُ الأجسام', p: 95, html: `<p>يسقطُ الحجرُ والكيسُ بالسرعةِ نفسِها؛ لذا ستحتاجُ إلى حلِّ المعادلةِ ${PQ('-5ن^2+ل=0')} لمعرفةِ الزمنِ الذي يحتاجُ إليه الجسمُ كي يصلَ إلى الأرضِ إذا سقطَ من ارتفاعٍ ابتدائيٍّ (ل) مترًا فوقَ الأرض، حيثُ (ن) تمثّلُ الزمنَ بالثواني بعد سقوطِ الجسم.</p>` },
    { h: 'تحليلُ ثلاثيّةِ حدودٍ على صورةِ مربّعٍ كامل', p: 95, html: `<p>تعلّمتَ قاعدةَ مفكوكِ ثنائيّتَي الحدّ ${PQ('(أ+ب)^2')} و ${PQ('(أ-ب)^2')}: ${PQ('(أ+ب)^2=أ^2+2أب+ب^2')} و ${PQ('(أ-ب)^2=أ^2-2أب+ب^2')}. وتساعدُك هذه القواعدُ على تحليلِ ثلاثيّاتِ الحدودِ التي تشكّلُ مربّعًا كاملًا.</p><p>لتكونَ ثلاثيّةُ حدودٍ قابلةً للتحليلِ على صورةِ مربّعٍ كامل، يجبُ أن يكونَ الحدّان الأولُ والأخيرُ مربّعين كاملين، وأن يكونَ الحدُّ الأوسطُ ضعفَ ناتجِ ضربِ الجذرِ التربيعيّ للحدّين الأولِ والأخير بإشارةٍ موجبةٍ أو سالبة.</p><p><b>مثال:</b> ${PQ('16س^2+24س+9')}: الحدُّ الأولُ ${PQ('16س^2=(4س)^2')} ، الأخيرُ ${PQ('9=3^2')} ، والأوسطُ ${PQ('24س=2(4س)(3)')} ← ${PQ('(4س+3)^2')}.</p><p><b>أمثلة:</b> ${PQ('س^2+8س+16=(س+4)(س+4)=(س+4)^2')} ، ${PQ('س^2-6س+9=(س-3)(س-3)=(س-3)^2')}</p>` },
    { h: 'ملخّصُ المفهوم: طرقُ التحليل', p: 96, html: `<div style="overflow-x:auto;max-width:100%"><table style="border-collapse:collapse;width:100%;min-width:0;font-size:.92em"><tr><th>الخطوات</th><th>عددُ الحدود</th><th>أمثلة</th></tr><tr><td>١: حلِّلْ بإخراجِ (ق.م.أ).</td><td>أيُّ عدد</td><td>${PQ('4س^3+2س^2-6س=2س(2س^2+س-3)')}</td></tr><tr><td>٢: تحقّقْ هل كثيرةُ الحدودِ تشكّلُ فرقًا بين مربعين أم ثلاثيّةَ حدودٍ على صورةِ مربّعٍ كامل.</td><td>٢ أو ٣</td><td>${PQ('9س^2-16=(3س+4)(3س-4)')}</td></tr><tr><td>٣: طبِّقْ أنماطَ التحليلِ لـ س² + ب س + جـ أو أ س² + ب س + جـ، أو حلِّلْ بتجميعِ الحدود.</td><td>٣ أو ٤</td><td>${PQ('س^2-8س+12=(س-2)(س-6)')}</td></tr></table></div>` },
    { h: 'حلُّ معاداتٍ تتضمّنُ مربّعاتٍ كاملة'.replace('معاداتٍ', 'معادلاتٍ'), p: 97, html: '<p>عند استخدامِ خاصيّةِ الضربِ الصفريّ في حلِّ معادلاتٍ تتضمّنُ عواملَ متكرّرة، يكفي مساواةُ أحدِ هذه العواملِ بالصفر.</p>' },
    { h: 'خاصيّةُ الجذرِ التربيعيّ', p: 98, html: `<p>لحلِّ المعادلةِ التربيعيّةِ على الصورةِ ${PQ('س^2=ن')} خُذِ الجذرَ التربيعيَّ لكلِّ طرف. لأيِّ عددٍ حقيقيٍّ ن ≥ ٠ ، إذا كان س² = ن فإنّ س = ± √ن.</p><p><b>مثال:</b> ${PQ('س^2=25')} ← س = ± √٢٥ = ± ٥.</p><p>إذا كانتْ ن ليستْ مربّعًا كاملًا فنحتاجُ إلى تقريبِ الجذرِ التربيعيّ باستعمالِ الآلةِ الحاسبة، أمّا إذا كانتْ ن مربّعًا كاملًا فنحصلُ على إجابةٍ دقيقة. قراءةُ الرياضيّات: «± √١٦» تُقرأ «موجب أو سالب الجذر التربيعي لـ ١٦».</p>` }],
  examples: [
    EX('مثال ١ (أ): تمييزُ المربّعِ الكامل', 96, `حدِّدْ إن كانتْ ${PQ('4ص^2+12ص+9')} تشكّلُ مربّعًا كاملًا أم لا، وإذا كانتْ كذلك فحلّلْها.`, [['هل الحدُّ الأولُ مربّعٌ كامل؟', 'نعم: ٤ص² = (٢ص)².'], ['هل الحدُّ الأخيرُ مربّعٌ كامل؟', 'نعم: ٩ = ٣².'], ['هل الحدُّ الأوسطُ يساوي ٢(٢ص)(٣)؟', 'نعم: ١٢ص = ٢(٢ص)(٣).'], ['النتيجة', PQ('4ص^2+12ص+9=(2ص+3)^2')]]),
    EX('مثال ١ (ب)', 96, `حدِّدْ إن كانتْ ${PQ('9س^2-6س+4')} تشكّلُ مربّعًا كاملًا أم لا.`, [['الحدُّ الأول والأخير', '٩س² = (٣س)² و ٤ = ٢² كلاهما مربّعٌ كامل.'], ['الحدُّ الأوسط', 'لا: −٦س ≠ −٢(٣س)(٢) = −١٢س.'], ['النتيجة', 'لا تشكّلُ ثلاثيّةُ الحدودِ ٩س² − ٦س + ٤ مربّعًا كاملًا.']]),
    CF(mcq('١ (أ)', 'هل ٩ص² + ٢٤ص + ١٦ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 0, { sol: ['٩ص² = (٣ص)² ، ١٦ = ٤² ، ٢٤ص = ٢(٣ص)(٤) ← نعم: (٣ص + ٤)².'] }), { p: 96 }), CF(FAC('١ (أ) حلِّلْ', '9ص^2+24ص+16'), { p: 96 }),
    CF(mcq('١ (ب)', 'هل ٢أ² + ١٠أ + ٢٥ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 1, { sol: ['٢أ² ليس مربّعًا كاملًا، فلا تشكّلُ مربّعًا كاملًا.'] }), { p: 96 }),
    EX('مثال ٢ (أ): التحليلُ التامّ', 97, `حلِّلْ ${PQ('5س^2-80')} ، وإذا لم يكنْ ممكنًا فاكتبْ «أوّليّة».`, [['الخطوة ١: (ق.م.أ) = ٥', PQ('5(س^2-16)')], ['الخطوة ٢: فرقٌ بين مربعين', PQ('5(س-4)(س+4)')]]),
    EX('مثال ٢ (ب)', 97, `حلِّلْ ${PQ('9س^2-6س-35')}.`, [['الخطوة ١', '(ق.م.أ) للحدود = ١.'], ['الخطوة ٢', 'لأنّ ٣٥ ليس مربّعًا كاملًا فالحدودُ الثلاثةُ لا تشكّلُ مربّعًا كاملًا.'], ['الخطوة ٣', 'ابحثْ عن عددين ناتجُ ضربِهما ٩ × (−٣٥) = −٣١٥ ومجموعُهما −٦: ‏−٢١ و ١٥.'], ['جمِّع', PQ('9س^2-21س+15س-35=3س(3س-7)+5(3س-7)=(3س-7)(3س+5)')]]),
    CF(FAC('٢ (أ)', '2س^2-32'), { p: 97 }), CF(FAC('٢ (ب)', '12س^2+5س-25'), { p: 97 }),
    EX('مثال ٣: معادلةٌ تتضمّنُ عاملًا متكرّرًا', 97, `حُلَّ المعادلةَ ${PQ('9س^2-48س=-64')}.`, [['أضفْ ٦٤ إلى الطرفين', PQ('9س^2-48س+64=0')], ['تحقّقْ أنّها مربّعٌ كامل', PQ('(3س)^2-2(3س)(8)+(8)^2=0')], ['حلِّلْ', PQ('(3س-8)^2=0')], ['ضعْ أحدَ العاملين المتكرّرين = ٠', PQ('3س-8=0')], ['حلّ', 'س = ٨/٣']]),
    CF(RTS('٣ (أ)', 'أ^2+12أ+36=0', { v: 'أ' }), { p: 98 }), CF(RTS('٣ (ب)', 'ص^2-{4;3}ص+{4;9}=0', { v: 'ص', sol: ['(ص − ٢/٣)² = ٠ ← ص = ٢/٣ (جذرٌ واحد)'] }), { p: 98 }),
    EX('مثال ٤ (أ): خاصيّةُ الجذرِ التربيعيّ', 98, `حُلَّ المعادلةَ ${PQ('(ص-6)^2=81')}.`, [['المعادلةُ الأصليّة', PQ('(ص-6)^2=81')], ['خاصيّةُ الجذرِ التربيعيّ', 'ص − ٦ = ± √٨١'], ['٨١ = ٩ × ٩', 'ص − ٦ = ± ٩'], ['أضفْ ٦ إلى الطرفين', 'ص = ٦ ± ٩'], ['افصلْ إلى معادلتين وبسِّطْ', 'ص = ١٥ أو ص = −٣']]),
    EX('مثال ٤ (ب)', 99, `حُلَّ المعادلةَ ${PQ('(س+6)^2=12')}.`, [['خاصيّةُ الجذرِ التربيعيّ', 'س + ٦ = ± √١٢'], ['اطرحْ ٦ من الطرفين', 'س = −٦ ± √١٢'], ['الجذران', 'س = −٦ + √١٢ ≈ −٢٫٥٤ ، س = −٦ − √١٢ ≈ −٩٫٤٦']]),
    CF(RTS('٤ (أ)', '(أ-10)^2=121', { v: 'أ' }), { p: 99 }), CF(SQ('٤ (ب)', 'ع', 1, 3, 26), { p: 99 }),
    EX('مثال ٥ (فيزياء): حلُّ المعادلة', 99, 'أُسقطتْ كرةٌ من ارتفاعِ ٦٨ مترًا. إذا كانتِ المعادلةُ ع = −٥ن² + ع₀ تُستعملُ لإيجادِ عددِ الثواني (ن) التي تحتاجُ إليها الكرةُ للوصولِ إلى الارتفاعِ (ع) من الارتفاعِ الابتدائيّ (ع₀) بالمتر، فأوجدِ الزمنَ الذي تستغرقُه الكرةُ للوصولِ إلى الأرض.', [['عند مستوى الأرض ع = ٠ والارتفاعُ الابتدائيّ ٦٨', PQ('0=-5ن^2+68')], ['اطرحْ ٦٨ من الطرفين', PQ('-68=-5ن^2')], ['اقسمْ على −٥', 'ن² = ١٣٫٦'], ['خاصيّةُ الجذرِ التربيعيّ', 'ن ≈ ± ٣٫٧'], ['بما أنّ العددَ السالبَ هنا ليس منطقيًّا', 'تستغرقُ الكرةُ ٣٫٧ ثوانٍ تقريبًا للوصولِ إلى الأرض.']]),
    CF(num('٥ (فيزياء)', 'أوجدِ الزمنَ الذي تستغرقُه الكرةُ للوصولِ إلى الأرضِ إذا أُسقطتْ من سطحِ مبنًى ارتفاعُه نصفُ الارتفاعِ المذكورِ أعلاه (٣٤ مترًا). قرِّبْ إلى أقربِ جزءٍ من عشرة.', Math.round(Math.sqrt(34 / 5) * 10) / 10, { unit: 'ث', tol: 0.051, sol: ['٠ = −٥ن² + ٣٤ ← ن² = ٦٫٨ ← ن ≈ ٢٫٦ ثانية'] }), { p: 99 })],
  ex: [
    ['✅ تأكّد', 100, at(100, [
      mcq('١ (مثال ١)', 'هل ٢٥س² + ٦٠س + ٣٦ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 0, { sol: ['(٥س)² + ٢(٥س)(٦) + ٦² = (٥س + ٦)²'] }), FAC('١ (حلِّلْ)', '25س^2+60س+36'),
      mcq('٢', 'هل ٦س² + ٣٠س + ٣٦ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 1, { sol: ['٦س² ليس مربّعًا كاملًا (لكنّها قابلةٌ للتحليل: ٦(س + ٢)(س + ٣)).'] }),
      FAC('٣ (مثال ٢)', '2س^2-س-28'), FAC('٤', '4س^2+64'), FAC('٥', '4س^2+9س-16'),
      RTS('٦ (المثالان ٣، ٤)', '4س^2=36'), RTS('٧', '64ص^2-48ص+18=9', { v: 'ص' }), SQ('٨', 'ع', 1, 5, 47),
      num('٩ (طلاء، مثال ٥)', 'سقطتْ فرشاةُ الدهان من نايف أثناءَ قيامِه بطلاءِ غرفةِ نومِه، من ارتفاعِ ٢ م. استعملِ المعادلةَ ع = −٥ن² + ع₀ لإيجادِ العددِ التقريبيِّ للثواني التي تستغرقُها الفرشاةُ للوصولِ إلى الأرض (قرِّبْ إلى أقربِ جزءٍ من مئة).', Math.round(Math.sqrt(0.4) * 100) / 100, { unit: 'ث', tol: 0.0105, sol: ['٠ = −٥ن² + ٢ ← ن² = ٠٫٤ ← ن ≈ ٠٫٦٣ ثانية'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 100, at(100, [
      mcq('١٠ (مثال ١)', 'هل ٤س² − ٤٢س + ١١٠ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 1, { sol: ['(٢س)² = ٤س² لكنّ الحدَّ الأخيرَ ١١٠ ليس مربّعًا كاملًا.'] }),
      mcq('١١', 'هل ١٦س² − ٥٦س + ٤٩ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 0, { sol: ['(٤س)² − ٢(٤س)(٧) + ٧² = (٤س − ٧)²'] }), FAC('١١ (حلِّلْ)', '16س^2-56س+49'),
      mcq('١٢', 'هل ٨١س² − ٩٠س + ٢٥ تشكّلُ مربّعًا كاملًا؟', ['نعم', 'لا'], 0, { sol: ['(٩س − ٥)²'] }), FAC('١٢ (حلِّلْ)', '81س^2-90س+25'),
      FAC('١٣ (مثال ٢)', '24د^2+39د-18'), FAC('١٤', '8س^2+10س-21'), FAC('١٥', '2ب^2+12ب-24'), FAC('١٦', '16أ^2-121ب^2'), FAC('١٧', '12م^3-22م^2-70م'), FAC('١٨', '8ج^2-88ج+242'), FAC('١٩', 'و^2-و^4'), FAC('٢٠', '12ل^3-3ل'), FAC('٢١', '16ك^3-48ك^2+36ك'), FAC('٢٢', '4ن^3+10ن^2-84ن'), FAC('٢٣', '2أ^2 ب^2-2أ^2-2أ ب^3+2أ ب'), FAC('٢٤', '2ر^3-ر^2-72ر+36'), FAC('٢٥', '3ك^3-24ك^2+48ك'), FAC('٢٦', 'ج^2+2ج-3ه^2+4ه'), FAC('٢٧', '8ص^2-200ع^2'),
      RTS('٢٨ (المثالان ٣، ٤)', '4م^2-24م+36=0', { v: 'م' }), SQ('٢٩', 'ص', 1, -4, 7), RTS('٣٠', 'أ^2+{10;7}أ+{25;49}=0', { v: 'أ', sol: ['(أ + ٥/٧)² = ٠ ← أ = −٥/٧'] }), RTS('٣١', 'س^2-{3;2}س+{9;16}=0', { sol: ['(س − ٣/٤)² = ٠ ← س = ٣/٤'] }),
      RTS('٣٢', 'س^2+8س+16=25'), RTS('٣٣', '5س^2-60س=-180'), RTS('٣٤', '4س^2=80س-400'), RTS('٣٥', '9-54س=-81س^2'), SQ('٣٦', 'ج', 2, 1, 15, { eq: '4ج^2+4ج+1=15', sol: ['٤ج² + ٤ج + ١ = (٢ج + ١)² = ١٥', '٢ج + ١ = ± √١٥ ← ج = (−١ ± √١٥)/٢'] }),
      num('٣٧ (فيزياء، مثال ٥)', 'أُسقطَ بالونُ ماءٍ في تجربةٍ من نافذةٍ في المدرسة، ارتفاعُها ٩ م. ما الزمنُ الذي يستغرقُه البالونُ ليصلَ إلى الأرض؟ قرِّبِ الإجابةَ إلى أقربِ جزءٍ من مئة.', Math.round(Math.sqrt(9 / 5) * 100) / 100, { unit: 'ث', tol: 0.0105, sol: ['٠ = −٥ن² + ٩ ← ن² = ١٫٨ ← ن ≈ ١٫٣٤ ثانية'] }),
      XA('٣٨ (هندسة)', 'تُمثَّلُ مساحةُ مربّعٍ بالعبارةِ ٩س² − ٤٢س + ٤٩. أوجدْ طولَ ضلعِ المربّع.', '3س-7', { free: true, sol: ['٩س² − ٤٢س + ٤٩ = (٣س − ٧)² ← طولُ الضلعِ (٣س − ٧)'] }),
      open('٣٩ (هندسة)', 'إذا كانتِ العبارةُ ٨ص³ + ٤٠ص² + ٥٠ص تمثّلُ حجمَ منشورٍ رباعيٍّ قاعدتُه مستطيلة، فأوجدِ الأبعادَ الممكنةَ على صورةِ كثيراتِ حدودٍ بمعاملاتِ أعدادٍ صحيحة.', '٨ص³ + ٤٠ص² + ٥٠ص = ٢ص(٤ص² + ٢٠ص + ٢٥) = ٢ص(٢ص + ٥)² ← الأبعادُ الممكنة: ٢ص ، (٢ص + ٥) ، (٢ص + ٥) (أو ص ، ٢(٢ص + ٥) ، (٢ص + ٥)).')])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 101, at(101, [
      mcq('٤٠ (اكتشفِ الخطأ)', 'حلّلَ كلٌّ من منصورٍ وفيصلٍ العبارةَ س⁸ − س⁴ تحليلًا تامًّا. منصور: س⁴(س² + ١)(س² − ١). فيصل: س⁴(س² + ١)(س − ١)(س + ١). أيُّهما إجابتُه صحيحة؟', ['منصور', 'فيصل'], 1, { sol: ['س² − ١ فرقٌ بين مربعين ويمكنُ تحليلُه إلى (س − ١)(س + ١)، فالتحليلُ التامّ هو ما كتبَه فيصل.'] }),
      open('٤١ (تحدٍّ)', 'حلِّلْ س^(ن+٦) + س^(ن+٢) + س^ن تحليلًا تامًّا.', 'س^ن(س⁶ + س² + ١)'),
      open('٤٢ (مسألةٌ مفتوحة)', 'اكتبْ معادلةَ ثلاثيّةِ حدودٍ تشكّلُ مربّعًا كاملًا يكونُ معاملُ الحدِّ الأوسطِ فيها سالبًا والحدُّ الأخيرُ كسرًا اعتياديًّا، ثم حُلَّ المعادلة.', 'مثال: س² − ٢س/٣ + ١/٩ = ٠ ← (س − ١/٣)² = ٠ ← س = ١/٣.'),
      open('٤٣ (تبرير)', 'اكتبْ مثالًا مضادًّا للعبارة: «معادلةُ كثيرةِ الحدودِ من الدرجةِ الثالثةِ ثلاثةُ حلولٍ حقيقيّةٍ دائمًا».', 'مثال: س³ − س = ٠ ← س(س − ١)(س + ١) = ٠ لها ثلاثةُ حلولٍ، أمّا س³ − ١ = ٠ فلها حلٌّ حقيقيٌّ واحدٌ هو س = ١. (أو س³ = ٠ ← س = ٠ فقط).'),
      open('٤٤ (اكتب)', 'فسِّرْ كيف تحلّلُ كثيرةَ حدودٍ تحليلًا تامًّا.', 'أحلّلُ أولًا بإخراجِ (ق.م.أ)، ثم أنظرُ: فرقٌ بين مربعين؟ مربّعٌ كامل؟ ثلاثيّةُ حدودٍ أخرى (م ، ن)؟ أو أربعةُ حدودٍ (تجميع)؟ وأكرّرُ التحليلَ حتى لا يمكنَ تحليلُ أيِّ عاملٍ أكثر.'),
      mcq('٤٥', 'حدِّدْ ثلاثيّةَ الحدودِ التي تختلفُ عن كثيراتِ الحدودِ الأخرى فيما يأتي: ٩س² − ٢٤س + ١٦ ، ٤س² + ١٠س + ٤ ، ٢٥س² + ١٠س + ١ ، ٤س² − ٣٦س + ٨١', ['٩س² − ٢٤س + ١٦', '٤س² + ١٠س + ٤', '٢٥س² + ١٠س + ١', '٤س² − ٣٦س + ٨١'], 1, { sol: ['الثلاثيّاتُ الأخرى مربّعاتٌ كاملة، أمّا ٤س² + ١٠س + ٤ فحدُّها الأوسطُ ١٠س ≠ ٢(٢س)(٢) = ٨س، فهي ليستْ مربّعًا كاملًا.'] }),
      open('٤٦ (اكتب)', 'فسِّرْ كيف تحدّدُ إذا كانتْ ثلاثيّةُ الحدودِ تشكّلُ مربّعًا كاملًا.', 'الحدّان الأولُ والأخيرُ مربّعان كاملان، والحدُّ الأوسطُ يساوي ضعفَ ناتجِ ضربِ جذريهما (موجبًا أو سالبًا).')])],
    ['📝 تدريبٌ على اختبار', 101, at(101, [
      mcq('٤٧', 'حُلَّ المعادلةَ (س − ٣)² = ٢٥.', ['−٨ ، ٢', '−٢ ، ٨', '٤ ، ١٤', '−٤ ، ١٤'], 1, { sol: ['س − ٣ = ± ٥ ← س = ٨ أو س = −٢'] }),
      mcq('٤٨ (هندسة)', 'إذا كان محيطُ دائرةٍ ٦ط/٥ وحدة، فما مساحتُها؟', ['٣ط/٥ وحدة مربعة', '١٢ط/٥ وحدة مربعة', '٩ط/٢٥ وحدة مربعة', '٣٠ط/٢٥ وحدة مربعة'], 2, { sol: ['٢ط نق = ٦ط/٥ ← نق = ٣/٥ ← المساحةُ = ط × (٣/٥)² = ٩ط/٢٥'] })])],
    ['📚 مراجعةٌ تراكميّة', 102, at(102, [
      FAC('٤٩ (الدرس ٧-٥)', '4س^2-81ص^2'), FAC('٥٠', '100ل^2-1'), FAC('٥١', '3أ^2-20'), FAC('٥٢', '25ن^2-1'),
      RTS('٥٣ (الدرس ٧-٤)', '6س^2-48س+90=0'), RTS('٥٤', '14س^2+14س=28'), RTS('٥٥', '2س^2-10س=48'),
      fld('٥٦ (مهارةٌ سابقة)', 'أوجدْ ميلَ المستقيمِ المارِّ بالنقطتين (٥ ، ٧) ، (−٢ ، −٣). (اكتبْ البسطَ والمقام)', [['البسط', 10], ['المقام', 7]], { sol: ['م = (٧ − (−٣))/(٥ − (−٢)) = ١٠/٧'] })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 102, at(102, [
      fld('٥٧', 'أوجدْ ميلَ المستقيمِ المارِّ بالنقطتين (٢ ، −١) ، (٥ ، −٣). (البسط والمقام)', [['البسط', -2], ['المقام', 3]], { sol: ['م = (−٣ − (−١))/(٥ − ٢) = −٢/٣'] }),
      mcq('٥٨', 'ما ميلُ المستقيمِ المارِّ بالنقطتين (−٥ ، ٤) ، (−٥ ، −١)؟', ['٠', '١', 'غيرُ معرَّف', '٥'], 2, { sol: ['فرقُ الإحداثيّاتِ السينيّةِ = ٠ فالميلُ غيرُ معرَّف (مستقيمٌ رأسيّ).'] }),
      num('٥٩', 'أوجدْ ميلَ المستقيمِ المارِّ بالنقطتين (−٢ ، ٣) ، (٨ ، ٣).', 0, { sol: ['م = (٣ − ٣)/(٨ − (−٢)) = ٠'] })])]] };


/* ═════════ التهيئة والاختبارات (ص ٦١ ، ١٠٣ ، ١٠٤–١٠٥) ═════════ */
const gcdAll = a => a.reduce((x, y) => gcd(x, y));
units.t7r = { kind: 'test', title: 'التهيئةُ للفصل ٧', idea: 'مراجعةُ خاصيّةِ التوزيعِ وضربِ ثنائيّاتِ الحدّ والمربّعاتِ الكاملة من الفصل السادس.',
  ex: [['📝 اختبارٌ سريع', 61, at(61, [
    XA('١ (الدرس ٦-٥)', 'استعملْ خاصيّةَ التوزيعِ لإعادةِ كتابةِ العبارةِ وبسِّطْها: أ(أ + ٥)', 'أ^2+5أ', { free: true, sol: ['أ × أ + أ × ٥ = أ² + ٥أ'] }),
    XA('٢', 'استعملْ خاصيّةَ التوزيعِ: ٢(س + ٣)', '2س+6', { free: true, sol: ['٢س + ٦'] }),
    XA('٣', 'استعملْ خاصيّةَ التوزيعِ: ن(ن − ٣ن² + ٢)', 'ن^2-3ن^3+2ن', { free: true, sol: ['ن² − ٣ن³ + ٢ن'] }),
    XA('٤', 'استعملْ خاصيّةَ التوزيعِ: −٦(س² − ٥س + ٦)', '-6س^2+30س-36', { free: true, sol: ['−٦س² + ٣٠س − ٣٦'] }),
    num('٥ (مال)', 'ذهبَ خمسةُ أصدقاءَ إلى متنزّهٍ ترفيهيّ، فاشترى كلٌّ منهم بطاقةَ دخولٍ بـ ٩ ريالات، وعلبةَ عصيرٍ بـ ٣ ريالات، وشطيرةً بـ ٦ ريالات. العبارةُ ٥(٩ + ٣ + ٦) تمثّلُ المبلغَ الإجماليَّ الذي دفعوه جميعًا؛ فكم ريالًا دفعوا؟', 5 * (9 + 3 + 6), { unit: 'ريالًا', sol: ['٥(٩ + ٣ + ٦) = ٥ × ١٨ = ٩٠'] }),
    ...[['٦ (الدرس ٦-٦)', '(س+2)(س-5)'], ['٧', '(س+4)(س-1)'], ['٨', '(2أ-3)(5أ+4)'], ['٩', '(3س-4)(س+5)'], ['١٠', '(س+4)(س+7)'], ['١١', '(9أ+ب)(6أ-2ب)']].map(([t, e]) => XA(t, `أوجدْ ناتجَ الضربِ: ${PQ(e)}`, pstr(parse(e)), { free: true, sol: [`${PQ(e)} = ${PQ(pstr(parse(e)))}`] })),
    XA('١٢ (مفرش مائدة)', 'مفرشُ مائدةٍ مستطيلُ الشكلِ طولُه (٢س + ٣) وعرضُه (س + ١). اكتبْ عبارةً تمثّلُ مساحتَه (بعد التبسيط).', '2س^2+5س+3', { free: true, sol: ['(٢س + ٣)(س + ١) = ٢س² + ٥س + ٣'] }),
    ...[['١٣ (الدرس ٦-٧)', '(أ-3)^2'], ['١٤', '(س+5)^2'], ['١٥', '(3س-2ص)^2'], ['١٦', '(2س+5ص)(2س-5ص)']].map(([t, e]) => XA(t, `أوجدْ ناتجَ: ${PQ(e)}`, pstr(parse(e)), { free: true, sol: [`${PQ(e)} = ${PQ(pstr(parse(e)))}`] })),
    XA('١٧ (تصوير)', 'صورةٌ بُعداها (س + ٦) سم و (س − ٦) سم. فما مساحتُها؟', 'س^2-36', { free: true, sol: ['(س + ٦)(س − ٦) = س² − ٣٦ سم²'] })])]] };
units.t7c = { kind: 'test', title: 'اختبارُ الفصل ٧', idea: 'اختبارُ الفصلِ كاملًا (١–٣٠).',
  ex: [['📝 اختبارُ الفصل', 103, at(103, [
    PFM('١', '25س^2 ص^4'), PFM('٢', '17أ ب^2'), PFM('٣', '-18ج^5 د^3'),
    (() => { let c = 0; const ws = []; for (let r = 4; r <= 140; r++) if (140 % r === 0 && 140 / r >= 6) { c++; ws.push(`${r} × ${140 / r}`); } return num('٤ (حديقة)', 'زرعَ مالكٌ ١٤٠ نبتةً مرتّبةً على صورةِ مستطيلٍ في حديقةِ منزلِه. فكم طريقةً يمكنُه ترتيبُها ليكونَ لديه على الأقلِّ ٤ صفوف، وعددُ النباتاتِ نفسُه في كلِّ صفّ، على ألّا يقلَّ عن ٦ نباتات؟', c, { sol: ['عواملُ ١٤٠ (عددُ الصفوف × النباتاتُ في الصفّ): ' + ws.join(' ، '), `عددُ الطرقِ = ${AR(c)}`] }); })(),
    GCFQ('٥', ['2أ', '8أ^2', '16أ^3']), GCFQ('٦', ['7ج', '24د']), GCFQ('٧', ['50ج^2 ه', '120ج ه']), GCFQ('٨', ['8ك^2 ر^2', '36ك ر']),
    mcq('٩ (اختيارٌ من متعدّد)', 'إذا كانتْ مساحةُ المستطيلِ أدناه ٢س² − س − ١٥ وحدةً مربّعة وعرضُه (٢س + ٥)، فما طولُه؟', ['س − ٥', 'س + ٣', 'س − ٣', '٢س − ٣'], 2, { sol: ['٢س² − س − ١٥ = (٢س + ٥)(س − ٣) ← الطولُ س − ٣'] }),
    GFAC('١٠', '5س ص-10س'), GFAC('١١', '7أ ب+14أ ب^2+21أ^2 ب'), GFAC('١٢', '4س^2+8س+س+2'), GFAC('١٣', '10أ^2-50أ-أ+5'),
    RTS('١٤', 'ص(ص-14)=0', { v: 'ص' }), RTS('١٥', '3س(س+6)=0'), RTS('١٦', 'أ^2=12أ', { v: 'أ' }),
    mcq('١٧ (اختيارٌ من متعدّد)', 'ترغبُ نوالُ في فرشِ غرفةِ مساحتُها (س² − ٩) مترٍ مربّعٍ بالسجّاد، إذا كان عرضُ الغرفةِ (س − ٣) مترًا، فما طولُها بالأمتار؟', ['س − ٣', 'س − ٩', 'س + ٣', '٣'], 2, { sol: ['س² − ٩ = (س − ٣)(س + ٣) ← الطولُ س + ٣'] }),
    FAC('١٨', 'س^2+7س+6'), FAC('١٩', 'س^2-3س-28'), FAC('٢٠', '10س^2-س-3'), FAC('٢١', '15س^2+7س-2'), FAC('٢٢', 'س^2-25'), FAC('٢٣', '4س^2-81'), FAC('٢٤', '9س^2-12س+4'), FAC('٢٥', '16س^2+40س+25'),
    RTS('٢٦', 'س^2-4س=21'), RTS('٢٧', 'س^2-2س-24=0'), RTS('٢٨', '6س^2-5س-6=0'), RTS('٢٩', '2س^2-13س+20=0'),
    mcq('٣٠ (اختيارٌ من متعدّد)', 'أيٌّ مما يأتي يُعدُّ عاملًا من عواملِ س⁴ − ١ عند تحليلِها تحليلًا تامًّا؟', ['س² − ١', 'س − ١', 'س', '١'], 1, { sol: ['س⁴ − ١ = (س² + ١)(س − ١)(س + ١) تحليلًا تامًّا، والعاملُ المذكورُ من بينها س − ١.'] })])]] };
units.t7x = { kind: 'test', title: 'الاختبارُ التراكميّ (الفصول ١–٧)', idea: 'اختيارٌ من متعدّد، وإجاباتٌ قصيرةٌ ومطوّلة.',
  ex: [['🔘 اختيارٌ من متعدّد', 104, at(104, [
    (() => { const ns = [54, 45, 36, 60], g = gcdAll(ns); const bk = Math.min(...ns) / g; return mcq('١', 'جهّزَ زيادٌ الأعدادَ المدوَّنةَ في الجدولِ لكلِّ نوعٍ من أنواعِ الكعك (بالشوكولاتة ٥٤ ، بالفراولة ٤٥ ، بالفواكه ٣٦ ، بالكراميل ٦٠). إذا أرادَ وضعَ العددِ نفسِه من كلِّ نوعٍ في كلِّ سلّة، بحيثُ تحوي السلّةُ أكبرَ عددٍ ممكنٍ من كلِّ نوعٍ من أنواعِ الكعكِ جميعِها، فما عددُ السلالِ اللازمة؟ (تلميح: لا يُشترطُ استخدامُ جميعِ قطعِ الكعك).', ['١٨', '١٦', '١٢', '١٠'].map(x => x), ['١٨', '١٦', '١٢', '١٠'].indexOf(AR(bk)), { sol: [`(ق.م.أ) للأعدادِ ٥٤ ، ٤٥ ، ٣٦ ، ٦٠ = ${AR(g)} ← كلُّ سلّةٍ تحوي ${AR(g)} قطعٍ من كلِّ نوع.`, `أقلُّ نوعٍ ٣٦ قطعةً ← عددُ السلالِ = ٣٦ ÷ ${AR(g)} = ${AR(bk)}`] }); })(),
    mcq('٢', 'باستعمالِ المعلوماتِ في السؤالِ ١، كم قطعةَ كعكٍ من كلِّ نوعٍ ستحتوي كلُّ سلّة؟', ['٢', '٣', '٤', '٦'], 1, { sol: ['(ق.م.أ) = ٣ قطعٍ من كلِّ نوع.'] }),
    mcq('٣', 'حلِّلْ: م ن + ٥م − ٣ن − ١٥', ['(م ن − ٣)(٥)', '(ن − ٣)(م + ٥)', '(م − ٥)(ن + ٣)', '(م − ٣)(ن + ٥)'], 3, { sol: ['م(ن + ٥) − ٣(ن + ٥) = (م − ٣)(ن + ٥)'] }),
    mcq('٤', 'أيٌّ مما يأتي يمثّلُ حلًّا للمعادلةِ س² + ٦س − ١١٢ = ٠؟', ['−١٤', '−٨', '٦', '١٢'], 0, { sol: ['(س + ١٤)(س − ٨) = ٠ ← س = −١٤ أو ٨'], ex: 'يمكنُ التحقّقُ من الحلِّ بتعويضِ العددِ في المعادلة.' }),
    mcq('٥', 'أيٌّ من كثيراتِ الحدودِ الآتيةِ كثيرةُ حدودٍ أوّليّة؟', ['٥س² + ٣٤س + ٢٤', '٤س² + ٢٢س + ١٠', '٤س² + ٣٨س + ٧٠', '٥س² + ٣س + ٤'], 3, { sol: ['٥س² + ٣س + ٤ لا يُحلَّلُ بأعدادٍ صحيحةٍ (أ × جـ = ٢٠ ولا عددين مجموعُهما ٣)، أمّا الباقي فتُحلَّل.'] }),
    mcq('٦', 'أيٌّ مما يأتي لا يُعدُّ عاملًا من عواملِ كثيرةِ الحدودِ ٤٥ب² − ٨٠جـ²؟', ['٥', '٣ب − ٤جـ', '٢ب − ٥جـ', '٣ب + ٤جـ'], 2, { sol: ['٤٥ب² − ٨٠جـ² = ٥(٣ب − ٤جـ)(٣ب + ٤جـ)'] }),
    mcq('٧', 'إذا كان حجمُ متوازي المستطيلاتِ أدناه (أبعادُه س ، س − ٥ ، س − ٤) يساوي ٥٦ س سنتمترًا مكعبًا، فأيٌّ من الأعدادِ التاليةِ لا يمثّلُ بُعدًا لمتوازي المستطيلات؟', ['٦ سم', '٧ سم', '٨ سم', '١٢ سم'], 0, { sol: ['س(س − ٤)(س − ٥) = ٥٦س ← س² − ٩س − ٣٦ = ٠ ← (س − ١٢)(س + ٣) = ٠ ← س = ١٢ ، فالأبعادُ ١٢ ، ٨ ، ٧ ولا يوجدُ ٦.'] }),
    mcq('٨', 'عند تحليلِ كثيرةِ الحدودِ ص² − ٩ص + ٢٠ نحصلُ على:', ['(ص − ١٠)(ص − ٢)', '(ص − ٥)(ص − ٤)', '(ص − ٧)(ص − ٢)', '(ص + ٢)(ص − ٥)'], 1, { sol: ['−٥ × −٤ = ٢٠ و −٥ + −٤ = −٩ ← (ص − ٥)(ص − ٤)'] })])],
  ['✍️ إجاباتٌ قصيرة', 105, at(105, [
    XA('٩ (مساحةُ المثلث)', 'مساحةُ مثلثٍ قائمِ الزاويةِ طولا ضلعَيْه القائمين ٢س ص² هـ و ٣س² ص. عبِّرْ عنها في صورةِ وحيدةِ حدّ.', '3س^3 ص^3 ه', { free: true, sol: ['½ × ٢س ص² هـ × ٣س² ص = ٣س³ص³هـ'] }),
    XA('١٠ (حجمُ الأسطوانة)', 'حجمُ أسطوانةٍ نصفُ قطرِ قاعدتِها ص وارتفاعُها ٣ص². عبِّرْ عنه في صورةِ وحيدةِ حدّ (اكتبْ ط حرفًا).', '3ط ص^4', { free: true, sol: ['ط × ص² × ٣ص² = ٣ط ص⁴'] }),
    XA('١١', 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا: م³ن² / (م ن)', 'م^2 ن', { free: true, sol: ['م^(٣−١) ن^(٢−١) = م²ن'] }),
    XA('١٢', 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا: (٣جـ²هـ³ / س²)³', '{27ج^6 ه^9;س^6}', { free: true, sol: ['(٣)³ جـ⁶ هـ⁹ / س⁶ = ٢٧جـ⁶هـ⁹ / س⁶'] }),
    XA('١٣', 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا: (٩س²ص³ / ٥هـ³س²ص²)⁰', '1', { free: true, sol: ['أيُّ عددٍ غيرِ صفريٍّ مرفوعٍ للقوّةِ صفرٍ يساوي ١.'] }),
    num('١٤', 'المعادلةُ ع = −١٦ن² + ٤٠ن + ٣ تمثّلُ ارتفاعَ بالونٍ فوق سطحِ الأرضِ بالقدمِ بعد ن ثانيةً من إطلاقِه. أوجدْ ارتفاعَه بعد ثانيتين من إطلاقِه.', -16 * 4 + 40 * 2 + 3, { unit: 'قدمًا', sol: ['ع = −١٦(٢)² + ٤٠(٢) + ٣ = −٦٤ + ٨٠ + ٣ = ١٩'] })])],
  ['📖 إجابةٌ مطوّلة', 105, at(105, [
    FAC('١٥ (أ)', '-16ن^2+200ن', { pre: 'المعادلةُ ع = −١٦ن² + ٢٠٠ن تمثّلُ ارتفاعَ كرةٍ تمَّ ركلُها من الأرضِ لأعلى. عبِّرْ عن الارتفاعِ بصورةِ كثيرةِ حدودٍ بعد تحليلِها تحليلًا تامًّا' }),
    num('١٥ (ب)', 'في أيِّ وقتٍ يكونُ ارتفاعُ الكرةِ عن الأرضِ مساويًا للصفر (غيرَ لحظةِ الإطلاق)؟ وضِّحْ معنى ذلك. (اكتبِ الزمنَ بالثواني)', 12.5, { unit: 'ث', sol: ['ع = ٠: −٨ن(٢ن − ٢٥) = ٠ ← ن = ٠ (لحظةُ الإطلاق) أو ن = ١٢٫٥', 'معنى ذلك: تعودُ الكرةُ إلى الأرضِ بعد ١٢٫٥ ثانيةً.'] }),
    fld('١٥ (جـ)', 'ما أقصى ارتفاعٍ تصلُ إليه الكرة؟ ومتى يكونُ ذلك؟', [['الزمنُ (ث)', 6.25], ['أقصى ارتفاع', 625]], { sol: ['الذروةُ في منتصفِ الجذرين ٠ و ١٢٫٥: ن = ٦٫٢٥ ثانية', 'ع = −١٦(٦٫٢٥)² + ٢٠٠(٦٫٢٥) = −٦٢٥ + ١٢٥٠ = ٦٢٥'] })])]] };


export default { units, gens: G, gnames: GN, skills: GN };

