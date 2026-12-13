// الفصل 6 — كثيرات الحدود — الصف الثالث المتوسط (الجزء الثاني)
// ───── أدواتٌ مشتركةٌ بين وحداتِ الفصل: محرّكُ جبرٍ رمزيّ (كثيراتُ حدودٍ بمعاملاتٍ كسريّةٍ وأسسٍ صحيحة) ─────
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
const isMonoExpr = q => { const p = parse(q); if (p.size !== 1) return false; return Object.values(mobj([...p.keys()][0])).every(e => e > 0); };
const monoWhy = q => { const p = parse(q); if (p.size > 1) return 'تتضمّنُ العبارةُ عمليّةَ جمعٍ أو طرح، فهي تحتوي على أكثرَ من حدّ.'; if (p.size === 0) return 'العددُ صفر ثابتٌ فهو وحيدةُ حد.'; const o = mobj([...p.keys()][0]); if (Object.values(o).some(e => e < 0)) return 'تتضمّنُ العبارةُ قسمةً على متغيّر، فهي ليست وحيدةَ حدّ.'; return Object.keys(o).length ? 'حاصلُ ضربِ عددٍ في متغيّرٍ أو أكثرَ بأسسٍ صحيحةٍ غيرِ سالبة، فهي وحيدةُ حد.' : 'العددُ الثابتُ وحيدةُ حد.'; };
function YN(tag, q, o = {}) { const y = isMonoExpr(q); const P = mcq(tag, `${o.pre || 'حدِّدْ إذا كانتِ العبارةُ وحيدةَ حدٍّ، وفسِّرْ إجابتَك'}: ${PQ(q)}`, ['نعم، وحيدةُ حد', 'لا، ليست وحيدةَ حد'], y ? 0 : 1, { sol: [`${y ? 'نعم' : 'لا'}؛ ${monoWhy(q)}`], ...o }); P._m = { q, y }; return P; }
/** مجموعةُ تمارينَ بالصيغةِ نفسها */
const SXS = (list, o = {}) => list.map(([tag, q, oo]) => SX(tag, q, { ...o, ...(oo || {}) }));
/** استعدّ للدرسِ اللاحق: ناتجُ قسمةِ أعدادٍ عشريّة */
const DIVQ = (tag, a, b, o = {}) => num(tag, `أوجدْ ناتجَ القسمة: ${PQ(`${a}÷${b < 0 ? '(' + b + ')' : b}`)}`, Math.round(a / b * 1e9) / 1e9, { sol: [`${AR(a).replace('-', '−')} ÷ ${AR(b).replace('-', '−')} = ${fmt(Math.round(a / b * 1e9) / 1e9)}`], skill: 'divdec', ...o });
const NEGP = v => v < 0 ? `(${v})` : `${v}`;
/** المخطّطُ الرمزيُّ للمولّدات */
const LET = [['س', 'ص', 'ع'], ['أ', 'ب', 'ج'], ['ك', 'ل', 'م'], ['ن', 'ر', 'ف'], ['د', 'ه', 'و']];
const letters = k => pick(LET).slice(0, k);
const tm = (vs, mx, cm = 9, opt = {}) => { const c = opt.noCoef ? 1 : nz(-cm, cm); let s = c === 1 ? '' : c === -1 ? '-' : String(c); vs.forEach(v => { const e = rr(opt.min ?? 1, mx); s += e === 1 ? v : v + '^' + e; }); return s === '' ? '1' : s === '-' ? '-1' : s; };
const par = s => '(' + s + ')';
/* رسمُ قوانينِ الأسس: أداةٌ تفاعليّةٌ تُظهرُ التوسيعَ إلى عوامل */
function lawsTool(el, modes = ['mul', 'pow', 'prod']) {
  const M = { mul: 'ضربُ القوى', pow: 'قوّةُ القوّة', prod: 'قوّةُ حاصلِ الضرب', div: 'قسمةُ القوى', quo: 'قوّةُ القسمة' };
  let mode = modes[0], a = 3, b = 2, c = 2; const L = 'س';
  const fac = (e, v = L) => Array.from({ length: e }, () => `<b class="n v">${v}</b>`).join('<i class="op">×</i>');
  el.innerHTML = `<div class="row c lawm">${modes.map(m => `<button class="btn s sm" data-m="${m}">${M[m]}</button>`).join('')}</div><div class="row c"><label>الأسُّ الأوّل <input type="range" min="1" max="6" value="${a}" class="la" aria-label="الأس الأول"></label><label>الأسُّ الثاني <input type="range" min="1" max="6" value="${b}" class="lb" aria-label="الأس الثاني"></label><label class="lcw">المعاملُ <input type="range" min="2" max="5" value="${c}" class="lc" aria-label="المعامل"></label></div><div class="lawout card" style="text-align:center;line-height:2.1;overflow-x:auto"></div>`;
  const out = $('.lawout', el);
  const draw = () => { a = +$('.la', el).value; b = +$('.lb', el).value; c = +$('.lc', el).value; $$('.lawm button', el).forEach(x => x.classList.toggle('on', x.dataset.m === mode)); $('.lcw', el).style.display = mode === 'prod' ? '' : 'none';
    let h = '';
    if (mode === 'mul') h = `<div>${PQ(`س^${a}×س^${b}`)}</div><div class="meta">= ${a} عوامل × ${b} عوامل</div><div style="display:inline-block;direction:rtl"><span class="mx">${fac(a)}</span> <i class="op">×</i> <span class="mx">${fac(b)}</span></div><div>${a} + ${b} = <b>${AR(a + b)}</b> عاملًا ← ${PQ(`س^${a + b}`)}</div><div class="meta">لضربِ قوتين لهما الأساسُ نفسُه: اجمعِ الأسس</div>`;
    else if (mode === 'pow') h = `<div>${PQ(`(س^${a})^${b}`)}</div><div class="meta">${AR(b)} نسخٍ من ${PQ(`س^${a}`)}</div><div class="mx">${Array.from({ length: b }, () => `<i class="pr">(</i>${PQ('س^' + a).replace(/<\/?span[^>]*>/g, '')}<i class="pr">)</i>`).join('<i class="op">×</i>')}</div><div>${a} × ${b} = <b>${AR(a * b)}</b> ← ${PQ(`س^${a * b}`)}</div><div class="meta">لإيجادِ قوّةِ القوّة: اضربِ الأسس</div>`;
    else if (mode === 'prod') h = `<div>${PQ(`(${c}س^${a})^${b}`)}</div><div>= ${PQ(`${c}^${b}`)} ${PQ(`س^${a * b}`)} = ${PQ(`${c ** b}س^${a * b}`)}</div><div class="meta">لإيجادِ قوّةِ حاصلِ الضرب: أوجدْ قوّةَ كلِّ عاملٍ (المعاملِ والمتغيّرِ) ثم اضرب</div>`;
    else if (mode === 'div') { const hi = Math.max(a, b), lo = Math.min(a, b); h = `<div>${PQ(`{س^${hi};س^${lo}}`)}</div><div class="meta">تُشطبُ ${AR(lo)} عواملَ مشتركةً</div><div class="mx">${fac(hi)}<br>${fac(lo)}</div><div>${hi} − ${lo} = <b>${AR(hi - lo)}</b> ← ${hi - lo ? PQ(`س^${hi - lo}`) : PQ('1')}</div><div class="meta">عندَ قسمةِ قوتين لهما الأساسُ نفسُه: اطرحْ أسَّ المقامِ من أسِّ البسط</div>`; }
    else h = `<div>${PQ(`({س;ص})^${a}`)}</div><div>= ${PQ(`{س^${a};ص^${a}}`)}</div><div class="meta">لإيجادِ قوّةِ ناتجِ القسمة: أوجدْ قوّةَ البسطِ وقوّةَ المقام</div>`;
    out.innerHTML = h; };
  $$('.lawm button', el).forEach(x => x.onclick = () => { mode = x.dataset.m; draw(); }); $$('input', el).forEach(i => i.oninput = draw); draw();
}

/** معادلةُ مستقيمٍ بصيغةِ الميلِ والمقطع: want بصيغةِ المحرّك (الطرفُ الأيمنُ فقط) */
const LNQ = (tag, pt, given, want, show) => { const j = judgeP(want, { free: true }); return fnq(tag, `اكتبْ معادلةَ المستقيمِ المارِّ بالنقطةِ ${pt} والموازي للمستقيمِ ${given} بصيغةِ الميلِ والمقطع (الطرفُ الأيمنُ فقط أو المعادلةُ كاملةً).`, raw => j(String(raw).replace(/^\s*ص\s*[=＝]\s*/, '')), show, { kp: 'expr', sol: [show], skill: 'linepar' }); };

/** متباينةٌ: v op val بكتابةٍ بأيِّ ترتيب (مثل ه<5 أو 5>ه) */
const INQ = (tag, v, op, val, disp, src) => { const O = { '<': '>', '>': '<', '<=': '>=', '>=': '<=' }, sym = o => o.replace('<=', '≤').replace('>=', '≥');
  const judge = raw => { let s = toW(String(raw)).replace(/\s+/g, '').replace(/ـ/g, '').replace(/≤/g, '<=').replace(/≥/g, '>=').replace(/[−–]/g, '-').replace(/[٫]/g, '.'); if (!s) return { empty: true }; const m = s.match(/^(.+?)(<=|>=|<|>)(.+)$/); if (!m) return { empty: true, msg: 'اكتبِ المتباينةَ مثل: س < ٥' };
    const [, L, o, Rr] = m; const ok = (L === v && o === op && +Rr === val) || (Rr === v && O[o] === op && +L === val); return { ok, msg: ok ? '' : 'تحقّقْ بالتعويضِ، وانتبهْ لاتّجاهِ المتباينةِ عندَ الضربِ أو القسمةِ في عددٍ سالب.' }; };
  const P = fnq(tag, `حُلَّ المتباينةَ الآتيةَ وتحقّقْ من صحّةِ الحلّ: ${disp}`, judge, `${v} ${sym(op)} ${AR(val)}`, { kp: 'num', ph: 'مثل: س < ٥', sol: [`${v} ${sym(op)} ${AR(val)}`], skill: 'ineq' }); P.ans.kp = 'cmp'; P._ineq = { src, v, op, val }; return P; };

/* ═════════ كثيراتُ الحدّ: تصنيفٌ ودرجةٌ وصورةٌ قياسيّة ═════════ */
const KINDS = ['ليست كثيرةَ حدود', 'وحيدةُ حدّ', 'ثنائيّةُ الحدّ', 'ثلاثيّةُ الحدّ', 'كثيرةُ حدودٍ (أكثرُ من ثلاثةِ حدود)'];
const polyKind = q => { const p = parse(q); if (p.size && [...p.keys()].some(k => Object.values(mobj(k)).some(e => e < 0))) return 0; return Math.min(Math.max(p.size, 1), 4); };
const WHYK = ['تتضمّنُ العبارةُ متغيّرًا بأسٍّ سالبٍ (أو في المقام) فليستْ كثيرةَ حدود', 'عددُ حدودِها واحدٌ فهي وحيدةُ حدّ', 'عددُ حدودِها اثنان فهي ثنائيّةُ حدّ', 'عددُ حدودِها ثلاثةٌ فهي ثلاثيّةُ حدّ', 'عددُ حدودِها أكثرُ من ثلاثة فهي كثيرةُ حدود'];
function PK(tag, q, o = {}) { const k = o.kind !== undefined ? o.kind : polyKind(q); const disp = o.html || PQ(q);
  const P = mcq(tag, `${o.pre || 'حدِّدْ إذا كانتِ العبارةُ كثيرةَ حدودٍ أم لا، وإذا كانتْ كذلك فصنِّفْها إلى وحيدةِ حدٍّ أو ثنائيّةِ حدٍّ أو ثلاثيّةِ حدود'}: ${disp}`, KINDS, k, { sol: [WHYK[k] + (o.note ? '؛ ' + o.note : '')], ...o }); P._k = { q, k }; return P; }
const pdegOf = q => { const d = pdeg(parse(q)); return d < 0 ? 0 : d; };
function DEG(tag, q, o = {}) { const d = o.deg !== undefined ? o.deg : pdegOf(q); const P = num(tag, `${o.pre || 'أوجدْ درجةَ كثيرةِ الحدودِ'}: ${o.html || PQ(q)}`, d, { sol: o.sol || [`درجةُ كلِّ حدٍّ هي مجموعُ أسسِ متغيّراتِه، ودرجةُ كثيرةِ الحدودِ هي أكبرُ درجةٍ بينَها ← ${AR(d)}`], hints: ['أوجدْ درجةَ كلِّ حدٍّ (مجموعَ أسسِ متغيّراتِه) ثم خذْ أكبرَها.'], ...o }); P._d = { q, d }; return P; }
/** الصورةُ القياسيّةُ لكثيرةِ حدودٍ بمتغيّرٍ واحد + معاملُها الرئيس */
function STD(tag, q, v = 'س', o = {}) { const p = parse(q), std = pstr(p, v), ks = sortKeysBy(p, v), lead = p.get(ks[0]); const L = lead.n / lead.d;
  const P = fld(tag, `${o.pre || 'اكتبْ كثيرةَ الحدودِ الآتيةَ بالصورةِ القياسيّةِ (ترتيبُ الحدودِ تنازليًّا بحسبِ الدرجة)، وحدِّدِ المعاملَ الرئيسَ فيها'}: ${PQ(q)}`, [['الصورةُ القياسيّة', null, 'fn', { fn: judgeP(std, { desc: v }), show: PQ(std), kp: 'expr', w: '230px' }], ['المعاملُ الرئيس', L]], { sol: [`${PQ(std)} ← المعاملُ الرئيسُ (معاملُ أوّلِ حدّ) هو ${fmt(L)}`], hints: ['رتّبِ الحدودَ من الأكبرِ أسًّا إلى الأصغر؛ والمعاملُ الرئيسُ هو معاملُ الحدِّ الأوّلِ بعدَ الترتيب.'], ...o }); P._std = { q, std }; return P; }

/** سؤالُ معادلةِ مستقيمٍ بنصٍّ مخصَّص */
const LNX = (tag, text, want, show, o = {}) => { const j = judgeP(want, { free: true }); return fnq(tag, text, raw => j(String(raw).replace(/^\s*ص\s*[=＝]\s*/, '')), show, { kp: 'expr', sol: [show], skill: 'linepar', ...o }); };
/** تحليلُ عددٍ إلى عواملَ أوليّة: يقبلُ ٢×٢×٣ أو ٢^٢×٣ بأيِّ ترتيب */
const FACT = n => { const want = []; let m = n; for (let d = 2; d * d <= m; d++) while (m % d === 0) { want.push(d); m /= d; } if (m > 1) want.push(m); const key = want.join(',');
  return raw => { const s = toW(String(raw || '')).replace(/[xX*×·]/g, '×').replace(/\s+/g, ''); if (!s) return { empty: true }; const got = []; for (const part of s.split('×')) { const mm = part.match(/^(\d+)(?:\^(\d+))?$/); if (!mm) return { ok: false, msg: 'اكتبِ العواملَ مفصولةً بعلامةِ ×، مثل ٢×٢×٣ (أو ٢^٢×٣).' }; for (let i = 0; i < (+mm[2] || 1); i++) got.push(+mm[1]); } return { ok: got.slice().sort((a, b) => a - b).join(',') === key, msg: got.reduce((a, b) => a * b, 1) === n ? 'الضربُ صحيحٌ لكنّ بعضَ العواملِ ليسَ أوّليًّا (أو ناقص).' : '' }; }; };

const units = {};
const G = {}, GN = {};
/* مولّداتُ «بلا حدود» */
GN.mono = 'وحيدةُ حدّ أم لا'; GN.mulm = 'ضربُ وحيداتِ الحدّ'; GN.powm = 'قوّةُ وحيدةِ حدّ'; GN.simp = 'تبسيطُ عباراتٍ مركّبة';
G.mono = () => { const vs = letters(2), k = rr(0, 5); const q = [() => tm(vs, 4, 9), () => `${tm(vs.slice(0, 1), 3, 9)}+${rr(2, 9)}`, () => `{${rr(2, 9)}${vs[0]}^${rr(2, 5)};${vs[1]}}`, () => `{${tm(vs, 3, 9)};${pick([2, 3, 5, 10])}}`, () => String(rr(2, 99)), () => `${tm(vs.slice(0, 1), 3, 9)}-${tm(vs.slice(1), 3, 9)}`][k](); return YN('', q); };
G.mulm = () => { const vs = letters(rr(1, 3)); const q = par(tm(vs, 5, 9)) + par(tm(vs, 5, 9)); return SX('', q, { skill: 'mulm' }); };
G.powm = () => { const vs = letters(rr(1, 3)); const q = par(tm(vs, 4, 5)) + '^' + rr(2, 4); return SX('', q, { skill: 'powm' }); };
G.simp = () => { const vs = letters(2); const q = par(tm(vs, 3, 4)) + '^' + rr(2, 3) + par(tm(vs, 3, 5)) + par(tm(vs, 3, 3)); return SX('', q, { skill: 'simp' }); };

/* ═════════ ٦-١ ضرب وحيدات الحد (ص ١٢–١٧) ═════════ */
units['6-1'] = { kind: 'lesson', title: 'ضربُ وحيداتِ الحدّ', gens: ['mono', 'mulm', 'powm', 'simp'], idea: 'أضربُ وحيداتِ الحدِّ وأبسّطُ عباراتٍ تتضمّنُ وحيداتِ حدٍّ بتطبيقِ قوانينِ الأسس.',
  vocab: [['وحيدة الحد', 'عددٌ، أو متغيّرٌ، أو حاصلُ ضربِ عددٍ في متغيّرٍ واحدٍ أو أكثرَ بأسسٍ صحيحةٍ غيرِ سالبة؛ وتتكوّنُ من حدٍّ واحدٍ فقط.'], ['الثابت', 'وحيدةُ حدٍّ تمثّلُ عددًا حقيقيًّا؛ مثل ١٠ و −٣.']],
  intro: [{ h: 'ما وحيدةُ الحد؟', p: 12, html: `<p>تحتوي كثيرٌ من الصيغِ على وحيداتِ حد؛ فمثلًا صيغةُ قوّةِ محرّكِ السيارةِ بالحصان: ${PQ('ق=ك({ع;234})^3')} حيث ق قوّةُ المحرّك، ك كتلةُ السيارةِ بركّابِها، ع سرعتُها بعدَ مسيرِها مسافةَ ربعِ ميل.</p><p><b>وحيدةُ الحد</b> تكونُ عددًا أو متغيّرًا أو حاصلَ ضربِ عددٍ في متغيّرٍ واحدٍ أو أكثرَ بأسسٍ صحيحةٍ غيرِ سالبة، وتتكوّنُ من حدٍّ واحدٍ فقط. أمّا العبارةُ التي تتضمّنُ القسمةَ على متغيّرٍ مثل ${PQ('{أ ب;ج}')} فليستْ وحيدةَ حد.</p><p><b>الثابت</b>: وحيدةُ حدٍّ تمثّلُ عددًا حقيقيًّا. و${PQ('3س')} عبارةٌ خطّيّةٌ لأنّ أسَّ المتغيّرِ ١، أمّا ${PQ('2س^2')} فليستْ خطّيّةً لأنّ الأسَّ عددٌ موجبٌ أكبرُ من ١.</p>` },
    { h: 'قوانينُ الأسس الثلاثةُ في هذا الدرس', p: 13, html: `<p>القوّةُ ${PQ('س^ن')}: س الأساسُ وَ ن الأسُّ، وتعني ضربَ س في نفسِها ن مرّة؛ مثل ${PQ('3^4=3×3×3×3=81')}.</p>
      <div class="card" style="background:#f6f9ff"><b>ضربُ القوى</b>: لضربِ قوّتين لهما الأساسُ نفسُه اجمعْ أسَّيْهما؛ بالرموز: أ<sup>م</sup> × أ<sup>ن</sup> = أ<sup>م + ن</sup>. مثال: ${PQ('ب^3×ب^5=ب^8')}</div>
      <div class="card" style="background:#f6f9ff"><b>قوّةُ القوّة</b>: لإيجادِ قوّةِ القوّةِ اضربِ الأسس: (أ<sup>م</sup>)<sup>ن</sup> = أ<sup>م × ن</sup>. مثال: ${PQ('(ب^3)^5=ب^15')}</div>
      <div class="card" style="background:#f6f9ff"><b>قوّةُ حاصلِ الضرب</b>: لإيجادِ قوّةِ حاصلِ الضربِ أوجدْ قوّةَ كلِّ عاملٍ: (أ ب)<sup>ن</sup> = أ<sup>ن</sup> ب<sup>ن</sup>. مثال: ${PQ('(-2س ص^3)^5=-32س^5 ص^15')}</div>
      <p class="meta">إرشادٌ للدراسة: عندما لا يظهرُ أسُّ المتغيّرِ أو معاملُه يمكنُ افتراضُ أنّ كليهما يساوي ١؛ أي س = ١س¹. وعندَ تبسيطِ عباراتٍ متداخلةِ الأسسِ ابدأْ بالعباراتِ من الداخلِ إلى الخارج.</p>` },
    { h: '🔧 جرّبْ: اكتشفْ قوانينَ الأسس', tool: el => lawsTool(el, ['mul', 'pow', 'prod']) },
    { h: 'تبسيطُ العبارات', p: 15, html: `<p>لتبسيطِ عبارةٍ تتضمّنُ وحيداتِ حدٍّ اكتبْ عبارةً مكافئةً لها بحيثُ: <b>١)</b> يظهرُ كلُّ متغيّرٍ على صورةِ أساسٍ مرّةً واحدةً فقط. <b>٢)</b> لا تتضمّنُ العبارةُ قوّةً قوّة. <b>٣)</b> تكونُ جميعُ الكسورِ في أبسطِ صورة.</p>` }],
  examples: [
    EX('مثال ١', 12, `حدِّدْ إذا كانتِ العباراتُ الآتيةُ وحيدةَ حدٍّ، اكتبْ «نعم» أو «لا» وفسِّرْ إجابتَك: ${PQ('10')} ، ${PQ('ف+24')} ، ${PQ('ه^2')} ، ${PQ('ل')}.`, [['أ) ١٠', 'نعم؛ العددُ ١٠ ثابتٌ فهو وحيدةُ حد.'], ['ب) ف + ٢٤', 'لا؛ تتضمّنُ عمليّةَ جمعٍ فهي تحتوي على أكثرَ من حد.'], ['جـ) هـ²', 'نعم؛ حاصلُ ضربِ المتغيّرِ في نفسِه.'], ['د) ل', 'نعم؛ المتغيّراتُ المنفردةُ وحيداتُ حد.']]),
    CF(YN('١ (أ)', '-س+5')), CF(YN('١ (ب)', '23أ ب ج^2 د')), CF(YN('١ (جـ)', '{س ص ع^2;2}')), CF(YN('١ (د)', '{م ف;ن}')),
    EX('مثال ٢ (أ)', 13, `بسِّطْ ${PQ('(6ن^3)(2ن^7)')}.`, [['جمعُ المعاملاتِ والمتغيّرات', PQ('(6×2)(ن^3×ن^7)')], ['ضربُ القوى', '(٦ × ٢)(ن<sup>٣ + ٧</sup>)'], ['بسِّطْ', PQ('12ن^10')]]),
    EX('مثال ٢ (ب)', 13, `بسِّطْ ${PQ('(3ب ه^3)(ب^3 ه^4)')}.`, [['جمعُ المعاملاتِ والمتغيّرات', PQ('(3×1)(ب×ب^3)(ه^3×ه^4)')], ['ضربُ القوى', '٣ × ب<sup>١ + ٣</sup> × هـ<sup>٣ + ٤</sup>'], ['بسِّطْ', PQ('3ب^4 ه^7')]]),
    CF(SX('٢ (أ)', '(3ص^4)(7ص^5)')), CF(SX('٢ (ب)', '(-4ر س^2 ن^3)(-6ر^5 س^2 ن)')),
    EX('مثال ٣', 14, `بسِّطِ العبارةَ ${PQ('[(2^3)^2]^4')}.`, [['قوّةُ القوّة', '(٢<sup>٣ × ٢</sup>)<sup>٤</sup>'], ['بسِّطْ', PQ('(2^6)^4')], ['قوّةُ القوّة', '٢<sup>٦ × ٤</sup>'], ['بسِّطْ', PQ('2^24') + ' = ١٦٬٧٧٧٬٢١٦']]),
    CF(VQ('٣ (أ)', '[(2^2)^2]^4', { sol: ['(٢²)² = ٢⁴ ← ٢⁴ مرفوعةٌ للقوّةِ ٤ = ٢¹⁶ = ٦٥٥٣٦'] })), CF(VQ('٣ (ب)', '[(3^2)^3]^2', { sol: ['(٣²)³ = ٣⁶ ← (٣⁶)² = ٣¹² = ٥٣١٤٤١'] })),
    EX('مثال ٤ (هندسة)', 14, `عبّرْ عن مساحةِ الدائرةِ التي نصفُ قطرِها ${PQ('2س ص^2')} على صورةِ وحيدةِ حد.`, [['مساحةُ الدائرة', 'م = ط نق²'], ['عوِّضْ عن نق بـ ٢س ص²', PQ('ط(2س ص^2)^2')], ['قوّةُ حاصلِ الضرب', PQ('ط(2^2 س^2 ص^4)')], ['بسِّطْ', PQ('4ط س^2 ص^4') + ' ، إذن المساحةُ ٤س²ص⁴ط وحدةً مربّعة.']]),
    CF(XA('٤ (أ)', `عبّرْ عن مساحةِ المربّعِ الذي طولُ ضلعِه ${PQ('3س ص^2')} على صورةِ وحيدةِ حد.`, '9س^2 ص^4', { q: '(3س ص^2)^2', sol: [EQL('(3س ص^2)^2', '9س^2 ص^4')] }), { p: 14 }),
    CF(XA('٤ (ب)', `عبّرْ عن مساحةِ المثلثِ الذي ارتفاعُه ${PQ('4أ')} وطولُ قاعدتِه ${PQ('5أ^2 ب')} على صورةِ وحيدةِ حد (اكتبِ الناتجَ بأبسطِ صورة).`, '10أ^3 ب', { q: '{1;2}(4أ)(5أ^2 ب)', sol: ['م = ½ × ق × ع = ½ × ٥أ²ب × ٤أ = ' + PQ('10أ^3 ب')] }), { p: 14 }),
    EX('مثال ٥', 15, `بسِّطِ العبارةَ ${PQ('(3س ص^4)^2[(-2ص)^2]^3')}.`, [['قوّةُ القوّةِ وقوّةُ حاصلِ الضرب', '(٣)² س² (ص⁴)² (−٢)⁶ (ص²)³ ← (٣)²(س²)(ص⁴)²(−٢)⁶(ص)⁶'], ['قوّةُ القوّة', PQ('9س^2 ص^8 (64) ص^6')], ['خاصيةُ الإبدال', PQ('9×64 س^2 ص^8 ص^6')], ['ضربُ القوى', PQ('576س^2 ص^14')]]),
    CF(SX('٥', '({1;2}أ^2 ب)^3[(-4ب)^2]^2', { p: 15 }), { p: 15 })],
  ex: [
    ['✅ تأكّد', 15, [
      YN('١ (مثال ١)', '15'), YN('٢ (مثال ١)', '3-2أ'), YN('٣ (مثال ١)', '{ج^5;د}'), YN('٤ (مثال ١)', '-15ج^2'), YN('٥ (مثال ١)', '{ر;2}'), YN('٦ (مثال ١)', '7ب+9'),
      ...SXS([['٧ (مثالان ٢، ٣)', 'ك(ك^3)'], ['٨', 'م^4(م^2)'], ['٩', '2ك^2(9ك^4)'], ['١٠', '(5م^4 ف)(7م^4 ف^3)'], ['١١', '[(3^2)^2]^2'], ['١٢', '(س ص^4)^6'], ['١٣', '(-2ف^2 ج^3 ه^2)^3'], ['١٤', '(-3ب^5 ن^6)^4'], ['١٥', '(4أ^4 ب^9 ج)^2']], { p: 15 }),
      fld('١٦ (مثال ٤، هندسة)', 'مساحةُ سطحِ المكعّبِ م = ٦ض² حيثُ م مساحةُ سطحِه وَ ض طولُ حرفِه. (أ) عبّرْ عن مساحةِ سطحِ المكعّبِ المجاورِ (طولُ حرفِه أ³ب) على صورةِ وحيدةِ حدّ (اكتبْ معاملَ المقدارِ ثم أسَّ أ ثم أسَّ ب). (ب) ما مساحةُ سطحِ المكعّبِ إذا كانتْ أ = ٣ ، ب = ٤؟', [['المعامل', 6], ['أسُّ أ', 6], ['أسُّ ب', 2], ['المساحة (أ = ٣ ، ب = ٤)', 69984]], { p: 15, sol: ['م = ٦(أ³ب)² = ٦أ⁶ب²', 'عندَ أ = ٣ ، ب = ٤: ٦ × ٣⁶ × ٤² = ٦ × ٧٢٩ × ١٦ = ٦٩٬٩٨٤ وحدةً مربّعة'] }),
      ...SXS([['١٧ (مثال ٥)', '(5س^2 ص)^2(2س ص ع^3)^3(4س ص ع)'], ['١٨', '(-3د^2 ن^3 ج)^2[(-3د^2 ن)^3]^2'], ['١٩', '(-2ج^3 ه)(-3ج ل^4)^2(-ج ه ل)^2'], ['٢٠', '(-7أ ب^4 ج)^3[(2أ^2 ج)^2]^3']], { p: 15 })]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 16, [
      YN('٢١ (مثال ١)', '12^2'), YN('٢٢ (مثال ١)', '3أ^4'), YN('٢٣ (مثال ١)', '2ج+2'), YN('٢٤ (مثال ١)', '{-2ج;4ه}'), YN('٢٥ (مثال ١)', '{5ك;10}'), YN('٢٦ (مثال ١)', '6م+3ن'),
      ...SXS([['٢٧ (مثالان ٢، ٣)', '(ك^2)(2ك^4)'], ['٢٨', '(ص^6 ع^9)(6ص^4 ع^2)'], ['٢٩', '(14ن ج^2 ه^2)(-3ن^4 ج^2 ه^2)'], ['٣٠', '[(2^2)^2]^2'], ['٣١', '[(-2س ص^2)^3]^2'], ['٣٢', '(ل^5 ك^7)^4']], { p: 16 }),
      XA('٣٣ (مثال ٤، هندسة)', 'عبّرْ عن مساحةِ المثلثِ الآتي على صورةِ وحيدةِ حد: قاعدتُه ٥جـ³د وارتفاعُه ٨جـ²د⁴.', '20ج^5 د^5', { p: 16, q: '{1;2}(5ج^3 د)(8ج^2 د^4)', sol: ['م = ½ × ٥جـ³د × ٨جـ²د⁴ = ' + PQ('20ج^5 د^5')] }),
      XA('٣٤ (مثال ٤، هندسة)', 'عبّرْ عن مساحةِ المثلثِ القائمِ الزاويةِ الآتي على صورةِ وحيدةِ حد: طولا ضلعَيْ القائمةِ ٣جـهـ و٢جـ²هـ⁵.', '3ج^3 ه^6', { p: 16, q: '{1;2}(3ج ه)(2ج^2 ه^5)', sol: ['م = ½ × ٣جـهـ × ٢جـ²هـ⁵ = ' + PQ('3ج^3 ه^6')] }),
      ...SXS([['٣٥ (مثال ٥)', '(2أ^3)^4(أ^3)^3'], ['٣٦', '(ج^3)^2(-3ج^5)^2'], ['٣٧', '(2ج ه^4)^3[(-2ج^4 ه)^3]^2'], ['٣٨', '(5ك^2 م)^3[(4ك م^4)^2]^2'], ['٣٩', '(6ب ر^3)(-7ب^3 ر^4)^2(ب^5 ر^2)^4'], ['٤٠', '(6أ^3 ب^4 ج^2)(5أ^2 ب^3 ج^4)^2'], ['٤١', '(0.5س^3)^2'], ['٤٢', '(-{3;4}ج)^3'], ['٤٣', '({4;5}أ^2)^2'], ['٤٤', '({4;7}م)^2(49م)(17ب)({1;34}ب^5)'], ['٤٥', '(3أ ب^2 ج)^2(-2أ^2 ب^4)^2(أ^4 ج^2)^3(أ ب^4 ج^5)^2(2أ^3 ب^2 ج^4)^3']], { p: 16 }),
      XA('٤٦ (هندسة)', 'عبّرْ عن حجمِ الأسطوانةِ الآتيةِ على صورةِ وحيدةِ حد (نصفُ قطرِها ٢س وارتفاعُها ٣س²، واكتبْ ط للعددِ π).', '12ط س^4', { p: 16, q: 'ط(2س)^2(3س^2)', sol: ['ح = ط نق² ع = ط (٢س)² (٣س²) = ' + PQ('12ط س^4')] }),
      XA('٤٧ (هندسة)', 'عبّرْ عن حجمِ متوازي المستطيلاتِ الآتي على صورةِ وحيدةِ حد: أبعادُه ٥س³ و٣س² و س².', '15س^7', { p: 16, q: '(5س^3)(3س^2)(س^2)', sol: ['ح = ٥س³ × ٣س² × س² = ' + PQ('15س^7'), 'لاحظْ: ٣ + ٢ + ٢ = ٧'] }),
      XA('٤٨ (هندسة)', 'عبّرْ عن حجمِ متوازي المستطيلاتِ الآتي على صورةِ وحيدةِ حد: أبعادُه ٢س² و٢س³ و٤س⁴.', '16س^9', { p: 16, q: '(2س^2)(2س^3)(4س^4)', sol: ['ح = ٢ × ٢ × ٤ × س²⁺³⁺⁴ = ' + PQ('16س^9')] }),
      fld('٤٩ (طاقة)', 'يمكنُ تحويلُ الكتلةِ كاملةً إلى طاقةٍ بالصيغةِ ط = ك ع² حيث ط الطاقةُ بالجول، ك الكتلةُ بالكيلوجرام، ع سرعةُ الضوءِ وتبلغُ ٣٠٠ مليونِ مترٍ لكلِّ ثانيةٍ تقريبًا. (أ) أكملْ حساباتِ تحويلِ ٣ كيلوجراماتٍ من البنزينِ إلى طاقةٍ: ما الطاقةُ بالجول (اكتبْ ٣ × ٩ × ١٠¹⁶ عددًا)؟ (ب) كم يصبحُ مقدارُ الطاقةِ بالنسبةِ إلى ما كان عليهِ إذا أصبحتْ كميةُ البنزينِ مثلي ما كانتْ عليه؟ (اكتبْ عددَ المرّات)', [['الطاقة (جول)', 270000000000000000, 'num', { w: '260px' }], ['نسبةُ الطاقةِ الجديدةِ إلى القديمة', 2]], { p: 17, sol: ['ط = ك ع² = ٣ × (٣٠٠٬٠٠٠٬٠٠٠)² = ٣ × (٣ × ١٠⁸)² = ٣ × ٩ × ١٠¹⁶ = ٢٫٧ × ١٠¹⁷ جول', 'الطاقةُ تتناسبُ طرديًّا مع الكتلة؛ فإذا تضاعفتِ الكتلةُ تضاعفتِ الطاقة'] }),
      fld('٥٠ (تمثيلاتٌ متعدّدة، جدوليًّا)', 'انقلِ الجدولَ واستعملِ الآلةَ الحاسبةَ لإكمالِه: قيمةُ كلٍّ من القوى ٣⁴ ، ٣³ ، ٣² ، ٣¹ ، ٣⁰ (والمعطى: ٣⁻¹ = ١/٣ ، ٣⁻² = ١/٩ ، ٣⁻³ = ١/٢٧ ، ٣⁻⁴ = ١/٨١).', [['٣⁴ =', 81], ['٣³ =', 27], ['٣² =', 9], ['٣¹ =', 3], ['٣⁰ =', 1]], { p: 17, sol: ['كلُّ عمودٍ إلى اليمينِ يُضربُ في ٣، وإلى اليسارِ يُقسمُ على ٣'] }),
      fld('٥٠ (ب) (تحليليًّا)', 'ما قيمةُ ٥⁰؟ وما قيمةُ ٥⁻¹؟ (اكتبْ ٥⁻¹ كسرًا عشريًّا، وتحقّقْ من تخمينِك بالآلةِ الحاسبة).', [['٥⁰ =', 1], ['٥⁻¹ =', 0.2]], { p: 17, sol: ['من النمطِ: ٣⁰ = ١ ، ٣⁻¹ = ١/٣ ؛ لذا ٥⁰ = ١ ، ٥⁻¹ = ١/٥ = ٠٫٢'] }),
      txt('٥٠ (جـ) (تحليليًّا)', 'أكملْ: لأيِّ عددٍ غيرِ صفريٍّ أ، وأيِّ عددٍ صحيحٍ ن، أ⁻ⁿ = ____ . (اكتبْ: ١/أ^ن)', ['1/أ^ن', '١/أ^ن', '1/أن', '١/أن', '١÷أ^ن'], { p: 17, sol: ['أ⁻ⁿ = ١/أⁿ'] }),
      mcq('٥٠ (د) (لفظيًّا)', 'ما قيمةُ عددٍ غيرِ الصفرِ مرفوعٍ للأسِّ صفر؟', ['٠', '١', 'العددُ نفسُه', 'غيرُ معرَّفة'], 1, { p: 17, sol: ['أيُّ عددٍ غيرِ صفريٍّ مرفوعٍ للأسِّ صفرٍ يساوي ١'] })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 17, [
      open('٥١ (تحدٍّ)', 'بسِّطِ العبارةَ (−<span class="fr"><b>أ<sup>م</sup></b><b>ب<sup>ن</sup></b></span>)<sup>٢ن</sup> موضّحًا كلَّ خطوة، علمًا بأنّ أ ، ب عددان حقيقيّان غيرُ صفريّين، وأنّ م ، ن عددان صحيحان.', 'الناتج: أ<sup>٢م ن</sup> / ب<sup>٢ن²</sup>. الخطوات: (−١)<sup>٢ن</sup> = ١ لأنّ ٢ن عددٌ زوجيّ؛ ثم (أ<sup>م</sup>)<sup>٢ن</sup> = أ<sup>٢م ن</sup> و (ب<sup>ن</sup>)<sup>٢ن</sup> = ب<sup>٢ن²</sup> بضربِ الأسسِ (قوّةُ القوّة وقوّةُ القسمة).', { p: 17 }),
      open('٥٢ (مسألة مفتوحة)', `اكتبْ ثلاثَ عباراتٍ مختلفةٍ يمكنُ تبسيطُها إلى ${PQ('س^6')}.`, 'أمثلة: ' + PQ('س^2×س^4') + ' ، ' + PQ('(س^3)^2') + ' ، ' + PQ('س×س^5') + ' ، ' + PQ('(س^2)^3') + '.', { p: 17 }),
      open('٥٣ (اكتب)', 'اكتبْ صيغتين تحتويانِ على وحيدةِ حدٍّ، وفسِّرْ كيف تستعملُ كلًّا منهما في مسائلَ من واقعِ الحياة.', 'مثال: مساحةُ الدائرةِ م = ط نق² (تستعملُها لحسابِ مساحةِ ساحةٍ دائريّة)، وحجمُ المكعّبِ ح = ل³ (تستعملُه لمعرفةِ سعةِ صندوقٍ مكعّب).', { p: 17 })]],
    ['📝 تدريبٌ على اختبار', 17, [
      mcq('٥٤', 'أيُّ العباراتِ الآتيةِ ليستْ وحيدةَ حد؟', [`${PQ('-6س ص')}`, `${PQ('{1;2}أ^2')}`, `${PQ('-{1;2ب^3}')}`, `${PQ('5ج ه^4')}`], 2, { p: 17, sol: ['العبارةُ (جـ) تتضمّنُ قسمةً على متغيّرٍ (ب³) فليستْ وحيدةَ حد'] }),
      open('٥٥ (إجابة قصيرة)', 'إذا كان ميلُ مستقيمٍ موجبًا ومقطعُه الصاديُّ سالبًا (كما في الشكلِ في الكتاب)، فماذا يحدثُ للمقطعِ السينيِّ إذا ضُوعفَ كلٌّ من المقطعِ الصاديِّ والميل؟', 'المقطعُ السينيُّ = −ب/م؛ فإذا ضُوعفَ كلٌّ من الميلِ م والمقطعِ ب أصبحَ −(٢ب)/(٢م) = −ب/م؛ أي أنّ المقطعَ السينيَّ لا يتغيّر.', { p: 17 })]],
    ['📚 مراجعةٌ تراكميّة', 17, [
      LNQ('٥٦ (مهارة سابقة)', '(−٣ ، ٢)', 'ص = س − ٦', 'س+5', 'ص = س + ٥'),
      LNQ('٥٧ (مهارة سابقة)', '(٢ ، −١)', 'ص = ٢س + ٢', '2س-5', 'ص = ٢س − ٥'),
      LNQ('٥٨ (مهارة سابقة)', '(−٥ ، −٤)', 'ص = ½س + ١', '{1;2}س-{3;2}', 'ص = ½س − ٣/٢'),
      num('٥٩ (مهارة سابقة)', `حُلَّ المعادلةَ ${PQ('7س=-28')} وتحقّقْ من صحّةِ الحل.`, -4, { p: 17, sol: ['٧س = −٢٨ ← س = −٤ ؛ تحقّق: ٧ × (−٤) = −٢٨ ✓'] }),
      num('٦٠ (مهارة سابقة)', `حُلَّ المعادلةَ ${PQ('-{2;5}ص=10')} وتحقّقْ من صحّةِ الحل.`, -25, { p: 17, sol: ['ص = ١٠ × (−٥/٢) = −٢٥ ؛ تحقّق: −(٢/٥) × (−٢٥) = ١٠ ✓'] }),
      fnq('٦١ (مهارة سابقة)', `حُلَّ المعادلةَ ${PQ('{2;3}س=7')} وتحقّقْ من صحّةِ الحل (اكتبْه عددًا عشريًّا أو كسرًا).`, raw => { const f = parseFrac(toW(String(raw)).replace(/[−–]/g, '-').trim()); if (!f) return { empty: true, msg: 'اكتبِ العددَ أو الكسرَ (مثل ٢١/٢).' }; return { ok: Math.abs(f.v - 10.5) < 1e-6 }; }, '١٠٫٥ (أي ٢١/٢)', { kp: 'num', sol: ['س = ٧ × ٣/٢ = ٢١/٢ = ١٠٫٥ ؛ تحقّق: (٢/٣) × ١٠٫٥ = ٧ ✓'] })]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارة سابقة: القسمة)', 17, [DIVQ('٦٢', -64, -8), DIVQ('٦٣', -78, 1.3), DIVQ('٦٤', 42.3, -6), DIVQ('٦٥', -23.94, 10.5), DIVQ('٦٦', -32.5, -2.5), DIVQ('٦٧', -98.44, 4.6)].map(P => ({ ...P, p: 17 }))]] };

/* أدواتٌ للدرس ٦-٢ */
function patternTool(el) {
  let b = 3; el.innerHTML = `<div class="row c"><label>الأساس <select class="pb" aria-label="الأساس">${[2, 3, 4, 5, 10].map(x => `<option ${x === 3 ? 'selected' : ''}>${x}</option>`).join('')}</select></label></div><div class="ptb" style="overflow-x:auto"></div><div class="meta pmsg" style="text-align:center"></div>`;
  const draw = () => { b = +$('.pb', el).value; const ns = [4, 3, 2, 1, 0, -1, -2, -3, -4]; const val = n => n >= 0 ? AR(b ** n) : fracShow(b ** n);
    $('.ptb', el).innerHTML = `<table class="tb" style="margin:auto"><tr><th>القوّة</th>${ns.map(n => `<td>${PQ(`${b}^${n}`)}</td>`).join('')}</tr><tr><th>القيمة</th>${ns.map(n => `<td>${val(n)}</td>`).join('')}</tr></table>`;
    $('.pmsg', el).innerHTML = `كلُّ خطوةٍ إلى اليمينِ تضربُ في ${AR(b)}، وإلى اليسارِ تقسمُ على ${AR(b)}؛ لذا ${PQ(`${b}^0=1`)} وَ ${PQ(`${b}^-1={1;${b}}`)}.`; };
  $('.pb', el).onchange = draw; draw();
}
function ordTool(el) {
  el.innerHTML = `<div class="row c"><label>العددُ الأوّل <input class="ans oa" inputmode="decimal" value="1.7" style="width:120px"></label><label>العددُ الثاني <input class="ans ob" inputmode="decimal" value="0.0008" style="width:120px"></label></div><div class="card oo" style="text-align:center"></div>`;
  const ord = x => Math.round(Math.log10(x));
  const draw = () => { const a = parseNum($('.oa', el).value), b = parseNum($('.ob', el).value); const o = $('.oo', el); if (!(a > 0) || !(b > 0)) { o.textContent = 'اكتبْ عددين موجبين.'; return; } const ka = ord(a), kb = ord(b);
    o.innerHTML = `رتبةُ مقدارِ ${fmt(a)} هي ${PQ(`10^${ka}`)}، ورتبةُ مقدارِ ${fmt(b)} هي ${PQ(`10^${kb}`)}<br>النسبةُ التقريبيّةُ = ${PQ(`{10^${ka};10^${kb}}=10^${ka - kb}`)} (والنسبةُ الفعليّةُ ≈ ${fmt(a / b)})`; };
  $$('input', el).forEach(i => i.oninput = draw); draw();
}
G.quo = () => { const vs = letters(3); const q = () => tm(vs.slice(0, rr(1, 3)), 6, 12); let a, b; do { a = q(); b = tm(vs, 6, 12); } while (a === b); const text = `{${a};${b}}`; return SX('', text, { skill: 'quo', pre: 'بسِّطْ (مفترضًا أنّ المقامَ لا يساوي صفرًا)' }); };
G.powq = () => { const vs = letters(2), n = rr(2, 3); return SX('', `({${tm(vs, 4, 5)};${tm(vs.slice(0, 1).concat(vs[1] ? [vs[1]] : []), 4, 5)}})^${n}`, { skill: 'powq', pre: 'بسِّطْ (مفترضًا أنّ المقامَ لا يساوي صفرًا)' }); };
G.neg = () => { const vs = letters(3); const e = () => rr(-5, 4); const t = (c) => `${c}` + vs.map(v => { const x = e(); return x === 0 ? '' : v + '^' + x; }).join(''); const a = t(rr(2, 12)), b = t(rr(2, 12)); return SX('', `{${a};${b}}`, { skill: 'neg', pre: 'بسِّطْ مستعملًا أسسًا موجبةً فقط (مفترضًا أنّ المقامَ لا يساوي صفرًا)' }); };
G.zero = () => { const vs = letters(3); const f = `{${tm(vs, 4, 9)};${tm(vs, 4, 9)}}`; return SX('', `(${f})^0`, { skill: 'zero', ans: '1', pre: 'بسِّطْ (مفترضًا أنّ المقامَ لا يساوي صفرًا)' }); };
G.ord = () => { const a = pick([rr(2, 9) * 10 ** rr(1, 6), +(rr(11, 99) / 10 ** rr(1, 4)).toFixed(4)]), b = pick([rr(2, 9) * 10 ** rr(0, 3), +(rr(11, 99) / 10 ** rr(2, 5)).toFixed(5)]); const ka = Math.round(Math.log10(a)), kb = Math.round(Math.log10(b)); return num('', `باستعمالِ رتبةِ المقدارِ (أقربِ قوّةٍ للعشرة)، قدِّرْ نسبةَ ${fmt(a)} إلى ${fmt(b)} على صورةِ قوّةٍ للعشرة: اكتبْ أسَّ العشرة.`, ka - kb, { skill: 'ord', sol: [`رتبةُ ${fmt(a)} = ١٠^${ka} ورتبةُ ${fmt(b)} = ١٠^${kb} ← النسبةُ ≈ ١٠^(${ka} − (${kb})) = ١٠^${ka - kb}`.replace(/\d+/g, m => AR(m))] }); };
GN.quo = 'قسمةُ وحيداتِ الحدّ'; GN.powq = 'قوّةُ ناتجِ القسمة'; GN.neg = 'الأسسُ السالبةُ'; GN.zero = 'الأسُّ الصفريّ'; GN.ord = 'رتبةُ المقدار';

/* ═════════ ٦-٢ قسمة وحيدات الحد (ص ١٨–٢٣) ═════════ */
units['6-2'] = { kind: 'lesson', title: 'قسمةُ وحيداتِ الحدّ', gens: ['quo', 'powq', 'neg', 'zero', 'ord'], idea: 'أجدُ ناتجَ قسمةِ وحيدتَيْ حدّ، وأبسّطُ عباراتٍ تحتوي أسسًا سالبةً أو صفريّة.',
  vocab: [['الأس الصفري', 'أيُّ عددٍ غيرِ صفريٍّ مرفوعٍ للأسِّ صفرٍ يساوي ١.'], ['الأسس السالبة', 'أ⁻ⁿ = ١/أⁿ لأيِّ عددٍ أ ≠ ٠ وأيِّ عددٍ صحيحٍ ن.'], ['رتبة المقدار', 'أقربُ قوّةٍ للعشرةِ إلى العدد؛ تُستعملُ لمقارنةِ المقاديرِ وتقديرِ الحسابات.']],
  intro: [{ h: 'قسمةُ القوى', p: 18, html: `<p>بلغَ عددُ سكانِ منطقةِ مكّةَ المكرّمةِ عامَ ١٤٣٨ هـ نحوَ ${PQ('10^7')} نسمةٍ، وعددُ سكانِ منطقةِ القصيمِ نحوَ ${PQ('10^6')}؛ فنسبةُ الأوّلِ إلى الثاني ${PQ('{10^7;10^6}=10')}؛ أي عشرةُ أمثال.</p>
    <p>لقسمةِ وحيدتَيْ حدٍّ استعملْ مبادئَ اختصارِ الكسورِ الاعتياديّة: ${PQ('{ن^4;ن^3}={ن×ن×ن×ن;ن×ن×ن}=ن')}.</p>
    <div class="card" style="background:#f6f9ff"><b>قسمةُ القوى</b>: عندَ قسمةِ قوّتين لهما الأساسُ نفسُه اطرحْ أسَّ المقامِ من أسِّ البسط: أ<sup>م</sup> / أ<sup>ن</sup> = أ<sup>م − ن</sup> (أ ≠ ٠). مثال: ${PQ('{ج^11;ج^8}=ج^3')}</div>` },
    { h: 'قوّةُ القسمة', p: 19, html: `<div class="card" style="background:#f6f9ff"><b>قوّةُ القسمة</b>: لإيجادِ قوّةِ ناتجِ قسمةٍ أوجدْ كلًّا من قوّةِ البسطِ وقوّةِ المقام: (أ/ب)<sup>م</sup> = أ<sup>م</sup>/ب<sup>م</sup> (ب ≠ ٠). مثال: ${PQ('({3;4})^3={27;64}')}</div>` },
    { h: '🔧 جرّبْ: قسمةُ القوى وقوّةُ القسمة', tool: el => lawsTool(el, ['div', 'quo']) },
    { h: 'الأسُّ الصفريّ والأسسُ السالبة', p: 19, html: `<p><b>خاصيّةُ الأسِّ الصفريّ</b>: أيُّ عددٍ غيرِ صفرٍ مرفوعٍ للأسِّ صفرٍ يساوي ١: ${PQ('أ^0=1')} (أ ≠ ٠). يمكنُ تفسيرُ ذلك بطريقتين: ${PQ('{3^5;3^5}=3^(5-5)')} = ${PQ('3^0')}، ولأنّ العبارةَ لها قيمةٌ واحدةٌ فقط وهي ١ فإنّ ${PQ('3^0=1')}.</p>
    <p><b>خاصيّةُ الأسسِ السالبة</b>: لأيِّ عددٍ أ ≠ ٠ وأيِّ عددٍ صحيحٍ ن: ${PQ('أ^-ن={1;أ^ن}')} ، ومقلوبُ أ<sup>ن</sup> هو أ<sup>−ن</sup>. مثال: ${PQ('2^-4={1;2^4}={1;16}')}.</p>
    <p>تُعدُّ العبارةُ في أبسطِ صورةٍ إذا احتوتْ على أسسٍ <b>موجبةٍ فقط</b>، وظهرَ كلُّ أساسٍ مرّةً واحدةً فقط، ولا تتضمّنُ قوّةً قوّة، وكانتْ جميعُ الكسورِ الاعتياديّةِ فيها في أبسطِ صورة.</p>` },
    { h: '🔧 جرّبْ: نمطُ القوى', tool: el => patternTool(el) },
    { h: 'رتبةُ المقدار', p: 21, html: `<p>تُستعملُ <b>رتبةُ المقدار</b> لمقارنةِ المقاديرِ وتقديرِ الحساباتِ وإجرائِها بسرعة، وتعبّرُ عن العددِ تقريبًا بأقربِ قوّةٍ للعشرة. فمثلًا العددُ ٩٥٠٠٠٠٠٠٠٠٠٠ مقرّبٌ إلى ١٠<sup>١١</sup>؛ لذا فرتبةُ مقدارِه هي ١٠<sup>١١</sup>.</p>` },
    { h: '🔧 جرّبْ: رتبةُ المقدارِ ونسبةُ عددين', tool: el => ordTool(el) }],
  examples: [
    EX('مثال ١', 18, `بسِّطِ العبارةَ ${PQ('{ج^3 ه^5;ج ه^2}')} مفترضًا أنّ المقامَ لا يساوي صفرًا.`, [['جمعُ القوى ذاتِ الأساسِ نفسِه', PQ('({ج^3;ج})({ه^5;ه^2})')], ['اقسمِ القوى', '(جـ<sup>٣ − ١</sup>)(هـ<sup>٥ − ٢</sup>)'], ['بسِّطْ', PQ('ج^2 ه^3')]]),
    CF(SX('١ (أ)', '{س^3 ص^4;س^2 ص}', { p: 18 }), { p: 18 }), CF(SX('١ (ب)', '{ك^7 م^10 ب;ك^5 م^3 ب}', { p: 18 }), { p: 18 }),
    EX('مثال ٢', 19, `بسِّطِ العبارةَ ${PQ('({3م^3;7})^2')}.`, [['قوّةُ القسمة', PQ('{(3م^3)^2;7^2}')], ['قوّةُ حاصلِ الضرب', PQ('{3^2 (م^3)^2;7^2}')], ['قوّةُ القوّة', PQ('{9م^6;49}')]]),
    CF(SX('٢ (أ)', '({3س^4;4})^3', { p: 19 }), { p: 19 }), CF(SX('٢ (ب)', '({2ص^2;3ع^3})^2', { p: 19 }), { p: 19 }), CF(SX('٢ (جـ)', '({4س^3;5ص^4})^3', { p: 19 }), { p: 19 }),
    EX('مثال ٣ (أ)', 20, `بسِّطِ العبارةَ ${PQ('(-{4ن^2 ك^0 ر^2;9ن^3 ك^2 ر})^0')} مفترضًا أنّ المقامَ لا يساوي صفرًا.`, [['الأسُّ الصفريّ', 'أيُّ عددٍ غيرِ صفريٍّ مرفوعٍ للأسِّ صفرٍ يساوي ١ (أ⁰ = ١)'], ['الناتج', PQ('(-{4ن^2 ك^0 ر^2;9ن^3 ك^2 ر})^0=1')]]),
    EX('مثال ٣ (ب)', 20, `بسِّطِ العبارةَ ${PQ('{س^5 ص^0;س^3}')} مفترضًا أنّ المقامَ لا يساوي صفرًا.`, [['الأسُّ الصفريّ', 'ص⁰ = ١ فتصبحُ العبارةُ ' + PQ('{س^5 (1);س^3}')], ['اقسمِ القوى', PQ('س^2')]]),
    CF(SX('٣ (أ)', '{ب^4 ج^2 د^0;ب^2 ج}', { p: 20 }), { p: 20 }), CF(SX('٣ (ب)', '({2ن^4 ج^7 ه^3;15ن^3 ج^9 ه^6})^0', { p: 20, ans: '1' }), { p: 20 }),
    EX('مثال ٤ (أ)', 21, `بسِّطِ العبارةَ ${PQ('{ن^-5 ف^4;ر^-2}')} بأسسٍ موجبةٍ مفترضًا أنّ المقامَ لا يساوي صفرًا.`, [['اكتبِ العبارةَ على صورةِ حاصلِ ضربِ كسورٍ اعتياديّة', PQ('({1;ن^5})({ف^4;1})({ر^2;1})')], ['اضرب', PQ('{ر^2 ف^4;ن^5}')]]),
    EX('مثال ٤ (ب)', 21, `بسِّطِ العبارةَ ${PQ('{2د^2 ب^3 ج^-5;10د^-3 ب^-1 ج^-4}')} بأسسٍ موجبة.`, [['جمعُ القوى للأساسِ نفسِه', PQ('({2;10})(د^2/د^-3)(ب^3/ب^-1)(ج^-5/ج^-4)'.replace(/\//g, ' ÷ '))], ['اقسمِ القوى', '(١/٥)(د<sup>٢ − (−٣)</sup>)(ب<sup>٣ − (−١)</sup>)(جـ<sup>−٥ − (−٤)</sup>)'], ['بسِّطْ', PQ('{1;5}د^5 ب^4 ج^-1')], ['خاصيّةُ الأسسِ السالبة', PQ('{1;5}د^5 ب^4({1;ج})')], ['اضرب', PQ('{د^5 ب^4;5ج}')]]),
    CF(SX('٤ (أ)', '{ف^-3 و س^2;و ص^-6}', { p: 21 }), { p: 21 }), CF(SX('٤ (ب)', '{32د^-8 ب^3 ج^-4;4د^3 ب^5 ج^-2}', { p: 21 }), { p: 21 }), CF(SX('٤ (جـ)', '{5ج^-3 ك^2 م^-6;25ك^-4 م^-2}', { p: 21 }), { p: 21 }),
    EX('مثال ٥ (طول)', 21, `افترضْ أنّ معدّلَ طولِ الرجلِ ١٫٧ متر، ومعدّلَ طولِ النملةِ ٠٫٠٠٠٨ متر. فكم مرّةً تقريبًا يساوي طولُ الرجلِ بالنسبةِ لطولِ النملة؟`, [['افهمْ', 'علينا إيجادُ رتبةِ طولِ كلٍّ من الرجلِ والنملةِ، ثم إيجادُ النسبةِ بينهما.'], ['خطّطْ', 'قرّبْ كلَّ طولٍ إلى أقربِ قوّةٍ للعشرة، ثم أوجدْ نسبةَ طولِ الرجلِ إلى طولِ النملة.'], ['حُلَّ', 'معدّلُ طولِ الرجلِ قريبٌ من ١ متر فرتبتُه ١٠⁰؛ ومعدّلُ طولِ النملةِ ≈ ٠٫٠٠١ متر فرتبتُه ١٠⁻³.<br>النسبةُ ≈ ' + PQ('{10^0;10^-3}=10^(0-(-3))'.replace('^(0-(-3))', '^3')) + ' = ١٠٠٠. فطولُ الرجلِ يساوي نحو ١٠٠٠ مرّةٍ من طولِ النملة.'], ['تحقّقْ', 'النسبةُ الفعليّةُ ١٫٧ ÷ ٠٫٠٠٠٨ = ٢١٢٥ وأقربُ قوّةٍ للعشرةِ إلى ٢١٢٥ هي ١٠³ ✓']]),
    CF(num('٥ (علم الفلك)', 'رتبةُ مقدارِ كتلةِ الأرضِ ودربِ التبّانةِ لأقربِ قوّةٍ للعشرةِ هي ١٠²⁷ ، ١٠⁴⁴ على الترتيب. فكم مرّةً تساوي رتبةُ مقدارِ كتلةِ دربِ التبّانةِ رتبةَ مقدارِ كتلةِ الأرض؟ (اكتبْ أسَّ العشرة: ١٠^؟)', 17, { sol: ['١٠⁴⁴ ÷ ١٠²⁷ = ١٠¹⁷ مرّة'] }), { p: 22 })],
  ex: [
    ['✅ تأكّد (الأمثلة ١–٤: بسِّطْ كلَّ عبارةٍ مفترضًا أنّ المقامَ لا يساوي صفرًا)', 22, [
      ...SXS([['١', '{هـ^5 ل^4;هـ^2 ل}'.replace(/هـ/g, 'ه')], ['٢', '{م^6 ر^5 ب^3;م^5 ر^2 ب^3}'], ['٣', '{ب^4 ج^6 ن^8;ب^4 ج^3 ن^5}'], ['٤', '{ج^8 ه^2 م;ه ج^7}'], ['٥', '{ر^4 ن^7 ف^2;ن^7 ف^2}'], ['٦', '{س^3 ص^2 ع^6;ع^5 س^2 ص}'], ['٧', '{ن^4 ك^4 و^6;ك^2 ن^3 و}'], ['٨', '{ر^3 ف^-2;ن^-7}'], ['٩', '({2ج^3 د^5;5ه^2})^5'], ['١٠', '(-{3س ص^4 ع^2;س^3 ص ع^4})^0', { ans: '1' }], ['١١', '{4ر^2 ف^0 ه^5;2ر ه^3}'], ['١٢', '{ف^-3 ج^2;ه^-4}']], { p: 22 }),
      num('١٣ (مثال ٥، إنترنت)', 'ارتفعَ عددُ مستعملي الإنترنتِ في المملكةِ من ١١٠٠٠٠٠٠ شخصٍ عامَ ١٤٤٠ هـ إلى ٢٤٠٠٠٠٠٠ شخصٍ عامَ ١٤٤٧ هـ. حدِّدْ نسبةَ عددِ مستعملي الإنترنتِ عامَ ١٤٤٧ هـ إلى مستعمليهِ عامَ ١٤٤٠ هـ باستعمالِ رتبةِ المقدارِ للعامين (اكتبِ النسبةَ عددًا).', 1, { p: 22, sol: ['رتبةُ ١١٬٠٠٠٠٠٠ هي ١٠⁷ ورتبةُ ٢٤٬٠٠٠٠٠٠ هي ١٠⁷ (لأنّ ٢٫٤ أقربُ إلى ١ منه إلى ١٠)', 'النسبةُ ≈ ١٠⁷ ÷ ١٠⁷ = ١٠⁰ = ١ (النسبةُ الفعليّةُ ≈ ٢٫٢)'] })]],
    ['✏️ تدرّبْ وحُلَّ المسائل (الأمثلة ١–٤: بسِّطْ كلَّ عبارةٍ مفترضًا أنّ المقامَ لا يساوي صفرًا)', 22, [
      ...SXS([['١٤', '{م^4 ن^2;م^2 ن}'], ['١٥', '{ج^4 د^4 ه^3;ج^2 د^4 ه^3}'], ['١٦', '({3س ص^4;5ع^2})^2'], ['١٧', '{س^-4 ص^9;ع^-2}'], ['١٨', '{أ^7 ب^8 ج;أ^5 ب ج^7}'], ['١٩', '(-{5ن^9 ج^4 ه^2;ن ج^2 ه^3})^0', { ans: '1' }], ['٢٠', '{ل^12 ن^7 ر^2;ل^2 ن^7 ر}'], ['٢١', '-{5ج^2 د^5;8ج د^5 ن^0}'], ['٢٢', '{-2ن^3 ج^2 ه^0;8ن^2 ج^2}'], ['٢٣', '{12م^-4 ل^2;-15م^3 ل^-9}'], ['٢٤', '({أ^-2 ب^4 ج^5;أ^-4 ب^-4 ج^3})^2'], ['٢٥', '{ر^3 ن^-1 س^-5;ن س^5}']], { p: 22 }),
      num('٢٦ (مثال ٥، حواسيب)', 'وصلتْ سرعةُ معالجِ الحاسوبِ عامَ ١٤١٤ هـ إلى ١٠⁸ عمليّةٍ في الثانيةِ تقريبًا، وازدادتْ هذه السرعةُ إلى أكثرَ من (١٠)¹¹ عمليّةٍ في الثانيةِ عامَ ١٤٣٨ هـ. فبكمْ مرّةً يكونُ الحاسوبُ الجديدُ أسرعَ من القديم؟', 1000, { p: 23, sol: ['١٠¹¹ ÷ ١٠⁸ = ١٠³ = ١٠٠٠ مرّة'] }),
      fld('٢٧ (تمثيلاتٌ متعدّدة)', 'تُستعملُ الصيغةُ م = ط نق² لمساحةِ الدائرةِ والصيغةُ م = ل² لمساحةِ المربعِ الذي طولُ ضلعِه ل. استعملِ الشكلَ المجاورَ (دائرةٌ نصفُ قطرِها نق داخلَ مربعٍ يمسُّ ضلعُه الدائرةَ). جدوليًّا: أكملِ الجدولَ بكتابةِ معاملِ نق² في مساحةِ المربعِ (مساحةُ المربعِ = ل² حيثُ ل = ٢نق) لكلِّ نصفِ قطرٍ: نق، ٢نق، ٣نق، ٤نق، ٥نق.', [['نق', 4], ['٢نق', 16], ['٣نق', 36], ['٤نق', 64], ['٥نق', 100]], { p: 23, sol: ['ل = ٢ × نصفُ القطر ← مساحةُ المربعِ = (٢ك نق)² = ٤ك² نق² حيثُ ك = ١ ، ٢ ، … ، ٥', 'نسبةُ مساحةِ الدائرةِ إلى المربعِ = ط ك² نق² ÷ ٤ك² نق² = ط/٤ في كلِّ الحالات'] }),
      mcq('٢٧ (د) (تحليليًّا)', 'ما الاستنتاجُ الذي توصّلتَ إليه في السؤالِ ٢٧ حولَ نسبةِ مساحةِ الدائرةِ إلى مساحةِ المربع؟', ['النسبةُ ثابتةٌ (ط/٤) مهما كان نصفُ القطر', 'النسبةُ تزدادُ بزيادةِ نصفِ القطر', 'النسبةُ تقلُّ بزيادةِ نصفِ القطر', 'النسبةُ تساوي ١'], 0, { p: 23, sol: ['عندَ ضربِ نصفِ القطرِ وضلعِ المربعِ في العددِ نفسِه يتضاعفُ كلٌّ من المساحتين بالمقدارِ نفسِه فتبقى النسبةُ ط/٤'] })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 23, [
      mcq('٢٨ (تبرير)', 'هل المعادلةُ «س<sup>ص</sup> × س<sup>ع</sup> = س<sup>ص ع</sup>» صحيحةٌ أحيانًا أم صحيحةٌ دائمًا أم غيرُ صحيحةٍ أبدًا؟', ['صحيحةٌ دائمًا', 'صحيحةٌ أحيانًا', 'غيرُ صحيحةٍ أبدًا'], 1, { p: 23, sol: ['القاعدةُ: س<sup>ص</sup> × س<sup>ع</sup> = س<sup>ص + ع</sup>، فتصحُّ المعادلةُ فقط عندما يكونُ ص + ع = ص × ع؛ مثل ص = ع = ٢ (٢ + ٢ = ٢ × ٢) أو عندما س = ١ أو ٠ في بعضِ الحالات'] }),
      open('٢٩ (مسألة مفتوحة)', 'أعطِ مثالًا لوحيدتَيْ حدٍّ يكونُ ناتجُ قسمتِهما ٢٤أ²ب³.', 'مثال: ' + PQ('{48أ^4 ب^5;2أ^2 ب^2}') + ' = ' + PQ('24أ^2 ب^3') + '؛ أو ' + PQ('{24أ^3 ب^4;أ ب}') + '.', { p: 23 }),
      open('٣٠ (تحدٍّ)', 'استعملْ خاصيّةَ قسمةِ القوى لتفسيرِ المساواةِ س⁻ⁿ = ١/سⁿ.', 'س⁻ⁿ = س⁰⁻ⁿ = س⁰/سⁿ (بقسمةِ القوى: ٠ − ن) = ١/سⁿ لأنّ س⁰ = ١.', { p: 23 }),
      open('٣١ (اكتب)', 'وضِّحْ كيف تستعملُ خاصيّةَ قسمةِ القوى وخاصيّةَ قوّةِ القسمة.', 'قسمةُ القوى: عندَ قسمةِ قوّتين لهما الأساسُ نفسُه نطرحُ أسَّ المقامِ من أسِّ البسط. قوّةُ القسمة: نرفعُ البسطَ والمقامَ كلًّا إلى الأسِّ نفسِه. ونجمعُهما في تبسيطِ عباراتٍ مثل (٣م³/٧)² = ٩م⁶/٤٩.', { p: 23 })]],
    ['📝 تدريبٌ على اختبار', 23, [
      mcq('٣٢ (هندسة)', 'ما محيطُ الشكلِ المجاور؟ (شكلٌ مدرّجٌ أبعادُه ٢٠س ، ١٢س ، ٨س كما في الكتاب)', ['٤٠س', '٨٠س', '١٦٠س', '٤٠٠س'], 1, { p: 23, sol: ['محيطُ الشكلِ المدرّجِ = محيطُ المستطيلِ المحيطِ به: عرضُه ٢٠س وارتفاعُه ١٢س + ٨س = ٢٠س', 'المحيط = ٢(٢٠س + ٢٠س) = ٨٠س'] }),
      VQ('٣٣', '(4^-2×5^0×64)^3', { p: 23, text: `بسِّطِ العبارةَ: ${PQ('(4^-2×5^0×64)^3')} (اكتبِ الناتجَ عددًا).`, sol: ['٤⁻² = ١/١٦ ، ٥⁰ = ١ ← (١/١٦ × ١ × ٦٤)³ = ٤³ = ٦٤'] })]],
    ['📚 مراجعةٌ تراكميّة', 23, [
      num('٣٤ (علم الأرض، الدرس ٦-٢)', 'موجةُ زلزالٍ قوّتُه ٦ أكبرُ من موجةِ زلزالٍ قوّتُه ٤ بـ ١٠² مرّات. وموجةُ زلزالٍ قوّتُه ٤ تساوي ١٠ أمثالِ موجةِ زلزالٍ قوّتُه ٣. فكم مرّةً تساوي موجةُ زلزالٍ قوّتُه ٦ موجةَ زلزالٍ قوّتُه ٣؟', 1000, { p: 23, sol: ['١٠² × ١٠ = ١٠³ = ١٠٠٠ مرّة'] }),
      INQ('٣٥ (مهارة سابقة)', 'ه', '<', 5, '٥(٢ه − ٦) < ٤ه', '5(2ه-6)<4ه'), INQ('٣٦ (مهارة سابقة)', 'ب', '<=', 11, '٤(ب − ٨) + ١٠ ≤ ٢٢', '4(ب-8)+10<=22'), INQ('٣٧ (مهارة سابقة)', 'ب', '<=', 35, '٥(ب − ٨) ≤ ٣(ب + ١٠)', '5(ب-8)<=3(ب+10)')]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارة سابقة: تبسيطُ العبارات)', 23, [
      SX('٣٨', '3س+10س', { p: 23, free: true, pre: 'بسِّطْ' }), SX('٣٩', '5أ-2+16أ', { p: 23, free: true }), SX('٤٠', '4ص^2+ص+15ص^2', { p: 23, free: true }), SX('٤١', '13(5+4أ)', { p: 23, free: true, text: `بسِّطْ: ${PQ('13(5+4أ)')} (بالتوزيعِ)` })]]] };

/* أدواتٌ للدرس ٦-٣ ومعملِ بطاقاتِ الجبر */
function polyTool(el, init = '2د^3-9ج^5 د-7') {
  el.innerHTML = `<div class="row c"><label>اكتبْ كثيرةَ حدودٍ <input class="ans pin" dir="rtl" value="${init}" style="width:260px" aria-label="كثيرة الحدود"></label><button class="btn sm" data-r="ex">مثال آخر</button></div><div class="card pout" style="line-height:2"></div>`;
  const EXS = ['2د^3-9ج^5 د-7', '4س^3-5س^2+2س+7', '-7ص+3ص^4-2+ص^2', '8-ك', '5م ن^2+3م^2 ن-م^3', '12'];
  const draw = () => { const s = $('.pin', el).value, o = $('.pout', el); let p; try { p = parse(s); if (!s.trim()) throw 0; } catch (e) { o.textContent = 'اكتبْ كثيرةَ حدودٍ مثل: ٤س^٣ − ٥س + ٧ (استعملْ ^ للأس).'; return; }
    if ([...p.keys()].some(k => Object.values(mobj(k)).some(e => e < 0))) { o.innerHTML = '⚠️ تتضمّنُ العبارةُ أسًّا سالبًا (أو قسمةً على متغيّر)، فهي <b>ليستْ</b> كثيرةَ حدود.'; return; }
    const ks = sortKeys(p), vs = [...new Set(ks.flatMap(k => Object.keys(mobj(k))))], v = vs[0]; const sk = v ? sortKeysBy(p, v) : ks;
    o.innerHTML = `<div>عددُ الحدودِ: <b>${AR(p.size)}</b> ← <b>${KINDS[Math.min(Math.max(p.size, 1), 4)]}</b></div><div>درجةُ كلِّ حدّ: ${sk.map(k => `${PQ(termStr(k, p.get(k), true).replace(/^\+/, ''))} ← ${AR(mdeg(k))}`).join(' ، ')}</div><div>درجةُ كثيرةِ الحدود = أكبرُ درجة = <b>${AR(Math.max(...ks.map(mdeg), 0))}</b></div><div>الصورةُ القياسيّة${vs.length > 1 ? ' (بحسبِ ' + v + ')' : ''}: ${PQ(pstr(p, v))} ، المعاملُ الرئيسُ: <b>${fmt(p.get(sk[0]).n / p.get(sk[0]).d)}</b></div>`; };
  let ei = 0; $('.pin', el).oninput = draw; $('[data-r="ex"]', el).onclick = () => { $('.pin', el).value = EXS[ei++ % EXS.length]; draw(); }; draw();
}
/** بطاقاتُ الجبر: جمعُ كثيراتِ الحدودِ وطرحُها (معمل ٦-٤) */
function tilesTool(el, o = {}) {
  const A = { ...{ a: [2, -3, 5], b: [1, 6, -4], op: '+' }, ...o }; let st = { a: [...A.a], b: [...A.b], op: A.op, step: 0 };
  const T = [['س²', '#2f5d8a', 44, 44], ['س', '#2f8f4a', 18, 44], ['١', '#e0b020', 18, 18]];
  const tile = (i, neg, z) => `<span style="display:inline-flex;align-items:center;justify-content:center;width:${T[i][2]}px;height:${T[i][3]}px;margin:2px;border-radius:5px;font-size:${i === 0 ? 13 : 11}px;font-weight:800;color:#fff;background:${neg ? '#c0392b' : T[i][1]};${z ? 'opacity:.35;outline:2px dashed #555;' : ''}${i === 2 ? 'color:#3a2a00;' : ''}${neg && i === 2 ? 'color:#fff;' : ''}" title="${neg ? 'سالبة' : 'موجبة'}">${neg ? '−' : ''}${T[i][0]}</span>`;
  const row = (c, zero = [0, 0, 0]) => c.map((n, i) => { const s = n < 0, m = Math.abs(n); return `<span style="display:inline-block;margin-inline:8px;vertical-align:top">${Array.from({ length: m }, (_, k) => tile(i, s, false)).join('')}</span>`; }).join('');
  const poly = c => { const s = (c[0] ? (c[0] === 1 ? '' : c[0] === -1 ? '-' : c[0]) + 'س^2' : '') + (c[1] ? (c[1] > 0 && c[0] ? '+' : '') + (c[1] === 1 ? '' : c[1] === -1 ? '-' : c[1]) + 'س' : '') + (c[2] ? (c[2] > 0 && (c[0] || c[1]) ? '+' : '') + c[2] : ''); return s || '0'; };
  el.innerHTML = `<div class="tlt"><div class="row c" style="gap:14px"><div><b>الكثيرةُ الأولى</b><div class="ta"></div></div><select class="top" aria-label="العملية"><option value="+">+ جمع</option><option value="-">− طرح</option></select><div><b>الكثيرةُ الثانية</b><div class="tb2"></div></div></div>
  <div class="row c">${['٠', '١', '٢'].map(() => '').join('')}<span class="meta">اضبطْ عددَ البطاقاتِ (موجبةً أو سالبةً) لكلِّ نوع:</span></div>
  <div class="tctl"></div><div class="row c"><button class="btn sm tnext">الخطوةُ التالية ←</button><button class="btn s sm treset">إعادة</button></div><div class="tmat card" style="min-height:90px;text-align:center"></div><div class="tmsg fb" style="text-align:center"></div></div>`;
  const ctl = $('.tctl', el);
  ctl.innerHTML = ['a', 'b'].map(w => `<div class="row c" data-w="${w}"><b>${w === 'a' ? 'الأولى' : 'الثانية'}:</b>${['س²', 'س', '١'].map((n, i) => `<span><button class="btn s sm" data-w="${w}" data-i="${i}" data-d="-1" aria-label="أنقص ${n}">−</button> ${n} <b class="cnt" data-w="${w}" data-i="${i}"></b> <button class="btn s sm" data-w="${w}" data-i="${i}" data-d="1" aria-label="أضف ${n}">+</button></span>`).join('')}</div>`).join('');
  const msg = $('.tmsg', el), mat = $('.tmat', el);
  const draw = () => { st.op = $('.top', el).value; $$('.cnt', el).forEach(b => b.textContent = AR(st[b.dataset.w][+b.dataset.i]).replace('-', '−')); $('.ta', el).innerHTML = PQ(poly(st.a)); $('.tb2', el).innerHTML = PQ(poly(st.b));
    const nb = st.op === '-' && st.step >= 1 ? st.b.map(x => -x) : st.b; const all = st.a.map((x, i) => x + 0); 
    if (st.step === 0) mat.innerHTML = `<div>${row(st.a)}</div><div class="meta">${st.op === '+' ? '+' : '−'}</div><div>${row(st.b)}</div>`;
    else if (st.step === 1) mat.innerHTML = `<div>${row(st.a)}</div><div class="meta">+ ${st.op === '-' ? '(المعكوسُ الجمعيّ: اقلبْ كلَّ بطاقةٍ إلى لونِها المعاكس)' : ''}</div><div>${row(nb)}</div>`;
    else { const tot = st.a.map((x, i) => x + nb[i]); const zp = st.a.map((x, i) => (x * nb[i] < 0 ? Math.min(Math.abs(x), Math.abs(nb[i])) : 0));
      mat.innerHTML = `<div>${tot.map((n, i) => `<span style="display:inline-block;margin-inline:8px;vertical-align:top">${Array.from({ length: Math.abs(n) }, () => tile(i, n < 0, false)).join('')}</span>`).join('')}</div><div class="meta">الأزواجُ الصفريّةُ المحذوفةُ: ${zp.map((z, i) => z ? AR(z) + ' من ' + ['س²', 'س', '١'][i] : '').filter(Boolean).join('، ') || 'لا يوجد'}</div>`; } };
  const nextStep = () => { const nb = st.op === '-' ? st.b.map(x => -x) : st.b; const tot = st.a.map((x, i) => x + nb[i]);
    if (st.step === 0) { st.step = st.op === '-' ? 1 : 2; msg.innerHTML = st.op === '-' ? 'لطرحِ كثيرةِ الحدودِ نضيفُ <b>معكوسَها الجمعيّ</b>: نقلبُ لونَ كلِّ بطاقةٍ في الكثيرةِ الثانية.' : 'اجمعِ الحدودَ المتشابهةَ (البطاقاتِ المتماثلةَ في الشكل)، واحذفِ الأزواجَ الصفريّة (بطاقةٌ موجبةٌ وسالبةٌ من النوعِ نفسِه).'; }
    else if (st.step === 1) { st.step = 2; msg.innerHTML = 'اجمعِ الحدودَ المتشابهةَ واحذفِ الأزواجَ الصفريّة.'; }
    else { msg.innerHTML = `الناتج: ${PQ(poly(st.a) + (st.op === '-' ? '-' : '+') + '(' + poly(st.b) + ')')} = <b>${PQ(poly(tot))}</b>`; star(1, 'استعملتَ بطاقاتِ الجبر'); }
    draw(); };
  ctl.onclick = e => { const b = e.target.closest('button[data-d]'); if (!b) return; const w = b.dataset.w, i = +b.dataset.i; st[w][i] = Math.max(-6, Math.min(6, st[w][i] + +b.dataset.d)); st.step = 0; msg.textContent = ''; draw(); };
  $('.top', el).value = st.op; $('.top', el).onchange = () => { st.step = 0; msg.textContent = ''; draw(); }; $('.tnext', el).onclick = nextStep; $('.treset', el).onclick = () => { st = { a: [...A.a], b: [...A.b], op: A.op, step: 0 }; $('.top', el).value = st.op; msg.textContent = ''; draw(); }; draw();
}
G.pkind = () => { const vs = letters(2), n = rr(1, 4); const terms = Array.from({ length: n }, (_, i) => tm(vs.slice(0, rr(1, 2)), 4, 9)); const bad = rr(0, 3) === 0; if (bad) terms[0] = `{${rr(2, 9)};${vs[0]}}`; return PK('', terms.join('+').replace(/\+-/g, '-'), { skill: 'pkind' }); };
G.pdeg = () => { const vs = letters(3); const n = rr(2, 4); const q = Array.from({ length: n }, () => tm(vs.slice(0, rr(1, 3)), 4, 9)).join('+').replace(/\+-/g, '-'); return DEG('', q, { skill: 'pdeg' }); };
G.pstd = () => { const v = pick(['س', 'ص', 'ن', 'م']); const ex = shuf([0, 1, 2, 3, 4, 5]).slice(0, rr(3, 4)); const q = shuf(ex).map(e => { const c = nz(-9, 9); return (c === 1 && e ? '' : c === -1 && e ? '-' : c) + (e === 0 ? '' : v + (e > 1 ? '^' + e : '')); }).join('+').replace(/\+-/g, '-').replace(/^(-?)$/, '1'); return STD('', q, v, { skill: 'pstd' }); };
GN.pkind = 'تصنيفُ كثيراتِ الحدود'; GN.pdeg = 'درجةُ كثيرةِ الحدود'; GN.pstd = 'الصورةُ القياسيّة';

/* ═════════ ٦-٣ كثيرات الحدود (ص ٢٤–٢٨) ═════════ */
units['6-3'] = { kind: 'lesson', title: 'كثيراتُ الحدود', gens: ['pkind', 'pdeg', 'pstd'], idea: 'أجدُ درجةَ كثيرةِ حدود، وأكتبُ كثيرةَ الحدودِ بالصورةِ القياسيّة.',
  vocab: [['كثيرة الحدود', 'وحيدةُ حدٍّ أو مجموعُ وحيداتِ حدّ؛ وتُسمّى كلُّ وحيدةِ حدٍّ منها حدًّا.'], ['ثنائية الحد', 'كثيرةُ حدودٍ هي مجموعُ وحيدتَيْ حدٍّ في أبسطِ شكل.'], ['ثلاثية الحد', 'مجموعُ ثلاثِ وحيداتِ حدٍّ في أبسطِ شكل.'], ['درجة وحيدة الحد', 'مجموعُ أسسِ متغيّراتِها؛ ودرجةُ الثابتِ غيرِ الصفرِ تساوي صفرًا.'], ['درجة كثيرة الحدود', 'أكبرُ درجةٍ لأيِّ حدٍّ من حدودِها.'], ['الصورة القياسية', 'كتابةُ حدودِ كثيرةِ الحدودِ بمتغيّرٍ واحدٍ بترتيبٍ تنازليٍّ بحسبِ درجتِها.'], ['المعامل الرئيس', 'معاملُ أوّلِ حدٍّ في كثيرةِ الحدودِ المكتوبةِ بالصورةِ القياسيّة.']],
  intro: [{ h: 'ما كثيرةُ الحدود؟', p: 24, html: `<p>سجّلتْ مبيعاتُ الأجهزةِ الذكيّةِ عالميًّا أرقامًا قياسيّةً في عام ٢٠١٧م، ويمكنُ تمثيلُ عددِ المبيعاتِ بالمعادلةِ ${PQ('ع=-2.7ن^2+49.4ن+128.7')} علمًا بأنّ ع عددُ الأجهزةِ بالملايين، وَ ن عددُ السنواتِ منذ ٢٠٠٥م. العبارةُ ${PQ('-2.7ن^2+49.4ن+128.7')} مثالٌ على <b>كثيرةِ حدود</b>.</p>
    <p><b>كثيرةُ الحدود</b> هي وحيدةُ حدٍّ أو مجموعُ وحيداتِ حد. وتُسمّى كلُّ وحيدةِ حدٍّ منها <b>حدًّا</b>. وبعضُ كثيراتِ الحدودِ تحملُ أسماءً خاصّة: <b>ثنائيّةُ الحدّ</b> مجموعُ وحيدتَيْ حدٍّ في أبسطِ شكل، و<b>ثلاثيّةُ الحدّ</b> مجموعُ ثلاثِ وحيداتِ حدٍّ في أبسطِ شكل.</p>` },
    { h: 'درجةُ وحيدةِ الحدِّ ودرجةُ كثيرةِ الحدود', p: 24, html: '<p><b>درجةُ وحيدةِ الحدّ</b> هي مجموعُ أسسِ متغيّراتِها. ودرجةُ الثابتِ غيرِ الصفرِ تساوي صفرًا، وليس للصفرِ درجة. أمّا <b>درجةُ كثيرةِ الحدود</b> فهي أكبرُ درجةٍ لأيِّ حدٍّ من حدودِها؛ ولإيجادِها أوجدْ أوّلًا درجةَ كلِّ حدٍّ فيها.</p><p>ويمكنُ تسميةُ بعضِ كثيراتِ الحدودِ اعتمادًا على درجتِها: ذاتُ الدرجةِ صفر: ثابتة؛ وذاتُ الدرجةِ ١: خطّيّة؛ وذاتُ الدرجةِ ٢: تربيعيّة؛ وذاتُ الدرجةِ ٣: تكعيبيّة.</p>' },
    { h: '🔍 جرّبْ: حلِّلْ كثيرةَ الحدود', tool: el => polyTool(el) },
    { h: 'الصورةُ القياسيّةُ والمعاملُ الرئيس', p: 25, html: `<p>يمكنُ كتابةُ كثيرةِ الحدودِ بأيِّ ترتيب. ولاستخدامِ <b>الصورةِ القياسيّةِ</b> لكثيرةِ الحدودِ بمتغيّرٍ واحدٍ اكتبْ حدودَها بترتيبٍ تنازليٍّ بحسبِ درجتِها. وعندما تُكتبُ كثيرةُ الحدودِ بالصورةِ القياسيّةِ فإنّ معاملَ أوّلِ حدٍّ فيها يُسمّى <b>المعاملَ الرئيس</b>. مثال: ${PQ('4س^3-5س^2+2س+7')}: المعاملُ الرئيسُ ٤ والحدُّ الأوّلُ هو الأكبرُ درجة.</p><p>ويمكنُ استعمالُ كثيراتِ الحدودِ لتقديرِ القيمِ بين سنتين، وللتنبّؤِ بقيمِ الحوادثِ قبل وقوعِها أيضًا.</p>` }],
  examples: [
    EX('مثال ١', 24, 'حدِّدْ إذا كانتْ كلُّ عبارةٍ فيما يأتي كثيرةَ حدودٍ أم لا، وإذا كانتْ كذلك فصنِّفْها إلى وحيدةِ حدّ، أو ثنائيّةِ حدّ، أو ثلاثيّةِ حدود.', [['أ) ٤ص − ٥س ع', 'نعم؛ ٤ص − ٥س ع هي مجموعُ وحيدتَيْ حدٍّ هما: ٤ص ، −٥س ع ← ثنائيّةُ حد'], ['ب) −٥٫٦', 'نعم؛ −٥٫٦ عددٌ حقيقيّ ← وحيدةُ حد'], ['جـ) ٧أ⁻³ + ٩ب', 'لا؛ ٧أ⁻³ = ٧/أ³ وهي ليستْ وحيدةَ حدّ (قسمةٌ على متغيّر)'], ['د) ٦س³ + ٤س + س + ٣', 'نعم؛ ٦س³ + ٤س + س + ٣ = ٦س³ + ٥س + ٣ ← مجموعُ ثلاثِ وحيداتِ حدّ: ثلاثيّةُ حدود']]),
    CF(PK('١ (أ)', 'س')), CF(PK('١ (ب)', '-3ص^2-2ص+4ص-1')), CF(PK('١ (جـ)', '5ر س+7ن ف ك')), CF(PK('١ (د)', '', { kind: 0, html: '١٠س<sup>−٤</sup> − ٨س<sup>أ</sup>', note: 'الأسُّ −٤ سالبٌ والأسُّ أ متغيّر' })),
    EX('مثال ٢', 25, `أوجدْ درجةَ كثيرةِ الحدودِ ${PQ('2د^3-9ج^5 د-7')}.`, [['الخطوة ١: درجةُ كلِّ حد', 'درجةُ ٢د³ = ٣ ؛ درجةُ −٩جـ⁵د = ٥ + ١ = ٦ ؛ درجةُ −٧ هي صفر'], ['الخطوة ٢', 'درجةُ كثيرةِ الحدودِ هي أكبرُ درجةٍ لأيِّ حدٍّ من حدودِها، وتساوي ٦']]),
    CF(DEG('٢ (أ)', '7س ص^5 ع')), CF(DEG('٢ (ب)', '2م ن-3م ن^2-7م^2 ن^2-13')),
    EX('مثال ٣', 25, `اكتبْ كثيرةَ الحدودِ ${PQ('5ص-9-2ص^4-6ص^3')} بالصورةِ القياسيّةِ وحدِّدِ المعاملَ الرئيسَ فيها.`, [['الخطوة ١: درجةُ كلِّ حدّ', 'الدرجاتُ: ٥ص ← ١ ؛ −٩ ← ٠ ؛ −٢ص⁴ ← ٤ ؛ −٦ص³ ← ٣'], ['الخطوة ٢: رتّبْ تنازليًّا', PQ('-2ص^4-6ص^3+5ص-9') + ' ، فيكونُ المعاملُ الرئيسُ −٢']]),
    CF(STD('٣ (أ)', '8-2س^2+4س^4-3س', 'س'), { p: 25 }), CF(STD('٣ (ب)', 'ص+5ص^3-2ص^2-7ص^6+10', 'ص'), { p: 25 }),
    EX('مثال ٤ (مصانع)', 25, `تمثّلُ المعادلةُ ${PQ('ع=3ن^2-2ن+10')} عددَ أطنانِ الأسمنتِ بمئاتِ الألوفِ التي أنتجَها أحدُ المصانعِ من عامِ ١٤٤٢ هـ إلى ١٤٤٧ هـ، حيثُ ن عددُ السنواتِ منذ ١٤٤٢ هـ. فما عددُ أطنانِ الأسمنتِ المنتَجةِ حتى بدايةِ عامِ ١٤٤٤ هـ؟`, [['أوجدْ قيمةَ ن', 'ن = ١٤٤٤ − ١٤٤٢ = ٢'], ['عوِّضْ في المعادلة', PQ('ع=3(2)^2-2(2)+10')], ['بسِّطْ', 'ع = ١٢ − ٤ + ١٠ = ١٨'], ['الناتج', 'بما أنّ ع بمئاتِ الألوف فعددُ الأطنانِ ١٨ مئةَ ألفٍ، أي ١٬٨٠٠٬٠٠٠ طن']]),
    CF(num('٤ (أ)', 'كم طنًّا أُنتجَ عامَ ١٤٤٧ هـ؟ (ن = ٥؛ اكتبِ الناتجَ بالطنّ)', 7500000, { sol: ['ع = ٣(٥)² − ٢(٥) + ١٠ = ٧٥ − ١٠ + ١٠ = ٧٥ ← ٧٥ مئةَ ألفٍ = ٧٬٥٠٠٬٠٠٠ طن'] }), { p: 26 }), CF(num('٤ (ب)', 'إذا استمرَّ هذا النمطُ فكم طنًّا سيُنتجُ عامَ ١٤٥٧ هـ؟ (ن = ١٥؛ اكتبِ الناتجَ بالطنّ)', 65500000, { sol: ['ع = ٣(١٥)² − ٢(١٥) + ١٠ = ٦٧٥ − ٣٠ + ١٠ = ٦٥٥ ← ٦٥٥ مئةَ ألفٍ = ٦٥٬٥٠٠٬٠٠٠ طن'] }), { p: 26 })],
  ex: [
    ['✅ تأكّد', 26, [
      PK('١ (مثال ١)', '2ص-5+3ص^2'), PK('٢', '3س^2'), PK('٣', '5م^2 ن^3+6'), PK('٤', '5ك^-4+6ك'),
      DEG('٥ (مثال ٢)', '-3'), DEG('٦', '6ن^3-ن^4'), DEG('٧', '-7ع'), DEG('٨', '{3;4}'), DEG('٩', '12-7ك^2 ن+8ن'), DEG('١٠', '2أ^2 ب^5+5-أ ب'), DEG('١١', '6د ن^3+3د^2 ن^2+2د+1'),
      STD('١٢ (مثال ٣)', '-ص^3+3ص-3ص^2+2', 'ص'), STD('١٣', '4ع-2ع^2-5ع^4', 'ع'), STD('١٤', '2أ+4أ^3-5أ^2-1', 'أ'),
      fld('١٥ (مثال ٤، جامعات)', 'افترضْ أنّه يمكنُ تمثيلُ عددِ الطلابِ المسجَّلينَ في جامعةٍ من عامِ ١٤٣٦ هـ إلى ١٤٤٥ هـ بالمئاتِ بالمعادلةِ ن = س² + ١٫٥س + ٠٫٥، حيثُ س عددُ السنواتِ منذ عامِ ١٤٣٦ هـ. أ) ما عددُ الطلابِ الذين تمَّ تسجيلُهم في الجامعةِ في عامِ ١٤٤١ هـ؟ ب) وفي عامِ ١٤٤٣ هـ؟ (اكتبْ عددَ الطلابِ)', [['عام ١٤٤١ هـ (س = ٥)', 3300], ['عام ١٤٤٣ هـ (س = ٧)', 6000]], { p: 26, sol: ['س = ٥: ن = ٢٥ + ٧٫٥ + ٠٫٥ = ٣٣ مئة = ٣٣٠٠ طالب', 'س = ٧: ن = ٤٩ + ١٠٫٥ + ٠٫٥ = ٦٠ مئة = ٦٠٠٠ طالب'] })]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 26, [
      PK('١٦ (مثال ١)', '', { kind: 0, html: PQ('{5ص^3;س^2}+4س'), note: 'ص³/س² تتضمّنُ قسمةً على متغيّر' }), PK('١٧', '21'), PK('١٨', 'ج^4-2ج^2+1'), PK('١٩', '', { kind: 0, html: 'د + ٣د<sup>−جـ</sup>', note: 'الأسُّ −جـ متغيّرٌ سالب' }), PK('٢٠', 'أ-أ^2'), PK('٢١', '5ن^3+ن ك^3'),
      DEG('٢٢ (مثال ٢)', '13-4أ ب+5أ^3 ب'), DEG('٢٣', '3س-8'), DEG('٢٤', '-4'), DEG('٢٥', '17ج^2 ه'), DEG('٢٦', '10+2ج^4 د-6د^2 ج'), DEG('٢٧', '2ع^2 ص^2-7+5ص^3 ن^4'),
      STD('٢٨ (مثال ٣)', '5س^2-2+3س', 'س'), STD('٢٩', '8ص+7ص^3', 'ص'), STD('٣٠', '4-3ج-5ج^2', 'ج'), STD('٣١', '-4د^4+1-د^2', 'د'), STD('٣٢', '{1;2}س-3س^4+7', 'س'), STD('٣٣', '-9ب^2+10ب-ب^6', 'ب'),
      fld('٣٤ (مثال ٤، ألعابٌ نارية)', 'أُطلقَ صاروخُ ألعابٍ ناريّةٍ من ارتفاعِ ١ م من الأرضِ وبسرعةِ ١٥٠ م/ث، ويمكنُ تمثيلُ ارتفاعِ الصاروخِ ع بعدَ ن ثانيةٍ بالمعادلةِ ع = −٥ن² + ١٥٠ن + ١. أ) ما الارتفاعُ الذي يصلُه الصاروخُ بعدَ ٣ ثوانٍ؟ ب) وما الارتفاعُ بعدَ ٥ ثوانٍ؟ (بالأمتار)', [['بعد ٣ ثوانٍ', 406], ['بعد ٥ ثوانٍ', 626]], { p: 27, sol: ['ن = ٣: ع = −٥(٩) + ١٥٠(٣) + ١ = −٤٥ + ٤٥٠ + ١ = ٤٠٦ م', 'ن = ٥: ع = −٥(٢٥) + ١٥٠(٥) + ١ = −١٢٥ + ٧٥٠ + ١ = ٦٢٦ م'] }),
      fnq('٣٥ (مشروع)', 'يصمّمُ طارقٌ جسمَ صاروخٍ يكونُ جزؤه العلويُّ على شكلِ مخروطٍ نصفُ قطرِ قاعدتِه نق وارتفاعُه ع١، وجسمُه على شكلِ أسطوانةٍ نصفُ قطرِها نق وارتفاعُها ع٢. حجمُ المخروطِ = ⅓ ط × نق² × ع١ ، وحجمُ الأسطوانةِ = ط × نق² × ع٢. ب) إذا كان ارتفاعُ جسمِ الصاروخِ ٨ سم، وارتفاعُ الجزءِ العلويِّ منه ٦ سم، ونصفُ قطرِ القاعدةِ ٣ سم، فما حجمُ الصاروخِ؟ (اكتبْه بدلالةِ ط أو عددًا تقريبيًّا ط = ٣٫١٤)', raw => { const s = normIn(raw); if (!s) return { empty: true }; let v; try { const p = parse(s.replace(/π/g, 'ط')); const k = [...p.keys()]; if (k.length === 1 && k[0] === 'ط:1') v = 36 * 0 + (p.get(k[0]).n / p.get(k[0]).d) * Math.PI; else if (k.length === 1 && k[0] === '') v = p.get('').n / p.get('').d; else return { empty: true, msg: 'اكتبْ مثل ٣٦ط أو ١١٣' }; } catch (e) { return { empty: true, msg: 'اكتبْ مثل ٣٦ط أو ١١٣' }; } return { ok: Math.abs(v - 36 * Math.PI) < 0.8 || Math.abs(v - 36 * 3.14) < 0.1 }; }, '٣٦ط ≈ ١١٣٫١ سم³', { p: 27, kp: 'expr', sol: ['أ) الحجمُ = ⅓ ط نق² ع١ + ط نق² ع٢', 'ب) المخروط: ⅓ ط × ٩ × ٦ = ١٨ط ؛ الأسطوانةُ (ارتفاعُها ٨ − ٦ = ٢): ط × ٩ × ٢ = ١٨ط ؛ المجموع = ٣٦ط ≈ ١١٣٫١ سم³'] })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 27, [
      open('٣٦ (تحدٍّ)', 'إذا كان س عددًا صحيحًا، فاكتبْ كثيرةَ حدودٍ تمثّلُ العددَ الصحيحَ الفرديَّ، وفسِّرْ ذلك.', 'كثيرةُ الحدود ٢س + ١ (أو ٢س − ١)؛ لأنّ ٢س عددٌ زوجيٌّ لأيِّ عددٍ صحيحٍ س، وإضافةُ ١ إلى الزوجيِّ تعطي عددًا فرديًّا.', { p: 27 }),
      mcq('٣٧ (تبرير)', 'ما صحّةُ العبارةِ: «يمكنُ أن تكونَ درجةُ ثنائيّةِ الحدِّ صفرًا»؟', ['صحيحةٌ دائمًا', 'صحيحةٌ أحيانًا', 'غيرُ صحيحةٍ أبدًا'], 2, { p: 27, sol: ['لو كانتْ درجةُ ثنائيّةِ الحدِّ صفرًا لكان الحدّان ثابتين، وجمعُ ثابتين يعطي ثابتًا واحدًا فتصبحُ وحيدةَ حدّ؛ لذا لا يمكنُ ذلك أبدًا'] }),
      open('٣٨ (مسألة مفتوحة)', 'اكتبْ مثالًا على ثلاثيّةِ حدودٍ تكعيبيّة.', 'مثال: ' + PQ('س^3+2س+1') + ' أو ' + PQ('4ص^3-ص^2+5') + ' (درجتُها ٣ وعددُ حدودِها ٣).', { p: 27 }),
      open('٣٩ (اكتب)', 'فسِّرْ كيف تكتبُ كثيرةَ حدودٍ على الصورةِ القياسيّة، وكيف تحدّدُ المعاملَ الرئيسَ فيها؟', 'أوجدُ درجةَ كلِّ حدٍّ ثم أرتّبُ الحدودَ تنازليًّا بحسبِ الدرجة؛ فيكونُ معاملُ أوّلِ حدٍّ (أعلى درجة) هو المعاملَ الرئيس.', { p: 27 })]],
    ['📝 تدريبٌ على اختبار', 28, [
      num('٤٠ (إجابة قصيرة)', 'إذا كان لديكَ بطاقةُ تخفيضٍ بقيمةِ ٨ ريالاتٍ من أحدِ المتاجر، واشتريتَ أرزًا بـ ٥٩٫٩٥ ريالًا، وعلبةَ جبنٍ بـ ١٥٫٩٥ ريالًا، فكم تدفعُ مقابلَ ذلك؟ (بالريال)', 67.9, { p: 28, unit: 'ريال', sol: ['٥٩٫٩٥ + ١٥٫٩٥ − ٨ = ٧٥٫٩ − ٨ = ٦٧٫٩ ريالًا'] }),
      mcq('٤١', 'ما قيمةُ ص التي تحقّقُ نظامَ المعادلاتِ أدناه؟ ٢س + ص = ١٩ ، ٤س − ٦ص = −٢', ['٥', '٨', '٧', '١٠'], 0, { p: 28, sol: ['من الأولى ص = ١٩ − ٢س ← ٤س − ٦(١٩ − ٢س) = −٢ ← ١٦س = ١١٢ ← س = ٧ ، ص = ٥'] })]],
    ['📚 مراجعةٌ تراكميّة (الدرس ٦-٢): بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا', 28, [
      SX('٤٢', 'أ^0(أ^4)(أ^-8)', { p: 28 }), SX('٤٣', '{(4م^-3 ج^6)^0;م ج}', { p: 28 }), SX('٤٤', '{(3ن^2 ج^6)^0;(18ن^6 ج^2)^0}', { p: 28 }), SX('٤٥', '{(ن ك^-1)^3;(ن^4 ك^8)^-1}', { p: 28 }),
      LNX('٤٦ (مهارة سابقة)', 'اكتبْ معادلةَ المستقيمِ المارِّ بالنقطةِ (١ ، ٣) والعموديِّ على المستقيمِ ص = س (بصيغةِ الميلِ والمقطع).', '-س+4', 'ص = −س + ٤', { p: 28 })]],
    ['➡️ استعدّ للدرسِ اللاحق (بسِّطْ إن أمكن، وإلّا فاكتبْ «في أبسط شكل»)', 28, [
      SX('٤٧', '7ب^2+14ب-10ب', { p: 28, free: true }), SX('٤٨', '5ت+12ت^2-8ت', { p: 28, free: true }), SX('٤٩', '3ص^4+2ص^4+2ص^5', { p: 28, free: true }),
      fnq('٥٠', `بسِّطْ إن أمكن، وإلّا فاكتبْ «في أبسط شكل»: ${PQ('7ه^5-7س^5+8ك^5')}`, raw => { const s = toW(String(raw)).replace(/\s/g, ''); if (!s) return { empty: true }; return { ok: /أبسط|ابسط|بسط/.test(s) }; }, 'في أبسط شكل', { p: 28, kp: 'num', sol: ['لا توجدُ حدودٌ متشابهة، فالعبارةُ في أبسطِ شكل'] }),
      SX('٥١', 'ن+{ن;3}+{2ن;3}', { p: 28, free: true }), SX('٥٢', '2ل+{ل;2}+ل^2', { p: 28, free: true })]]] };

/* ═════════ معمل الجبر ٦-٤: جمع كثيراتِ الحدودِ وطرحُها (ص ٢٩–٣٠) ═════════ */
units.x6a = { kind: 'lab', title: 'معمل الجبر: جمع كثيرات الحدود وطرحها', idea: 'أستعملُ بطاقاتِ الجبرِ لجمعِ كثيراتِ الحدودِ وطرحِها.',
  vocab: [['بطاقات الجبر', 'بطاقةٌ مربّعةٌ كبيرةٌ تمثّلُ س²، ومستطيلةٌ تمثّلُ س، وصغيرةٌ تمثّلُ ١؛ ولونٌ مختلفٌ للسالب.'], ['الزوج الصفري', 'بطاقةٌ موجبةٌ وأخرى سالبةٌ من النوعِ نفسِه؛ مجموعُهما صفر.']],
  intro: [{ h: 'بطاقاتُ الجبر', p: 29, html: '<p>يمكنُ استعمالُ <b>بطاقاتِ الجبر</b> لتمثيلِ كثيراتِ الحدودِ. الحدودُ المتشابهةُ هي البطاقاتُ المتماثلةُ في الشكل. وإذا اجتمعتْ بطاقةٌ موجبةٌ وأخرى سالبةٌ من النوعِ نفسِه شكّلتا <b>زوجًا صفريًّا</b> ويمكنُ حذفُهما لأنّ مجموعَهما صفر. ولطرحِ كثيرةِ حدودٍ نجمعُ معكوسَها الجمعيّ (نقلبُ كلَّ بطاقةٍ إلى لونِها المعاكس).</p>' },
    { h: '🧩 جرّبْ بطاقاتِ الجبر (إثراء)', tool: el => tilesTool(el) }],
  examples: [
    EX('نشاط ١: الجمع', 29, `أوجدْ ${PQ('(2س^2-3س+5)+(س^2+6س-4)')}.`, [['مثّلْ', 'مثّلْ كلَّ كثيرةِ حدودٍ ببطاقاتٍ'], ['اجمعْ', 'اجمعِ البطاقاتِ المتماثلةَ واحذفِ الأزواجَ الصفريّة'], ['الناتج', PQ('3س^2+3س+1')]]),
    SX('نشاط ١ (تحقّق)', '(2س^2-3س+5)+(س^2+6س-4)', { p: 29 }),
    EX('نشاط ٢: الطرح', 29, `أوجدْ ${PQ('(4س+5)-(-3س+1)')}.`, [['مثّلْ', 'مثّلْ ٤س + ٥ ببطاقات'], ['اطرحْ', 'لا توجدُ بطاقاتُ −٣س ١ كافية، فأضفْ أزواجًا صفريّةً ثم أزلِ البطاقاتِ المطلوبَ طرحُها'], ['الناتج', PQ('7س+4')]]),
    SX('نشاط ٢ (تحقّق)', '(4س+5)-(-3س+1)', { p: 29 }),
    EX('نشاط ٣: الطرحُ بجمعِ المعكوس', 30, 'لطرحِ كثيرةِ حدودٍ أضفْ معكوسَها الجمعيّ: اقلبْ كلَّ بطاقةٍ إلى لونِها المعاكس ثم اجمعْ.', [['مثال', PQ('(4س+5)-(-3س+1)=(4س+5)+(3س-1)=7س+4')]])],
  ex: [['تمثيلٌ وتحليل', 30, [
    SX('١', '(س^2+5س-2)+(3س^2-2س+6)', { p: 30 }), SX('٢', '(2س^2+8س+1)-(س^2-4س-2)', { p: 30 }), SX('٣', '(-4س^2+س)-(س^2+5س)', { p: 30 }),
    SX('٤ (كتابة)', '(4س^2-س+3)-(2س+1)', { p: 30, sol: ['بجمعِ المعكوسِ الجمعيّ: (٤س² − س + ٣) + (−٢س − ١) = ٤س² − ٣س + ٢؛ وبالأزواجِ الصفريّةِ نحصلُ على الناتجِ نفسِه'] })]]] };

/* ═════════ أداةُ الجمع والطرح بالطريقتين الأفقيّةِ والرأسيّة (إثراء) ═════════ */
function addSubTool(el, a0 = '2س^2+5س-7', b0 = '3-4س^2+6س', op0 = '+') {
  el.innerHTML = `<div class="row c"><input class="ans ia" dir="rtl" value="${a0}" style="width:180px" aria-label="الكثيرة الأولى"><select class="op" aria-label="العملية"><option value="+">+</option><option value="-">−</option></select><input class="ans ib" dir="rtl" value="${b0}" style="width:180px" aria-label="الكثيرة الثانية"></div><div class="card out" style="line-height:2.1"></div>`;
  $('.op', el).value = op0;
  const draw = () => { const o = $('.out', el), sa = $('.ia', el).value, sb = $('.ib', el).value, op = $('.op', el).value; let A, B; try { A = parse(sa); B = parse(sb); if (!sa.trim() || !sb.trim()) throw 0; } catch (e) { o.textContent = 'اكتبْ كثيرتَيْ حدود مثل ٢س^٢+٥س−٧ (استعملْ ^ للأس).'; return; }
    const NB = pmul(B, parse('-1')), R = padd(A, op === '+' ? B : NB); const vs = [...new Set([...A.keys(), ...B.keys()].flatMap(k => Object.keys(mobj(k))))]; const v = vs[0] || 'س';
    let h = `<div><b>الطريقةُ الأفقيّة:</b></div>`;
    if (op === '-') h += `<div>النظيرُ الجمعيُّ للثانية (اضربْ كلَّ حدٍّ في −١): ${PQ(pstr(NB, v))}</div>`;
    h += `<div>${PQ('(' + pstr(A, v) + ')+(' + pstr(op === '+' ? B : NB, v) + ')')} = <b>${PQ(pstr(R, v))}</b></div>`;
    if (vs.length <= 1) { const ds = [...new Set([...A.keys(), ...B.keys()].map(k => mdeg(k)))].sort((x, y) => y - x); const cf = (P, d) => { const k = [...P.keys()].find(k => mdeg(k) === d); return k === undefined ? 0 : P.get(k).n / P.get(k).d; }; const B2 = op === '+' ? B : NB;
      const cell = (c, d) => c === 0 ? '' : PQ((c < 0 ? '-' : '') + (Math.abs(c) === 1 && d ? '' : Math.abs(c)) + (d ? v + (d > 1 ? '^' + d : '') : ''));
      const row = (P, nm) => `<tr><td>${nm}</td>${ds.map(d => `<td>${cell(cf(P, d), d)}</td>`).join('')}</tr>`;
      h += `<div style="margin-top:8px"><b>الطريقةُ الرأسيّة:</b></div><table class="tb" style="margin:auto;text-align:center;min-width:60%"><tbody>${row(A, '')}${row(B2, op === '+' ? '(+)' : '(+) نظير')}${`<tr style="border-top:2px solid #333"><td></td>${ds.map(d => `<td><b>${cell(cf(R, d), d)}</b></td>`).join('')}</tr>`}</tbody></table>`; }
    o.innerHTML = h; };
  ['.ia', '.ib'].forEach(s => $(s, el).oninput = draw); $('.op', el).onchange = draw; draw();
}
const rpoly = (v, ds, lo = -9, hi = 9) => ds.map(d => { const c = nz(lo, hi); return (c === 1 && d ? '' : c === -1 && d ? '-' : c) + (d ? v + (d > 1 ? '^' + d : '') : ''); }).join('+').replace(/\+-/g, '-');
G.padd = () => { const v = pick(['س', 'ص', 'ن', 'ك']); const a = rpoly(v, shuf([0, 1, 2, 3]).slice(0, 3).sort((x, y) => y - x)), b = rpoly(v, shuf([0, 1, 2, 3]).slice(0, 3)); const op = pick(['+', '-']); const q = `(${a})${op}(${b})`; if (S(q) === '0') return G.padd(); return SX('', q, { pre: 'أوجدْ ناتجَ', skill: 'padd' }); };
GN.padd = 'جمعُ كثيراتِ الحدودِ وطرحُها';

/* ═════════ ٦-٤ جمع كثيرات الحدود وطرحها (ص ٣١–٣٥) ═════════ */
units['6-4'] = { kind: 'lesson', title: 'جمع كثيرات الحدود وطرحها', gens: ['padd'], idea: 'أجمعُ كثيراتِ الحدودِ وأطرحُها بالطريقتين الأفقيّةِ والرأسيّة.',
  vocab: [['النظير الجمعي', 'نظيرُ كثيرةِ الحدودِ الجمعيُّ (معكوسُها) هو كثيرةُ الحدودِ الناتجةُ عن كتابةِ معكوسِ كلِّ حدٍّ فيها (ضربُ كلِّ حدٍّ في −١).']],
  intro: [{ h: 'لماذا؟ (حجاجُ الداخلِ والخارج)', p: 31, html: '<p>يمكنُ تمثيلُ العددِ التقريبيِّ لحجاجِ الداخلِ (ع١) وحجاجِ الخارجِ (ع٢) بمئاتِ الألوفِ من عام ١٤٤٤ هـ إلى ١٤٤٧ هـ بمعادلتين كثيرتَيْ حدودٍ في س (س عددُ السنواتِ منذ عام ١٤٤٤ هـ)؛ وإجماليُّ عددِ الحجاجِ تقريبًا يمثّلُه المجموعُ ع١ + ع٢. (المعادلتان في الكتابِ ص ٣١.)</p>' },
    { h: 'جمعُ كثيراتِ الحدود', p: 31, html: '<p><b>جمعُ كثيراتِ الحدود:</b> يتمُّ جمعُ كثيرتَيْ حدودٍ بجمعِ الحدودِ المتشابهة، ويمكنُ جمعُ كثيرتَيْ حدودٍ باستعمالِ <b>الطريقةِ الأفقيّةِ</b> أو <b>الرأسيّة</b>.</p>' },
    { h: 'طرحُ كثيراتِ الحدود', p: 32, html: '<p><b>طرحُ كثيراتِ الحدود:</b> تذكّرْ أنّه يمكنُ طرحُ عددٍ صحيحٍ بإضافةِ معكوسِه أو نظيرِه الجمعيّ. وبالمثلِ يمكنُ طرحُ كثيرةِ حدودٍ بإضافةِ نظيرِها الجمعيّ. ولإيجادِ النظيرِ الجمعيِّ لكثيرةِ حدودٍ اكتبْ معكوسَ كلِّ حدٍّ من حدودِها: ' + PQ('-(3س^2-2س+6)=-3س^2+2س-6') + '</p><p><b>إرشاداتٌ للدراسة:</b> عند إيجادِ النظيرِ الجمعيِّ (أو المعكوسِ) لكثيرةِ حدودٍ اضربْ كلَّ حدٍّ فيها في العددِ −١. وفي الطريقةِ الرأسيّةِ تُرتَّبُ الحدودُ المتشابهةُ عموديًّا بعضُها فوقَ بعضٍ، وقد تحتاجُ كتابةَ الحدِّ ٠ص² مثلًا للمساعدةِ على الترتيب.</p>' },
    { h: '🔍 جرّبْ: الطريقتان الأفقيّةُ والرأسيّة (إثراء)', tool: el => addSubTool(el) }],
  examples: [
    EX('مثال ١ (أ)', 31, `أوجدْ ناتجَ ${PQ('(2س^2+5س-7)+(3-4س^2+6س)')}.`, [['الطريقةُ الأفقيّة', 'جمعُ الحدودِ المتشابهةِ: [٢س² + (−٤س²)] + [٥س + ٦س] + [−٧ + ٣]'], ['اجمعْ', PQ('=-2س^2+11س-4')], ['الطريقةُ الرأسيّة', 'رتِّبِ الحدودَ المتشابهةَ عموديًّا واجمعْ ← ' + PQ('-2س^2+11س-4')]]),
    EX('مثال ١ (ب)', 31, `أوجدْ ناتجَ ${PQ('(3ص+ص^3-5)+(4ص^2-4ص+2ص^3+8)')}.`, [['الأفقيّة', '[ص³ + ٢ص³] + [٤ص²] + [٣ص + (−٤ص)] + [(−٥) + ٨]'], ['اجمعْ', PQ('=3ص^3+4ص^2-ص+3')], ['الرأسيّة', 'أضفِ الحدَّ ٠ص² للمساعدةِ على ترتيبِ الحدودِ المتشابهةِ تحتَ بعضِها ثم اجمعْ']]),
    CF(SX('١ (أ)', '(5س^2-3س+4)+(6س-3س^2-3)', { pre: 'أوجدْ ناتجَ', p: 32 })), CF(SX('١ (ب)', '(ص^4-3ص+7)+(2ص^3+2ص-2ص^4-11)', { pre: 'أوجدْ ناتجَ', p: 32 })),
    EX('مثال ٢', 32, `أوجدْ ناتجَ ${PQ('(7ك+4ك^3-8)-(3ك^2+2-9ك)')}.`, [['الأفقيّة: اطرحْ بإضافةِ النظيرِ الجمعيّ', 'النظيرُ الجمعيُّ لـ (٣ك² + ٢ − ٩ك) هو (−٣ك² − ٢ + ٩ك)'], ['اجمعْ الحدودَ المتشابهة', PQ('(7ك+4ك^3-8)+(-3ك^2-2+9ك)=4ك^3-3ك^2+16ك-10')], ['الرأسيّة', 'رتّبِ الحدودَ المتشابهةَ عموديًّا واطرحْ بإضافةِ النظيرِ الجمعيّ ← ' + PQ('4ك^3-3ك^2+16ك-10')]]),
    CF(SX('٢ (أ)', '(4س^3-3س^2+6س-4)-(-2س^3+س^2-2)', { pre: 'أوجدْ ناتجَ', p: 32 })), CF(SX('٢ (ب)', '(8ص-10+5ص^2)-(7-ص^3+12ص)', { pre: 'أوجدْ ناتجَ', p: 32 })),
    EX('مثال ٣ (متجر إلكترونيات)', 33, 'تمثّلُ المعادلتان أدناه عددَ الهواتفِ المحمولةِ هـ وعددَ آلاتِ التصويرِ الرقميّةِ ك التي بيعتْ في ش شهرٍ لمتجرِ بيعِ إلكترونيات: هـ = ٧ش + ١٣٧ ، ك = ٤ش + ٧٨. أ) اكتبْ معادلةً تمثّلُ المبيعاتِ الكليّةَ (ن) من الهواتفِ وآلاتِ التصوير شهريًّا. ب) استعملِ المعادلةَ للتنبّؤِ بعددِ الهواتفِ المحمولةِ وآلاتِ التصويرِ الرقميّةِ التي ستُباعُ في ١٠ أشهر.', [['أ) اجمعْ كثيرتَيْ الحدودِ هـ ، ك', 'المبيعاتُ الكليّةُ = مبيعاتُ الهواتفِ + مبيعاتُ آلاتِ التصوير ← ن = (٧ش + ١٣٧) + (٤ش + ٧٨) = ١١ش + ٢١٥'], ['ب) عوّضْ عن ش بـ ١٠', 'ن = ١١(١٠) + ٢١٥ = ١١٠ + ٢١٥ = ٣٢٥'], ['الناتج', 'سيُباعُ ٣٢٥ هاتفًا محمولًا وآلةَ تصويرٍ رقميّةٍ في ١٠ أشهر']]),
    CF(fld('٣', 'استعملِ المعلوماتِ السابقةَ لكتابةِ معادلةٍ تمثّلُ الفرقَ (ف) بين مبيعاتِ الهواتفِ المحمولةِ وآلاتِ التصويرِ شهريًّا، ثم استعملِ المعادلةَ للتنبّؤِ بالفرقِ في المبيعاتِ الشهريّةِ في ٢٤ شهرًا.', [['ف =', null, 'fn', { fn: judgeP('3ش+59', {}), show: PQ('3ش+59'), kp: 'expr', w: '200px' }], ['الفرقُ بعد ٢٤ شهرًا', 131]], { p: 33, sol: ['ف = هـ − ك = (٧ش + ١٣٧) − (٤ش + ٧٨) = ٣ش + ٥٩', 'ش = ٢٤: ف = ٣(٢٤) + ٥٩ = ٧٢ + ٥٩ = ١٣١'] }))],
  ex: [
    ['✅ تأكّد', 33, [
      SX('١ (مثال ١)', '(6س^3-4)+(-2س^3+9)', { pre: 'أوجدْ ناتجَ' }), SX('٢', '(ج^3-2ج^2+5ج+6)-(ج^2+2ج)', { pre: 'أوجدْ ناتجَ' }), SX('٣', '(8ص-4ص^2)+(3ص-9ص^2)', { pre: 'أوجدْ ناتجَ' }), SX('٤', '(-4ع^3-2ع+8)-(4ع^3+3ع^2-5)', { pre: 'أوجدْ ناتجَ' }),
      SX('٥', '(-3د^2-8+2د)+(4د-12+د^2)', { pre: 'أوجدْ ناتجَ' }), SX('٦', '(3ن^3-5ن+ن^2)-(-8ن^2+3ن^3)', { pre: 'أوجدْ ناتجَ' }),
      fld('٧ (مثال ٣، إجازة)', 'يتوزَّعُ العددُ الكليُّ للطلابِ (ك) الذين يسافرون خلالَ الإجازةِ إلى مجموعتين: مجموعةٌ تسافرُ إلى المنطقةِ (ف) بالطائرة، والأخرى تسافرُ إلى المنطقةِ (د) بالسيّارة. ويمكنُ تمثيلُ العددِ الكليِّ بالآلافِ للطلابِ (ك) الذين سافروا خلالَ الإجازة، وعددِ الطلابِ (ع) الذين سافروا للمنطقةِ (ف) بالمعادلتين: ك = ١٤ن + ٢١ ، ع = ٨ن + ٧ ، حيثُ (ن) عددُ السنواتِ منذ عام ١٤٣٣ هـ. أ) اكتبِ المعادلةَ التي تمثّلُ عددَ الطلابِ (ل) الذين توجَّهوا إلى المنطقةِ د في هذه الفترة. ب) كم طالبًا يُتوقَّعُ أن يتوجَّهوا إلى المنطقةِ د في عام ١٤٥٠ هـ؟ جـ) كم طالبًا يُتوقَّعُ أن يسافروا في عام ١٤٥٣ هـ؟ (بالآلاف)', [['أ) ل =', null, 'fn', { fn: judgeP('6ن+14', {}), show: PQ('6ن+14'), kp: 'expr', w: '200px' }], ['ب) عامُ ١٤٥٠ هـ', 116], ['جـ) عامُ ١٤٥٣ هـ (الكليّ)', 301]], { p: 33, sol: ['ل = ك − ع = (١٤ن + ٢١) − (٨ن + ٧) = ٦ن + ١٤', 'ن = ١٧: ل = ٦(١٧) + ١٤ = ١١٦ ألفًا', 'ن = ٢٠: ك = ١٤(٢٠) + ٢١ = ٣٠١ ألفًا'] })]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 34, [
      SX('٨ (مثال ١)', '(ص+5)+(2ص+4ص^2-2)', { pre: 'أوجدْ ناتجَ' }), SX('٩ (مثال ٢)', '(3ج^3-ج+11)-(ج^2+2ج+8)', { pre: 'أوجدْ ناتجَ' }), SX('١٠', '(ع^2+ع)+(ع^2-11)', { pre: 'أوجدْ ناتجَ' }), SX('١١', '(2س-2ص+1)-(3ص+4س)', { pre: 'أوجدْ ناتجَ' }),
      SX('١٢', '(4أ-5ب^2+3)+(6-2أ+3ب^2)', { pre: 'أوجدْ ناتجَ' }), SX('١٣', '(س^2 ص-3س^2+ص)+(3ص-2س^2 ص)', { pre: 'أوجدْ ناتجَ' }), SX('١٤', '(6أ ب^2+2أ ب)+(3أ^2 ب-4أ ب+أ ب^2)', { pre: 'أوجدْ ناتجَ' }),
      SX('١٥', '(جـ د^2+2جـ د-4)+(-6+4جـ د-2جـ د^2)', { pre: 'أوجدْ ناتجَ' }), SX('١٦', '(3ن^3+3ن-10)-(4ن^2-5ن)+(4ن^3-3ن^2-9ن+4)', { pre: 'أوجدْ ناتجَ' }),
      fld('١٧ (مثال ٣، مبيعات)', 'يُقدَّرُ متجرُ بيعِ إلكترونياتٍ أنّ تكلفةَ س وحدةٍ من أجهزةِ التلفاز LCD بالريالِ تُعطى بالعبارةِ ١٥٠٠ + ٢١٢٨س − ١٫٤٢س²، وأنّ الربحَ من بيعِ س تلفازًا هو ٧٥س، حيثُ س بين صفرٍ وَ ٨٠٠. أ) اكتبْ كثيرةَ حدودٍ تمثّلُ سعرَ بيعِ س وحدة. ب) ما سعرُ بيعِ ٧٥٠ تلفازًا؟ (بالريال)', [['أ) سعرُ بيعِ س وحدة', null, 'fn', { fn: judgeP('-1.42س^2+2203س+1500', { desc: 'س' }), show: PQ('-1.42س^2+2203س+1500'), kp: 'expr', w: '260px' }], ['ب) سعرُ بيعِ ٧٥٠ تلفازًا', 855000]], { p: 34, sol: ['سعرُ البيعِ = التكلفةُ + الربحُ = (١٥٠٠ + ٢١٢٨س − ١٫٤٢س²) + ٧٥س = −١٫٤٢س² + ٢٢٠٣س + ١٥٠٠', 'س = ٧٥٠: −١٫٤٢(٥٦٢٥٠٠) + ٢٢٠٣(٧٥٠) + ١٥٠٠ = ٨٥٥٠٠٠ ريال'] }),
      XA('١٨ (هندسة)', 'اكتبْ كثيرةَ حدودٍ تمثّلُ محيطَ شبهِ المنحرفِ الذي أضلاعُه: ٢س + ١ (العلوي) ، ٢س + ½ (الأيمن) ، ٥س + ¼ (السفلي) ، ٣س − ½ (الأيسر).', '12س+{5;4}', { p: 34, sol: ['المحيطُ = (٢س + ١) + (٢س + ½) + (٥س + ¼) + (٣س − ½) = ١٢س + ١٫٢٥ = ١٢س + ٥/٤'] }),
      XA('١٩ (هندسة)', 'تمثّلُ العبارةُ ٣س² − ٧س + ٢ محيطَ المثلثِ الذي ضلعاه: س² − س − 4 ، ٢س² − ١٠س + ٦ . اكتبْ كثيرةَ حدودٍ تمثّلُ قياسَ الضلعِ الثالث.', '4س', { p: 34, sol: ['الضلعُ الثالثُ = (٣س² − ٧س + ٢) − (س² − س − ٤) − (٢س² − ١٠س + ٦) = ٤س'] })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 34, [
      mcq('٢٠ (اكتشفِ الخطأ)', 'يجدُ كلٌّ من ثامرٍ وسلطانَ ناتجَ: (٢س² − س) − (٣س + ٣س² − ٢). فأيُّهما كانتْ إجابتُه صحيحة؟ (ثامر: = (٢س² − س) + (−٣س + ٣س² − ٢) = ٥س² − ٤س − ٢ ، سلطان: = (٢س² − س) + (−٣س − ٣س² + ٢) = −س² − ٤س + ٢)', ['ثامر', 'سلطان'], 1, { p: 34, sol: ['ناتجُ سلطان صحيح: النظيرُ الجمعيُّ لـ (٣س + ٣س² − ٢) هو (−٣س − ٣س² + ٢)؛ أمّا ثامرٌ فلم يغيّرْ إشارةَ ٣س² و−٢ عند الطرح'] }),
      open('٢١ (مسألة مفتوحة)', 'اكتبْ كثيرتَيْ حدودٍ الفرقُ بينهما ٢س³ − ٧س + ٨.', 'مثال: (٣س³ + ٥) − (س³ + ٧س − ٣) = ٢س³ − ٧س + ٨ (توجدُ إجاباتٌ كثيرةٌ صحيحة).', { p: 34 }),
      open('٢٢ (تبرير)', 'أوجدْ مثالًا مضادًّا للعبارةِ الآتية: «طرحُ كثيراتِ الحدودِ عمليّةٌ إبداليّة».', 'مثال: (س + ٣) − (س + ١) = ٢ بينما (س + ١) − (س + ٣) = −٢؛ فالناتجان مختلفان، إذن الطرحُ ليس إبداليًّا.', { p: 34 }),
      open('٢٣ (اكتب)', 'صفْ كيف تجمعُ كثيرتَيْ حدودٍ وتطرحُهما باستعمالِ الطريقتين الرأسيّةِ والأفقيّة، وأيُّ الطريقتين هي الأسهلُ في نظرِك؟ ولماذا؟', 'في الأفقيّةِ نجمعُ الحدودَ المتشابهةَ في سطرٍ واحد، وفي الرأسيّةِ نرتّبُ الحدودَ المتشابهةَ عموديًّا ثم نجمع. وللطرحِ نضيفُ النظيرَ الجمعيَّ للكثيرةِ الثانية. (الإجابةُ عن الأسهلِ تعتمدُ على رأيِ الطالب).', { p: 34 })]],
    ['📝 تدريبٌ على اختبار', 35, [
      mcq('٢٤', 'يمكنُ التعبيرُ عن ثلاثةِ أعدادٍ صحيحةٍ متتاليةٍ بالرموز: س ، س + ١ ، س + ٢. ما مجموعُ هذه الأعدادِ الثلاثة؟', ['س(س + ١)(س + ٢)', 'س³ + ٣', '٣س + ٣', 'س + ٣'], 2, { p: 35, sol: ['س + (س + ١) + (س + ٢) = ٣س + ٣'] }),
      XA('٢٥ (إجابة قصيرة)', 'ما محيطُ مربعٍ طولُ ضلعِه (٢س + ٣) وحدة؟', '8س+12', { p: 35, sol: ['المحيطُ = ٤ × (٢س + ٣) = ٨س + ١٢'] })]],
    ['📚 مراجعةٌ تراكميّة: أوجدْ درجةَ كلِّ كثيرةِ حدودٍ فيما يأتي (الدرس ٦-٣)', 35, [
      DEG('٢٦', '25'), DEG('٢٧', 'ن^3+6و'), DEG('٢٨', '2+3أ ب^3-أ^2 ب+4أ^6'), DEG('٢٩', '6-ك^4+ك^2 ع^3+6ك^3')]],
    ['📚 مراجعةٌ تراكميّة: بسِّطْ كلَّ عبارةٍ فيما يأتي (الدرس ٦-١)', 35, [
      SX('٣٠', 'ن^3(ن^2)(-2ن^3)', { pre: 'بسِّطْ' }), SX('٣١', '(-8و^4 ع^5)(5و ع^4)', { pre: 'بسِّطْ' }), SX('٣٢', '(6س ص)^2(2س^2 ص^2 ع^2)^3', { pre: 'بسِّطْ' })]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة): بسِّطْ كلًّا ممّا يأتي', 35, [
      SX('٣٣', 'ل(ل^5)(ل^7)'), SX('٣٤', 'ن^3(ن^2)(-2ن^3)'), SX('٣٥', '(5ت^5 ف^2)(10ت^3 ف^4)'), SX('٣٦', '(-8و^4 هـ^5)(5و هـ^4)'),
      VQ('٣٧', '(3^2)^3'), VQ('٣٨', '(2^3)^2'), SX('٣٩', '(2م^4 ك^3)^2(-3م ك^2)^3'), SX('٤٠', '(6ص ع)^2(2ص^2 ع^2 ز^2)^3')]]] };

/* ═════════ اختبار منتصف الفصل (ص ٣٦) ═════════ */
units.t6m = { kind: 'test', title: 'اختبار منتصف الفصل', idea: 'الدروسُ من ٦-١ إلى ٦-٤.',
  ex: [['📝 اختبارُ منتصفِ الفصل', 36, [
    SX('١ (الدرس ٦-١)', '(س^3)(4س^5)', { pre: 'بسِّطْ' }), SX('٢', '(م^2 ب^5)^3', { pre: 'بسِّطْ' }), SX('٣', '[(2س ص^3)^2]^3', { pre: 'بسِّطْ' }), SX('٤', '(6أ^3 جـ^4)(-3أ^2 ب^3 جـ)', { pre: 'بسِّطْ' }),
    mcq('٥ (اختيار من متعدد)', 'عبِّرْ عن حجمِ المجسّمِ أدناه (متوازي مستطيلاتٍ أبعادُه س² ، ٤س⁴ ، ٢س³) في صورةِ وحيدةِ حدّ:', ['٦س⁹', '٨س⁹', '٨س²⁴', '٧س²⁴'], 1, { p: 36, sol: ['الحجمُ = س² × ٤س⁴ × ٢س³ = ٨س⁹'] }),
    SX('٦ (الدرس ٦-٢)', '({2أ^4 ب^3;جـ^6})^3', { pre: 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا' }),
    SX('٧', '{2س ص^0;6س}', { pre: 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا' }), SX('٨', '{م^7 ن^4 ب;م^3 ن^3 ب}', { pre: 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا' }), SX('٩', '{ب^4 هـ^-2;ر^-5}', { pre: 'بسِّطْ مفترضًا أنّ المقامَ لا يساوي صفرًا' }),
    VQ('١٠ (علم الفلك)', '10^10', { text: 'يُقدِّرُ علماءُ الفلكِ رتبةَ عددِ النجومِ في الكونِ بـ ١٠²¹ ، ورتبةَ عددِ النجومِ في درب التبانةِ بحوالي ١٠٠ مليار (١٠¹¹). فكم مرّةً تساوي رتبةُ عددِ النجومِ في الكونِ رتبةَ عددِ نجومِ درب التبانة؟ (اكتبْه كقوّةٍ للعددِ ١٠ أو عددًا)', val: 1e10, show: '١٠¹⁰ (عشرةُ مليارات مرّة)', p: 36, sol: ['١٠²¹ ÷ ١٠¹¹ = ١٠¹⁰'] }),
    PK('١١ (الدرس ٦-٣)', '3ص^2-2'), PK('١٢', '4ت^5+3ت^2+ت'), PK('١٣', '', { kind: 0, html: PQ('{3س;5ص}'), note: 'المقامُ يتضمّنُ متغيّرًا' }), PK('١٤', '', { kind: 0, html: 'ب س<sup>−٣</sup>', note: 'الأسُّ −٣ سالب' }), PK('١٥', '3ب^2'), PK('١٦', '', { kind: 0, html: '٢س<sup>−٣</sup> − ٤س + ١', note: 'الأسُّ −٣ سالب' }),
    mcq('١٧ (أ) كثافةٌ سكّانيّة', 'الجدولُ يبيّنُ كثافةَ عددِ السكانِ في إحدى المدن (٠ سنةً: ١ ؛ ٣٠ سنةً: ١٫٧ ؛ ٥٠ سنةً: ٧٫٢ ؛ ٦٠ سنةً: ١١٫٤ شخص/ميل²). إذا كانتِ الدالةُ د(س) = ٠٫٠٠٥س² − ٠٫١٢٧س + ١ تمثّلُ الكثافةَ السكّانيّةَ، حيثُ س عددُ السنواتِ منذ عام ١٩٤٠م، فحدِّدْ نوعَ كثيرةِ الحدود.', KINDS, 3, { p: 36, sol: ['ثلاثةُ حدودٍ ← ثلاثيّةُ حدّ'] }),
    num('١٧ (ب)', 'حدِّدْ درجةَ كثيرةِ الحدودِ في د(س).', 2, { p: 36, sol: ['أكبرُ أسٍّ هو ٢ ← الدرجةُ ٢'] }),
    num('١٧ (جـ)', 'استعملِ الدالةَ لتوقّعِ الكثافةِ السكّانيّةِ لعامِ ٢٠٣٠م (س = ٩٠) مبيّنًا خطواتِ الحلّ. (شخص/ميل²)', 30.07, { p: 36, sol: ['د(٩٠) = ٠٫٠٠٥(٨١٠٠) − ٠٫١٢٧(٩٠) + ١ = ٤٠٫٥ − ١١٫٤٣ + ١ = ٣٠٫٠٧ شخص/ميل²'] }),
    SX('١٨ (الدرس ٦-٤)', '(8ل^2-9ل+5ل^3)+(2ل^2-ل+2ل^3)', { pre: 'أوجدْ ناتجَ' }), SX('١٩', '(5س-3س^2+7س^3)-(2س^2+3س)', { pre: 'أوجدْ ناتجَ' }), SX('٢٠', '(7هـ^4-2هـ^2)-(هـ^3+2هـ)', { pre: 'أوجدْ ناتجَ' })]]] };

/* ═════════ أدواتُ الدرس ٦-٥ ═════════ */
function distTool(el, m0 = '-3س^2', p0 = '7س^2-س+4') {
  el.innerHTML = `<div class="row c"><label>وحيدةُ الحدّ <input class="ans dm" dir="rtl" value="${m0}" style="width:110px"></label><label>كثيرةُ الحدود <input class="ans dp" dir="rtl" value="${p0}" style="width:200px"></label></div><div class="card dout" style="line-height:2.1"></div>`;
  const draw = () => { const o = $('.dout', el); let M, P; try { M = parse($('.dm', el).value); P = parse($('.dp', el).value); if (M.size !== 1) throw 0; } catch (e) { o.textContent = 'اكتبْ وحيدةَ حدٍّ (مثل -3س^2) وكثيرةَ حدودٍ (مثل 7س^2-س+4).'; return; }
    const mk = [...M.keys()][0], mc = M.get(mk); const mono = pstr(M, 'س'); const terms = [...P.keys()].map(k => { const q = new Map([[k, P.get(k)]]); return [pstr(q, 'س'), pstr(pmul(M, q), 'س')]; });
    o.innerHTML = `<div>${PQ('(' + mono + ')(' + pstr(P, 'س') + ')')}</div><div>خاصيّةُ التوزيع: ${terms.map(([t]) => PQ('(' + mono + ')(' + t + ')')).join(' + ')}</div><div>اضربْ: ${terms.map(([, r]) => PQ('(' + r + ')')).join(' + ')}</div><div>الناتجُ: <b>${PQ(pstr(pmul(M, P), 'س'))}</b></div>`; };
  ['.dm', '.dp'].forEach(s => $(s, el).oninput = draw); draw();
}
/** حلُّ معادلةٍ خطيّةٍ بعدَ توزيعِ الضرب: الجوابُ يُحسَبُ بالـ CAS */
function LEQ(tag, l, r, v0, o = {}) {
  const v = v0.replace('ـ', '');
  const D = padd(parse(l), pmul(parse(r), parse('-1'))); let a = null, b = { n: 0, d: 1 };
  for (const k of D.keys()) { const m = mobj(k), c = D.get(k); const ks = Object.keys(m); if (ks.length === 0) b = c; else if (ks.length === 1 && ks[0] === v && m[v] === 1) a = c; else throw new Error('LEQ not linear: ' + l + '=' + r + ' ' + k); }
  if (!a) throw new Error('LEQ no var');
  let n = -b.n * a.d, d = b.d * a.n; if (d < 0) { n = -n; d = -d; } const g = (x, y) => y ? g(y, x % y) : Math.abs(x); const gg = g(n, d) || 1; n /= gg; d /= gg;
  const q = d === 1 ? String(n) : `{${n};${d}}`; const val = n / d; const nm = v === 'ن' || true ? '' : '';
  const P = VQ(tag, q, { val, text: `${o.pre || 'حُلَّ المعادلةَ'}: ${PQ(l + '=' + r)}`, kp: 'frac', show: d === 1 ? AR(n < 0 ? '−' + (-n) : String(n)) : fracShow(val), sol: o.sol || [`بعدَ التوزيعِ وجمعِ الحدودِ المتشابهةِ: ${v} = ${d === 1 ? AR(n < 0 ? '−' + (-n) : n) : fracShow(val)}`], ...o }); P._leq = { l, r, v, val }; return P;
}
const dstr = (c, v, e) => (c === 1 && e ? '' : c === -1 && e ? '-' : c) + (e ? v + (e > 1 ? '^' + e : '') : '');
G.dmul = () => { const v = pick(['س', 'ص', 'ن', 'ك']); const m = dstr(nz(-6, 6), v, rr(1, 3)); const es = [2, 1, 0].slice(0, rr(2, 3)); const p = es.map(e => dstr(nz(-8, 8), v, e)).join('+').replace(/\+-/g, '-'); return SX('', `${m}(${p})`, { pre: 'أوجدْ ناتجَ الضربِ', skill: 'dmul' }); };
G.dsimp = () => { const v = pick(['س', 'ن', 'ل']); const t = () => `${dstr(nz(-5, 5), v, 0 || 1)}` ; const mk = () => `${nz(-5, 5)}${rr(0, 1) ? v : ''}(${dstr(nz(-6, 6), v, 2)}+${dstr(nz(-6, 6), v, 1)}+${nz(-9, 9)})`; const q = `${mk()}+${mk()}`.replace(/\+-/g, '-'); return SX('', q.replace(/\+-/g, '-'), { pre: 'بسِّطْ', skill: 'dsimp' }); };
G.deq = () => { const v = pick(['س', 'ن', 'ع', 'ك']); const x = nz(-6, 6); const a1 = nz(1, 4), a2 = nz(2, 5), c1 = nz(-6, 6), c2 = nz(-6, 6), b = nz(1, 3); /* a1(v+c1)+ b v = a2(v+c2) + k  with chosen solution x */ const lhs = `${a1}(${v}+${c1})+${b}${v}`; const lhsV = a1 * (x + c1) + b * x; const rhsC = lhsV - a2 * (x + c2); const rhs = `${a2}(${v}+${c2})+${rhsC}`; if (a1 + b === a2) return G.deq(); return LEQ('', lhs.replace(/\+-/g, '-'), rhs.replace(/\+-/g, '-'), v, { skill: 'deq' }); };
GN.dmul = 'ضربُ وحيدةِ حدٍّ في كثيرةِ حدود'; GN.dsimp = 'تبسيطُ عباراتٍ بالتوزيع'; GN.deq = 'معادلاتٌ تتضمّنُ كثيراتِ حدودٍ';

/* ═════════ ٦-٥ ضرب وحيدة حدّ في كثيرة حدود (ص ٣٧–٤٢) ═════════ */
units['6-5'] = { kind: 'lesson', title: 'ضرب وحيدة حدّ في كثيرة حدود', gens: ['dmul', 'dsimp', 'deq'], idea: 'أضربُ وحيدةَ حدٍّ في كثيرةِ حدودٍ، وأحلُّ معادلاتٍ تتضمّنُ حاصلَ ضربِ وحيداتِ حدٍّ في كثيراتِ حدود.',
  vocab: [['خاصية التوزيع', 'أ(ب + جـ) = أب + أجـ ؛ نضربُ وحيدةَ الحدِّ في كلِّ حدٍّ من حدودِ كثيرةِ الحدودِ ثم نجمعُ النواتج.']],
  intro: [{ h: 'لماذا؟ (قاعةُ التمارين)', p: 37, html: '<p>يريدُ نادٍ رياضيٌّ بناءَ قاعةٍ خاصّةٍ بالتماريـنِ الرياضيّة، على أن يزيدَ طولُها على ثلاثةِ أمثالِ عرضِها بـ ٣ أمتار. ولمعرفةِ مساحةِ أرضِ القاعةِ لتغطيتِها بسجّادٍ خاصّ بالتمارينِ الرياضيّةِ نضربُ عرضَ القاعةِ في طولِها؛ أي أنّ مساحةَ أرضِ القاعةِ تُعطى بالعبارةِ ' + PQ('ض(3ض+3)') + '.</p><p><b>ضربُ وحيدةِ حدٍّ في كثيرةِ حدود:</b> يمكنُك استعمالُ خاصيّةِ التوزيعِ لإيجادِ ناتجِ ضربِ وحيدةِ حدٍّ في كثيرةِ حدود.</p>' },
    { h: '✖️ جرّبْ: التوزيعُ خطوةً خطوة (إثراء)', tool: el => distTool(el) },
    { h: 'حلُّ معادلاتٍ تتضمّنُ كثيراتِ حدود', p: 39, html: '<p>تستطيعُ استعمالَ خاصيّةِ التوزيعِ لحلِّ معاداتٍ تتضمّنُ حاصلَ ضربِ وحيدةِ حدٍّ بكثيرةِ حدود. <b>إرشادٌ للدراسة (جمعُ الحدودِ المتشابهة):</b> إذا أردتَ تبسيطَ عبارةٍ تحوي الكثيرَ من الحدود فقد يساعدُك على ذلك وضعُ دوائرَ حولَ أحدِ مجموعاتِ الحدودِ المتشابهةِ ومستطيلاتٍ حولَ مجموعةٍ أخرى، ومثلّثاتٍ حولَ عناصرِ مجموعةٍ ثالثة، وهكذا.</p>' }],
  examples: [
    EX('مثال ١', 37, `أوجدْ ناتجَ: ${PQ('-3س^2(7س^2-س+4)')}.`, [['الطريقةُ الأفقيّة: العبارةُ الأصليّة', PQ('-3س^2(7س^2-س+4)')], ['خاصيّةُ التوزيع', PQ('=(-3س^2)(7س^2)-(-3س^2)(س)+(-3س^2)(4)')], ['اضربْ', PQ('=-21س^4-(-3س^3)+(-12س^2)')], ['بسِّطْ', PQ('=-21س^4+3س^3-12س^2')], ['الطريقةُ الرأسيّة', 'اكتبْ ٧س² − س + ٤ وتحتَها (×) −٣س²، واضربْ كلَّ حدٍّ (خاصيّةُ التوزيع) ← ' + PQ('-21س^4+3س^3-12س^2')]]),
    CF(SX('١ (أ)', '5أ^2(-4أ^2+2أ-7)', { pre: 'أوجدْ ناتجَ', p: 37 })), CF(SX('١ (ب)', '-6د^3(3د^4-2د^3-د+9)', { pre: 'أوجدْ ناتجَ', p: 37 })),
    EX('مثال ٢ (تبسيطُ العبارات)', 37, `بسِّطْ ${PQ('2ل(-4ل^2+5ل)-5(2ل^2+20)')}.`, [['العبارةُ الأصليّة', PQ('2ل(-4ل^2+5ل)-5(2ل^2+20)')], ['خاصيّةُ التوزيع', PQ('=(2ل)(-4ل^2)+(2ل)(5ل)+(-5)(2ل^2)+(-5)(20)')], ['اضربْ', PQ('=-8ل^3+10ل^2-10ل^2-100')], ['خاصيّةُ التجميع', PQ('=-8ل^3+(10ل^2-10ل^2)-100')], ['اجمعِ الحدودَ المتشابهة', PQ('=-8ل^3-100')]]),
    CF(SX('٢ (أ)', '3(5س^2+2س-4)-س(7س^2+2س-3)', { pre: 'بسِّطْ', p: 38 })), CF(SX('٢ (ب)', '15ن(10ص^3 ن^5+5ص^2 ن)-2ص(ص ن^2+4ص^2)', { pre: 'بسِّطْ', p: 38 })),
    num('مثال ٣ (من اختبار): لوحةٌ جداريّة', 'غُطِّيتْ لوحةٌ جداريّةٌ على شكلِ شبهِ منحرفٍ بورقٍ ذهبيّ، قاعدتاه (ع + ١) و(٢ع + ٤) وارتفاعُه ع. فإذا كان ارتفاعُ اللوحةِ ٤٤ سم، فكم سنتمترًا مربّعًا نحتاجُ إليه من الورقِ الذهبيّ؟', 3014, { p: 38, unit: 'سم²', sol: ['م = ½ع(ق١ + ق٢) = ½ع[(ع + ١) + (٢ع + ٤)] = ½ع(٣ع + ٥) = (٣/٢)ع² + (٥/٢)ع', 'ع = ٤٤: (٣/٢)(٤٤)² + (٥/٢)(٤٤) = ٢٩٠٤ + ١١٠ = ٣٠١٤ سم²'] }),
    CF(num('٣ (مرآب)', 'يمثّلُ الجزءُ العلويُّ من الواجهةِ الأماميّةِ للمرآبِ شبهَ منحرفٍ قاعدتاه (هـ + ٤) و(٣هـ + ١) وارتفاعُه هـ. إذا كان ارتفاعُ شبهِ المنحرفِ ١٫٧٥ متر، فأوجدْ مساحةَ الجزءِ العلويِّ من الواجهةِ الأماميّةِ للمرآب (م²).', 10.5, { unit: 'م²', sol: ['م = ½هـ[(هـ + ٤) + (٣هـ + ١)] = ½هـ(٤هـ + ٥) = ٢هـ² + ٢٫٥هـ', 'هـ = ١٫٧٥: ٢(٣٫٠٦٢٥) + ٢٫٥(١٫٧٥) = ٦٫١٢٥ + ٤٫٣٧٥ = ١٠٫٥ م²'] }), { p: 38 }),
    EX('مثال ٤ (معادلاتٌ تتضمّنُ كثيراتِ حدودٍ في طرفيها)', 39, `حُلَّ المعادلةَ: ${PQ('2أ(5أ-2)+3أ(2أ+6)+8=أ(4أ+1)+2أ(6أ-4)+50')}.`, [['المعادلةُ الأصليّة', PQ('2أ(5أ-2)+3أ(2أ+6)+8=أ(4أ+1)+2أ(6أ-4)+50')], ['خاصيّةُ التوزيع', PQ('10أ^2-4أ+6أ^2+18أ+8=4أ^2+أ+12أ^2-8أ+50')], ['اجمعِ الحدودَ المتشابهة', PQ('16أ^2+14أ+8=16أ^2-7أ+50')], ['اطرحْ ١٦أ² من الطرفين', '١٤أ + ٨ = −٧أ + ٥٠'], ['أضفْ ٧أ إلى الطرفين', '٢١أ + ٨ = ٥٠'], ['اطرحْ ٨ من الطرفين', '٢١أ = ٤٢'], ['اقسمْ على ٢١', 'أ = ٢'], ['تحقّقْ', 'بالتعويضِ: ١٠٠ = ١٠٠ ✓']]),
    CF(LEQ('٤ (أ)', '2س(س+4)+7', '(س+8)+2س(س+1)+12', 'س', { p: 39 })), CF(LEQ('٤ (ب)', 'د(د+3)-د(د-4)', '9د-16', 'د', { p: 39 }))],
  ex: [
    ['✅ تأكّد', 39, [
      SX('١ (مثال ١)', '5ن(-3ن^2+2ن-4)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٢', '6جـ^2(3جـ^3+4جـ^2+10جـ-1)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٣', '-3ل^4 ر^3(2ل^2 ر^4-6ل^6 ر^3-5)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('٤', '2أ ب(7أ^4 ب^2+أ^5 ب-2أ)', { pre: 'أوجدْ ناتجَ الضربِ' }),
      SX('٥ (مثال ٢)', 'ن(4ن^2+15ن+4)-4(3ن-1)', { pre: 'بسِّطْ' }), SX('٦', 'س(3س^2+4)+2(7س-3)', { pre: 'بسِّطْ' }), SX('٧', '-2د(د^3 جـ^2-4د جـ^2+2د^2 جـ)+جـ^2(د جـ^2-3د^4)', { pre: 'بسِّطْ' }),
      num('٨ (مثال ٣، تلفاز)', 'اشترى أحمدُ تلفازًا جديدًا. ارتفاعُ شاشتِه يساوي نصفَ عرضِها، بالإضافةِ إلى ٥ بوصات، وعرضُها ٣٠ بوصة. أوجدْ ارتفاعَ الشاشةِ بالبوصات.', 20, { p: 39, unit: 'بوصة', sol: ['الارتفاعُ = ½ × ٣٠ + ٥ = ١٥ + ٥ = ٢٠ بوصة'] }),
      LEQ('٩ (مثال ٤)', '-6(11-2جـ)', '7(-2-2جـ)', 'جـ', { p: 39 }), LEQ('١٠', 'ن(2ن+3)+20', '2ن(ن-3)', 'ن', { p: 39 }), LEQ('١١', 'أ(أ+3)+أ(أ-6)', '35+(أ-5)أ+(أ+7)أ', 'أ', { p: 39 })]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 40, [
      SX('١٢ (مثال ١)', 'ب(ب^2-12ب+1)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('١٣', '2جـ^2(5جـ^3-15جـ^2+2جـ+2)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('١٤', '2ب ر^2(2ب ر+5ب^2 ر-15ب)', { pre: 'أوجدْ ناتجَ الضربِ' }), SX('١٥', '4ن^3 ل(2ن^2 ل^2-10ن ل^4+2)', { pre: 'أوجدْ ناتجَ الضربِ' }),
      SX('١٦ (مثال ٢)', '-3(5س^2+2س+9)+س(2س-3)', { pre: 'بسِّطْ' }), SX('١٧', 'أ(-8أ^2+2أ+4)+3(6أ^2-4)', { pre: 'بسِّطْ' }), SX('١٨', '-4د(5د^2-12)+7(د+5)', { pre: 'بسِّطْ' }), SX('١٩', '-9جـ(-2جـ+جـ^2)+3(جـ^2+4)', { pre: 'بسِّطْ' }), SX('٢٠', '4ن(2ن^3 ب^2-3ن ب^2+5ن)+4ب(6ن^2 ب-2ن ب^2+3ب)', { pre: 'بسِّطْ' }),
      fld('٢١ (مثال ٣، سدود)', 'واجهةُ سدٍّ على شكلِ شبهِ منحرف. طولُ قاعدتِها السفليّةِ مِثلا ارتفاعِها، وقاعدتُها العليا أقلُّ من ⅕ ارتفاعِها بـ ١٠ أمتار. أ) اكتبْ عبارةً لإيجادِ مساحةِ هذه الواجهة. ب) إذا كان ارتفاعُ السدِّ ٦٠ مترًا، فأوجدْ هذه المساحة (م²).', [['أ) المساحةُ بدلالةِ ع', null, 'fn', { fn: judgeP('1.1ع^2-5ع', { desc: 'ع' }), show: PQ('1.1ع^2-5ع'), kp: 'expr', w: '230px' }], ['ب) المساحة', 3660]], { p: 40, sol: ['القاعدةُ السفليّة = ٢ع ، القاعدةُ العليا = ع/٥ − ١٠ ، الارتفاعُ ع', 'م = ½ع(٢ع + ع/٥ − ١٠) = ½ع(١١ع/٥ − ١٠) = ١٫١ع² − ٥ع', 'ع = ٦٠: ١٫١(٣٦٠٠) − ٥(٦٠) = ٣٩٦٠ − ٣٠٠ = ٣٦٦٠ م²'] }),
      LEQ('٢٢ (مثال ٤)', '7(ن^2+5ن-9)+ن', 'ن(7ن-2)+13', 'ن', { p: 40 }), LEQ('٢٣', '5(4ع+6)-2(ع-4)', '7ع(ع+4)-ع(7ع-2)-48', 'ع', { p: 40 }), LEQ('٢٤', '9جـ(جـ-11)+10(5جـ-3)', '3جـ(جـ+5)+جـ(6جـ-3)-30', 'جـ', { p: 40 }), LEQ('٢٥', '2ن(5ن-2)-10(ن^2-3ن+6)', '-8ن(ن+4)+4(2ن^2-7ن)', 'ن', { p: 40 }),
      SX('٢٦', '{2;3}ن ب^2(30ب^2+9ن^2 ب-12)', { pre: 'بسِّطْ' }), SX('٢٧', '{3;5}ر^2 ل(10ر^3+5ر ل^3+15ل^2)', { pre: 'بسِّطْ' }), SX('٢٨', '-س^2 ع(2ع^2+4س ع^3)+س ع^2(س ع+5س^3 ع)+س^2 ع^3(3س^2 ع+4س ع)', { pre: 'بسِّطْ' }),
      fld('٢٩ (تنسٌ أرضيّ)', 'يبني نادي التنس ملعبًا جديدًا يحيطُ به ممرٌّ منتظم كما في الشكل (في الكتابِ ص ٤١): أبعادُ الملعبِ س و(١٫٥س + ٢٤) وأبعادُ المستطيلِ الخارجيِّ ٢٫٥س و(س + ٦). أ) اكتبْ عبارةً تمثّلُ مساحةَ ملعبِ التنس. ب) اكتبْ عبارةً تمثّلُ مساحةَ الممر.', [['أ) مساحةُ الملعب', null, 'fn', { fn: judgeP('1.5س^2+24س', { desc: 'س' }), show: PQ('1.5س^2+24س'), kp: 'expr', w: '230px' }], ['ب) مساحةُ الممر', null, 'fn', { fn: judgeP('س^2-9س', { desc: 'س' }), show: PQ('س^2-9س'), kp: 'expr', w: '230px' }]], { p: 41, sol: ['مساحةُ الملعبِ = س(١٫٥س + ٢٤) = ١٫٥س² + ٢٤س', 'مساحةُ الممرِّ = مساحةُ المستطيلِ الخارجيِّ − مساحةُ الملعبِ = ٢٫٥س(س + ٦) − (١٫٥س² + ٢٤س) = س² − ٩س'] }),
      open('٣٠ (تمثيلاتٌ متعدّدة)', 'أ) جدوليًّا: اكتبْ ثلاثَ وحيداتِ حدٍّ مختلفةِ الدرجات وثلاثَ كثيراتِ حدودٍ، ثم حدِّدْ درجةَ كلِّ وحيدةِ حدٍّ وكثيرةِ حدود، واضربْ وحيداتِ الحدِّ في كثيراتِ الحدود، وحدِّدْ درجةَ ناتجِ الضرب، وسجِّلْ نتائجَك في جدولٍ (وحيدةُ الحدّ، درجتُها، كثيرةُ الحدود، درجتُها، ناتجُ الضربِ، درجتُه). ب) لفظيًّا: خمِّنْ درجةَ ناتجِ ضربِ وحيدةِ حدٍّ في كثيرةِ حدود. ما درجةُ ناتجِ ضربِ وحيدةِ حدٍّ من الدرجةِ أ في كثيرةِ حدودٍ من الدرجةِ ب؟', 'مثال: (٢س)(س² + ١) = ٢س³ + ٢س ← الدرجات ١ ، ٢ ، ٣. التخمين: درجةُ الناتجِ = أ + ب (مجموعُ الدرجتين).', { p: 41 })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 41, [
      num('٣١ (تحدٍّ)', 'أوجدْ قيمةَ ب التي تجعلُ: ٣س^ب (٤س^(٢ب+٣) + ٢س^(٣ب−٢)) = ١٢س¹² + ٦س¹⁰.', 3, { p: 41, sol: ['٣س^ب · ٤س^(٢ب+٣) = ١٢س^(٣ب+٣) = ١٢س¹² ← ٣ب + ٣ = ١٢ ← ب = ٣', 'تحقّقْ: ٣س³ · ٢س⁷ = ٦س¹⁰ ✓'] }),
      open('٣٢ (تبرير)', 'هل توجدُ قيمةٌ للمتغيّرِ س تجعلُ العبارةَ (س + ٢)² = س² + ٢² صحيحة؟ وإذا كان كذلك فأوجدْ هذه القيمةَ، وفسِّرْ إجابتَك.', 'نعم: (س + ٢)² = س² + ٤س + ٤ ، فتتساوى مع س² + ٤ عندما ٤س = ٠ أي س = ٠ فقط.', { p: 41 }),
      open('٣٣ (مسألة مفتوحة)', 'اكتبْ وحيدةَ حدٍّ وكثيرةَ حدودٍ باستعمالِ المتغيّرِ نفسِه، وأوجدْ ناتجَ ضربِهما.', 'مثال: ٣س(٢س² − ٥) = ٦س³ − ١٥س.', { p: 41 }),
      open('٣٤ (اكتب)', 'صفْ خطواتِ ضربِ وحيدةِ حدٍّ في كثيرةِ حدود.', 'أوزّعُ وحيدةَ الحدِّ على كلِّ حدٍّ من كثيرةِ الحدود (أضربُ المعاملاتِ وأجمعُ أسسَ المتغيّراتِ المتماثلة)، ثم أجمعُ الحدودَ المتشابهةَ إن وُجدتْ.', { p: 41 })]],
    ['📝 تدريبٌ على اختبار', 41, [
      mcq('٣٥', 'يبيعُ محلُّ ملابسَ م بنطالًا، ن قميصًا أسبوعيًّا، فإذا كان ثمنُ القميصِ ٨٠ ريالًا، والبنطالِ ١٢٠ ريالًا، فأيُّ العباراتِ الآتيةِ تمثّلُ المبلغَ الذي يحصلُ عليه المحلُّ ثمنًا لذلك؟', ['٨٠م + ١٢٠ن', '١٢٠م + ٨٠ن', '٢٠٠(م + ن)', '٩٦٠٠م ن'], 1, { p: 41, sol: ['البناطيل: ١٢٠م ، القمصان: ٨٠ن ← ١٢٠م + ٨٠ن'] }),
      mcq('٣٦', 'إذا كان أ = ٥س + ٧ص ، ب = ٢ص − ٣س ، فأوجدْ أ + ب.', ['٢س − ٩ص', '٣ص + ٤س', '٢س + ٩ص', '٢س − ٥ص'], 2, { p: 41, sol: ['(٥س + ٧ص) + (٢ص − ٣س) = ٢س + ٩ص'] })]],
    ['📚 مراجعةٌ تراكميّة: أوجدْ ناتجَ كلٍّ ممّا يأتي (الدرس ٦-٤)', 42, [
      SX('٣٧', '(3ع^2+2ع-1)+(ع^2-6)', { pre: 'أوجدْ ناتجَ' }), SX('٣٨', '(أ^3-3أ^2+4)-(4أ^2+7)', { pre: 'أوجدْ ناتجَ' }), SX('٣٩', '(8جـ^3-3جـ^2+جـ-2)-(3جـ^3+9)', { pre: 'أوجدْ ناتجَ' })]],
    ['📚 مراجعةٌ تراكميّة: أوجدْ درجةَ كلِّ كثيرةِ حدودٍ (الدرس ٦-٣)', 42, [DEG('٤٠', '12ص'), DEG('٤١', '-10'), DEG('٤٢', '-3ب^4 ر^5 ن^2')]],
    ['📚 مراجعةٌ تراكميّة: بسِّطْ كلًّا ممّا يأتي (الدرس ٦-١)', 42, [
      SX('٤٣', '-ص^4(-2ص^3)'), SX('٤٤', '2م(-4م^4)-3(-5م^3)'), SX('٤٥', '4ب^2(-2ب^3)+2ب^4(5ب^6)')]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة): بسِّطْ كلًّا ممّا يأتي', 42, [
      SX('٤٦', 'ب(ب^2)(ب^3)'), SX('٤٧', '2ص(3ص^2)'), SX('٤٨', '-ص^4(-2ص^3)'), SX('٤٩', '-3ع^3(-5ع^4+2ع)'), SX('٥٠', '2م(-4م^4)-3(-5م^3)'), SX('٥١', '4ب^2(-2ب^3)+2ب^4(5ب^6)')]]] };

/** نموذجُ المساحة (بطاقات الجبر) لضربِ ثنائيّتَيْ حدّ (إثراء) */
function areaTool(el, a0 = 'س+3', b0 = 'س+4') {
  el.innerHTML = `<div class="row c"><label>العاملُ الأوّل <input class="ans ia" dir="rtl" value="${a0}" style="width:130px"></label><b>×</b><label>العاملُ الثاني <input class="ans ib" dir="rtl" value="${b0}" style="width:130px"></label></div><div class="card aout" style="overflow:auto;text-align:center"></div>`;
  const draw = () => { const o = $('.aout', el); let A, B; try { A = parse($('.ia', el).value); B = parse($('.ib', el).value); if (!A.size || !B.size) throw 0; } catch (e) { o.textContent = 'اكتبْ ثنائيّتَيْ حدٍّ مثل س+3 و 2س-5.'; return; }
    const ak = sortKeys(A), bk = sortKeys(B); const part = (x, k) => new Map([[k, x.get(k)]]);
    const cell = (k1, k2) => { const p = pmul(part(A, k1), part(B, k2)); const s = pstr(p, 'س'); const neg = [...p.values()][0].n < 0; return `<td style="border:1px solid #888;padding:10px 14px;background:${neg ? '#fbe3e0' : '#e4f1e4'}">${PQ(s)}</td>`; };
    const head = bk.map(k => `<th style="padding:4px 10px">${PQ(pstr(part(B, k), 'س'))}</th>`).join('');
    const rows = ak.map(k1 => `<tr><th style="padding:4px 10px">${PQ(pstr(part(A, k1), 'س'))}</th>${bk.map(k2 => cell(k1, k2)).join('')}</tr>`).join('');
    o.innerHTML = `<table style="margin:auto;border-collapse:collapse"><thead><tr><th></th>${head}</tr></thead><tbody>${rows}</tbody></table><div style="margin-top:8px">المجموعُ بعدَ جمعِ الحدودِ المتشابهة: <b>${PQ(pstr(pmul(A, B), 'س'))}</b></div>`; };
  ['.ia', '.ib'].forEach(s => $(s, el).oninput = draw); draw();
}
/* ═════════ معمل الجبر ٦-٦: ضرب كثيرات الحدود (ص ٤٣–٤٤) ═════════ */
units.x6b = { kind: 'lab', title: 'معمل الجبر: ضرب كثيرات الحدود', idea: 'أستعملُ بطاقاتِ الجبرِ (نموذجَ المساحة) لإيجادِ ناتجِ ضربِ ثنائيّتَيْ حدّ.',
  intro: [{ h: 'ضربُ ثنائيّتَيْ حدّ ببطاقاتِ الجبر', p: 43, html: '<p>يمكنُك استعمالُ بطاقاتِ الجبرِ لإيجادِ ناتجِ ضربِ ثنائيّتَيْ حدّ: حدِّدْ بُعدَيِ المستطيل، ثم استعملْ بطاقاتِ الجبرِ لإكمالِ المستطيل. مساحةُ المستطيلِ هي مجموعُ مساحاتِ البطاقاتِ داخلَه. تذكّرْ أنّ مساحةَ بطاقةِ (١) هي حاصلُ ضربِ (−١) في (−١)، ومساحةَ بطاقةِ (−س) هي حاصلُ ضربِ س في (−١).</p>' },
    { h: '🟦 جرّبْ نموذجَ المساحة (إثراء)', tool: el => areaTool(el) }],
  examples: [
    EX('نشاط ١: ضربُ ثنائيّتَيْ حدّ', 43, `استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ ${PQ('(س+3)(س+4)')}.`, [['حدِّدْ بُعدَيِ المستطيل', 'س + ٣ ، س + ٤ ثم أكملْ المستطيلَ ببطاقاتِ الجبر'], ['عُدَّ البطاقات', 'يحتوي المستطيلُ على بطاقةِ س² واحدة، و٧ بطاقاتِ س، و١٢ بطاقةَ ١'], ['الناتج', PQ('(س+3)(س+4)=س^2+7س+12')]]),
    SX('نشاط ١ (تحقّق)', '(س+3)(س+4)', { p: 43 }),
    EX('نشاط ٢: ضربُ ثنائيّتَيْ حدّ', 43, `استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ ${PQ('(س-2)(س-5)')}.`, [['الخطوة ١', 'حدِّدْ بُعدَيِ المستطيلِ س − ٢ ، س − ٥ ثم ابدأْ بتكوينِه بالبطاقات'], ['الخطوة ٢', 'بما أنّ مساحةَ كلِّ بطاقةِ ١ هي ناتجُ ضربِ (−١) في (−١) فاملأِ الفراغَ بـ ١٠ بطاقاتِ ١ لتكملةِ المستطيل'], ['الناتج', 'يحتوي المستطيلُ على س² واحدة، و٧ بطاقاتِ −س، و١٠ بطاقاتِ ١ ← ' + PQ('(س-2)(س-5)=س^2-7س+10')]]),
    SX('نشاط ٢ (تحقّق)', '(س-2)(س-5)', { p: 43 }),
    EX('نشاط ٣: ضربُ ثنائيّتَيْ حدّ', 44, `استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ ${PQ('(س-4)(2س+3)')}.`, [['الخطوة ١', 'حدِّدْ بُعدَيِ المستطيلِ س − ٤ ، ٢س + ٣ ثم ابدأْ بتكوينِه'], ['الخطوة ٢', 'استعملْ للمستطيلِ ثمانيَ بطاقاتِ −س، وثلاثَ بطاقاتِ س، و١٢ بطاقةَ −١'], ['الخطوة ٣', 'أعدْ ترتيبَ البطاقاتِ لتبسيطِ كثيرةِ الحدودِ: تشكّلتْ ٣ أزواجٍ صفريّةٍ (س و −س) فيبقى بطاقتان س² و٥ بطاقاتِ −س و١٢ بطاقةَ −١'], ['الناتج', PQ('(س-4)(2س+3)=2س^2-5س-12')]]),
    SX('نشاط ٣ (تحقّق)', '(س-4)(2س+3)', { p: 44 })],
  ex: [['التمثيلُ والتحليل', 44, [
    SX('١', '(س+4)(س+1)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }), SX('٢', '(س-2)(س-3)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }), SX('٣', '(س+5)(س-1)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }),
    SX('٤', '(س+2)(2س+3)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }), SX('٥', '(2س-1)(س-1)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }), SX('٦', '(س+4)(2س-5)', { p: 44, pre: 'استعملْ بطاقاتِ الجبرِ لإيجادِ ناتجِ' }),
    mcq('٧', 'هل العبارةُ (س + ٣)(س + ٥) = س² + ١٥ صوابٌ أم خطأ؟ تحقّقْ من إجابتِك باستعمالِ بطاقاتِ الجبر.', ['صواب', 'خطأ'], 1, { p: 44, sol: ['(س + ٣)(س + ٥) = س² + ٥س + ٣س + ١٥ = س² + ٨س + ١٥؛ ينقصُها الحدُّ ٨س، فالعبارةُ خطأ'] }),
    open('٨ (اكتب)', 'يبيّنُ الشكلُ المجاورُ تمثيلًا لـ (س + ٤)(س + ٥) مقسَّمًا إلى ٤ أجزاء. فسِّرْ كيف يظهرُ هذا التمثيلُ استعمالَ خاصيّةِ التوزيعِ لإيجادِ ناتجِ الضرب.', 'المستطيلُ مقسَّمٌ إلى أربعةِ أجزاء: س·س = س² ، س·٥ = ٥س ، ٤·س = ٤س ، ٤·٥ = ٢٠؛ وهي نواتجُ توزيعِ كلِّ حدٍّ في (س + ٤) على كلِّ حدٍّ في (س + ٥). مجموعُها = س² + ٩س + ٢٠.', { p: 44 })]]] };

/* ═════════ ٦-٦ ضرب كثيرات الحدود (ص ٤٥–٥٠) ═════════ */
const GR = 'أوجدْ ناتجَ الضربِ';
units['6-6'] = { kind: 'lesson', title: 'ضرب كثيرات الحدود', gens: ['fmul', 'pmul3'], idea: 'أضربُ كثيراتِ الحدودِ باستعمالِ خاصيّةِ التوزيعِ، وأضربُ ثنائيّتَيْ حدٍّ بطريقةِ التوزيعِ بالترتيب.',
  vocab: [['طريقة التوزيع بالترتيب', 'الصيغةُ المختصرةُ لخاصيّةِ التوزيعِ في ضربِ ثنائيّتَيْ حدّ: نجمعُ ناتجَ ضربِ الحدّين الأوّلين، والحدّين في الطرفين، والحدّين الأوسطين، والحدّين الأخيرين.'], ['العبارة التربيعية', 'عبارةٌ ذاتُ متغيّرٍ واحدٍ من الدرجةِ الثانية؛ ونتيجةُ ضربِ عبارتين خطّيّتين تكونُ عبارةً تربيعيّة.']],
  intro: [{ h: 'لماذا؟ (قطعةُ القماش)', p: 45, html: '<p>لخياطةِ ثوبٍ نستعملُ قطعةً من القماشِ مستطيلةَ الشكل، ويُحدَّدُ بُعداها بناءً على طولِ الثوبِ وعرضِه. فإذا كان طولُ قطعةِ القماشِ المرادِ تفصيلُها كثوبٍ لأيمنَ يساوي طولَ أيمنَ ع زائد ١٨٠ سم، أو ع + ١٨٠، وعرضُ القطعةِ يساوي نصفَ طولِ أيمنَ مضافًا إليه ٢٧ سم، أو ½ع + ٢٧؛ ولإيجادِ المساحةِ التقريبيّةِ لقطعةِ القماشِ تحتاجُ إلى إيجادِ ناتجِ ' + PQ('(ع+180)({1;2}ع+27)') + '.</p><p><b>ضربُ ثنائيّتَيْ حدّ:</b> تستعملُ خاصيّةَ التوزيعِ لضربِ ثنائيّتَيْ حدٍّ مثل ع + ١٨٠ ، ½ع + ٢٧. ويمكنُ ضربُ ثنائيّتَيْ الحدِّ أفقيًّا أو رأسيًّا.</p>' },
    { h: 'مفهومٌ أساسيّ: طريقةُ التوزيعِ بالترتيب', p: 46, html: '<p>لضربِ ثنائيّتَيْ حدّ، أوجدْ ناتجَ جمعِ كلٍّ من: ضربِ الحدّين الأوّلين، وضربِ الحدّين في الطرفين، وضربِ الحدّين الأوسطين، وضربِ الحدّين الأخيرين بالترتيب.</p><p>مثال: ' + PQ('(س+4)(س-2)=(س)(س)+(س)(-2)+(4)(س)+(4)(-2)') + ' = ' + PQ('س^2-2س+4س-8') + ' = ' + PQ('س^2+2س-8') + '</p><p><b>قراءةُ الرياضيّات:</b> كثيراتُ الحدودِ (س + ٤) (س − ٢) تُقرأُ العبارةُ (س + ٤) على الصورةِ س زائد ٤ مضروبًا في س ناقص ٢.</p>' },
    { h: '🟦 جرّبْ: نموذجُ المساحةِ والتوزيعُ بالترتيب (إثراء)', tool: el => areaTool(el, '2ص-7', '3ص+5') },
    { h: 'العبارةُ التربيعيّة', p: 46, html: '<p>لاحظْ أنه عند ضربِ عبارتين خطّيّتين تكونُ النتيجةُ عبارةً تربيعيّة. <b>العبارةُ التربيعيّةُ</b> هي عبارةٌ ذاتُ متغيّرٍ واحدٍ من الدرجةِ الثانية، ونتيجةُ ضربِ ثلاثِ عباراتٍ خطّيّةٍ هي عبارةٌ من الدرجةِ الثالثة. ويمكنُك استعمالُ طريقةِ التوزيعِ بالترتيبِ لإيجادِ عبارةٍ تمثّلُ مساحةَ مستطيلٍ أُعطي بعداه على صورةِ ثنائيّتَيْ حدّ.</p>' }],
  examples: [
    EX('مثال ١ (أ): خاصيّةُ التوزيع', 45, `أوجدْ ناتجَ ${PQ('(2س+3)(س+5)')}.`, [['الطريقةُ الأفقيّة', PQ('(2س+3)(س+5)=2س(س+5)+3(س+5)')], ['خاصيّةُ التوزيع', PQ('=2س^2+10س+3س+15')], ['اجمعِ الحدودَ المتشابهة', PQ('=2س^2+13س+15')], ['الطريقةُ الرأسيّة', 'اضربْ في ٥ ثم في س ثم اجمعْ ← ' + PQ('2س^2+13س+15')]]),
    EX('مثال ١ (ب)', 45, `أوجدْ ناتجَ ${PQ('(س-2)(3س+4)')}.`, [['الطريقةُ الرأسيّة', 'اضربْ في ٣س ثم في ٤: ' + PQ('3س^2-6س') + ' و ' + PQ('4س-8')], ['الطريقةُ الأفقيّة', PQ('(س-2)(3س+4)=3س(س-2)+4(س-2)=3س^2-6س+4س-8')], ['اجمعْ', PQ('=3س^2-2س-8')]]),
    CF(SX('١ (أ)', '(3م+4)(م+5)', { pre: 'بسِّطْ', p: 46 })), CF(SX('١ (ب)', '(5ص-2)(ص+8)', { pre: 'بسِّطْ', p: 46 })),
    EX('مثال ٢ (أ): طريقةُ التوزيعِ بالترتيب', 46, `أوجدْ ناتجَ ${PQ('(2ص-7)(3ص+5)')}.`, [['التوزيعُ بالترتيب', PQ('=(2ص)(3ص)+(2ص)(5)+(-7)(3ص)+(-7)(5)')], ['اضربْ', PQ('=6ص^2+10ص-21ص-35')], ['اجمعِ الحدودَ المتشابهة', PQ('=6ص^2-11ص-35')]]),
    EX('مثال ٢ (ب)', 46, `أوجدْ ناتجَ ${PQ('(4أ-5)(2أ-9)')}.`, [['التوزيعُ بالترتيب', PQ('=(4أ)(2أ)+(4أ)(-9)+(-5)(2أ)+(-5)(-9)')], ['اضربْ', PQ('=8أ^2-36أ-10أ+45')], ['اجمعْ', PQ('=8أ^2-46أ+45')]]),
    CF(SX('٢ (أ)', '(4ب-5)(3ب+2)', { pre: 'أوجدْ ناتجَ الضرب', p: 46 })), CF(SX('٢ (ب)', '(2ص-5)(ص-6)', { pre: 'أوجدْ ناتجَ الضرب', p: 46 })),
    EX('مثال ٣ (بركةُ سباحة)', 47, 'يحيطُ ممرٌّ ببركةِ سباحةٍ مستطيلةِ الشكل (بعداها ٧ م و ٥ م). إذا كان عرضُ الممرِّ هو س متر، فاكتبْ عبارةً تمثّلُ مساحةَ سطحِ البركةِ والممرِّ معًا.', [['افهمْ', 'المطلوبُ كتابةُ عبارةٍ لمساحةِ سطحِ البركةِ والممرِّ حولَها'], ['خطّطْ', 'استعملْ صيغةَ مساحةِ المستطيلِ بعدَ تحديدِ طولِ البركةِ وعرضِها بالإضافةِ إلى عرضِ الممر'], ['حلّ', 'بما أنّ الممرَّ منتظمٌ من جميعِ جهاتِ البركةِ فإنّ طولَ المستطيلِ الممثّلِ للبركةِ والممرِّ يزيدُ على طولِ البركةِ بمقدارِ ٢س، وكذلك العرضُ؛ فالطولُ ٢س + ٧ والعرضُ ٢س + ٥'], ['المساحة', PQ('(2س+7)(2س+5)=4س^2+10س+14س+35=4س^2+24س+35')], ['تحقّقْ', 'اختر قيمةً لـ س وعوّضْها في العبارتين (٢س + ٧)(٢س + ٥) ، ٤س² + ٢٤س + ٣٥ ← ستجدُ أنّ النتيجةَ نفسُها']]),
    CF(XA('٣', 'إذا كان طولُ البركةِ ٩ م وعرضُها ٧ م وعرضُ الممرِّ س، فأوجدْ مساحةَ سطحِ البركةِ والممرِّ معًا (بدلالةِ س).', '4س^2+32س+63', { p: 47, sol: ['(٢س + ٩)(٢س + ٧) = ٤س² + ١٤س + ١٨س + ٦٣ = ٤س² + ٣٢س + ٦٣'] })),
    EX('مثال ٤: خاصيّةُ التوزيع', 47, `أوجدْ ناتجَ ${PQ('(6س+5)(2س^2-3س-5)')}.`, [['خاصيّةُ التوزيع', PQ('=6س(2س^2-3س-5)+5(2س^2-3س-5)')], ['اضربْ', PQ('=12س^3-18س^2-30س+10س^2-15س-25')], ['اجمعِ الحدودَ المتشابهة', PQ('=12س^3-8س^2-45س-25')]]),
    EX('مثال ٤ (ب)', 47, `أوجدْ ناتجَ ${PQ('(2ص^2+3ص-1)(3ص^2-5ص+2)')}.`, [['خاصيّةُ التوزيع', PQ('=2ص^2(3ص^2-5ص+2)+3ص(3ص^2-5ص+2)-1(3ص^2-5ص+2)')], ['اضربْ', PQ('=6ص^4-10ص^3+4ص^2+9ص^3-15ص^2+6ص-3ص^2+5ص-2')], ['اجمعْ', PQ('=6ص^4-ص^3-14ص^2+11ص-2')]]),
    CF(SX('٤ (أ)', '(3س-5)(2س^2+7س-8)', { pre: 'أوجدْ ناتجَ الضرب', p: 47 })), CF(SX('٤ (ب)', '(م^2+2م-3)(4م^2-7م+5)', { pre: 'أوجدْ ناتجَ الضرب', p: 47 }))],
  ex: [
    ['✅ تأكّد', 48, [
      SX('١ (مثال ١)', '(س+2)(س+5)', { pre: GR }), SX('٢', '(ص-2)(ص+4)', { pre: GR }), SX('٣', '(ب-7)(ب+3)', { pre: GR }), SX('٤ (مثال ٢)', '(4ن+3)(ن+9)', { pre: GR }), SX('٥', '(8هـ-1)(2هـ-3)', { pre: GR }), SX('٦', '(2أ+9)(5أ-6)', { pre: GR }),
      XA('٧ (مثال ٣، إطارُ صورة)', 'صمّمَ خالدٌ إطارًا لصورةٍ (بعداها ٥٠ سم و٤٠ سم) كما في الشكل، وعرضُ الإطارِ المنتظمِ س سم من جميعِ جهاتِه. فاكتبْ عبارةً تمثّلُ المساحةَ الكليّةَ للصورةِ والإطارِ معًا.', '4س^2+180س+2000', { p: 48, sol: ['الطولُ الكليُّ = ٥٠ + ٢س ، العرضُ الكليُّ = ٤٠ + ٢س', '(٥٠ + ٢س)(٤٠ + ٢س) = ٤س² + ١٨٠س + ٢٠٠٠'] }),
      SX('٨ (مثال ٤)', '(4ص^2-3)(4ص^2+7ص+2)', { pre: GR }), SX('٩', '(س^2-4س+5)(5س^2+3س-4)', { pre: GR })]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 48, [
      SX('١٠ (مثال ١)', '(5ص-4)(3ص-1)', { pre: GR }), SX('١١', '(6د-5)(4د-7)', { pre: GR }), SX('١٢', '(3م+5)(2م+3)', { pre: GR }), SX('١٣ (مثال ٢)', '(12ن-5)(12ن+5)', { pre: GR }), SX('١٤', '(5ر+7)(5ر-7)', { pre: GR }), SX('١٥', '(8ل+4س)(5ل-6س)', { pre: GR }),
      XA('١٦ (مثال ٣، حديقة)', 'يحيطُ ممرٌّ عرضُه س بحديقةٍ مستطيلةِ الشكل، طولُها ٨ أمتار، وعرضُها ٦ أمتار. اكتبْ عبارةً تمثّلُ المساحةَ الكليّةَ للحديقةِ والممر.', '4س^2+28س+48', { p: 48, sol: ['(٨ + ٢س)(٦ + ٢س) = ٤س² + ١٦س + ١٢س + ٤٨ = ٤س² + ٢٨س + ٤٨'] }),
      SX('١٧ (مثال ٤)', '(2ص-11)(ص^2-3ص+2)', { pre: GR }), SX('١٨', '(4أ+7)(9أ^2+2أ-7)', { pre: GR }), SX('١٩', '(س^2+5س-1)(5س^2-6س+1)', { pre: GR }), SX('٢٠', '(6ع^2-5ع-2)(3ع^3-2ع-4)', { pre: GR }),
      SX('٢١', '(م+2)[(م^2+3م-6)+(م^2-2م+4)]', { pre: 'بسِّطِ العبارةَ' }),
      open('٢٢ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلةِ في الشكل (دائرةٌ نصفُ قطرِها ٢س + ٣ يقعُ فيها مستطيلٌ أبعادُه س + ١ و٣س + ٢).', 'مساحةُ المنطقةِ المظلّلة = مساحةُ الدائرةِ − مساحةُ المستطيل = ط(٢س + ٣)² − (س + ١)(٣س + ٢) = ط(٤س² + ١٢س + ٩) − (٣س² + ٥س + ٢).', { p: 48 }),
      open('٢٣ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلةِ في الشكل (مستطيلٌ ارتفاعُه ٤س + ١ وعرضُه ٥س + (٢س − ٣)، ويحتوي مثلثًا غيرَ مظلّلٍ قاعدتُه ٢س − ٣).', 'المساحةُ = ٥س(٤س + ١) + ½(٢س − ٣)(٤س + ١) = (٤س + ١)(٦س − ١٫٥) = ٢٤س² − ١٫٥.', { p: 48 }),
      fld('٢٤ (كرةٌ طائرة)', 'تمثّلُ العبارتان: (٧ص − ٥) متر ، (٨ص + ٢) متر بعديْ ملعبِ كرةٍ طائرة. أ) اكتبْ عبارةً تمثّلُ مساحةَ الملعب. ب) إذا كان طولُ ملعبِ كرةٍ طائرةٍ ١٨ م، فأوجدْ مساحتَه (م²).', [['أ) المساحة', null, 'fn', { fn: judgeP('56ص^2-26ص-10', { desc: 'ص' }), show: PQ('56ص^2-26ص-10'), kp: 'expr', w: '240px' }], ['ب) مساحةُ الملعب', 162]], { p: 49, sol: ['(٧ص − ٥)(٨ص + ٢) = ٥٦ص² + ١٤ص − ٤٠ص − ١٠ = ٥٦ص² − ٢٦ص − ١٠', '٨ص + ٢ = ١٨ ← ص = ٢ ← العرض = ٧(٢) − ٥ = ٩ ← المساحة = ١٨ × ٩ = ١٦٢ م²'] }),
      XA('٢٥ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ مثلثٍ طولُ قاعدتِه ٢س + ٣ وارتفاعُه ٣س − ١.', '3س^2+3.5س-1.5', { p: 49, sol: ['م = ½(٢س + ٣)(٣س − ١) = ½(٦س² + ٧س − ٣) = ٣س² + ٣٫٥س − ١٫٥'] }),
      fld('٢٦ (قوالب)', 'تسمحُ القوالبُ المختلفةُ بصنعِ ألواحِ شوكولاتةٍ مربّعةٍ أو مستطيلةِ الشكل: مربّعٌ بُعداه (س − ٢) و(س − ٢)، ومستطيلٌ بُعداه س و(س − ٤). أ) ما قيمُ س الممكنة؟ ب) أيُّ الشكلين مساحتُه أكبر؟ (١ للمربّع، ٢ للمستطيل) ج) ما الفرقُ بين مساحتَيْ القالبين؟', [['أ) أصغرُ عددٍ صحيحٍ ممكنٌ لـ س', 5], ['ب) الأكبرُ مساحةً (١ مربّع، ٢ مستطيل)', 1], ['ج) الفرقُ بين المساحتين', 4]], { p: 49, sol: ['الأطوالُ موجبة: س > ٤ (أي س أكبرُ من ٤، وأصغرُ عددٍ صحيحٍ ٥)', 'مساحةُ المربّع (س − ٢)² = س² − ٤س + ٤ ، مساحةُ المستطيل س(س − ٤) = س² − ٤س', 'المربّعُ أكبر والفرقُ = ٤'] }),
      fld('٢٧ (تمثيلاتٌ متعدّدة، جدوليًّا)', 'ستكتشفُ في هذا السؤالِ قاعدةَ مربّعِ مجموعِ حدّين. انقلِ الجدولَ وأكمله: أوجدْ مربّعَ كلِّ عبارةٍ: (س + ٥)² ، (٣ص + ١)² ، (ك + ع)².', [['(س + ٥)²', null, 'fn', { fn: judgeP('س^2+10س+25', { desc: 'س' }), show: PQ('س^2+10س+25'), kp: 'expr', w: '200px' }], ['(٣ص + ١)²', null, 'fn', { fn: judgeP('9ص^2+6ص+1', { desc: 'ص' }), show: PQ('9ص^2+6ص+1'), kp: 'expr', w: '200px' }], ['(ك + ع)²', null, 'fn', { fn: judgeP('ك^2+2ك ع+ع^2', {}), show: PQ('ك^2+2ك ع+ع^2'), kp: 'expr', w: '200px' }]], { p: 49, sol: ['(س + ٥)² = س² + ١٠س + ٢٥', '(٣ص + ١)² = ٩ص² + ٦ص + ١', '(ك + ع)² = ك² + ٢كع + ع²'] }),
      open('٢٧ (لفظيًّا ورمزيًّا)', 'ب) اكتبْ جملةً توضّحُ كيفيّةَ الحصولِ على مربّعِ مجموعِ حدّين. جـ) اكتبْ عبارةً تمثّلُ مربّعَ مجموعِ الحدّين أ + ب.', 'ب) مربّعُ مجموعِ حدّين = مربّعُ الحدِّ الأوّل + ضعفُ حاصلِ ضربِ الحدّين + مربّعُ الحدِّ الثاني. جـ) (أ + ب)² = أ² + ٢أب + ب².', { p: 49 })]],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 49, [
      mcq('٢٨ (تبرير)', 'وضِّحْ إذا كانت العبارةُ «يمكنُ استعمالُ التوزيعِ بالترتيبِ لضربِ ثنائيّةِ حدٍّ في ثلاثيّةِ حدود» صحيحةً دائمًا، أم صحيحةً أحيانًا، أم غيرَ صحيحةٍ أبدًا؟', ['صحيحةٌ دائمًا', 'صحيحةٌ أحيانًا', 'غيرُ صحيحةٍ أبدًا'], 2, { p: 49, sol: ['التوزيعُ بالترتيبِ (الأوّلان، الطرفان، الأوسطان، الأخيران) يصلحُ لثنائيّتَيْ حدٍّ فقط، فلا يصلحُ لضربِ ثنائيّةِ حدٍّ في ثلاثيّةِ حدود (يلزمُ خاصيّةُ التوزيع)'] }),
      open('٢٩ (تحدٍّ)', 'أوجدْ ناتجَ (س^م + س^ن)(س^(م−1) − س^(1−ن) + س^ن) (أسسُ المتغيّر س).', 'بالتوزيعِ: س^(٢م−١) − س^(م−ن+١) + س^(م+ن) + س^(م+ن−١) − س + س^(٢ن).', { p: 49 }),
      open('٣٠ (مسألةٌ مفتوحة)', 'اكتبْ ثنائيّةَ حدٍّ وثلاثيّةَ حدودٍ تتضمّنُ كلٌّ منهما متغيّرًا واحدًا، ثم أوجدْ ناتجَ ضربِهما.', 'مثال: (س + ٢)(س² − س + ٣) = س³ − س² + ٣س + ٢س² − ٢س + ٦ = س³ + س² + س + ٦.', { p: 49 }),
      open('٣١ (اكتب)', 'لخِّصِ الطرقَ التي يمكنُ استعمالُها لضربِ كثيراتِ الحدود.', 'خاصيّةُ التوزيعِ (أفقيًّا)، والطريقةُ الرأسيّةُ (الضربُ العموديّ)، وطريقةُ التوزيعِ بالترتيبِ لثنائيّتَيْ الحدّ، ونموذجُ المساحةِ ببطاقاتِ الجبر.', { p: 49 })]],
    ['📝 تدريبٌ على اختبار', 49, [
      mcq('٣٢', 'ما ناتجُ ضربِ العبارتين: ٢س − ٥ ، ٣س + ٤؟', ['٥س − ١', '٦س² − ٧س − ٢٠', '٦س² − ٢٠', '٦س² + ٧س − ٢٠'], 1, { p: 49, sol: ['(٢س − ٥)(٣س + ٤) = ٦س² + ٨س − ١٥س − ٢٠ = ٦س² − ٧س − ٢٠'] }),
      mcq('٣٣ (خطُّ الأعداد)', 'أيُّ نقطةٍ على خطِّ الأعدادِ تمثّلُ عددًا مكعّبُه أكبرُ منه؟ (النقاطُ: ب عندَ ≈ −٢ ، ك وَ ر قربَ الصفر، ن عندَ ≈ ١٫٦)', ['ب', 'ك', 'ر', 'ن'], 3, { p: 49, sol: ['العددُ الذي مكعّبُه أكبرُ منه هو العددُ الأكبرُ من ١ (مثل ١٫٦: ١٫٦³ = ٤٫٠٩٦ > ١٫٦) وهو النقطةُ ن.'] })]],
    ['📚 مراجعةٌ تراكميّة: أوجدْ ناتجَ كلٍّ ممّا يأتي (الدرس ٦-٤)', 50, [
      SX('٣٤', '(7أ^2-5)+(-3أ^2+10)'), SX('٣٥', '(8ن-2ن^2)+(4ن-6ن^2)'), SX('٣٦', '(3أ+4أ ب+3ب)-(2ب+5أ+8أ ب)')]],
    ['📚 مراجعةٌ تراكميّة: بسِّطْ كلًّا من العباراتِ الآتية (الدرس ٦-١)', 50, [
      SX('٣٧', '(-2ن^4)^3-3(-2ن^3)^4'), SX('٣٨', '(-3هـ^2)^3-2(-هـ^3)^2'), SX('٣٩', '2(-5ص^3)^2+(-3ص^3)^3')]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة): بسِّطْ كلًّا ممّا يأتي', 50, [
      SX('٤٠', '(-2ت^4)^3-3(-2ت^3)^4'), SX('٤١', '3(-6ن^4)^2+(-2ن^2)^2')]]] };
G.fmul = () => { const v = pick(['س', 'ص', 'ن', 'م']); const b = () => `${rr(1, 5) === 1 ? '' : rr(2, 6)}${v}${pick(['+', '-'])}${rr(1, 9)}`; return SX('', `(${b()})(${b()})`, { pre: GR, skill: 'fmul' }); };
G.pmul3 = () => { const v = pick(['س', 'ص', 'ن']); const t = () => `${nz(-4, 5)}${v}^2${pick(['+', '-'])}${rr(1, 6)}${v}${pick(['+', '-'])}${rr(1, 7)}`; return SX('', `(${rr(2, 4)}${v}${pick(['+', '-'])}${rr(1, 5)})(${t()})`.replace('(1', '(1'), { pre: GR, skill: 'pmul3' }); };
GN.fmul = 'ضربُ ثنائيّتَيْ حدّ'; GN.pmul3 = 'ضربُ ثنائيّةِ حدٍّ في ثلاثيّةِ حدود';

/* ═════════ ٦-٧ حالات خاصة من ضرب كثيرات الحدود (ص ٥١–٥٦) ═════════ */
const SQ = (tag, q, o = {}) => SX(tag, q, { pre: 'أوجدْ ناتجَ', ...o });
units['6-7'] = { kind: 'lesson', title: 'حالات خاصة من ضرب كثيرات الحدود', gens: ['sqs', 'dsq'], idea: 'أجدُ مربعَ مجموعِ حدّين ومربعَ الفرقِ بينهما، وأجدُ ناتجَ ضربِ مجموعِ حدّين في الفرقِ بينهما.',
  vocab: [['مربع المجموع', '(أ + ب)² = أ² + ٢أب + ب²'], ['مربع الفرق', '(أ − ب)² = أ² − ٢أب + ب²'], ['حاصل ضرب المجموع في الفرق', '(أ + ب)(أ − ب) = أ² − ب²'], ['المربع الكامل', 'ناتجُ مربعِ المجموعِ أو مربعِ الفرقِ بين حدّين (ثلاثيُّ الحدودِ الذي يشكّلُ مربّعًا كاملًا).']],
  intro: [{ h: 'لماذا؟ (لوحةُ الرمي)', p: 51, html: '<p>يريدُ محمدٌ تثبيتَ لوحةِ الرميِ بالسهامِ إلى لوحٍ خشبيٍّ مربّعِ الشكل. فإذا كان نصفُ قطرِ لوحةِ السهامِ هو (نق + ١٢)، فما مساحةُ لوحِ الخشبِ الذي يحتاجُ إليه؟ يعرفُ محمدٌ أنّ قطرَ لوحةِ السهامِ هو ٢(نق + ١٢) = ٢نق + ٢٤. فيكونُ طولُ كلِّ ضلعٍ من أضلاعِ المربعِ يساوي ٢نق + ٢٤. ولإيجادِ مساحةِ لوحِ الخشبِ يحتاجُ إلى إيجادِ مساحةِ المربع: م = (٢نق + ٢٤)².</p>' },
    { h: 'مربعُ مجموعِ حدّين', p: 51, html: '<p>بعضُ أزواجِ ثنائيّاتِ الحدِّ، كالمربّعاتِ مثل (٢نق + ٢٤)²، لها ناتجُ ضربٍ يتبعُ قاعدةً معيّنة. واستعمالُ هذه القاعدةِ يسهّلُ من عمليّةِ إيجادِ ناتجِ الضرب. فمربّعُ المجموعِ (أ + ب)² = (أ + ب)(أ + ب) هو أحدُ نواتجِ الضربِ تلك.</p><div class="card"><b>مفهومٌ أساسيّ: مربعُ مجموعِ حدّين</b><p>التعبيرُ اللفظيّ: مربعُ (أ + ب) هو مربعُ أ زائد مثلَيْ حاصلِ ضربِ أ في ب مضافًا إليه مربعُ ب.</p><p>الرموز: ' + PQ('(أ+ب)^2=(أ+ب)(أ+ب)=أ^2+2أ ب+ب^2') + '</p><p>مثال: ' + PQ('(س+4)^2=(س+4)(س+4)=س^2+8س+16') + '</p></div>' },
    { h: 'مربعُ الفرقِ بين حدّين', p: 52, html: '<p>ولإيجادِ قاعدةِ مربعِ الفرقِ بين حدّين، اكتبْ أ − ب على صورةِ أ + (−ب)، وربّعِ الناتجَ باستعمالِ قاعدةِ مربعِ مجموعِ حدّين.</p><div class="card"><b>مفهومٌ أساسيّ: مربعُ الفرقِ بين حدّين</b><p>مربعُ (أ − ب) هو مربعُ أ ناقص مثلَيْ حاصلِ ضربِ أ في ب مضافًا إليه مربعُ ب.</p><p>الرموز: ' + PQ('(أ-ب)^2=(أ-ب)(أ-ب)=أ^2-2أ ب+ب^2') + '</p><p>مثال: ' + PQ('(س-3)^2=(س-3)(س-3)=س^2-6س+9') + '</p></div><p><b>تنبيه:</b> تذكّرْ أنّ ناتجَ (س − ٧)² لا يساوي س² − ٤٩ أو س² + ٤٩؛ وأنّ (س − ٧)² = (س − ٧)(س − ٧) = س² − ١٤س + ٤٩.</p><p>يُسمّى ناتجُ مربعِ المجموعِ أو مربعِ الفرقِ بين حدّين بالمربعِ الكاملِ أو ثلاثيِّ الحدودِ الذي يشكّلُ مربّعًا كاملًا.</p>' },
    { h: '🟦 جرّبْ: مربعُ المجموعِ والفرقُ (إثراء)', tool: el => areaTool(el, 'س+4', 'س+4') },
    { h: 'حاصلُ ضربِ المجموعِ في الفرقِ بينهما', p: 53, html: '<p>سنرى الآنَ ناتجَ ضربِ مجموعِ حدّين في الفرقِ بينهما (أ + ب)(أ − ب). تذكّرْ أنه يمكنُ كتابةُ أ − ب على الصورةِ أ + (−ب). الحدّان الأوسطان كلٌّ منهما معكوسٌ جمعيٌّ للآخر، ومجموعُهما صفر. لذا فإنّ (أ + ب)(أ − ب) = أ² − أب + أب − ب² = أ² − ب².</p><div class="card"><b>مفهومٌ أساسيّ: ناتجُ ضربِ مجموعِ حدّين في الفرقِ بينهما</b><p>ناتجُ ضربِ (أ + ب)، (أ − ب) هو مربعُ أ ناقص مربعِ ب.</p><p>الرموز: ' + PQ('(أ+ب)(أ-ب)=أ^2-ب^2') + '</p></div>' }],
  examples: [
    EX('مثال ١: مربعُ مجموعِ حدّين', 51, `أوجدْ ناتجَ ${PQ('(3س+5)^2')}.`, [['مربعُ المجموع', PQ('(أ+ب)^2=أ^2+2أ ب+ب^2')], ['أ = ٣س ، ب = ٥', PQ('(3س+5)^2=(3س)^2+2(3س)(5)+(5)^2')], ['بسِّطْ (باستعمالِ طريقةِ التوزيعِ بالترتيب وتحقّقْ من حلّك)', PQ('=9س^2+30س+25')]]),
    CF(SQ('١ (أ)', '(8جـ+3د)^2', { p: 51 })), CF(SQ('١ (ب)', '(3س+4ص)^2', { p: 51 })),
    EX('مثال ٢: مربعُ الفرقِ بين حدّين', 52, `أوجدْ ناتجَ ${PQ('(2س-5ص)^2')}.`, [['مربعُ الفرق', PQ('(أ-ب)^2=أ^2-2أ ب+ب^2')], ['أ = ٢س ، ب = ٥ص', PQ('(2س-5ص)^2=(2س)^2-2(2س)(5ص)+(5ص)^2')], ['بسِّطْ', PQ('=4س^2-20س ص+25ص^2')]]),
    CF(SQ('٢ (أ)', '(6ب-1)^2', { p: 52 })), CF(SQ('٢ (ب)', '(أ-2ب)^2', { p: 52 })),
    EX('مثال ٣ (فيزياء)', 52, 'طولُ ضلعِ مكعّبِ ألمنيومٍ أقلُّ من طولِ ضلعِ مكعّبِ نحاسٍ بـ ٤ سم. اكتبْ معادلةً تمثّلُ مساحةَ سطحِ مكعّبِ الألمنيومِ بدلالةِ طولِ ضلعِ مكعّبِ النحاس.', [['ليكنْ جـ طولَ ضلعِ مكعّبِ النحاس', 'إذن طولُ ضلعِ مكعّبِ الألمنيوم = جـ − ٤'], ['مساحةُ السطح = ٦ل²', 'عوِّضْ عن ل بـ (جـ − ٤): ٦(جـ − ٤)²'], ['مربعُ الفرق', PQ('=6[جـ^2-2(4)(جـ)+4^2]')], ['بسِّطْ', PQ('=6(جـ^2-8جـ+16)=6جـ^2-48جـ+96')]]),
    CF(fld('٣ (حديقة)', 'لدى عمادٍ حديقةٌ طولُها وعرضُها ل مترًا، ويريدُ إضافةَ ٣ أمتارٍ إلى كلٍّ من الطولِ والعرض. أ) بيِّنْ كيف يمكنُ التعبيرُ عن مساحةِ الحديقةِ الجديدةِ بمربعِ ثنائيّةِ حدّ، واكتبْ مربعَ ثنائيّةِ الحدِّ السابقة. ب) أوجدْ مربعَ ثنائيّةِ الحدِّ السابقة.', [['أ) المساحةُ الجديدةُ = (   )²، اكتبْ القوسَ', null, 'fn', { fn: judgeP('ل+3', { free: true, paren: true }), show: PQ('ل+3'), kp: 'expr', w: '160px' }], ['ب) مربعُها', null, 'fn', { fn: judgeP('ل^2+6ل+9', { desc: 'ل' }), show: PQ('ل^2+6ل+9'), kp: 'expr', w: '200px' }]], { p: 52, sol: ['الطولُ الجديدُ (ل + ٣) والعرضُ (ل + ٣) ← المساحةُ (ل + ٣)²', '(ل + ٣)² = ل² + ٦ل + ٩'] })),
    EX('مثال ٤: ضربُ المجموعِ في الفرق', 53, `أوجدْ ناتجَ ${PQ('(2س^2+3)(2س^2-3)')}.`, [['حاصلُ ضربِ المجموعِ في الفرق', PQ('(أ+ب)(أ-ب)=أ^2-ب^2')], ['أ = ٢س² ، ب = ٣', PQ('(2س^2+3)(2س^2-3)=(2س^2)^2-(3)^2')], ['بسِّطْ', PQ('=4س^4-9')]]),
    CF(SQ('٤ (أ)', '(3ن+2)(3ن-2)', { p: 53 })), CF(SQ('٤ (ب)', '(4جـ-7د)(4جـ+7د)', { p: 53 }))],
  ex: [
    ['✅ تأكّد', 53, [
      SQ('١ (مثال ١)', '(س+5)^2'), SQ('٢ (مثال ٢)', '(أ-11)^2'), SQ('٣', '(2س+7ص)^2'), SQ('٤', '(3م-4)(3م-4)'), SQ('٥', '(جـ-4هـ)(جـ-4هـ)'), SQ('٦', '(3جـ+6د)^2'),
      fld('٧ (مثال ٣، ألعاب)', 'تحوي لعبةُ القرصِ الطائرِ قرصًا على شكلِ دائرةٍ نصفُ قطرِها (س + ٤) سم. أ) اكتبْ عبارةً تمثّلُ مساحةَ القرصِ الطائر. ب) إذا كان قطرُ القرصِ الطائرِ ٢٤ سم، فما مساحتُه؟ (ط ≈ ٣٫١٤)', [['أ) المساحةُ بدلالةِ ط', null, 'fn', { fn: judgeP('ط(س+4)^2', { free: true, paren: true }), show: PQ('ط(س+4)^2'), kp: 'expr', w: '200px' }], ['ب) المساحةُ (سم²)', 452.16]], { p: 53, sol: ['م = ط(س + ٤)² = ط(س² + ٨س + ١٦)', 'نصفُ القطرِ = ١٢ ← م = ٣٫١٤ × ١٤٤ = ٤٥٢٫١٦ سم²'] }),
      SQ('٨ (مثال ٤)', '(أ-3)(أ+3)'), SQ('٩', '(س+5)(س-5)'), SQ('١٠', '(6ص-7)(6ص+7)')]],
    ['✏️ تدرّبْ وحُلَّ المسائل', 54, [
      SQ('١١ (مثال ١، ٢)', '(أ+10)(أ-10)'), SQ('١٢', '(ب-6)(ب+6)'), SQ('١٣', '(هـ+7)^2'), SQ('١٤', '(س+6)^2'), SQ('١٥', '(م-8)^2'), SQ('١٦', '(9-2ص)^2'), SQ('١٧', '(2ب+3)^2'), SQ('١٨', '(5ن-2)^2'), SQ('١٩', '(8هـ-4ن)^2'),
      fld('٢٠ (مثال ٣، مصارعة)', 'تكونُ سجّادةُ المصارعةِ في العادةِ مربّعةَ الشكل، طولُ ضلعِها ١٢ مترًا تقريبًا، وتحتوي على دائرتين كما في الشكل المجاور. افترضْ أنّ نصفَ قطرِ الدائرةِ الداخليّةِ (ر) متر، وأنّ نصفَ قطرِ الدائرةِ الخارجيّةِ يزيدُ على نصفِ قطرِ الدائرةِ الداخليّةِ بـ ٣ أمتار. أ) اكتبْ عبارةً تمثّلُ مساحةَ الدائرةِ الكبرى. ب) اكتبْ عبارةً تمثّلُ مساحةَ جزءِ المربّعِ خارجَ الدائرةِ الكبرى.', [['أ) مساحةُ الدائرةِ الكبرى', null, 'fn', { fn: judgeP('ط(ر+3)^2', { free: true, paren: true }), show: PQ('ط(ر+3)^2'), kp: 'expr', w: '200px' }], ['ب) مساحةُ الجزءِ خارجَها', null, 'fn', { fn: judgeP('144-ط(ر+3)^2', { free: true, paren: true }), show: PQ('144-ط(ر+3)^2'), kp: 'expr', w: '230px' }]], { p: 54, sol: ['نصفُ قطرِ الدائرةِ الكبرى = ر + ٣ ← المساحةُ = ط(ر + ٣)²', 'مساحةُ المربّع = ١٢² = ١٤٤ ← الجزءُ خارجَها = ١٤٤ − ط(ر + ٣)²'] }),
      SQ('٢١ (مثال ٤)', '(ل+3)(ل-3)'), SQ('٢٢', '(4-س)(4+س)'), SQ('٢٣', '(2ك-5ر)(2ك+5ر)'), SQ('٢٤', '(3أ^2+7ب)(3أ^2-7ب)'),
      SQ('٢٥', '(5ص+7)^2'), SQ('٢٦', '(8-10أ)^2'), SQ('٢٧', '(3ن+12)(3ن-12)'), SQ('٢٨', '(4ب+أ)^2'), SQ('٢٩', '(3ك-5ر)^2'), SQ('٣٠', '(9د-2جـ)^2'), SQ('٣١', '(3أ^4-ب)(3أ^4+ب)'), SQ('٣٢', '(5س^2-ص^2)^2'), SQ('٣٣', '(8أ^2-9ب^3)(8أ^2+9ب^3)'), SQ('٣٤', '({3;4}ك+8)^2'), SQ('٣٥', '({2;5}ص-4)^2'), SQ('٣٦', '(7ع^2+5ص^2)(7ع^2-5ص^2)'), SQ('٣٧', '(م+4)(2م-3)(2م+3)'), SQ('٣٨', '(ر+2)(ر-5)(ر-2)(ر+5)'),
      XA('٣٩ (هندسة)', 'اكتبْ كثيرةَ حدودٍ تمثّلُ مساحةَ الشكلِ أدناه (مربّعان ضلعاهما س + ٢ وَ س − ١).', '2س^2+2س+5', { p: 54, sol: ['مساحةُ المربّعين = (س + ٢)² + (س − ١)² = س² + ٤س + ٤ + س² − ٢س + ١ = ٢س² + ٢س + ٥'] }),
      SQ('٤٠', '(جـ+د)(جـ+د)'), SQ('٤١', '(2أ-ب)^3'), SQ('٤٢', '(ف+جـ)(ف-جـ)(ف+جـ)'), SQ('٤٣', '(ك-م)(ك+م)(ك-م)'), SQ('٤٤', '(ن-ب)^2(ن+ب)'), SQ('٤٥', '(ك+ر)^2(ك-ر)'),
      open('٤٦ (تمثيلاتٌ متعدّدة)', 'سوف تكتشفُ في هذه المسألةِ قاعدةَ حاصلِ ضربِ مجموعِ حدّين في الفرقِ بينهما. ابدأْ بورقةِ مربّعات، وارمزْ إلى طولِ كلِّ ضلعٍ في المربّعِ بالرمزِ أ، ثم ارسمْ مربّعًا صغيرًا في إحدى زواياه، وارمزْ إلى طولِ ضلعِه بالرمزِ ب. أ) عدديًّا: أوجدْ مساحةَ كلِّ مربّع. ب) حسّيًّا: قصَّ المربّعَ الصغيرَ من الزاويةِ. ما مساحةُ الشكلِ المتبقّية؟ جـ) تحليليًّا: افصلِ المستطيلَ الصغيرَ السفليَّ، ثم دوِّرْه واسحبْه إلى جوارِ المستطيلِ العلويّ. ما طولُ المستطيلِ العلويِّ في التمثيلِ الجديد؟ وما عرضُه؟ وما مساحتُه؟ د) تحليليًّا: ما القاعدةُ التي توصّلتَ إليها من الفقرتين ب، جـ؟', 'أ) المساحتان: أ² و ب². ب) المساحةُ المتبقّية = أ² − ب². جـ) الطولُ = أ + ب ، العرضُ = أ − ب ، المساحةُ = (أ + ب)(أ − ب). د) (أ + ب)(أ − ب) = أ² − ب².', { p: 55 })]],

    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 55, [
      mcq('٤٧ (حدِّدِ العبارةَ المختلفة)', 'حدِّدِ العبارةَ المختلفةَ عن العباراتِ الثلاثِ الأخرى فيما يأتي: (٢جـ − د)(٢جـ − د) ، (٢جـ + د)(٢جـ − د) ، (٢جـ + د)(٢جـ + د) ، (جـ + د)(جـ + د).', ['(٢جـ − د)(٢جـ − د)', '(٢جـ + د)(٢جـ − د)', '(٢جـ + د)(٢جـ + د)', '(جـ + د)(جـ + د)'], 1, { p: 55, sol: ['الثلاثُ الأخرى مربّعاتٌ كاملةٌ (مربعُ ثنائيّةِ حدّ)، أمّا (٢جـ + د)(٢جـ − د) فهي حاصلُ ضربِ المجموعِ في الفرق'] }),
      open('٤٨ (تحدٍّ)', 'هل يوجدُ قاعدةٌ لمكعّبِ المجموع (أ + ب)³؟ أ) استقصِ إجابةَ هذا السؤالِ بإيجادِ ناتجِ: (أ + ب)(أ + ب)(أ + ب). ب) استعملِ القاعدةَ التي وجدتَها في الفرعِ أ لإيجادِ ناتجِ: (س + ٢)³.', 'أ) (أ + ب)³ = أ³ + ٣أ²ب + ٣أب² + ب³. ب) (س + ٢)³ = س³ + ٦س² + ١٢س + ٨.', { p: 55 }),
      num('٤٩ (تبرير)', 'أوجدْ قيمةَ جـ التي تجعلُ العبارةَ ٢٥س² − ٩٠س + جـ مربّعًا كاملًا.', 81, { p: 55, sol: ['(٥س − ٩)² = ٢٥س² − ٩٠س + ٨١ ← جـ = ٨١ (نصفُ الحدِّ الأوسطِ ٤٥ = ٥س × ٩ فيكونُ ٩² = ٨١)'] }),
      open('٥٠ (اكتب)', 'صفْ كيف تجدُ مربعَ مجموعِ حدّين ومربعَ الفرقِ بين حدّين، وكيف تجدُ ناتجَ ضربِ مجموعِ حدّين في الفرقِ بينهما.', 'مربعُ المجموعِ: أ² + ٢أب + ب² ؛ مربعُ الفرق: أ² − ٢أب + ب² ؛ المجموعُ × الفرق = أ² − ب².', { p: 55 })]],
    ['📝 تدريبٌ على اختبار', 56, [
      mcq('٥١', 'ما ناتجُ ضربِ (٢أ − ٣)(٢أ − ٣)؟', ['٤أ² + ١٢أ + ٩', '٤أ² + ٩', '٤أ² − ١٢أ − ٩', '٤أ² − ١٢أ + ٩'], 3, { p: 56, sol: ['(٢أ − ٣)² = ٤أ² − ١٢أ + ٩'] }),
      mcq('٥٢', 'يقطعُ مروانُ مسافةَ ٦ كلم في م دقيقةً بسيّارتِه. كم دقيقةً سيحتاجُ إليها لقطعِ ٣٠ كلم بهذا المعدّل؟', ['(٣/١٥)م', '١٨٠م', '٥م', 'م/٥'], 2, { p: 56, sol: ['المعدّلُ = ٦ كلم لكلِّ م دقيقة ← ٣٠ كلم تحتاجُ ٣٠ ÷ ٦ = ٥ أمثالِ الزمن ← ٥م دقيقة'] })]],
    ['📚 مراجعةٌ تراكميّة', 56, [
      SX('٥٣ (الدرس ٦-٦)', '(4هـ-3)(2هـ-7)', { pre: 'أوجدْ ناتجَ' }), SX('٥٤ (الدرس ٦-٥)', '3ب(6ب-4)+2({1;2}ب^2-3ب)', { pre: 'بسِّطِ العبارةَ' }),
      LNX('٥٥ (مهارةٌ سابقة)', 'اكتبْ معادلةَ المستقيمِ المارِّ بالنقطتين (١ ، ١) ، (٤ ، ٧) (بصيغةِ الميلِ والمقطع).', '2س-1', 'ص = ٢س − ١', { p: 56 })]],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة): حلِّلْ كلًّا من الأعدادِ التاليةِ إلى عواملِها الأوليّة', 56, [
      fnq('٥٦', 'حلِّلِ العددَ ٤٠ إلى عواملِه الأوليّة (اكتبْ مثل ٢×٢×٣).', FACT(40), '٢×٢×٢×٥', { p: 56, kp: 'num', sol: ['٤٠ = ٢ × ٢ × ٢ × ٥ = ٢³ × ٥'] }),
      fnq('٥٧', 'حلِّلِ العددَ ١٢٠ إلى عواملِه الأوليّة (اكتبْ مثل ٢×٢×٣).', FACT(120), '٢×٢×٢×٣×٥', { p: 56, kp: 'num', sol: ['١٢٠ = ٢³ × ٣ × ٥'] }),
      fnq('٥٨', 'حلِّلِ العددَ ٩٠٠ إلى عواملِه الأوليّة (اكتبْ مثل ٢×٢×٣).', FACT(900), '٢×٢×٣×٣×٥×٥', { p: 56, kp: 'num', sol: ['٩٠٠ = ٢² × ٣² × ٥²'] }),
      fnq('٥٩', 'حلِّلِ العددَ ١٦٥ إلى عواملِه الأوليّة (اكتبْ مثل ٢×٢×٣).', FACT(165), '٣×٥×١١', { p: 56, kp: 'num', sol: ['١٦٥ = ٣ × ٥ × ١١'] })]]] };
G.sqs = () => { const v = pick(['س', 'ص', 'ن', 'م']); const b = () => `${rr(1, 4) === 1 ? '' : rr(2, 7)}${v}${pick(['+', '-'])}${rr(1, 9)}`; return SQ('', `(${b()})^2`, { skill: 'sqs' }); };
G.dsq = () => { const v = pick(['س', 'ص', 'ن', 'م']); const a = `${rr(1, 3) === 1 ? '' : rr(2, 7)}${v}`; const b = rr(1, 9); return SQ('', `(${a}+${b})(${a}-${b})`, { skill: 'dsq' }); };
GN.sqs = 'مربعُ المجموعِ والفرق'; GN.dsq = 'المجموعُ في الفرق';

/* ═════════ التهيئة واختبار الفصل والاختبار التراكمي ═════════ */
const SUPD = '⁰¹²³⁴⁵⁶⁷⁸⁹'; const SUP = n => [...String(n)].map(c => SUPD[+c]).join('');
/** اكتبْ بالصيغةِ الأسّيّة: خياراتٌ محسوبةٌ بالكود */
function EXPM(tag, text, baseTxt, n, o = {}) { const cand = [`${baseTxt}${SUP(n)}`, `${baseTxt}${SUP(n - 1)}`, `${baseTxt}${SUP(n + 1)}`, `${n}${baseTxt}`]; const opts = [...new Set(cand)]; const P = mcq(tag, text, shuf(opts), 0, { sol: [`${text.replace(/^.*?:\s*/, '')} = ${cand[0]} (${AR(n)} مرّاتٍ كعاملٍ)`], ...o }); const c = cand[0]; P.ans.v = P.ans.opts.indexOf(c); P._mcq = { want: c }; return P; }
units.t6r = { kind: 'test', title: 'التهيئة', idea: 'أتأكّدُ من مهاراتِ الأسسِ والمساحةِ والحجمِ قبلَ الفصل.',
  ex: [['🧮 اختبارٌ سريع (مهارةٌ سابقة)', 11, [
    EXPM('١', 'اكتبْ بالصيغةِ الأسّيّة: ٤ × ٤ × ٤ × ٤ × ٤', '٤', 5, { p: 11 }), EXPM('٢', 'اكتبْ بالصيغةِ الأسّيّة: ب × ب × ب × ب × ب × ب', 'ب', 6, { p: 11 }),
    mcq('٣', 'اكتبْ بالصيغةِ الأسّيّة: م × م × م × ب × ب × ب × ب × ب × ب', ['م³ب⁶', 'م⁶ب³', 'م³ + ب⁶', '(مب)⁹'], 0, { p: 11, sol: ['م ثلاثُ مرّاتٍ و ب ستُّ مرّاتٍ ← م³ب⁶'] }),
    mcq('٤', 'اكتبْ بالصيغةِ الأسّيّة: ⅓ × ⅓ × ⅓ × ⅓ × ⅓ × ⅓ × ⅓ × ⅓', ['(⅓)⁸', '(⅓)⁷', '٨ × ⅓', '(⅛)³'], 0, { p: 11, sol: ['العاملُ ⅓ يتكرّرُ ٨ مرّاتٍ ← (⅓)⁸'] }),
    mcq('٥', 'اكتبْ بالصيغةِ الأسّيّة: (س/ص) × (س/ص) × (س/ص) × (س/ص) × (و/ع) × (و/ع)', ['(س/ص)⁴(و/ع)²', '(س/ص)²(و/ع)⁴', '(س/ص)⁶', '(سو/صع)⁶'], 0, { p: 11, sol: ['(س/ص) أربعُ مرّاتٍ و(و/ع) مرّتان ← (س/ص)⁴(و/ع)²'] }),
    VQ('٦', '2^3', { p: 11, pre: 'أوجدْ قيمةَ' }), VQ('٧', '(-5)^2', { p: 11, pre: 'أوجدْ قيمةَ' }), VQ('٨', '3^3', { p: 11, pre: 'أوجدْ قيمةَ' }), VQ('٩', '(-4)^3', { p: 11, pre: 'أوجدْ قيمةَ' }), VQ('١٠', '({2;3})^2', { p: 11, pre: 'أوجدْ قيمةَ' }), VQ('١١', '({1;2})^4', { p: 11, pre: 'أوجدْ قيمةَ' }),
    VQ('١٢ (مدرسة)', '({1;2})^5', { p: 11, text: 'إذا كان احتمالُ تخمينِ الإجابةِ الصحيحةِ عن ٥ أسئلةٍ من نوعِ الصوابِ والخطأِ هو (½)⁵، فعبّرْ عن هذا الاحتمالِ في صورةِ كسرٍ اعتياديٍّ دونَ استعمالِ الأسس.', sol: ['(½)⁵ = ١/٣٢'] }),
    num('١٣ (مساحةُ الدائرة)', 'أوجدْ مساحةَ الدائرةِ التي نصفُ قطرِها ٢ م (ط ≈ ٣٫١٤).', 12.56, { p: 11, unit: 'م²', sol: ['م = ط نق² = ٣٫١٤ × ٤ = ١٢٫٥٦ م²'] }),
    num('١٤ (مساحةُ المثلث)', 'أوجدْ مساحةَ المثلثِ القائمِ الذي طولا ضلعَيْ القائمةِ فيه ٩ سم و١٢ سم (وترُه ١٥ سم).', 54, { p: 11, unit: 'سم²', sol: ['م = ½ × ١٢ × ٩ = ٥٤ سم²'] }),
    num('١٥ (الحجم)', 'أوجدْ حجمَ متوازي المستطيلاتِ الذي أبعادُه ٣ سم و٥ سم و٧ سم.', 105, { p: 11, unit: 'سم³', sol: ['ح = ل × ض × ع = ٣ × ٥ × ٧ = ١٠٥ سم³'] })]]] };

/* ═════════ اختبار الفصل (ص ٥٧) ═════════ */
units.t6c = { kind: 'test', title: 'اختبار الفصل', idea: 'مراجعةُ الفصلِ السادسِ كاملًا.',
  ex: [['📝 اختبارُ الفصل', 57, [
    SX('١', '(س^2)(7س^8)', { pre: 'بسِّطْ' }), SX('٢', '(5أ^7 ب جـ^2)(-6أ^2 ب جـ^5)', { pre: 'بسِّطْ' }),
    mcq('٣ (اختيار من متعدّد)', 'عبِّرْ عن حجمِ المجسّمِ أدناه (مكعّبٌ طولُ ضلعِه س) كوحيدةِ حدّ:', ['س³', '٦س', '٦س³', 'س⁶'], 0, { p: 57, sol: ['الحجمُ = س × س × س = س³'] }),
    SX('٤', '(س+5)+(س^2-3س+7)', { pre: 'أوجدْ الناتجَ' }), SX('٥', '(7م-8ن^2+3ن)-(-2ن^2+4م-3ن)', { pre: 'أوجدْ الناتجَ' }),
    mcq('٦ (اختيار من متعدّد)', 'ترغبُ نوالُ في شراءِ سجّادٍ لغرفتين في منزلِها، أبعادُهما: (س + ٥) × (س − ٢) و(س + ٣) × س. فما المساحةُ الكليّةُ للمنطقةِ التي ستُغطّى بالسجّاد؟', ['س² + ٣س', 'س² + ٣س − ٥', '٢س² + ٦س − ١٠', '٨س + ١٢'], 2, { p: 57, sol: ['(س + ٥)(س − ٢) + س(س + ٣) = (س² + ٣س − ١٠) + (س² + ٣س) = ٢س² + ٦س − ١٠'] }),
    SX('٧', '{س^6 ص^8;س^2}', { pre: 'بسِّطْ مفترضًا أنّ أيَّ مقامٍ لا يساوي صفرًا' }), SX('٨', '({2أ^4 ب^3;جـ^6})^0', { pre: 'بسِّطْ مفترضًا أنّ أيَّ مقامٍ لا يساوي صفرًا' }), SX('٩', '{2س ص^-7;8س}', { pre: 'بسِّطْ مفترضًا أنّ أيَّ مقامٍ لا يساوي صفرًا' }),
    SX('١٠', 'أ(أ^2+2أ-10)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('١١', '(2أ-5)(3أ+5)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('١٢', '(س-3)(س^2+5س-6)', { pre: 'أوجدْ ناتجَ الضرب' }), SX('١٣', '(س+3)^2', { pre: 'أوجدْ ناتجَ الضرب' }), SX('١٤', '(2ب-5)(2ب+5)', { pre: 'أوجدْ ناتجَ الضرب' }),
    fld('١٥ (هندسة)', 'منشورٌ رباعيٌّ قاعدتُه مستطيلةٌ وأبعادُه هي: س ، س + ٣ ، ٢س + ٥. أ) أوجدْ حجمَ المنشورِ بدلالةِ س. ب) أوجدْ حجمَ المنشورِ بتعويضِ قيمتين لـ س (س = ١ ثم س = ٢)، وكيف تقارنُ بين الحجمين؟', [['أ) الحجم', null, 'fn', { fn: judgeP('2س^3+11س^2+15س', { desc: 'س' }), show: PQ('2س^3+11س^2+15س'), kp: 'expr', w: '240px' }], ['ب) الحجمُ عندَ س = ١', 28], ['الحجمُ عندَ س = ٢', 90]], { p: 57, sol: ['ح = س(س + ٣)(٢س + ٥) = ٢س³ + ١١س² + ١٥س', 'س = ١: ١ × ٤ × ٧ = ٢٨ ويطابقُ ٢ + ١١ + ١٥ = ٢٨', 'س = ٢: ٢ × ٥ × ٩ = ٩٠ ويطابقُ ١٦ + ٤٤ + ٣٠ = ٩٠ ← الحجمُ يزدادُ بزيادةِ س، والصيغتان متساويتان'] }),
    LEQ('١٦', '5(ن^2-3ن+2)', 'ن(5ن-2)', 'ن', { p: 57 }), LEQ('١٧', '3س(س+2)', '3(س^2-2)', 'س', { p: 57 }),
    XA('١٨ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلةِ في الشكلِ الآتي: مستطيلٌ بُعداه (٢س + ٥) و(٢س − ٥) يحتوي مستطيلًا غيرَ مظلّلٍ بُعداه (س + ٢) و(س − ٢).', '3س^2-21', { p: 57, sol: ['(٢س + ٥)(٢س − ٥) − (س + ٢)(س − ٢) = (٤س² − ٢٥) − (س² − ٤) = ٣س² − ٢١'] })]]] };

/* ═════════ الاختبار التراكمي (ص ٥٨–٥٩) ═════════ */
units.t6x = { kind: 'test', title: 'الاختبار التراكمي', idea: 'اختيارٌ من متعدّدٍ وإجاباتٌ قصيرةٌ ومطوّلةٌ تراجعُ الفصلَ السادس.',
  ex: [['اختيارٌ من متعدّد', 58, [
    mcq('١', 'عبِّرْ عن مساحةِ المثلثِ أدناه (قاعدتُه ٤ب³د² وارتفاعُه ٣ب²د⁵) في صورةِ وحيدةِ حدّ؟', ['١٢ب⁵د⁷', '١٢ب⁶د¹⁰', '٦ب⁶د¹⁰', '٦ب⁵د⁷'], 3, { p: 58, sol: ['م = ½ × ٤ب³د² × ٣ب²د⁵ = ٦ب⁵د⁷'] }),
    mcq('٢', 'بسِّطِ العبارةَ (٢ع²ل⁵ / ٣س⁴)³', ['٢ع⁶ل⁸ / ٣س⁷', '٨ع⁶ل¹⁵ / ٢٧س¹٢', '٨ع⁶ل⁸ / ٢٧س⁷', '٢ع⁶ل¹⁵ / ٣س¹٢'], 1, { p: 58, sol: ['(٢ع²ل⁵/٣س⁴)³ = ٨ع⁶ل¹⁵/٢٧س¹٢ (القوّةُ على القوّةِ: نضربُ الأسس)'] }),
    mcq('٣', 'إذا كانت مساحةُ المستطيلِ أدناه س² − ٩ وحدةً مربّعة (أحدُ بُعديه س + ٣)، فكم وحدةً عرضُه؟', ['س + ٣', 'س + ٩', 'س − ٩', 'س − ٣'], 3, { p: 58, sol: ['س² − ٩ = (س + ٣)(س − ٣) ← العرضُ س − ٣'] }),
    mcq('٤', 'عبِّرْ عن محيطِ المستطيلِ أدناه (بُعداه ٢س² − س + ٣ و س² − ٣س + ٤) بصورةِ كثيرةِ حدود.', ['٣س² − ٤س + ٧', '٣س² + س + ٧', '٦س² − ٨س + ١٤', '٦س² − ٤س + ٧'], 2, { p: 58, sol: ['المحيطُ = ٢[(٢س² − س + ٣) + (س² − ٣س + ٤)] = ٢(٣س² − ٤س + ٧) = ٦س² − ٨س + ١٤'] }),
    mcq('٥', 'أوجدْ ناتجَ طرحِ: (٧أ² − ٦أ − ٢) − (−٤أ³ + ٣أ² + ٥)', ['٤أ³ + ٤أ² − ٦أ − ٧', '١١أ² − ٣أ − ٧', '٤أ³ + ١٠أ² + ٦أ + ٣', '٤أ³ − ٧أ³ + ٣أ'], 0, { p: 58, sol: ['(٧أ² − ٦أ − ٢) + (٤أ³ − ٣أ² − ٥) = ٤أ³ + ٤أ² − ٦أ − ٧'] }),
    mcq('٦', 'بسِّطِ العبارةَ: هـ⁻³ل² / (هـ³ل⁻⁴)', ['هـ⁶/ل⁶', 'ل⁶/هـ⁶', 'ل²', 'هـ⁶ل⁶'], 1, { p: 58, sol: ['هـ⁻³⁻³ × ل²⁻⁽⁻⁴⁾ = هـ⁻⁶ل⁶ = ل⁶/هـ⁶'] })]],
    ['إجابةٌ قصيرة', 59, [
      fld('٧ (مزرعة)', 'يريدُ مزارعٌ زراعةَ قطعةِ الأرضِ المستطيلةِ المبيّنةِ في الشكل (عرضُها س متر وطولُها (١٨٠ − ٢س) متر). أ) اكتبْ كثيرةَ حدودٍ تعبّرُ عن مساحةِ الأرض. ب) أوجدْ مساحةَ قطعةِ الأرضِ إذا كان عرضُها ٤٠ مترًا.', [['أ) المساحة', null, 'fn', { fn: judgeP('-2س^2+180س', { desc: 'س' }), show: PQ('-2س^2+180س'), kp: 'expr', w: '220px' }], ['ب) المساحةُ (م²)', 4000]], { p: 59, sol: ['م = س(١٨٠ − ٢س) = ١٨٠س − ٢س² = −٢س² + ١٨٠س', 'س = ٤٠: ٤٠ × (١٨٠ − ٨٠) = ٤٠ × ١٠٠ = ٤٠٠٠ م²'] }),
      mcq('٨ (اكتشفِ المختلف)', 'أيُّ العباراتِ التاليةِ مختلفة؟ فسِّرْ إجابتَك.', ['(٣م − ٢ن)(٣م + ٢ن)', '(٣م + ٢ن)(٣م + ٢ن)', '(٣م + ٢ن)(٣م − ٢ن)'], 1, { p: 59, sol: ['الأولى والثالثةُ حاصلُ ضربِ المجموعِ في الفرقِ وناتجُهما ٩م² − ٤ن²؛ أمّا الثانيةُ فمربّعُ مجموعٍ وناتجُها ٩م² + ١٢م ن + ٤ن²'] }),
      XA('٩ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلةِ (دائرةٌ نصفُ قطرِها ٢س + ٥ يقعُ فيها مثلثٌ قائمٌ ساقاه س + ١ وَ س + ١، والمظلَّلُ هو الدائرةُ خارجَ المثلث).', 'ط(2س+5)^2-0.5(س+1)^2', { p: 59, free: true, paren: true, sol: ['مساحةُ الدائرةِ − مساحةُ المثلث = ط(٢س + ٥)² − ½(س + ١)²'] }),
      XA('١٠ (هندسة)', 'اكتبْ عبارةً تمثّلُ مساحةَ المنطقةِ المظلّلةِ (المثلثُ الصغيرُ القائمُ الذي ساقاه س وَ س).', '0.5س^2', { p: 59, sol: ['م = ½ × س × س = ½س²'] })]],
    ['إجابةٌ مطوّلة', 59, [
      fld('١١ (جناحُ نوم)', 'المخطّطُ يبيّنُ تفاصيلَ جناحِ نوم: العرضُ الكليُّ (٣س + ٤) والارتفاعُ الكليُّ (٢س + ١)، وفي الأعلى غرفةُ ملابسَ وحمّامٌ، وتحتَهما غرفةُ النوم. أ) أوجدْ مساحةَ الجناحِ كاملًا. ب) إذا كان عرضُ غرفةِ الملابسِ س وطولُها س + ١، فأوجدْ مساحتَها. جـ) أوجدْ مساحةَ الحمّام. د) أوجدْ مساحةَ غرفةِ النوم.', [['أ) مساحةُ الجناح', null, 'fn', { fn: judgeP('6س^2+11س+4', { desc: 'س' }), show: PQ('6س^2+11س+4'), kp: 'expr', w: '220px' }], ['ب) غرفةُ الملابس', null, 'fn', { fn: judgeP('س^2+س', { desc: 'س' }), show: PQ('س^2+س'), kp: 'expr', w: '200px' }], ['جـ) الحمّام', null, 'fn', { fn: judgeP('2س^2+6س+4', { desc: 'س' }), show: PQ('2س^2+6س+4'), kp: 'expr', w: '220px' }], ['د) غرفةُ النوم', null, 'fn', { fn: judgeP('3س^2+4س', { desc: 'س' }), show: PQ('3س^2+4س'), kp: 'expr', w: '200px' }]], { p: 59, sol: ['أ) (٣س + ٤)(٢س + ١) = ٦س² + ١١س + ٤', 'ب) س(س + ١) = س² + س', 'جـ) عرضُ الحمّامِ ٣س + ٤ − س = ٢س + ٤ وطولُه س + ١ ← (٢س + ٤)(س + ١) = ٢س² + ٦س + ٤', 'د) (٣س + ٤)(٢س + ١ − (س + ١)) = (٣س + ٤)(س) = ٣س² + ٤س', 'تحقّقْ: المجموعُ = (س² + س) + (٢س² + ٦س + ٤) + (٣س² + ٤س) = ٦س² + ١١س + ٤ ✓'] })]]] };

export default { units, gens: G, gnames: GN, skills: GN };
