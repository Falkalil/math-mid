// الفصل 9 — المعادلات الجذرية والمثلثات — الصف الثالث المتوسط (الجزء الثاني)
import { toW, parseNum, parseList, rnd, pick, shuf, ansInput } from './mathkit.js';
import { $, $$, star, toast, num, lst, mcq, ch, open, fld, fnq, tbl, txt, pfq } from './engine.js';
const AR = s => String(s).replace(/\d/g, d => '٠١٢٣٤٥٦٧٨٩'[d]).replace(/\./g, '٫'); // فاصلةٌ عشريّةٌ عربيّة «٫»

/* ═════════ ١) عرضُ العباراتِ الجذريّة ═════════
   الصيغة: √٢ جذرٌ تربيعيّ، √(…) جذرٌ لعبارة، ∛ ∜ ⁵√ جذورٌ بدليل، {أ;ب} كسرٌ مُكدَّس، |…| قيمةٌ مطلقة، ^ أسّ، ضربٌ ضمنيّ (٣√٢)
   المعاملُ يُكتبُ قبل الجذر (فيظهرُ على يمينِه كما في الكتاب) */
const SUPD = '⁰¹²³⁴⁵⁶⁷⁸⁹';
const OPS = { '+': '+', '-': '−', '−': '−', '*': '×', '×': '×', '·': '×', '/': '÷', '÷': '÷', '=': '=', '<': '<', '>': '>', '≤': '≤', '≥': '≥', '≠': '≠', '≈': '≈', '±': '±' };
function splitTop(s, ch1) { let d = 0; for (let i = 0; i < s.length; i++) { const c = s[i]; if (c === '{' || c === '(') d++; else if (c === '}' || c === ')') d--; else if (c === ch1 && !d) return [s.slice(0, i), s.slice(i + 1)]; } return null; }
function matchEnd(s, i, o, c) { let d = 0; for (let j = i; j < s.length; j++) { if (s[j] === o) d++; else if (s[j] === c) { d--; if (!d) return j; } } return s.length - 1; }
function rh(s) {
  s = String(s).replace(/<=/g, '≤').replace(/>=/g, '≥').replace(/∛/g, '³√').replace(/∜/g, '⁴√');
  let h = '', i = 0, prev = '';
  while (i < s.length) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    let idx = '';
    if (SUPD.includes(c)) { let j = i; while (SUPD.includes(s[j])) { idx += SUPD.indexOf(s[j]); j++; } if (s[j] === '√') i = j; else { h += `<sup>${AR(idx)}</sup>`; i = j; prev = 'x'; continue; } }
    if (s[i] === '√') {
      i++; let inner;
      if (s[i] === '(') { const e = matchEnd(s, i, '(', ')'); inner = s.slice(i + 1, e); i = e + 1; }
      else if (s[i] === '{') { const e = matchEnd(s, i, '{', '}'); inner = s.slice(i, e + 1); i = e + 1; }
      else { const m = /^(\d+(?:\.\d+)?|[ء-ي]ـ?(?:\^\d+)?)/.exec(s.slice(i)); inner = m ? m[1] : ''; i += m ? m[1].length : 0; }
      h += `<span class="rd">${idx ? `<sup class="ri">${AR(idx)}</sup>` : ''}<i class="rs">√</i><span class="rb">${rh(inner)}</span></span>`; prev = 'r'; continue;
    }
    if (c === '{') { const e = matchEnd(s, i, '{', '}'); const inner = s.slice(i + 1, e), p = splitTop(inner, ';'); i = e + 1; h += p ? `<span class="fr"><b>${rh(p[0])}</b><b>${rh(p[1])}</b></span>` : rh(inner); prev = 'f'; continue; }
    let m;
    if ((m = /^\d+(?:\.\d+)?/.exec(s.slice(i)))) { h += `<b class="n">${AR(m[0])}</b>`; i += m[0].length; prev = 'n'; continue; }
    if (/[ء-ي]/.test(c)) { i++; if (s[i] === 'ـ') i++; h += `<b class="n v">${c === 'ج' ? 'جـ' : c === 'ه' ? 'هـ' : c}</b>`; prev = 'v'; continue; }
    if (c === '^') { i++; let sg = ''; let t = s.slice(i); if ((m = /^\(([-−]?)(\d+)\)/.exec(t))) { sg = m[1] ? '−' : ''; h += `<sup>${sg}${AR(m[2])}</sup>`; i += m[0].length; } else if ((m = /^([-−]?)(\d+)/.exec(t))) { h += `<sup>${m[1] ? '−' : ''}${AR(m[2])}</sup>`; i += m[0].length; } continue; }
    if (c === '(' || c === ')') { h += `<i class="pr">${c}</i>`; i++; prev = c; continue; }
    if (c === '|') { h += '<i class="pr abs">|</i>'; i++; prev = '|'; continue; }
    if ((c === '-' || c === '−') && (prev === '' || /^[-−+*×\/÷=<>≤≥≠(±]$/.test(prev))) { h += '<i class="op neg">−</i>'; i++; prev = '-'; continue; }
    if (OPS[c]) { h += `<i class="op">${OPS[c]}</i>`; i++; prev = c; continue; }
    h += `<b class="n">${c}</b>`; i++; prev = 'x';
  }
  return h;
}
const PQ = s => `<span class="mx">${rh(s)}</span>`;
if (typeof document !== 'undefined' && !document.getElementById('g9ch9css')) {
  const st = document.createElement('style'); st.id = 'g9ch9css';
  st.textContent = `.rd{display:inline-block;white-space:nowrap;direction:rtl;unicode-bidi:isolate}.rd .rs{font-style:normal;font-size:1.3em;line-height:1;vertical-align:-.06em;margin:0 0 0 -.05em}.rd .rb{display:inline-block;border-top:2px solid currentColor;padding:0 .18em;line-height:1.3}.rd .ri{font-size:.6em;vertical-align:.8em;margin-left:-.35em}.g9t{background:#fff;border-radius:14px;padding:8px;margin:6px 0}.g9t svg{width:100%;max-width:440px;display:block;margin:6px auto;touch-action:none;direction:ltr;background:#fff;border:1px solid #cfd8e3;border-radius:10px}.g9t .row{gap:10px;flex-wrap:wrap}.g9t input[type=range]{width:min(260px,70%)}.g9t .out{line-height:2;text-align:center}`;
  document.head.appendChild(st);
}
export const CHK = [];

/* ═════════ ٢) محرّكُ العباراتِ الجذريّة: تحليلٌ وتقويمٌ عدديّ وفحصُ «أبسطِ صورة» ═════════ */
function rtok(src) {
  const s = toW(String(src)).replace(/[−–—]/g, '-').replace(/[×·*]/g, '*').replace(/÷/g, '/').replace(/٫/g, '.').replace(/ـ/g, '').replace(/∛/g, '³√').replace(/∜/g, '⁴√');
  const T = [];
  for (let i = 0; i < s.length;) {
    const c = s[i];
    if (/\s/.test(c)) { i++; continue; }
    if (/[\d.]/.test(c)) { let j = i; while (j < s.length && /[\d.]/.test(s[j])) j++; const v = parseFloat(s.slice(i, j)); if (isNaN(v)) throw new Error('n'); T.push({ t: 'n', v }); i = j; }
    else if (SUPD.includes(c)) { let j = i, d = ''; while (j < s.length && SUPD.includes(s[j])) { d += SUPD.indexOf(s[j]); j++; } if (s[j] !== '√') throw new Error('s'); T.push({ t: 'r', k: +d }); i = j + 1; }
    else if (c === '√') { T.push({ t: 'r', k: 2 }); i++; }
    else if (/[ء-ي]/.test(c)) { T.push({ t: 'v', v: c }); i++; }
    else if ('+-*/^(){};|'.includes(c)) { T.push({ t: c }); i++; }
    else throw new Error('x');
  }
  return T;
}
function rparse(src) {
  const T = rtok(src); let i = 0, ab = 0; const pk = () => T[i], nx = () => T[i++];
  const st = t => t && (t.t === 'n' || t.t === 'v' || t.t === 'r' || t.t === '(' || t.t === '{' || (t.t === '|' && !ab));
  const bad = () => { throw new Error('p'); };
  function expr() { let a = term(); while (pk() && (pk().t === '+' || pk().t === '-')) { const o = nx().t; a = { k: o === '+' ? 'add' : 'sub', a, b: term() }; } return a; }
  function term() { let a = unary(); for (;;) { const t = pk(); if (t && (t.t === '*' || t.t === '/')) { nx(); a = { k: t.t === '*' ? 'mul' : 'div', a, b: unary() }; } else if (st(t)) a = { k: 'mul', a, b: power(), imp: 1 }; else break; } return a; }
  function unary() { if (pk() && pk().t === '-') { nx(); return { k: 'neg', a: unary() }; } if (pk() && pk().t === '+') { nx(); return unary(); } return power(); }
  function power() { let b = atom(); while (pk() && pk().t === '^') { nx(); let sg = 1, par = 0; if (pk() && pk().t === '(') { nx(); par = 1; } if (pk() && pk().t === '-') { nx(); sg = -1; } const e = nx(); if (!e || e.t !== 'n') bad(); let ex = sg * e.v; if (par) { if (pk() && pk().t === '/') { nx(); const d = nx(); if (!d || d.t !== 'n') bad(); ex /= d.v; } if (!pk() || pk().t !== ')') bad(); nx(); } b = { k: 'pow', a: b, e: ex }; } return b; }
  function atom() { const t = nx(); if (!t) bad();
    if (t.t === 'n') return { k: 'num', v: t.v }; if (t.t === 'v') return { k: 'var', v: t.v };
    if (t.t === 'r') return { k: 'rad', idx: t.k, a: power() };
    if (t.t === '(') { const e = expr(); if (!pk() || pk().t !== ')') bad(); nx(); return { k: 'par', a: e }; }
    if (t.t === '{') { const a = expr(); if (!pk() || pk().t !== ';') bad(); nx(); const b = expr(); if (!pk() || pk().t !== '}') bad(); nx(); return { k: 'div', a, b, frac: 1 }; }
    if (t.t === '|') { ab++; const e = expr(); ab--; if (!pk() || pk().t !== '|') bad(); nx(); return { k: 'abs', a: e }; }
    bad(); }
  const r = expr(); if (i < T.length) bad(); return r;
}
function reval(n, env) {
  switch (n.k) {
    case 'num': return n.v; case 'var': return env[n.v] === undefined ? NaN : env[n.v]; case 'par': return reval(n.a, env); case 'neg': return -reval(n.a, env);
    case 'add': return reval(n.a, env) + reval(n.b, env); case 'sub': return reval(n.a, env) - reval(n.b, env);
    case 'mul': return reval(n.a, env) * reval(n.b, env); case 'div': return reval(n.a, env) / reval(n.b, env);
    case 'pow': return Math.pow(reval(n.a, env), n.e); case 'abs': return Math.abs(reval(n.a, env));
    case 'rad': { const x = reval(n.a, env); if (n.idx % 2) return Math.sign(x) * Math.pow(Math.abs(x), 1 / n.idx); return x < 0 ? NaN : Math.pow(x, 1 / n.idx); }
  }
  return NaN;
}
function rvars(n, o = new Set()) { if (n.k === 'var') o.add(n.v); else { if (n.a) rvars(n.a, o); if (n.b) rvars(n.b, o); } return o; }
const near = (x, y) => Math.abs(x - y) <= 1e-8 * Math.max(1, Math.abs(x), Math.abs(y));
function reqv(A, B, D, both) {
  const vs = [...new Set([...rvars(A), ...rvars(B), ...(D ? rvars(D) : [])])];
  if (!vs.length) { const x = reval(A, {}), y = reval(B, {}); return isFinite(x) && isFinite(y) && near(x, y); }
  let ok = 0; const mag = [0.7, 1.3, 2, 3.1, 4.7, 1.9, 2.6];
  for (let t = 0; t < 400 && ok < 6; t++) { const env = {}; vs.forEach(v => env[v] = mag[Math.floor(Math.random() * mag.length)] * (Math.random() < .5 ? -1 : 1)); const y = reval(B, env); if (!isFinite(y)) continue; if (D && !isFinite(reval(D, env))) continue; const x = reval(A, env); if (!isFinite(x)) { if (both) continue; return false; } if (!near(x, y)) return false; ok++; }
  return ok >= 3;
}
const gcdN = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
const sqfree = n => { for (let k = 2; k * k <= n; k++) if (n % (k * k) === 0) return false; return true; };
function flat(n, sg = 1, o = []) { if (n.k === 'par') return flat(n.a, sg, o); if (n.k === 'add') { flat(n.a, sg, o); flat(n.b, sg, o); } else if (n.k === 'sub') { flat(n.a, sg, o); flat(n.b, -sg, o); } else if (n.k === 'neg') flat(n.a, -sg, o); else o.push(n); return o; }
const isSum = n => { while (n.k === 'par') n = n.a; return n.k === 'add' || n.k === 'sub'; };
function facs(n, den, o) { if (n.k === 'par' && !isSum(n.a)) return facs(n.a, den, o); if (n.k === 'mul') { facs(n.a, den, o); facs(n.b, den, o); } else if (n.k === 'div') { facs(n.a, den, o); facs(n.b, !den, o); } else if (n.k === 'neg') facs(n.a, den, o); else o.push({ n, den }); return o; }
function termKey(n) {
  const F = facs(n, false, []); let nn = 0, nd = 0, vn = [], rad = 0, key = [], cn = 1, cd = 1;
  for (const { n: f, den } of F) {
    if (f.k === 'num') { if (den) { nd++; cd = f.v; } else { nn++; cn = f.v; } if (!Number.isInteger(f.v) && (den || F.some(x => x.den))) return null; }
    else if (f.k === 'var' || (f.k === 'pow' && f.a.k === 'var' && Number.isInteger(f.e))) { key.push(['v', f.k === 'var' ? f.v : f.a.v, den ? -(f.k === 'var' ? 1 : f.e) : (f.k === 'var' ? 1 : f.e)]); }
    else if (f.k === 'abs' && f.a.k === 'var' || (f.k === 'abs' && f.a.k === 'pow' && f.a.a.k === 'var')) { key.push(['a', f.a.k === 'var' ? f.a.v : f.a.a.v, f.a.k === 'var' ? 1 : f.a.e]); }
    else if (f.k === 'pow' && f.a.k === 'abs' && f.a.a.k === 'var') key.push(['a', f.a.a.v, f.e]);
    else if (f.k === 'rad') { if (den || f.idx !== 2) return null; rad++; const R = facs(f.a, false, []); let nr = 0, seen = new Set(); const rk = []; for (const { n: g, den: d2 } of R) { if (d2) return null; if (g.k === 'num') { if (!Number.isInteger(g.v) || g.v < 2 || !sqfree(g.v)) return null; nr++; rk.push('n' + g.v); } else if (g.k === 'var') { if (seen.has(g.v)) return null; seen.add(g.v); rk.push('v' + g.v); } else return null; } if (nr > 1) return null; key.push(['r', rk.sort().join('')]); }
    else return null;
  }
  if (nn > 1 || nd > 1 || rad > 1) return null; if (nn && nd && (!Number.isInteger(cn) || gcdN(cn, cd) !== 1)) return null; if (!nn && nd && cd === 1) return null;
  const vs = key.filter(k => k[0] !== 'r'); const seenV = new Set(); for (const k of vs) { const id = k[0] + k[1]; if (seenV.has(id)) return null; seenV.add(id); }
  return { key: key.map(k => k.join(':')).sort().join('|'), cn, cd };
}
function rsimple(A) {
  let n = A; while (n.k === 'par' || n.k === 'neg') n = n.a;
  if (n.k === 'div' && n.b.k === 'num' && Number.isInteger(n.b.v) && isSum(n.a)) { const L = flat(n.a), ks = L.map(termKey); if (ks.some(k => !k)) return false; if (new Set(ks.map(k => k.key)).size !== ks.length) return false; let g = n.b.v; ks.forEach(k => { g = gcdN(g, k.cn); }); return g === 1; }
  const L = flat(n), ks = L.map(termKey); if (ks.some(k => !k)) return false; return new Set(ks.map(k => k.key)).size === ks.length;
}
const RMSG = 'اكتبِ العبارةَ بمفتاحِ الجذر √ (مثل ٣√٢ أو √(١٨))، والكسرَ بالشرطةِ /، وضعْ ما يلزمُ بين الأقواس.';
const NOTSIMPLE = 'القيمةُ صحيحة، لكنّ العبارةَ ليستْ في <b>أبسطِ صورة</b>: لا عاملَ مربّعًا كاملًا تحتَ الجذر، ولا كسرَ تحتَه، ولا جذرَ في المقام، وتُجمعُ الحدودُ المتشابهة.';
const safeParse = raw => { try { return rparse(raw); } catch (e) { return null; } };
const judgeR = (want, o = {}) => { const W = rparse(want); return raw => { raw = String(raw || '').trim(); if (!raw) return { empty: true }; const A = safeParse(raw); if (!A) return { empty: true, msg: RMSG }; let eq = false; try { eq = reqv(A, W, o.q ? rparse(o.q) : null); } catch (e) {} if (!eq) return { ok: false, msg: o.wrong || '' }; if (!o.free && !rsimple(A)) return { ok: false, msg: NOTSIMPLE }; return { ok: true }; }; };
const dn = (v, d = 2) => { let s = (Math.round(v * 10 ** d) / 10 ** d).toFixed(d); return AR(s.replace('-', '−')).replace(',', '٫'); };
const rnum = (v, d) => Math.round(v * 10 ** d) / 10 ** d;
/** قيمةٌ عدديّة: عددٌ عشريٌّ مقرَّبٌ إلى d منازل، أو عبارةٌ جذريّةٌ مكافئةٌ بأبسطِ صورة */
const judgeV = (val, o = {}) => raw => { raw = String(raw || '').trim(); if (!raw) return { empty: true }; const A = safeParse(raw); if (!A) return { empty: true, msg: RMSG };
  const x = reval(A, {}); if (!isFinite(x)) return { empty: true, msg: 'اكتبْ عددًا أو عبارةً جذريّةً بلا متغيّرات.' };
  const hasRad = /[√∛∜]/.test(raw); const d = o.dec === undefined ? 2 : o.dec;
  if (hasRad) { if (o.exact === false) return { ok: false, msg: 'اكتبْ القيمةَ عددًا عشريًّا مقرَّبًا.' }; if (!near(x, val)) return { ok: false, msg: '' }; if (!rsimple(A)) return { ok: false, msg: NOTSIMPLE }; return { ok: true }; }
  const ok = Math.abs(x - val) <= 0.5 * 10 ** -d + 1e-9; return { ok, msg: ok ? '' : (Math.abs(x - val) < 0.5 * 10 ** -d * 3 ? `قرِّبْ إلى ${d ? 'أقربِ ' + (d === 1 ? 'جزءٍ من عشرة' : d === 2 ? 'جزءٍ من مئة' : AR(d) + ' منازلَ عشريّة') : 'أقربِ عددٍ كلّيّ'}.` : '') }; };
const RX = (tag, text, want, o = {}) => { const P = fnq(tag, text, judgeR(want, o), o.show || PQ(want), { kp: 'rad', hints: o.hints || ['حلِّلِ العددَ تحتَ الجذرِ إلى عاملٍ مربّعٍ كاملٍ في عاملٍ آخر، ثم أخرجِ جذرَ المربّعِ الكامل.'], sol: o.sol, ...(o.p ? { p: o.p } : {}) }); P.ans.w = o.w || '240px'; P._w = want; if (o.q) CHK.push({ tag, q: o.q, want, simple: !o.free }); return P; };
const VX = (tag, text, val, o = {}) => { const P = fnq(tag, text, judgeV(val, o), o.show || (o.ex ? PQ(o.ex) + ' ≈ ' : '') + dn(val, o.dec === undefined ? 2 : o.dec) + (o.unit ? ' ' + o.unit : ''), { kp: 'rad', hints: o.hints, sol: o.sol, ...(o.p ? { p: o.p } : {}) }); P.ans.w = '200px'; P._w = String(rnum(val, o.dec === undefined ? 2 : o.dec)); CHK.push({ tag, val, exactExpr: o.ex }); return P; };
/** سؤالُ «بسِّطْ»: q عبارةٌ، want الناتج بأبسط صورة؛ يُتحقَّقُ التكافؤُ آليًّا */
const SB = (tag, q, want, o = {}) => RX(tag, `${o.pre || 'بسِّطْ'}: ${PQ(o.disp || q)}`, want, { q, sol: o.sol || [`${PQ(o.disp || q)} = ${PQ(want)}`], ...o });
const EX = (tag, p, text, ws, o = {}) => ({ tag, p, text, ws, ans: { type: 'open', v: '' }, ...o });
const CF = (q, o = {}) => ({ ...q, tag: o.tag || (q.tag ? 'تحقّق ' + q.tag : 'تحقّق من فهمك'), cfu: true, p: o.p });
const rr = (a, b) => rnd(a, b), nz = (a, b) => { let v = 0; while (!v) v = rnd(a, b); return v; };
const at = (p, list) => list.map(P => ({ ...P, p: P.p || p }));
const units = {}, G = {}, GN = {};
/** لوحةُ الإدخال: √ ( ) / ^ | وحروفُ المتغيّراتِ الواردةُ في السؤال */
if (typeof document !== 'undefined' && !window.__g9ch9kp) { window.__g9ch9kp = 1;
  document.addEventListener('focusin', e => { const t = e.target; if (!t.matches || !t.matches('input.ans') || t.dataset.kp !== 'rad') return; const kx = document.querySelector('#kp .kx'); if (!kx) return; const have = new Set([...kx.querySelectorAll('button')].map(b => b.dataset.k));
    const add = k => { if (!have.has(k)) { have.add(k); kx.insertAdjacentHTML('afterbegin', `<button type="button" data-k="${k}">${k === '^' ? 'أُس' : k}</button>`); } };
    const pc = t.closest('.pc'); const vars = pc ? [...new Set([...pc.querySelectorAll('.ptext .v')].map(b => b.textContent.replace('ـ', '')))] : [];
    ['|', '^', '/', ')', '(', '+', '√'].forEach(add); vars.reverse().forEach(add); });
}

/* ═════════ ٣) أدواتٌ ومساعدات ═════════ */
const simp = n => { let k = 1, m = n; for (let f = 2; f * f <= m; f++) while (m % (f * f) === 0) { m /= f * f; k *= f; } return [k, m]; };
const rad = (c, n) => { const [k, m] = simp(n); const cc = c * k; return m === 1 ? String(cc) : (cc === 1 ? '' : cc === -1 ? '-' : String(cc)) + '√' + m; };
/** تعبيرٌ عن ما بعد الإخراج: مجموع حدودٍ جذريّةٍ {n:معامل} */
const radSum = (terms) => { const M = {}; terms.forEach(([c, n]) => { const [k, m] = simp(n); M[m] = (M[m] || 0) + c * k; }); const keys = Object.keys(M).map(Number).filter(m => M[m]).sort((a, b) => a - b); if (!keys.length) return '0'; return keys.map((m, i) => { const c = M[m]; const body = m === 1 ? String(Math.abs(c)) : (Math.abs(c) === 1 ? '' : String(Math.abs(c))) + '√' + m; return (c < 0 ? '-' : (i ? '+' : '')) + body; }).join(''); };
const FQ = (tag, text, poly, want, o = {}) => { const W = want ? rparse(want) : null, O = rparse(poly); const cnt = n => { while (n.k === 'par') n = n.a; if (n.k === 'mul') return cnt(n.a) + cnt(n.b); if (n.k === 'pow') { let b = n.a; while (b.k === 'par') b = b.a; return (b.k === 'add' || b.k === 'sub') ? n.e : 0; } return (n.k === 'add' || n.k === 'sub') ? 1 : 0; }; const top = n => { while (n.k === 'par') n = n.a; return n.k; };
  const P = fnq(tag, text, raw => { raw = String(raw || '').trim(); if (!raw) return { empty: true }; if (o.prime) return { ok: /أولي/.test(raw) }; const A = safeParse(raw); if (!A) return { empty: true, msg: 'اكتبِ العواملَ بأقواسٍ مثل (س−٣)(س+٣).' }; if (!reqv(A, O)) return { ok: false, msg: '' }; if (top(A) === 'add' || top(A) === 'sub') return { ok: false, msg: 'القيمةُ صحيحة لكنّها ليستْ محلَّلةً؛ اكتبْها حاصلَ ضربِ عوامل.' }; return { ok: o.prime ? false : cnt(A) === cnt(W), msg: cnt(A) === cnt(W) ? '' : 'التحليلُ صحيحٌ لكنّه غيرُ تامّ؛ حلِّلْ أكثر.' }; }, o.prime ? 'أوّليّة' : PQ(want), { kp: 'rad', sol: [o.prime ? 'كثيرةُ حدودٍ أوّليّة' : `${PQ(poly)} = ${PQ(want)}`] }); P.ans.w = '240px'; return P; };
const eqSolve = (tag, text, sols, o = {}) => lst(tag, text, sols, { unordered: true, sol: o.sol, ...o });
/** أداةٌ: تبسيطُ جذرٍ تربيعيٍّ لعددٍ كلّيّ */
function simplifyTool(el, n0 = 80) {
  el.innerHTML = `<div class="g9t"><div class="row c"><label>اكتبْ عددًا كلّيًّا (٢–٩٩٩٩) <input class="ans sn" type="number" min="2" max="9999" value="${n0}" style="width:110px"></label></div><div class="out"></div></div>`;
  const draw = () => { const n = +toW($('.sn', el).value), o = $('.out', el); if (!Number.isInteger(n) || n < 2 || n > 9999) { o.textContent = 'اكتبْ عددًا كلّيًّا بين ٢ و ٩٩٩٩.'; return; }
    const f = []; let m = n; for (let d = 2; m > 1;) { if (m % d === 0) { f.push(d); m /= d; } else d++; } const [k, r] = simp(n);
    o.innerHTML = `<div>${PQ('√' + n)} = ${PQ('√(' + f.join('×') + ')')}</div><div>${k > 1 ? `نُخرجُ كلَّ عاملٍ مكرَّرٍ مرّتين: ${f.length ? '' : ''}` : 'لا يوجدُ عاملٌ مربّعٌ كاملٌ غيرُ ١'}</div><div><b>${PQ('√' + n)} = ${PQ(r === 1 ? String(k) : (k > 1 ? k : '') + '√' + r)}</b> ${r === 1 ? '(جذرٌ تربيعيٌّ كامل)' : ''}</div><div class="meta">القيمةُ التقريبيّة ≈ ${dn(Math.sqrt(n), 3)}</div>`; };
  $('.sn', el).oninput = draw; draw();
}

/* ═════════ التهيئة للفصل ٩ (ص ١٤١) ═════════ */
const V2 = (tag, n) => VX(tag, `أوجدِ الجذرَ التربيعيَّ لـ ${n}، مقرِّبًا الجوابَ إلى أقربِ جزءٍ من مئة: ${PQ('√' + n)}`, Math.sqrt(n), { dec: 2, exact: false, ex: '√' + n, sol: [`${PQ('√' + n)} ≈ ${dn(Math.sqrt(n))}`] });
units.t9r = { kind: 'test', title: 'التهيئةُ للفصل ٩', idea: 'مراجعةُ الجذورِ التربيعيّةِ وتبسيطِ العباراتِ الجبريّةِ وحلِّ المعادلاتِ التربيعيّةِ والتناسب.',
  ex: [['📝 اختبارٌ سريع', 141, at(141, [
    V2('١ (مهارة سابقة)', 82), V2('٢', 26), V2('٣', 15), V2('٤', 99),
    num('٥ (صندوق الرمل)', 'إذا صنعَ إسحاقُ صندوقًا رمليًّا قاعدتُه مربّعةُ الشكلِ مساحتُها ١٠٠ قدمٍ مربّعة، فما طولُ ضلعِ قاعدةِ الصندوق؟', 10, { unit: 'قدمًا', sol: ['√١٠٠ = ١٠'] }),
    RX('٦ (مهارة سابقة)', `بسِّطِ العبارة: ${PQ('(21س+15ص)-(9س-4ص)')}`, '12س+19ص', { free: true, q: '(21س+15ص)-(9س-4ص)' }),
    RX('٧', `بسِّطِ العبارة: ${PQ('13س-5ص+2ص')}`, '13س-3ص', { free: true, q: '13س-5ص+2ص' }),
    RX('٨', `بسِّطِ العبارة: ${PQ('(10أ-5ب)+(6أ+5ب)')}`, '16أ', { free: true, q: '(10أ-5ب)+(6أ+5ب)' }),
    RX('٩', `بسِّطِ العبارة: ${PQ('6م+5ن+4-3م-2ن+6')}`, '3م+3ن+10', { free: true, q: '6م+5ن+4-3م-2ن+6' }),
    eqSolve('١٠ (الدرسان ٨-٣ و٨-٤)', 'حُلَّ المعادلةَ ٢س² − ٤س = ٠ (اكتبِ الحلَّيْن مفصولَيْنِ بفاصلة).', [0, 2], { sol: ['٢س(س − ٢) = ٠ ← س = ٠ أو س = ٢'] }),
    eqSolve('١١', 'حُلَّ المعادلةَ ٢س² + ٧س − ٥ = −١ (اكتبِ الحلَّيْن؛ استعملْ ٠٫٥ بدلَ ١/٢).', [-4, 0.5], { sol: ['٢س² + ٧س − ٤ = ٠ ← (٢س − ١)(س + ٤) = ٠ ← س = ٠٫٥ أو س = −٤'] }),
    num('١٢ (هندسة)', 'إذا كانتْ مساحةُ المستطيلِ المجاورِ ٩٠ سم² وبُعداه س ، (س − ١) فما قيمةُ س؟', 10, { sol: ['س(س − ١) = ٩٠ ← س² − س − ٩٠ = ٠ ← (س − ١٠)(س + ٩) = ٠ ← س = ١٠'] }),
    mcq('١٣ (مهارة سابقة)', 'استعملِ الضربَ التبادليَّ: هل النسبتان ٤/٩ ، ٢/٣ تشكّلانِ تناسبًا؟', ['نعم', 'لا'], 1, { sol: ['٤ × ٣ = ١٢ ، ٩ × ٢ = ١٨ ؛ ١٢ ≠ ١٨'] }),
    mcq('١٤', 'استعملِ الضربَ التبادليَّ: هل النسبتان ٣/٤ ، ١٥/٢٠ تشكّلانِ تناسبًا؟', ['نعم', 'لا'], 0, { sol: ['٣ × ٢٠ = ٦٠ = ٤ × ١٥'] }),
    num('١٥ (خرائط)', 'إذا مثّلتْ مسافةُ ١٠ كلم سنتمترًا واحدًا على الخريطة، فما المسافةُ بينَ مدينتين على الخريطةِ إن كانتِ المسافةُ بينَهما ٥٠ كلم؟', 5, { unit: 'سم', sol: ['١/١٠ = س/٥٠ ← س = ٥'] })])]] };

/* ═════════ ٩-١ تبسيط العبارات الجذرية (ص ١٤٢–١٤٧) ═════════ */
const SB1 = (tag, q, want, o = {}) => SB(tag, q, want, o);
GN.rs1 = 'تبسيطُ جذرٍ تربيعيٍّ لعدد'; GN.rs2 = 'ضربُ جذورٍ تربيعيّةٍ وتبسيطُها'; GN.rs3 = 'تبسيطُ جذرٍ يحوي متغيّرات'; GN.rs4 = 'إنطاقُ المقام';
G.rs1 = lv => { const k = rr(2, lv > 1 ? 12 : 7), m = pick([2, 3, 5, 6, 7, 10, 11, 13, 14, 15]); const n = k * k * m; return SB1('', `√${n}`, rad(1, n), { skill: 'rs1' }); };
G.rs2 = lv => { const a = rr(2, 9), b = rr(2, 9) * (lv > 1 ? rr(1, 3) : 1); const q = `√${a * 1}×√${b}`; const n = a * b; return SB1('', q, rad(1, n), { skill: 'rs2', pre: 'بسِّطْ' }); };
G.rs3 = lv => { const vs = shuf(['س', 'ص', 'ك', 'م', 'ن']).slice(0, 2), c = pick([8, 12, 18, 20, 27, 45, 50, 72, 75]); const e = vs.map(() => rr(2, lv > 1 ? 7 : 5)); const [k, m] = simp(c); let out = k > 1 ? String(k) : '', ins = m > 1 ? String(m) : ''; vs.forEach((v, i) => { const q2 = Math.floor(e[i] / 2); if (q2) out += q2 % 2 ? `|${v}|` + (q2 > 1 ? `^${q2}` : '') : (q2 === 0 ? '' : `${v}^${q2}`); if (e[i] % 2) ins += v; }); const q = `√(${c}${vs.map((v, i) => v + '^' + e[i]).join('')})`; if (!out) out = ''; const want = `${out}${ins ? `√(${ins})` : ''}` || '1'; return SB1('', q, want, { skill: 'rs3' }); };
G.rs4 = lv => { const a = rr(1, 9), b = pick([2, 3, 5, 6, 7]), c = rr(1, 6) * pick([1, -1]); const q = `{${a};${c}+√${b}}`; const d = c * c - b; const num_ = `${a * c}-${a}√${b}`; const D = d; const sg = D < 0 ? -1 : 1; const g = gcdN(gcdN(a * c, a), Math.abs(D)); const nn = `${(a * c) / g * sg}${(-a / g * sg) < 0 ? '' : '+'}${-a / g * sg}√${b}`; const dd = Math.abs(D) / g; return SB1('', q, dd === 1 ? nn : `{${nn};${dd}}`, { skill: 'rs4', pre: 'بسِّطْ (أنطقِ المقام)' }); };
units['9-1'] = { kind: 'lesson', title: 'تبسيطُ العباراتِ الجذريّة', gens: ['rs1', 'rs2', 'rs3', 'rs4'], idea: 'أستعملُ خاصيّةَ ضربِ الجذورِ التربيعيّةِ وخاصيّةَ قسمتِها في تبسيطِ العباراتِ الجذريّة.',
  vocab: [['العبارة الجذرية', 'عبارةٌ تتضمّنُ جذرًا، كالجذرِ التربيعيّ.'], ['إنطاق المقام', 'ضربُ كلٍّ من البسطِ والمقامِ في عاملٍ يؤدّي إلى حذفِ الجذرِ من المقام، فيُكتبُ الكسرُ على صورةِ عددٍ نسبيٍّ إذا كان جذرًا.'], ['المرافق', 'كلٌّ من ثنائيّتَي الحدِّ أ√ب + جـ√د ، أ√ب − جـ√د تُسمّى مرافقةً للأخرى، حيثُ أ ، ب ، جـ ، د أعدادٌ نسبيّة؛ وحاصلُ ضربِ العددين المترافقين عددٌ نسبيّ.']],
  intro: [
    { h: 'لماذا؟ الأقمارُ الاصطناعيّة', p: 142, html: `<p>تدورُ الأقمارُ الاصطناعيّةُ بسرعاتٍ محدّدةٍ حولَ الأرض، ويمكنُ حسابُها بالعلاقةِ ${PQ('ع=√({4×10^14;نق})')} حيثُ (ع) السرعةُ المداريّةُ بوحدةِ المتر/ثانية، (نق) بُعدُ القمرِ عن مركزِ الأرض.</p>` },
    { h: 'خاصيّةُ ضربِ الجذورِ التربيعيّة', p: 142, html: `<p>تتضمّنُ <b>العبارةُ الجذريّةُ</b> جذرًا، كالجذرِ التربيعيّ مثلًا، وتكونُ العبارةُ الجذريّةُ في أبسطِ صورةٍ إذا تحقّقتِ الشروطُ الآتيةُ فيما تحتَ الجذر:</p><ul><li>لا يكونُ أيٌّ من عواملِه مربّعًا كاملًا عدا ١.</li><li>لا يتضمّنُ كسورًا.</li><li>لا يظهرُ أيُّ جذرٍ في مقامِ الكسر.</li></ul><p><b>خاصيّةُ ضربِ الجذورِ التربيعيّة:</b> ${PQ('√(أب)=√أ×√ب')} ، إذا كانتْ أ ≥ ٠ ، ب ≥ ٠. مثال: ${PQ('√(4×9)=√4×√9=2×3=6')}.</p>` },
    { h: 'القيمةُ المطلقةُ والمتغيّرات', p: 143, html: `<p>عند إيجادِ الجذرِ التربيعيِّ الرئيسِ لعبارةٍ تحتوي متغيّراتٍ تأكّدْ أنّ النتيجةَ ليستْ سالبة. فمثلًا ${PQ('√(س^2)')} لا تساوي س دائمًا: إذا كانتْ س = −٣ فإنّ ${PQ('√((-3)^2)=√9=3')} وليستْ −٣.</p><p>إذا كان ما تحتَ الجذرِ متغيّرًا ذا أسٍّ زوجيّ، وناتجُ تبسيطِه ذا أسٍّ فرديّ، وجبَ استعمالُ القيمةِ المطلقة: ${PQ('√(س^2)=|س|')} ، ${PQ('√(س^4)=س^2')} ، ${PQ('√(س^6)=|س^3|')}.</p>` },
    { h: 'خاصيّةُ قسمةِ الجذورِ التربيعيّة', p: 143, html: `<p>لأيِّ عددين حقيقيّين أ ، ب حيثُ أ ≥ ٠ ، ب > ٠: ${PQ('√{أ;ب}={√أ;√ب}')}.</p>` },
    { h: 'إنطاقُ المقامِ والمرافق', p: 144, html: `<p>يمكنُ استعمالُ خصائصِ الجذرِ التربيعيِّ <b>لإنطاقِ المقام</b> وكتابتِه على صورةِ عددٍ نسبيٍّ إذا كان جذرًا، وهذا يتضمّنُ ضربَ كلٍّ من البسطِ والمقامِ في عاملٍ يؤدّي إلى حذفِ الجذرِ من المقام.</p><p>كلٌّ من ثنائيّتَي الحدِّ ${PQ('أ√ب+جـ√د')} ، ${PQ('أ√ب-جـ√د')} تُسمّى <b>مرافقةً</b> للأخرى، حيثُ أ ، ب ، جـ ، د أعدادٌ نسبيّة. وحاصلُ ضربِ العددين المترافقين هو عددٌ نسبيّ، ويمكنُ إيجادُه باستعمالِ الفرقِ بين مربّعين، مثلًا ${PQ('(2+√7)(2-√7)=4-7=-3')}.</p>` },
    { h: '🔧 جرّبْ: تبسيطُ الجذرِ (إثراء)', tool: el => simplifyTool(el) }],
  examples: [
    EX('مثال ١: تبسيطُ الجذورِ التربيعيّة', 142, `بسِّطِ العبارةَ ${PQ('√80')}.`, [['حلِّلْ ٨٠ إلى عواملِه الأوّليّة', PQ('√80=√(2×2×2×2×5)')], ['خاصيّةُ ضربِ الجذور', PQ('√(2^2)×√(2^2)×√5')], ['بسِّطْ', PQ('2×2×√5=4√5')]]),
    CF(SB('١ (أ)', '√54', '3√6', { p: 142 })), CF(SB('١ (ب)', '√180', '6√5', { p: 142 })),
    EX('مثال ٢: ضربُ الجذورِ التربيعيّة', 143, `بسِّطِ العبارةَ ${PQ('√2×√14')}.`, [['خاصيّةُ ضربِ الجذور', PQ('√2×√14=√(2×14)=√28=√(2×2×7)')], ['بسِّطْ', PQ('2√7')]]),
    CF(SB('٢ (أ)', '√10×√5', '5√2', { p: 143 })), CF(SB('٢ (ب)', '√8×√6', '4√3', { p: 143 })),
    EX('مثال ٣: الجذرُ التربيعيُّ لمتغيّرات', 143, `بسِّطِ العبارةَ ${PQ('√(90س^3ص^4ك^5)')}.`, [['حلِّلْ إلى العواملِ الأوّليّة', PQ('√(2×3^2×5×س^3×ص^4×ك^5)')], ['خاصيّةُ ضربِ الجذور', PQ('√2×√(3^2)×√5×√(س^2)×√س×√(ص^4)×√(ك^4)×√ك')], ['بسِّطْ (استعملِ القيمةَ المطلقة)', PQ('3|س|ص^2ك^2√(10سك)')]]),
    CF(SB('٣ (أ)', '√(32ر^2ك^4ت^5)', '4|ر|ك^2ت^2√(2ت)', { p: 143 })), CF(SB('٣ (ب)', '√(56س ص^10ك^5)', '2|ص^5|ك^2√(14سك)', { p: 143 })),
    EX('مثال ٤ (من اختبار)', 144, `اكتبِ العبارةَ ${PQ('√{35;15}')} في أبسطِ صورة. (أ) ${PQ('{5√21;15}')} (ب) ${PQ('{√21;3}')} (جـ) ${PQ('{√525;15}')} (د) ${PQ('{√35;15}')}`, [['بسِّطِ الكسر', PQ('√{35;15}=√{7;3}')], ['خاصيّةُ قسمةِ الجذور', PQ('{√7;√3}')], ['اضربْ في {√3;√3}', PQ('{√7;√3}×{√3;√3}={√21;3}')], ['إذن البديلُ الصحيح', 'هو (ب)']]),
    CF(SB('٤', '{√(6ص);√12}', '{√(2ص);2}', { p: 144, disp: '{√(6ص);√12}' })),
    EX('مثال ٥: استعمالُ المرافقِ في إنطاقِ المقام', 144, `بسِّطِ العبارةَ ${PQ('{3;5+√2}')}.`, [['مرافقُ ٥ + √٢ هو ٥ − √٢', PQ('{3;5+√2}×{5-√2;5-√2}')], ['(أ + ب)(أ − ب) = أ² − ب²', PQ('{3(5-√2);5^2-(√2)^2}')], ['بسِّطْ', PQ('{15-3√2;23}')]]),
    CF(SB('٥ (أ)', '{3;√2+2}', '{6-3√2;2}', { p: 144 })), CF(SB('٥ (ب)', '{7;3-√7}', '{21+7√7;2}', { p: 144 }))],
  ex: [
    ['✅ تأكّد', 145, at(145, [
      SB('١', '√24', '2√6'), SB('٢', '3√16', '12'), SB('٣', '2√25', '10'), SB('٤', '√14×√10', '2√35'), SB('٥', '√3×√18', '3√6'), SB('٦', '3√10×4√10', '120'),
      SB('٧', '√(60س^4ص^7)', '2س^2ص^3√(15ص)'), SB('٨', '√(88م^3ب^2ر^5)', '2|م||ب|ر^2√(22مر)'), SB('٩', '√(99أب^5جـ^2)', '3|جـ|ب^2√(11أب)'),
      mcq('١٠ (اختيارٌ من متعدّد، مثال ٤)', `بسِّطِ العبارةَ ${PQ('√{45;10}')}`, ['5√2/10', '√45/10', '√50/10', '3√2/2'], 3, { sol: [`${PQ('√{45;10}=√{9;2}={3;√2}={3√2;2}')}`] }),
      SB('١١ (مثال ٥)', '{3;√5+3}', '{9-3√5;4}'), SB('١٢', '{5;2-√6}', '{-10-5√6;2}'), SB('١٣', '{2;1-√10}', '{-2-2√10;9}'), SB('١٤', '{1;4+√12}', '{2-√3;2}'), SB('١٥', '{4;6-√7}', '{24+4√7;29}'), SB('١٦', '{6;5+√11}', '{15-3√11;7}')])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 145, at(145, [
      SB('١٧', '√52', '2√13'), SB('١٨', '√56', '2√14'), SB('١٩', '√72', '6√2'), SB('٢٠', '3√18', '9√2'), SB('٢١', '√243', '9√3'), SB('٢٢', '√245', '7√5'),
      SB('٢٣', '√5×√15', '5√3'), SB('٢٤', '3√8×2√7', '12√14'), SB('٢٥', '4√2×5√8', '80'),
      SB('٢٦', '3√(25ت^2)', '15|ت|'), SB('٢٧', '5√(81ك^5)', '45ك^2√ك'), SB('٢٨', '√(28أ^2ب^3)', '2|أ|ب√(7ب)'), SB('٢٩', '√(75كر^3)', '5|ر|√(3كر)'), SB('٣٠', '4√(66جـ^2هـ^4)', '4|جـ|هـ^2√66'),
      SB('٣١', '√(2أب^2)×√(10أ^5ب)', '2|أ^3|ب√(5ب)', { sol: ['حاصلُ الضربِ تحتَ الجذر: ٢٠أ⁶ب³ ← ٢|أ³|ب√(٥ب) '] }),
      mcq('٣٢ (مكافحةُ حرائق، أ)', 'تمثّلُ سرعةُ الماءِ (ع) المعادلةَ ع = √(٢ف جـ) حيثُ جـ = ٣٢ قدمًا/ث². حُلَّ المعادلةَ بالنسبةِ لـ ف.', ['ف = ع²/٦٤', 'ف = ع/٦٤', 'ف = ٦٤ع²', 'ف = ع²/٣٢'], 0, { sol: ['ع² = ٢ف جـ = ٦٤ف ← ف = ع²/٦٤'] }),
      mcq('٣٢ (ب)', 'إذا احتاجتْ إدارةُ مكافحةِ الحرائقِ إلى مضخّةٍ تضخُّ الماءَ إلى ارتفاعِ ٨٠ قدمًا، فهل تفي بحاجتِها مضخّةٌ تقذفُ الماءَ بسرعةِ ٧٠ قدمًا/ث؟', ['نعم', 'لا'], 1, { sol: ['ف = ع²/٦٤ = ٤٩٠٠/٦٤ ≈ ٧٦٫٦ قدمًا < ٨٠ ← لا تفي. (أو: السرعةُ اللازمةُ √(٢×٣٢×٨٠) ≈ ٧١٫٥ > ٧٠)'] }),
      mcq('٣٢ (جـ)', 'تريدُ الإدارةُ شراءَ مضخّةٍ تضخُّ الماءَ إلى ارتفاعِ ٩٠ قدمًا. فهل المضخّةُ التي تضخُّ الماءَ بسرعةِ ٧٧ قدمًا/ث تحقّقُ حاجتَها؟', ['نعم', 'لا'], 0, { sol: ['ف = ٧٧²/٦٤ = ٥٩٢٩/٦٤ ≈ ٩٢٫٦ قدمًا ≥ ٩٠ ← تحقّقُ الحاجة.'] })])],
    ['✏️ المثالان ٤ ، ٥', 146, at(146, [
      SB('٣٣', '√{32;ت^4}', '{4√2;ت^2}'), SB('٣٤', '√{27;م^5}', '{3√(3م);م^3}'), SB('٣٥', '{√(68أجـ^3);√(27أ^2)}', '{2|جـ|√(51أجـ);9|أ|}'),
      SB('٣٦', '√{3;16}×√{9;5}', '{3√15;20}'), SB('٣٧', '{9;6-√8}', '{27+9√2;14}'), SB('٣٨', '{2√5;2√7+3√3}', '4√35-6√15'),
      RX('٣٩ (طاقةٌ حركيّة، أ)', `تُحدَّدُ سرعةُ كرةٍ بالمعادلةِ ${PQ('ع=√{2ق;ك}')} حيثُ (ق) الطاقةُ الحركيّةُ و(ك) كتلةُ الكرة. بسِّطِ المعادلةَ بافتراضِ أنّ كتلةَ الكرةِ ٣ كيلوجرامات (اكتبِ ما يساوي ع).`, '{√(6ق);3}', { q: '√{2ق;3}', sol: [`${PQ('ع=√{2ق;3}={√(2ق);√3}={√(6ق);3}')}`] }),
      num('٣٩ (ب)', 'إذا كانتْ سرعةُ الكرةِ ٧ أمتار/ثانية فما قيمةُ الطاقةِ الحركيّةِ للكرةِ بالجول (ك = ٣ كجم)؟', 73.5, { unit: 'جول', sol: ['٤٩ = ٢ق/٣ ← ق = ٧٣٫٥'] }),
      fld('٤٠ (قفزٌ بالمظلّات)', 'يُعطى الزمنُ التقريبيُّ (ن) بالثواني لسقوطِ جسمٍ من ارتفاعِ (ل) بالأقدام بالمعادلةِ ن = √(ل/١٦). ما الارتفاعُ الذي سقطَ منه مظلّيٌّ إذا كانَ زمنُ السقوطِ ٤ ، ٥ ، ٦ ، ٧ ثوانٍ على الترتيب؟', [['ن = ٤', 256], ['ن = ٥', 400], ['ن = ٦', 576], ['ن = ٧', 784]], { sol: ['ل = ١٦ن² ← ٢٥٦ ، ٤٠٠ ، ٥٧٦ ، ٧٨٤ قدمًا'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 146, at(146, [
      open('٤١ (تبرير)', `وضِّحْ كيف تحلُّ ${PQ('(3س-2)^2=(2س+6)^2')}.`, 'نأخذُ الجذرَ التربيعيَّ للطرفين: ٣س − ٢ = ±(٢س + ٦)؛ فإمّا ٣س − ٢ = ٢س + ٦ ← س = ٨ ، أو ٣س − ٢ = −٢س − ٦ ← ٥س = −٤ ← س = −٤/٥.'),
      open('٤٢ (مسألةٌ مفتوحة)', 'اكتبْ ثنائيَّتَي حدٍّ على الصورةِ أ√ب + جـ√ف ، أ√ب − جـ√ف ثم أوجدْ ناتجَ ضربِهما.', 'مثال: (٢√٣ + ٥√٢)(٢√٣ − ٥√٢) = ٤×٣ − ٢٥×٢ = ١٢ − ٥٠ = −٣٨ ، وهو عددٌ نسبيّ.'),
      open('٤٣ (تحدٍّ)', 'استعملْ خاصيّةَ قسمةِ الجذورِ التربيعيّةِ لتشتقَّ القانونَ العامَّ لحلِّ المعادلةِ التربيعيّة أس² + بس + جـ = ٠ (ابدأ بإكمالِ المربّع).', 'س² + (ب/أ)س = −جـ/أ ← (س + ب/٢أ)² = (ب² − ٤أجـ)/٤أ² ← س + ب/٢أ = ±√(ب² − ٤أجـ)/(٢أ) ← س = (−ب ± √(ب² − ٤أجـ))/٢أ.'),
      open('٤٤ (اكتب)', 'اكتبْ ملخّصًا تبيّنُ فيه كيف تكتبُ عبارةً جذريّةً في أبسطِ صورة.', 'أحلّلُ ما تحتَ الجذرِ وأُخرجُ العواملَ المربّعةَ الكاملة، وأتخلّصُ من الكسورِ تحتَ الجذر، وأُنطقُ المقامَ إن وُجدَ فيه جذر، وأجمعُ الحدودَ المتشابهة.')])],
    ['📝 تدريبٌ على اختبار', 146, at(146, [
      open('٤٥ (إجابةٌ قصيرة)', 'دفعَ أحمدُ قيمةَ فاتورةِ الكهرباءِ أقلَّ بـ ٢٣ ريالًا مما دفعَ خالد، وكانَ مجموعُ قيمةِ الفاتورتين ١٠٩ ريالات. اكتبْ معادلةً يمكنُ استعمالُها لإيجادِ قيمةِ فاتورةِ خالد.', 'نفرضُ فاتورةَ خالد = س: س + (س − ٢٣) = ١٠٩ ← س = ٦٦ ريالًا.'),
      mcq('٤٦', `أيُّ العباراتِ الآتيةِ تكافئُ ${PQ('√(160س^2ص^5)')} ؟`, ['16|س|ص²√(10ص)', '|س|ص²√(160ص)', '4|س|ص²√(10ص)', '10|س|ص²√(4ص)'], 2, { sol: ['١٦٠ = ١٦ × ١٠ ← √(١٦٠س²ص⁵) = ٤|س|ص²√(١٠ص)'] })])],
    ['📚 مراجعةٌ تراكميّة', 147, at(147, [
      mcq('٤٧ (الدرس ٨-٤)', 'حُلَّ المعادلةَ ر² + ٢٥ = ٠ بالقانونِ العام.', ['لا يوجدُ حلٌّ حقيقيّ', 'ر = ٥', 'ر = −٥', 'ر = ±٥'], 0, { sol: ['المميِّز = −١٠٠ < ٠ ← لا يوجدُ حلٌّ حقيقيّ'] }),
      eqSolve('٤٨', 'حُلَّ المعادلةَ ٤و² + ١٠٠ = ٤٠و بالقانونِ العامِّ مقرِّبًا إلى أقربِ جزءٍ من عشرة.', [5], { sol: ['٤و² − ٤٠و + ١٠٠ = ٠ ← و² − ١٠و + ٢٥ = ٠ ← و = ٥'] }),
      eqSolve('٤٩', 'حُلَّ المعادلةَ ١١س² − س = ٣ بالقانونِ العامِّ مقرِّبًا إلى أقربِ جزءٍ من عشرة (اكتبِ الحلَّيْن).', [-0.5, 0.6], { sol: ['س = (١ ± √١٣٣)/٢٢ ← ٠٫٥٧ ، −٠٫٤٨ ← ٠٫٦ ، −٠٫٥'] }),
      FQ('٥٠ (مهارة سابقة)', 'حلِّلْ كثيرةَ الحدودِ تحليلًا تامًّا (أو اكتبْ «أولية»): ٤ − ٩أ²', '4-9أ^2', '(2-3أ)(2+3أ)'),
      FQ('٥١', 'حلِّلْ كثيرةَ الحدودِ (أو اكتبْ «أولية»): ٤ت² − ٢٧', '4ت^2-27', '', { prime: true }),
      FQ('٥٢', 'حلِّلْ كثيرةَ الحدودِ تحليلًا تامًّا: س³ − ٣س² − ٩س + ٢٧', 'س^3-3س^2-9س+27', '(س-3)^2(س+3)')])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 147, at(147, [
      pfq('٥٣', 24, { sol: ['٢ × ٢ × ٢ × ٣'] }), pfq('٥٤', 88, { sol: ['٢ × ٢ × ٢ × ١١'] }), pfq('٥٥', 180, { sol: ['٢ × ٢ × ٣ × ٣ × ٥'] }), pfq('٥٦', 31, { sol: ['٣١ عددٌ أوّليّ'] }), pfq('٥٧', 60, { sol: ['٢ × ٢ × ٣ × ٥'] }), pfq('٥٨', 90, { sol: ['٢ × ٣ × ٣ × ٥'] })])]] };

/* ═════════ توسّع ٩-١: الأسسُ النسبيّة (ص ١٤٨) ═════════ */
const RE = (tag, idx, base, k, o = {}) => { const val = Math.round(Math.pow(base, k / idx) * 1e9) / 1e9; const rt = idx === 2 ? `√${base}` : idx === 3 ? `∛${k === 1 ? base : '(' + base + '^' + k + ')'}` : `${idx === 4 ? '∜' : '⁵√'}${k === 1 ? base : '(' + base + '^' + k + ')'}`; const q = idx === 2 ? rt : rt;
  const P = fld(tag, `اكتبِ الجذرَ ${PQ(q)} على صورةِ عبارةٍ أسّيّةٍ باستعمالِ الأسسِ النسبيّة، ثم أوجدْ قيمتَها (اكتبِ الأسَّ كسرًا مثل ١/٢).`, [['الأسُّ النسبيّ (ك/ن)', `${k}/${idx}`, 'frac', { simplest: true }], ['القيمة', val]], { sol: [`${PQ(q)} = ${PQ(base + '^(' + k + '/' + idx + ')')} = ${AR(val)}`], ...o }); CHK.push({ tag, val, pow: [base, k, idx] }); return P; };
units.e9a = { kind: 'ext', title: 'توسّع ٩-١: الأسسُ النسبيّة', idea: 'أستعملُ الحاسبةَ لاستكشافِ معنى الأسسِ النسبيّة: أ^(١/٢) = √أ ، وأ^(١/ن) = ⁿ√أ ، وأ^(م/ن) = ⁿ√(أ^م).',
  vocab: [['الأسس النسبية', 'أسسٌ على صورةِ كسر؛ فإذا كان ن عددًا صحيحًا موجبًا فإنّ أ^(١/ن) هو الجذرُ النونيُّ لـ أ.']],
  intro: [{ h: 'نشاط: الأسسُ النسبيّة', p: 148, html: `<p>درستَ خصائصَ الأسسِ للأعدادِ الكلّيّة، إلّا أنّ بعضَ الأسسِ قد تكونُ أعدادًا نسبيّةً أو كسورًا. أكملِ الجدولَ بالحاسبة (الخطوة ١: احسبْ قيمةَ ${PQ('16^(1/2)')} ثم ${PQ('√16')}؛ الخطوة ٢: سجِّلْ النتائجَ في جدولِك).</p>${tbl([['العبارة', 'القيمة', 'العبارة', 'القيمة'], [PQ('16^(1/2)'), '٤', PQ('√16'), '٤'], [PQ('25^(1/2)'), '٥', PQ('√25'), '٥'], [PQ('64^(1/3)'), '٤', PQ('∛64'), '٤'], [PQ('125^(1/3)'), '٥', PQ('∛125'), '٥'], [PQ('64^(2/3)'), '١٦', PQ('∛(64^2)'), '١٦'], [PQ('81^(3/4)'), '٢٧', PQ('∜(81^3)'), '٢٧']], { headRow: true, headCol: false })}<p><b>أ)</b> قيمةُ العبارةِ ${PQ('أ^(1/ن)')} تساوي قيمةَ الجذرِ النونيِّ ${PQ('ⁿ√أ')}. <b>ب)</b> قيمةُ ${PQ('أ^(م/ن)')} تساوي ${PQ('ⁿ√(أ^م)')}.</p>` },
    { h: 'تمرين ١ و ٢', p: 148, html: `<p>تذكّرْ خاصيّةَ قوّةِ القوّة: ${PQ('(أ^م)^ن=أ^(م×ن)')}. افترضْ أنّ الأسسَ الكسريّةَ تعاملُ معاملةَ أسسِ الأعدادِ الكلّيّة: ${PQ('(ب^(1/2))^2=ب^(1/2×2)=ب^1=ب')} ، فإنّ ${PQ('ب^(1/2)')} عددٌ مربّعُه ب؛ لذا يمكنُ أن نعرِّفَ ${PQ('ب^(1/2)=√ب')} ، وبطريقةٍ مشابهة ${PQ('ب^(1/ن)=ⁿ√ب')}. ثم عرِّفْ ${PQ('ب^(م/ن)')}: هو ${PQ('(ⁿ√ب)^م')} أي ${PQ('ⁿ√(ب^م)')}.</p>` }],
  examples: [], gens: [],
  ex: [['✏️ تمارين', 148, at(148, [
    open('١ (تبرير)', 'افترضْ أنّ الأسسَ الكسريّةَ تعاملُ معاملةَ أسسِ الأعدادِ الكلّيّة، ووجدْ قيمةَ (ب^(١/٢))². ثم استعملْ طريقةً مشابهةً لتعريفِ ب^(١/ن).', '(ب^(١/٢))² = ب^(١/٢ × ٢) = ب¹ = ب. إذن ب^(١/٢) عددٌ مربّعُه ب فهو √ب. وبطريقةٍ مشابهة: (ب^(١/ن))ⁿ = ب فيكونُ ب^(١/ن) = ⁿ√ب.'),
    open('٢', 'عرِّفْ ب^(م/ن). برِّرْ إجابتَك.', 'ب^(م/ن) = (ب^(١/ن))^م = (ⁿ√ب)^م = ⁿ√(ب^م)، لأنّ (أ^م)^ن = أ^(م×ن) تبقى صحيحةً للأسسِ الكسريّة.'),
    RE('٣', 2, 36, 1), RE('٤', 2, 121, 1), RE('٥', 4, 256, 1), RE('٦', 5, 32, 1), RE('٧', 3, 8, 2), RE('٨', 4, 1296, 1), RE('٩', 4, 16, 3), RE('١٠', 3, 8, 3, { sol: ['∛(٨³) = ٨^(٣/٣) = ٨'] })])]] };

/* ═════════ ٩-٢ العمليات على العبارات الجذرية (ص ١٤٩–١٥٣) ═════════ */
GN.ra1 = 'جمعُ عباراتٍ جذريّةٍ متشابهةٍ وطرحُها'; GN.ra2 = 'جمعُ عباراتٍ جذريّةٍ تحتاجُ تبسيطًا'; GN.ra3 = 'ضربُ عباراتٍ جذريّة';
G.ra1 = () => { const m = pick([2, 3, 5, 6, 7, 11]), t = [[rr(2, 9), m], [nz(-9, 9), m], [rr(1, 9), m]]; const q = t.map(([c, n], i) => (i && c > 0 ? '+' : '') + (c === 1 ? '' : c === -1 ? '-' : c) + '√' + n).join(''); return SB('', q, radSum(t), { skill: 'ra1' }); };
G.ra2 = () => { const m = pick([2, 3, 5, 6, 7]), t = Array.from({ length: 3 }, () => [nz(-5, 6), m * pick([4, 9, 16, 25]) * 1]); const q = t.map(([c, n], i) => (i && c > 0 ? '+' : '') + (c === 1 ? '' : c === -1 ? '-' : c) + '√' + n).join(''); return SB('', q, radSum(t), { skill: 'ra2' }); };
G.ra3 = () => { const a = rr(1, 6), b = rr(2, 8), c = rr(1, 6), d = rr(2, 8), e = rr(1, 5), f = pick([3, 5, 7]); const q = `${a}√${b}(${c}√${d}+${e}√${f})`; const want = radSum([[a * c, b * d], [a * e, b * f]]); return SB('', q, want, { skill: 'ra3' }); };
units['9-2'] = { kind: 'lesson', title: 'العملياتُ على العباراتِ الجذريّة', gens: ['ra1', 'ra2', 'ra3'], idea: 'أجمعُ العباراتِ الجذريّةَ وأطرحُها، وأضربُ العباراتِ الجذريّة.',
  vocab: [['الجذور المتشابهة', 'عباراتٌ جذريّةٌ لها ما تحتَ الجذرِ نفسُه، مثل ٥√٢ ، ٧√٢ ، فيمكنُ جمعُها وطرحُها كما تُجمعُ وحيداتُ الحدِّ المتشابهة.']],
  intro: [
    { h: 'لماذا؟ تدريبُ الجري', p: 149, html: '<p>يتدرّبُ خالدٌ على الجري في الحديقةِ في مسارٍ على صورةِ مثلّث، استعدادًا للمشاركةِ في مسابقاتِ الجري، منهيًا ثلاثَ دوراتٍ يوميًّا. ما المسافةُ التي يقطعُها في دورةِ الجري الواحدة؟ وما المسافةُ التي يقطعُها يوميًّا؟</p>' },
    { h: 'جمعُ العباراتِ الجذريّةِ وطرحُها', p: 149, html: `<p>يجبُ أن تكونَ العباراتُ الجذريّةُ عندَ جمعِها أو طرحِها متشابهةً مثلَها مثلَ وحيداتِ الحدّ: ${PQ('4أ+2أ=(4+2)أ=6أ')} وكذلك ${PQ('4√5+2√5=(4+2)√5=6√5')} ، ${PQ('9√3-2√3=(9-2)√3=7√3')}. لاحظْ أنّ ما تحتَ الجذرِ لا يتغيّرُ عند جمعِ العباراتِ الجذريّةِ أو طرحِها.</p><p>بعضُ العباراتِ الجذريّةِ ليسَ لها ما تحتَ الجذرِ نفسُه، وعندَ تبسيطِها قد يكونُ لها ما تحتَ الجذرِ نفسُه فيمكنُك جمعُها أو طرحُها.</p>` },
    { h: 'ضربُ العباراتِ الجذريّة', p: 150, html: `<p>يشبهُ ضربُ العباراتِ الجذريّةِ ضربَ وحيداتِ الحدّ: ${PQ('(2√س)(3√س)=2×3×√س×√س=6س')}. ويمكنُك أيضًا تطبيقُ خاصيّةِ التوزيعِ على العباراتِ الجذريّة. وعندَ ضربِ عبارتين جذريّتين يضمُّ كلٌّ منهما أكثرَ من حدٍّ يمكنُك استعمالُ طريقةِ التوزيعِ بالترتيب (الحدّان الأولان + الحدّان في الطرفين + الحدّان الأوسطان + الحدّان الأخيران).</p><p class="meta">تنبيه: الخطأُ الشائعُ عندَ ضربِ العباراتِ الجذريّةِ هو جمعُ ما تحتَ جذورِها لا ضربُه.</p>` },
    { h: 'ملخّصُ المفهوم: العملياتُ على العباراتِ الجذريّة', p: 151, html: tbl([['العملية', 'الرموز', 'مثال'], ['الجمع (ب ≥ ٠)', PQ('أ√ب+جـ√ب=(أ+جـ)√ب'), PQ('4√3+6√3=10√3')], ['الطرح (ب ≥ ٠)', PQ('أ√ب-جـ√ب=(أ-جـ)√ب'), PQ('12√5-8√5=4√5')], ['الضرب (ب ≥ ٠ ، د ≥ ٠)', PQ('(أ√ب)(جـ√د)=أجـ√(بد)'), PQ('(3√2)(5√7)=15√14')]], { headRow: true, headCol: false }) }],
  examples: [
    EX('مثال ١ (أ): جمعُ عباراتٍ ما تحتَ جذورِها متشابه', 149, `بسِّطْ ${PQ('5√2+7√2-6√2')}.`, [['خاصيّةُ التوزيع', PQ('(5+7-6)√2')], ['بسِّطْ', PQ('6√2')]]),
    EX('مثال ١ (ب)', 149, `بسِّطْ ${PQ('10√7+5√11+4√7-6√11')}.`, [['خاصيّةُ التوزيع', PQ('(10+4)√7+(5-6)√11')], ['بسِّطْ', PQ('14√7-√11')]]),
    CF(SB('١ (أ)', '3√2-5√2+4√2', '2√2', { p: 149 })), CF(SB('١ (ب)', '6√11+2√11-9√11', '-√11', { p: 149 })), CF(SB('١ (جـ)', '15√3-14√5+6√5-11√3', '4√3-8√5', { p: 149 })), CF(SB('١ (د)', '4√3+3√7-6√3+3√7', '-2√3+6√7', { p: 149 })),
    EX('مثال ٢: جمعُ عباراتٍ ما تحتَ جذورِها غيرُ متشابه', 150, `بسِّطْ ${PQ('2√18+2√32+√72')}.`, [['خاصيّةُ الضرب', PQ('2√(3^2×2)+2√(4^2×2)+√(6^2×2)')], ['بسِّطْ', PQ('2(3√2)+2(4√2)+6√2')], ['اضرب', PQ('6√2+8√2+6√2')], ['بسِّطْ', PQ('20√2')]]),
    CF(SB('٢ (أ)', '4√54+2√24', '16√6', { p: 150 })), CF(SB('٢ (ب)', '4√12-6√48', '-16√3', { p: 150 })), CF(SB('٢ (جـ)', '3√45+√20-√245', '4√5', { p: 150 })), CF(SB('٢ (د)', '2√24-√54+√96', '5√6', { p: 150 })),
    EX('مثال ٣ (أ): ضربُ العباراتِ الجذريّة', 150, `بسِّطْ ${PQ('3√2×2√6')}.`, [['خاصيّةُ التجميع', PQ('(3×2)(√2×√6)')], ['اضرب', PQ('6√12')], ['بسِّطْ', PQ('6×2√3=12√3')]]),
    EX('مثال ٣ (ب)', 150, `بسِّطْ ${PQ('3√5(2√5+5√3)')}.`, [['خاصيّةُ التوزيع', PQ('(3√5×2√5)+(3√5×5√3)')], ['خاصيّةُ التجميع', PQ('[(3×2)(√5×√5)]+[(3×5)(√5×√3)]')], ['اضرب', PQ('[6(√25)]+[15(√15)]')], ['بسِّطْ', PQ('6(5)+15√15=30+15√15')]]),
    CF(SB('٣ (أ)', '2√6×7√3', '42√2', { p: 150 })), CF(SB('٣ (ب)', '9√5×11√15', '495√3', { p: 150 })), CF(SB('٣ (جـ)', '3√2(4√3+6√2)', '12√6+36', { p: 150 })), CF(SB('٣ (د)', '5√3(3√2-√3)', '15√6-15', { p: 150 })),
    EX('مثال ٤ (من واقع الحياة): ضربُ عباراتٍ جذريّة', 151, `هندسة: أوجدْ مساحةَ المستطيلِ المجاورِ بأبسطِ صورةٍ إذا كان بُعداه ${PQ('5√2-√3')} و ${PQ('√5+4√3')}.`, [['م = ل × ض', PQ('م=(5√2-√3)(√5+4√3)')], ['الحدّان الأولان + الطرفان + الأوسطان + الأخيران', PQ('(5√2)(√5)+(5√2)(4√3)+(-√3)(√5)+(-√3)(4√3)')], ['اضرب', PQ('5√10+20√6-√15-12')]]),
    CF(RX('٤ (هندسة)', `يمكنُ إيجادُ مساحةِ معيَّنٍ بالمعادلةِ م = ½ ق₁ × ق₂ حيثُ ق₁ ، ق₂ طولا قطريه. ما مساحةُ المعيَّنِ إذا كان قطراهُ ${PQ('8√5-3√6')} و ${PQ('6√5-2√3')}؟`, '120-8√15-9√30+9√2', { q: '{(8√5-3√6)(6√5-2√3);2}', sol: ['م = ½(٨√٥ − ٣√٦)(٦√٥ − ٢√٣) = ½(٢٤٠ − ١٦√١٥ − ١٨√٣٠ + ١٨√٢) = ١٢٠ − ٨√١٥ − ٩√٣٠ + ٩√٢'] }), { p: 151 })],
  ex: [
    ['✅ تأكّد', 151, at(151, [
      SB('١', '3√5+6√5', '9√5'), SB('٢', '√7-6√7', '-5√7'), SB('٣', '4√5+2√20', '8√5'), SB('٤', '√12-√3', '√3'), SB('٥', '√8+√12+√18', '5√2+2√3'), SB('٦', '√27+2√3-√12', '3√3'),
      SB('٧ (مثال ٣)', '9√2(4√6)', '72√3'), SB('٨', '√3(√7+3√2)', '√21+3√6'), SB('٩', '√5(√2+4√2)', '5√10'),
      RX('١٠ (هندسة، مثال ٤)', `مساحةُ المثلثِ م = ½ ق × ع. احسبْ مساحةَ المثلثِ القائمِ الزاويةِ الذي طولا ضلعَيْه القائمَيْن ${PQ('4√3+√5')} و ${PQ('2√3+√5')}.`, '{29+6√15;2}', { q: '{(4√3+√5)(2√3+√5);2}', sol: ['م = ½(٤√٣ + √٥)(٢√٣ + √٥) = ½(٢٤ + ٤√١٥ + ٢√١٥ + ٥) = (٢٩ + ٦√١٥)/٢'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 152, at(152, [
      SB('١١', '2√6+9√6', '11√6'), SB('١٢', '3√50-3√32', '3√2'), SB('١٣', '7√3-2√2+3√2+5√3', '12√3+√2'), SB('١٤', '√7(√5+3√5)', '4√35'), SB('١٥', '√6(2√10+3√2)', '4√15+6√3'), SB('١٦', '5√3(6√10-6√3)', '30√30-90'),
      SB('١٧', '(√3-√2)(√15+√12)', '3√5+6-√30-2√6'), SB('١٨', '(5√2+3√5)(2√10-5)', '5√5+5√2'),
      RX('١٩ (هندسة، المثال ٤، محيط)', `أوجدْ محيطَ مستطيلٍ عرضُه ${PQ('2√7-2√5')} وطولُه ${PQ('3√7+3√5')}.`, '10√7+2√5', { q: '2((2√7-2√5)+(3√7+3√5))', sol: ['المحيط = ٢(ض + ل) = ٢(٥√٧ + √٥) = ١٠√٧ + ٢√٥'] }),
      num('١٩ (المساحة)', 'أوجدْ مساحةَ المستطيلِ نفسِه (٢√٧ − ٢√٥)(٣√٧ + ٣√٥).', 12, { sol: ['٦(٧ − ٥) = ١٢'] }),
      SB('٢٠', '√{1;5}-√5', '{-4√5;5}'), SB('٢١', '√{2;3}+√6', '{4√6;3}'), SB('٢٢', '2√{1;2}+2√2-√8', '√2'), SB('٢٣', '{5;4}√8+3√20-{1;5}√10', '{5√2;2}+6√5-{√10;5}'), SB('٢٤', '(3-√5)^2', '14-6√5'), SB('٢٥', '(√2+√3)^2', '5+2√6'),
      VX('٢٦ (لعبةُ الأفعوانيّة، أ)', 'تعبّرُ المعادلةُ ع = √(ع₀² − ٦٤ل) عن سرعةِ الانطلاقِ (ع) بالقدم/ثانية في أدنى نقطةٍ لها عند هبوطِها من ارتفاعٍ عموديٍّ (ل) بالأقدامِ وبسرعةِ (ع₀). كم تكونُ سرعةُ الأفعوانيّةِ ع₀ عند قمّةِ ارتفاعِها ٢٢٥ قدمًا كي تصلَ سرعتُها إلى ١٢٠ قدمًا/ثانية في أدنى نقطةٍ؟ (قرِّبْ إلى أقربِ جزءٍ من عشرة، أو اكتبْها بصورةٍ جذريّة)', Math.sqrt(120 * 120 + 64 * 225), { dec: 1, ex: '120√2', sol: ['١٢٠² = ع₀² − ٦٤×٢٢٥ ← ع₀² = ١٤٤٠٠ + ١٤٤٠٠ = ٢٨٨٠٠ ← ع₀ = ١٢٠√٢ ≈ ١٦٩٫٧ قدمًا/ث'] }),
      open('٢٦ (ب)', 'فسِّرْ لماذا لا تكافئُ المعادلةُ ع = ع₀ − ٨√ل المعادلةَ المعطاة.', '√(ع₀² − ٦٤ل) لا يساوي ع₀ − √(٦٤ل)؛ فجذرُ الفرقِ لا يساوي فرقَ الجذرين (مثلًا √(٢٥ − ٩) = ٤ بينما √٢٥ − √٩ = ٢).'),
      VX('٢٧ (استثمار)', 'استثمرَ عامرٌ ٢٢٥٠٠ ريالٍ في التجارة فأصبحَ المبلغُ ٢٧٠٠٠ ريالٍ بعدَ سنتين. بالمعادلةِ ر = √(ع₂/ع₀) − ١ أوجدْ معدّلَ الربحِ السنويِّ بالنسبةِ المئويّة (قرِّبْ إلى أقربِ جزءٍ من عشرة).', Math.round((Math.sqrt(27000 / 22500) - 1) * 1000) / 10, { dec: 1, exact: false, unit: '%', sol: ['ر = √(٢٧٠٠٠/٢٢٥٠٠) − ١ = √١٫٢ − ١ ≈ ٠٫٠٩٥ ≈ ٩٫٥٪'] }),
      VX('٢٨ (كهرباء)', `شدةُ التيارِ ت = √(قد/م). ما شدّةُ التيارِ في فرنِ ميكروويف قدرتُه ٨٥٠ واط ومقاومتُه ٥ أوم؟ اكتبْها في أبسطِ صيغةٍ جذريّةٍ أو قدِّرْ قيمتَها إلى أقربِ جزءٍ من عشرة.`, Math.sqrt(170), { dec: 1, ex: '√170', sol: [`${PQ('ت=√{850;5}=√170')} ≈ ١٣٫٠ أمبير`] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 152, at(152, [
      open('٢٩ (تحدٍّ)', 'حدّدْ إذا كانتِ العبارةُ الآتيةُ صحيحةً أو غيرَ صحيحة، وأعطِ مثالًا أو مثالًا مضادًّا: √(س² + ص²) < س + ص عندما س > ٠ ، ص > ٠.', 'صحيحة. بتربيعِ الطرفين: س² + ص² < س² + ٢سص + ص² أي ٢سص > ٠ وهذا صحيحٌ لأنّ س > ٠ ، ص > ٠. مثال: س = ٣ ، ص = ٤: √٢٥ = ٥ < ٧.'),
      open('٣٠ (تبرير)', 'بيِّنْ أنّه إذا كانتْ أ ، ب ، جـ ، د أعدادًا نسبيّة، فإنّ ناتجَ ضربِ أ√ب + جـ√د ، أ√ب − جـ√د لا يحوي جذورًا. فسِّرْ إجابتَك.', '(أ√ب + جـ√د)(أ√ب − جـ√د) = أ²ب − جـ²د (فرقٌ بين مربّعين)، وهو عددٌ نسبيّ لأنّ أ ، ب ، جـ ، د أعدادٌ نسبيّة.'),
      open('٣١ (مسألةٌ مفتوحة)', 'اكتبْ معادلةَ جمعِ جذرين ما تحتَ كلٍّ منهما مختلف. وفسِّرْ كيف يمكنُ جمعُ هذين الحدّين.', 'مثال: √١٢ + √٣ = ٢√٣ + √٣ = ٣√٣؛ نبسِّطُ كلَّ جذرٍ أولًا، فإذا صارَ ما تحتَ الجذرين متشابهًا جمعنا المعاملين.'),
      open('٣٢ (اكتب)', 'صفْ بالخطواتِ كيف تضربُ عبارتين جذريّتين يتكوّنُ كلٌّ منهما من حدّين، واكتبْ مثالًا يوضّحُ ذلك.', 'نستعملُ طريقةَ التوزيعِ بالترتيب: نضربُ الحدّين الأولين ثم الطرفين ثم الأوسطين ثم الأخيرين ونبسِّطُ كلَّ ناتج ثم نجمعُ المتشابه. مثال: (√٢ + ٣)(√٢ − ١) = ٢ − √٢ + ٣√٢ − ٣ = −١ + ٢√٢.')])],
    ['📝 تدريبٌ على اختبار', 153, at(153, [
      num('٣٣ (إجابةٌ قصيرة)', 'عددُ سكانِ مدينةٍ ١٣٠٠٠٠ نسمة، ويتزايدون بمقدارِ ٢٥٠٠ شخصٍ في السنة، فيُعبَّرُ عن عددِ سكانِها بعد (س) سنةٍ بالمعادلةِ ع = ١٣٠٠٠٠ + ٢٥٠٠س. بعدَ كم سنةٍ يصبحُ عددُ سكانِ المدينةِ ١٤٥٠٠٠؟', 6, { unit: 'سنوات', sol: ['٢٥٠٠س = ١٥٠٠٠ ← س = ٦'] }),
      mcq('٣٤', 'أيُّ ممّا يأتي يكافئُ العبارةَ: ٨(٣ − ص) + ٥(٣ − ص)؟', ['٣٩ − ص', '٤٠(٣٠ − ص)', '١٣(٣ − ص)', '١٣(٦ − ٢ص)'], 2, { sol: ['(٨ + ٥)(٣ − ص) = ١٣(٣ − ص)'] }),
      mcq('٣٥ (هندسة)', 'أيُّ عبارةٍ ممّا يأتي تمثّلُ مجموعَ أطوالِ الاثنَي عشرَ حرفًا للمنشورِ الرباعيِّ (متوازي المستطيلات) أدناه الذي أبعادُه أ ، ب ، جـ؟', ['٢(أ + ب + جـ)', '٣(أ + ب + جـ)', '٤(أ + ب + جـ)', '١٢(أ + ب + جـ)'], 2, { sol: ['لكلِّ بُعدٍ أربعةُ حروفٍ متساوية ← ٤أ + ٤ب + ٤جـ = ٤(أ + ب + جـ)'] })])],
    ['📚 مراجعةٌ تراكميّة', 153, at(153, [
      SB('٣٦ (الدرس ٩-١)', '√18', '3√2'), SB('٣٧', '√24', '2√6'), SB('٣٨', '√60', '2√15'), SB('٣٩', '√(50أ^3ب^5)', '5|أ|ب^2√(2أب)'), SB('٤٠', '√(169س^4ص^7)', '13س^2ص^3√ص'), SB('٤١', '√(63جـ^3د^4ف^5)', '3|جـ|د^2ف^2√(7جـف)'),
      FQ('٤٢ (مهارة سابقة)', 'حلِّلْ ثلاثيّةَ الحدودِ: س² + ١٢س + ٢٧', 'س^2+12س+27', '(س+3)(س+9)'), FQ('٤٣', 'حلِّلْ: ص² + ١٣ص + ٣٠', 'ص^2+13ص+30', '(ص+3)(ص+10)'), FQ('٤٤', 'حلِّلْ: ب² − ١٧ب + ٧٢', 'ب^2-17ب+72', '(ب-8)(ب-9)'), FQ('٤٥', 'حلِّلْ: س² + ٦س − ٧', 'س^2+6س-7', '(س+7)(س-1)'), FQ('٤٦', 'حلِّلْ: ص² − ص − ٤٢', 'ص^2-ص-42', '(ص-7)(ص+6)'), FQ('٤٧', 'حلِّلْ: و² + ٦و − ٧٢', 'و^2+6و-72', '(و+12)(و-6)')])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 153, at(153, [
      num('٤٨', 'حُلَّ المعادلةَ −٤جـ − ١٫٢ = ٠٫٨.', -0.5, { sol: ['−٤جـ = ٢ ← جـ = −٠٫٥'] }),
      num('٤٩', 'حُلَّ المعادلةَ −٢٫٦ك − ٣٣٫٧ = ٨٤٫١.', -45.3, { sol: ['ك = −١١٧٫٨/٢٫٦ ≈ −٤٥٫٣'] }),
      num('٥٠', 'حُلَّ المعادلةَ ٠٫٣م + ٤ = ٩٫٦.', 18.7, { sol: ['م = ٥٫٦/٠٫٣ ≈ ١٨٫٧'] }),
      num('٥١', 'حُلَّ المعادلةَ −١٠ − ن/٥ = ٦.', -80, { sol: ['−ن/٥ = ١٦ ← ن = −٨٠'] }),
      num('٥٢', 'حُلَّ المعادلةَ (−٤هـ − (−٥))/(−٧) = ١٣.', 24, { sol: ['−٤هـ + ٥ = −٩١ ← هـ = ٢٤'] }),
      num('٥٣', 'حُلَّ المعادلةَ ٣٫٦ت + ٦ − ٢٫٥ت = ٨.', 1.8, { sol: ['١٫١ت = ٢ ← ت ≈ ١٫٨'] })])]] };

/* ═════════ ٩-٣ المعادلات الجذرية (ص ١٥٤–١٥٧) ═════════ */
const NOSOL = /لا\s*يوجد|لايوجد|∅|لا\s*حل|لاحل|ليس/;
const judgeSol = (sols, tol = 0.0105) => raw => { raw = String(raw || '').trim(); if (!raw) return { empty: true };
  if (!sols.length) return { ok: NOSOL.test(raw), msg: NOSOL.test(raw) ? '' : 'تحقّقْ من الحلولِ في المعادلةِ الأصليّة؛ قد تكونُ كلُّها دخيلة. إن لم يوجدْ حلٌّ اكتبْ «لا يوجد حل».' };
  if (NOSOL.test(raw)) return { ok: false, msg: 'يوجدُ حلٌّ على الأقلّ؛ عوِّضْ في المعادلةِ الأصليّة.' };
  const parts = raw.split(/[،,;؛]/).map(s => s.trim()).filter(Boolean); if (!parts.length) return { empty: true }; const vals = []; for (const p of parts) { const A = safeParse(p.replace(/^[ء-ي]\s*=\s*/, '')); if (!A) return { empty: true, msg: 'اكتبِ الحلَّ (أو الحلولَ مفصولةً بفاصلة) أعدادًا.' }; vals.push(reval(A, {})); }
  const w = sols.slice().sort((a, b) => a - b), g = [...new Set(vals.map(v => Math.round(v * 1e6) / 1e6))].sort((a, b) => a - b); const ok = w.length === g.length && w.every((x, i) => Math.abs(x - g[i]) <= tol);
  return { ok, msg: ok ? '' : g.length > w.length ? 'عوِّضْ كلَّ حلٍّ في المعادلةِ الأصليّة؛ فقد يكونُ أحدُها دخيلًا.' : g.length < w.length ? 'هناك حلٌّ آخر؛ راجعْ.' : '' }; };
const REQ = (tag, eq, sols, o = {}) => { const v = o.v || 'س'; const P = fnq(tag, o.text || `${o.pre || 'حُلَّ المعادلةَ وتحقّقْ من صحّةِ الحلّ'}: ${PQ(eq)}${o.post || ''}`, judgeSol(sols, o.tol), sols.length ? `${PQ(v)} = ${sols.map(x => dn(x, Number.isInteger(x) ? 0 : 2)).join(' ، ')}` : 'لا يوجد حل (الحلُّ المحسوبُ دخيل)', { kp: 'rad', hints: o.hints || ['اجعلِ الجذرَ في طرفٍ وحدَه، ثم ربِّعِ الطرفين، ثم حُلَّ المعادلةَ الناتجة، وتحقّقْ من كلِّ حلٍّ في المعادلةِ الأصليّة.'], sol: o.sol || [`الحلُّ بعد التحقّق: ${sols.length ? sols.map(x => dn(x, Number.isInteger(x) ? 0 : 2)).join(' ، ') : 'لا يوجد حل'}`] }); P.ans.w = '200px'; P._w = sols.length ? sols.join('،') : 'لا يوجد حل'; CHK.push({ tag, eq, sols, v }); return P; };
GN.re1 = 'معادلةٌ جذريّةٌ بسيطة'; GN.re2 = 'معادلةٌ جذريّةٌ فيها حلٌّ دخيل'; GN.re3 = 'جذرٌ في طرف ومتغيّرٌ في الطرفين';
const sgnT = a => a > 0 ? '+' + a : a < 0 ? '-' + (-a) : '';
G.re1 = lv => { const b = rr(2, lv > 1 ? 12 : 8), c = rr(1, 9), a = rr(1, 12), k = rr(1, 4); const x = b * b - a; const eq = `${k === 1 ? '' : k}√(س${sgnT(a)})${sgnT(c)}=${k * b + c}`; return REQ('', eq, [x], { skill: 're1' }); };
G.re2 = lv => { const c = rr(1, 4), r = c + rr(2, 5), a = (r - c) * (r - c) - r; const eq = `√(س${sgnT(a)})=س-${c}`; return REQ('', eq, [r], { skill: 're2' }); };
G.re3 = lv => { const k = rr(2, 6), t = rr(2, 9); return REQ('', `√(${k}س)=${t}`, [t * t / k], { skill: 're3', tol: 0.0105 }); };
units['9-3'] = { kind: 'lesson', title: 'المعادلاتُ الجذريّة', gens: ['re1', 're2', 're3'], idea: 'أحلُّ معادلاتٍ جذريّة، وأحلُّ معادلاتٍ جذريّةً تتضمّنُ حلولًا دخيلة.',
  vocab: [['المعادلات الجذرية', 'المعادلاتُ التي تحتوي متغيّراتٍ تحتَ الجذر، مثل ع = ٤٫٥√ل.'], ['الحلول الدخيلة', 'حلولٌ تنتجُ عن تربيعِ طرفَي المعادلةِ أحيانًا ولا تحقّقُ المعادلةَ الأصليّة؛ لذا يجبُ التحقّقُ من الحلولِ كلِّها.']],
  intro: [
    { h: 'لماذا؟ غاطسُ القارب', p: 154, html: `<p>طولُ غاطسِ القاربِ الشراعيِّ هو طولُ الخطِّ الذي يصنعُه مع حافةِ الماءِ عندما يكونُ حاملًا أقصى حمولتِه. يمكنُ تقديرُ أقصى سرعةٍ للقاربِ بالكيلومتر/ساعةٍ بالمعادلةِ ${PQ('ع=4.5√ل')} حيثُ (ل) طولُ غاطسِ القاربِ بالأمتار.</p>` },
    { h: 'المعادلاتُ الجذريّةُ وتربيعُ الطرفين', p: 154, html: `<p>المعادلاتُ التي تحتوي متغيّراتٍ تحتَ الجذرِ تُسمّى <b>معادلاتٍ جذريّة</b>. ولحلِّ مثلِ هذه المعادلاتِ اجعلِ المتغيّرَ الذي تريدُ إيجادَ قيمتِه في طرفٍ أولًا ثم ربِّعْ طرفَي المعادلة؛ للتخلّصِ من الجذر.</p><p><b>خاصيّةُ تربيعِ طرفَي المساواة:</b> إذا ربّعتَ طرفَي معادلةٍ صحيحةٍ فإنّ المعادلةَ الناتجةَ تبقى صحيحة. إذا كانتْ أ = ب فإنّ أ² = ب². مثال: إذا كانتْ ${PQ('√س=4')} فإنّ ${PQ('(√س)^2=4^2')} أي س = ١٦.</p>` },
    { h: 'الحلولُ الدخيلة', p: 155, html: '<p>ينتجُ عن تربيعِ طرفَي المعادلةِ أحيانًا حلٌّ لا يحقّقُ المعادلةَ الأصليّة. وهذه الحلولُ تُسمّى <b>حلولًا دخيلة</b>؛ لذا عليك التحقّقُ من الحلولِ كلِّها في المعادلةِ الأصليّة.</p><p class="meta">تنبيه: عند تربيعِ طرفَي المعادلةِ يجبُ تربيعُ كلِّ طرفٍ بأكملِه وإن كان يتكوّنُ من أكثرَ من حدٍّ واحد.</p>' },
    { h: '🔧 جرّبْ: فاحصُ الحلولِ الدخيلة (إثراء)', tool: el => radEqTool(el) }],
  examples: [
    EX('مثال ١ (من واقع الحياة): متغيّرٌ تحتَ الجذر', 154, `إبحار: يبحرُ إدريسُ وموسى في قاربٍ شراعيٍّ سرعتُه ١٦٫٦٥ كلم/ساعة. أوجدْ طولَ الغاطسِ إلى أقربِ عُشرٍ من المتر بالمعادلةِ ${PQ('ع=4.5√ل')}.`, [['معادلةُ سرعةِ القارب', PQ('ع=4.5√ل')], ['عوِّضْ ع = ١٦٫٦٥', PQ('16.65=4.5√ل')], ['اقسمْ على ٤٫٥', PQ('{16.65;4.5}={4.5√ل;4.5}')], ['بسِّطْ', PQ('3.7=√ل')], ['ربِّعْ طرفَي المعادلة', PQ('3.7^2=(√ل)^2')], ['بسِّطْ', 'ل = ١٣٫٦٩ ← طولُ الغاطسِ ≈ ١٣٫٧ مترًا'], ['تحقّقْ بالتعويضِ في المعادلةِ الأصليّة', PQ('4.5√13.7≈16.65')]]),
    CF(VX('١ (قيادة)', 'تمثّلُ المعادلةُ ع = √(٢١٫٣ نق) السرعةَ القصوى بالكيلومتر/ساعةٍ التي يمكنُ أن تسيرَ بها سيارةٌ بأمانٍ على طريقِ منحنٍ غيرِ محدَّدِ الجانبين حيثُ (نق) نصفُ قطرِ المنحنى بالأمتار. فإذا صُمِّمَ الطريقُ لسرعةٍ قصوى مقدارُها ١٠٥ كلم/ساعة فما طولُ نصفِ قطرِ المنحنى؟ (قرِّبْ إلى أقربِ جزءٍ من عشرة)', 105 * 105 / 21.3, { dec: 1, exact: false, unit: 'مترًا', sol: ['١٠٥² = ٢١٫٣ نق ← نق = ١١٠٢٥/٢١٫٣ ≈ ٥١٧٫٦ م '] }), { p: 155 }),
    EX('مثال ٢: حلُّ المعادلةِ الجذريّة', 155, `حُلَّ المعادلةَ ${PQ('√(أ+5)+7=12')}.`, [['المعادلةُ الأصليّة', PQ('√(أ+5)+7=12')], ['اطرحْ ٧ من الطرفين', PQ('√(أ+5)=5')], ['ربِّعِ الطرفين وبسِّطْ', PQ('أ+5=25')], ['اطرحْ ٥ من الطرفين', PQ('أ=20')]]),
    CF(REQ('٢ (أ)', '√(جـ-3)-2=4', [39], { v: 'جـ', sol: ['√(جـ − ٣) = ٦ ← جـ − ٣ = ٣٦ ← جـ = ٣٩'] }), { p: 155 }), CF(REQ('٢ (ب)', '4+√(4هـ+1)=14', [24.75], { v: 'هـ', sol: ['√(٤هـ + ١) = ١٠ ← ٤هـ + ١ = ١٠٠ ← هـ = ٢٤٫٧٥ '] }), { p: 155 }),
    EX('مثال ٣: متغيّرٌ في طرفَي المعادلة (حلٌّ دخيل)', 155, `حُلَّ المعادلةَ ${PQ('√(ك+1)=ك-1')} وتحقّقْ من صحّةِ الحلّ.`, [['ربِّعِ الطرفين', PQ('ك+1=(ك-1)^2')], ['بسِّطْ', PQ('ك+1=ك^2-2ك+1')], ['اطرحْ ك ، ١ من الطرفين', PQ('0=ك^2-3ك')], ['حلِّلْ', PQ('ك(ك-3)=0')], ['خاصيّةُ الضربِ الصفريّ', 'ك = ٠ أو ك = ٣'], ['تحقّقْ: ك = ٠', PQ('√(0+1)=0-1 ← 1=-1')+' ✘ خطأ'], ['تحقّقْ: ك = ٣', PQ('√4=3-1 ← 2=2')+' ✓ صحيح'], ['النتيجة', 'ك = ٣ هو الحلُّ الوحيد، والصفرُ حلٌّ دخيل.']]),
    CF(REQ('٣ (أ)', '√(ت+5)=ت+3', [-1], { v: 'ت', sol: ['ت + ٥ = ت² + ٦ت + ٩ ← ت² + ٥ت + ٤ = ٠ ← ت = −١ أو ت = −٤؛ ت = −٤ دخيل (٣ ≠ −١)'] }), { p: 155 }), CF(REQ('٣ (ب)', 'س-3=√(س-1)', [5], { sol: ['س² − ٦س + ٩ = س − ١ ← س² − ٧س + ١٠ = ٠ ← س = ٢ أو ٥؛ س = ٢ دخيل'] }), { p: 155 })],
  ex: [
    ['✅ تأكّد', 156, at(156, [
      open('١ (هندسة، مثال ١)', 'ما طولُ نصفِ قطرِ كرةِ سلّةٍ إذا كانتْ معادلةُ مساحةِ سطحِها م = ٤ط نق²؟ اكتبْ نق بدلالةِ م.', 'نق = √(م/(٤ط)) ؛ ثم عوِّضْ قيمةَ مساحةِ السطحِ المعطاةِ في الشكل (إثراء: الصورةُ في الكتابِ ص١٥٦).'),
      REQ('٢ (المثالان ٢ و٣)', '√(10هـ)+1=21', [40], { v: 'هـ' }), REQ('٣', '√(√ر+2)+3=7', [196], { v: 'ر', sol: ['√(√ر + ٢) = ٤ ← √ر + ٢ = ١٦ ← √ر = ١٤ ← ر = ١٩٦ '] }), REQ('٤', '5+√(جـ-3)=6', [4], { v: 'جـ' }),
      REQ('٥', '√(3س-5)=س-5', [10], { sol: ['٣س − ٥ = س² − ١٠س + ٢٥ ← س² − ١٣س + ٣٠ = ٠ ← س = ٣ أو ١٠؛ س = ٣ دخيل'] }), REQ('٦', '√(2ن+3)=ن', [3], { v: 'ن', sol: ['ن² − ٢ن − ٣ = ٠ ← ن = ٣ أو −١؛ ن = −١ دخيل'] }), REQ('٧', '√(أ-2)+4=أ', [6], { v: 'أ', sol: ['أ² − ٩أ + ١٨ = ٠ ← أ = ٣ أو ٦؛ أ = ٣ دخيل'] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 156, at(156, [
      VX('٨ (رياضة، أ، مثال ١)', 'يمكنُ استعمالُ الدالةِ ع = ط√(٩٫٨ل/٧) (ط = π) لتقريبِ أقصى سرعةٍ يمكنُ أن يركضَ بها شخص، حيثُ (ع) السرعةُ بالمتر/ثانية و(ل) طولُ ساقِ الشخصِ بالأمتار. ما أقصى سرعةٍ يركضُ بها شخصٌ طولُ ساقِه ٠٫٤ متر؟ (قرِّبْ إلى أقربِ جزءٍ من عشرة)', Math.PI * Math.sqrt(9.8 * 0.4 / 7), { dec: 1, exact: false, unit: 'م/ث', sol: ['ع = ط√(٩٫٨ × ٠٫٤/٧) = ط√٠٫٥٦ ≈ ٢٫٤'] }),
      VX('٨ (ب)', 'ما طولُ الساقِ لشخصٍ سرعتُه القصوى ٢٫٧ م/ث؟ (قرِّبْ إلى أقربِ جزءٍ من عشرة)', 7 * Math.pow(2.7 / Math.PI, 2) / 9.8, { dec: 1, exact: false, unit: 'م', sol: ['(٢٫٧/ط)² = ٩٫٨ل/٧ ← ل ≈ ٠٫٥ م'] }),
      mcq('٨ (جـ)', 'هل تزيدُ السرعةُ القصوى أم تنقصُ بزيادةِ طولِ الساق؟', ['تزيد', 'تنقص'], 0, { sol: ['ع = ط√(٩٫٨ل/٧) دالّةٌ متزايدةٌ في ل؛ فكلّما زادَ طولُ الساقِ زادتِ السرعة.'] }),
      REQ('٩ (المثالان ٢ و٣)', '√أ+11=21', [100], { v: 'أ' }), REQ('١٠', '√(ن-3)=63', [3972], { v: 'ن', sol: ['ن − ٣ = ٣٩٦٩ ← ن = ٣٩٧٢ '] }), REQ('١١', '√(ك+7)=3√2', [11], { v: 'ك', sol: ['ك + ٧ = ١٨ ← ك = ١١'] }),
      REQ('١٢', '√(ص-12)=ص', [], { v: 'ص', sol: ['ص − ١٢ = ص² ← ص² − ص + ١٢ = ٠ ← المميِّز = −٤٧ < ٠ ← لا يوجدُ حلّ'] }), REQ('١٣', '√(ر+3)=ر-3', [6], { v: 'ر', sol: ['ر² − ٧ر + ٦ = ٠ ← ر = ١ أو ٦؛ ر = ١ دخيل'] }), REQ('١٤', '5√(أ-3)+4=14', [7], { v: 'أ' }),
      REQ('١٥', '√(س^2+9س+15)=س+5', [], { sol: ['س² + ٩س + ١٥ = س² + ١٠س + ٢٥ ← س = −١٠ ؛ تعويضُه يعطي ٥ = −٥ ← دخيل ← لا يوجدُ حلّ'] }),
      REQ('١٦', '6√{5ك;4}-3=0', [0.2], { v: 'ك', sol: ['√(٥ك/٤) = ½ ← ٥ك/٤ = ¼ ← ك = ٠٫٢'] }), REQ('١٧', '√(5س^2-9)=2س', [3], { sol: ['٥س² − ٩ = ٤س² ← س² = ٩ ← س = ٣ أو −٣؛ س = −٣ دخيل'] }),
      VX('١٨ (بندول، أ)', 'يُطلقُ على الزمنِ (ن) بالثواني الذي يستغرقُه بندولُ ساعةٍ لعملِ دورةٍ كاملةٍ الزمنُ الدوريّ، ويُعبَّرُ عنه بالمعادلةِ ن = ٢ط√(ل/٣٢) حيثُ (ل) طولُ البندولِ بالأقدام. ما طولُ بندولِ ساعةٍ زمنُه الدوريُّ ٨ ثوانٍ؟ (قرِّبْ إلى أقربِ قدم)', 32 * Math.pow(8 / (2 * Math.PI), 2), { dec: 0, exact: false, unit: 'قدمًا', sol: ['(٨/٢ط)² = ل/٣٢ ← ل ≈ ٥٢ قدمًا'] }),
      mcq('١٨ (ب)', 'هل زيادةُ طولِ البندولِ تزيدُ السرعةَ أم تنقصُها؟ (السرعةُ هنا عددُ الدوراتِ في الثانية)', ['تزيدُها', 'تنقصُها'], 1, { sol: ['ن = ٢ط√(ل/٣٢) يزيدُ بزيادةِ ل؛ فيزدادُ زمنُ الدورة وتقلُّ السرعة.'] }),
      VX('١٩ (تمثيلاتٌ متعدّدة، د: حلٌّ جبريّ)', 'حُلَّ المعادلةَ √(٢س − ٧) = س − ٧ جبريًّا (أمّا أ ، ب ، جـ فتُنفَّذُ على الحاسبةِ البيانيّة: مثِّلِ ص = √(٢س − ٧) و ص = س − ٧ وأوجدْ نقطةَ التقاطع). اكتبِ الحلَّ مقرَّبًا إلى أقربِ جزءٍ من مئة.', 8 + 2 * Math.sqrt(2), { dec: 2, ex: '8+2√2', sol: ['٢س − ٧ = س² − ١٤س + ٤٩ ← س² − ١٦س + ٥٦ = ٠ ← س = ٨ ± ٢√٢ ؛ س = ٨ − ٢√٢ ≈ ٥٫١٧ دخيل ← س = ٨ + ٢√٢ ≈ ١٠٫٨٣ '] }),
      VX('٢٠ (تغليف، أ)', 'حجمُ علبةِ شوكولاتةٍ أسطوانيّةٍ ١٦٢ سنتمترًا مكعّبًا. تُستعملُ المعادلةُ نق = √(ح/(ط ع)) لإيجادِ نصفِ قطرِ العلبةِ (نق) وارتفاعِها (ع). إذا كان نصفُ قطرِ العلبةِ ٢٫٥ سم فأوجدْ ارتفاعَها إلى أقربِ جزءٍ من مئة.', 162 / (Math.PI * 6.25), { dec: 2, exact: false, unit: 'سم', sol: ['٢٫٥² = ١٦٢/(ط ع) ← ع = ١٦٢/(ط × ٦٫٢٥) ≈ ٨٫٢٥ سم'] }),
      VX('٢٠ (ب)', 'إذا كان ارتفاعُ العلبةِ ١٠ سم فأوجدْ نصفَ قطرِها إلى أقربِ جزءٍ من مئة.', Math.sqrt(162 / (10 * Math.PI)), { dec: 2, exact: false, unit: 'سم', sol: ['نق = √(١٦٢/(١٠ط)) ≈ ٢٫٢٧ سم'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 157, at(157, [
      open('٢١ (تبرير)', 'بيِّنِ الاختلافَ في حلِّ المعادلتين الآتيتين: √س + ١ = ٥ ، √(س + ١) = ٥.', 'في الأولى نعزلُ الجذرَ أولًا: √س = ٤ ← س = ١٦. وفي الثانيةِ الجذرُ معزولٌ فنربّعُ مباشرةً: س + ١ = ٢٥ ← س = ٢٤.'),
      open('٢٢ (مسألةٌ مفتوحة)', 'اكتبْ معادلةً جذريّةً تحتوي متغيّرًا في كلا طرفَيها، ثم حُلَّها.', 'مثال: √(س + ٦) = س ← س + ٦ = س² ← س² − س − ٦ = ٠ ← س = ٣ أو −٢؛ س = −٢ دخيل ← الحلُّ س = ٣.'),
      open('٢٣ (تبرير)', 'هل المعادلةُ √((س − ٢)²) = س − ٢ صحيحةٌ أحيانًا، أم صحيحةٌ دائمًا، أم غيرُ صحيحةٍ أبدًا؟ فسِّرْ إجابتَك.', 'صحيحةٌ أحيانًا: √((س − ٢)²) = |س − ٢| ، وهي تساوي س − ٢ فقط عندما س ≥ ٢.'),
      REQ('٢٤ (تحدٍّ)', '√(س+9)=√3+√س', [3], { sol: ['ربّعْ: س + ٩ = ٣ + ٢√(٣س) + س ← ٦ = ٢√(٣س) ← ٣ = √(٣س) ← ٣س = ٩ ← س = ٣'] }),
      open('٢٥ (اكتب)', 'بعضُ القواعدِ العامّةِ المتعلّقةِ بحلِّ المعادلاتِ الجذريّة، موضّحًا هذه القواعدَ من خلالِ حلِّ معادلاتٍ جذريّة.', 'أعزلُ الجذرَ في طرفٍ، ثم أربّعُ الطرفين (كلَّ طرفٍ بأكملِه)، ثم أحلُّ المعادلةَ الناتجة، ثم أتحقّقُ من كلِّ حلٍّ في المعادلةِ الأصليّةِ لاستبعادِ الحلولِ الدخيلة.')])],
    ['📝 تدريبٌ على اختبار', 157, at(157, [
      mcq('٢٦', 'ما حلُّ المعادلةِ √(س + ٣) − ١ = س − ٤ ؟', ['١ ، ٦', '١', '−١ ، −٦', '٦'], 3, { sol: ['√(س + ٣) = س − ٣ ← س² − ٧س + ٦ = ٠ ← س = ١ أو ٦؛ س = ١ دخيل ← س = ٦'] }),
      mcq('٢٧', `أيُّ العباراتِ الآتيةِ تكافئُ ${PQ('√{36;27}')} ؟`, [PQ('{√3;3}'), PQ('{2√3;3}'), PQ('{√6;3}'), PQ('{3√2;2}')], 1, { sol: [PQ('√{36;27}={6;3√3}={2;√3}={2√3;3}')] })])],
    ['📚 مراجعةٌ تراكميّة', 157, at(157, [
      SB('٢٨ (الدرس ٩-١)', '3√7×2√6', '6√42'), SB('٢٩', '√{27;أ^2}', '{3√3;|أ|}'), SB('٣٠', '√{جـ^5;4د^5}', '{جـ^2√(جـد);2|د^3|}'),
      mcq('٣١ (فيزياء، الدرس ٨-٤)', 'قُذفَ جسمٌ إلى الأعلى من مستوى الأرضِ حسبَ المعادلةِ ع = ٦٩ن − ١٦ن² حيثُ (ع) ارتفاعُه بالأقدامِ بعد (ن) من الثواني. أوجدْ قيمَ ن عندما يكونُ ارتفاعُ الجسمِ ٩٦ قدمًا.', ['ن = ٢ أو ن = ٣', 'ن = ١٫٥', 'لا يوجدُ حلٌّ حقيقيّ (المميِّز سالب)', 'ن = ٦'], 2, { sol: ['١٦ن² − ٦٩ن + ٩٦ = ٠ ← المميِّز = ٤٧٦١ − ٦١٤٤ = −١٣٨٣ < ٠ ← لا يوجدُ حلٌّ حقيقيّ'] }),
      FQ('٣٢ (مهارة سابقة)', 'حلِّلْ ٢س² + ٧س + ٥', '2س^2+7س+5', '(2س+5)(س+1)'), FQ('٣٣', 'حلِّلْ ٦ب² + ٥ب − ٦', '6ب^2+5ب-6', '(2ب+3)(3ب-2)'), FQ('٣٤', 'حلِّلْ ٨ك² − ١٩ك + ٩ (أو اكتبْ «أولية»)', '8ك^2-19ك+9', '', { prime: true }),
      mcq('٣٥ (حدِّدِ الوحيدة الحد)', 'هل ١٢ وحيدةُ حد؟', ['نعم', 'لا'], 0, { sol: ['العددُ الثابتُ وحيدةُ حدّ.'] }), mcq('٣٦', 'هل ٤س³ وحيدةُ حد؟', ['نعم', 'لا'], 0, { sol: ['حاصلُ ضربِ عددٍ في متغيّرٍ بأسٍّ صحيح ← نعم'] }), mcq('٣٧', 'هل أ − ٢ب وحيدةُ حد؟', ['نعم', 'لا'], 1, { sol: ['هي ثنائيّةُ حد.'] })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 157, at(157, [
      num('٣٨', 'أوجدْ ناتجَ ٩².', 81), num('٣٩', 'أوجدْ ناتجَ ١٠⁶.', 1000000), num('٤٠', 'أوجدْ ناتجَ ٤⁵.', 1024),
      RX('٤١', `أوجدْ ناتجَ ${PQ('(8ف)^2')}`, '64ف^2', { free: true, q: '(8ف)^2' }), RX('٤٢', `أوجدْ ناتجَ ${PQ('({ل^3;9})^2')}`, '{ل^6;81}', { free: true, q: '({ل^3;9})^2' }), RX('٤٣', `أوجدْ ناتجَ ${PQ('(10ص^2)^3')}`, '1000ص^6', { free: true, q: '(10ص^2)^3' })])]] };
/** أداةٌ: فاحصُ الحلولِ الدخيلة لمعادلةِ √(أس+ب) = ج س + د */
function radEqTool(el) {
  el.innerHTML = `<div class="g9t"><div class="row c"><span>√(</span><input class="ans ta" type="number" value="1" style="width:60px"> س + <input class="ans tb" type="number" value="1" style="width:60px"><span>) = </span><input class="ans tc" type="number" value="1" style="width:60px"> س + <input class="ans td" type="number" value="-1" style="width:60px"></div><div class="out"></div></div>`;
  const draw = () => { const [a, b, c, d] = ['.ta', '.tb', '.tc', '.td'].map(s => +toW($(s, el).value)), o = $('.out', el); if ([a, b, c, d].some(x => !isFinite(x))) { o.textContent = 'اكتبْ أعدادًا.'; return; }
    // (أس+ب) = (جس+د)² ← ج²س² + (2جد − أ)س + (د² − ب) = 0
    const A = c * c, B = 2 * c * d - a, C = d * d - b; let rs = []; if (Math.abs(A) < 1e-12) { if (Math.abs(B) > 1e-12) rs = [-C / B]; } else { const D = B * B - 4 * A * C; if (D >= 0) rs = [(-B - Math.sqrt(D)) / (2 * A), (-B + Math.sqrt(D)) / (2 * A)]; }
    rs = [...new Set(rs.map(r => Math.round(r * 1e9) / 1e9))];
    o.innerHTML = `<div>بتربيعِ الطرفين: ${AR(A)}س² + ${AR(B)}س + ${AR(C)} = ٠</div>` + (rs.length ? rs.map(r => { const L = a * r + b, Rr = c * r + d, ok = L >= -1e-9 && Math.abs(Math.sqrt(Math.max(L, 0)) - Rr) < 1e-7; return `<div>س = ${dn(r, Number.isInteger(r) ? 0 : 3)}: الطرفُ الأيمنُ ${dn(Rr, 3)} ، الجذرُ ${L < 0 ? 'غيرُ معرَّف' : dn(Math.sqrt(L), 3)} ← <b style="color:${ok ? '#1a8a4a' : '#c0401a'}">${ok ? 'حلٌّ صحيح ✓' : 'حلٌّ دخيل ✘'}</b></div>`; }).join('') : '<div>لا يوجدُ حلٌّ حقيقيٌّ للمعادلةِ المربّعة ← لا حلَّ للمعادلةِ الجذريّة.</div>'); };
  $$('input', el).forEach(i => i.oninput = draw); draw();
}

/* ═════════ أداةٌ مشتركة: المثلثُ القائمُ القابلُ للسحب (إثراء) — فيثاغورس والنسبُ المثلّثيّة ═════════ */
function exs(n) { const [k, r] = simp(n); return r === 1 ? String(k) : k === 1 ? '√' + r : k + '√' + r; }
function triTool(el, mode = 'pyth', a0 = 3, b0 = 4) {
  const U = 14, AX = 150, AY = 290, W = 460, H = 420; let a = a0, b = b0;
  el.innerHTML = `<div class="g9t"><svg viewBox="0 0 ${W} ${H}" role="img" aria-label="مثلثٌ قائمُ الزاوية قابلٌ للسحب"></svg>
  <div class="row c"><label>الساقُ الأفقيّة <input class="sa" type="range" min="1" max="9" value="${a}"></label><label>الساقُ الرأسيّة <input class="sb" type="range" min="1" max="9" value="${b}"></label></div><div class="out"></div><p class="mut" style="text-align:center;font-size:.85em">اسحبِ النقطتين الملوّنتين أو استعملِ المنزلقين.</p></div>`;
  const svg = $('svg', el), out = $('.out', el), sa = $('.sa', el), sb = $('.sb', el);
  const N = 'http://www.w3.org/2000/svg';
  const poly = (pts, f, s) => `<polygon points="${pts.map(p => p.join(',')).join(' ')}" fill="${f}" stroke="${s}" stroke-width="1.5"/>`;
  const draw = () => {
    const B = [AX + a * U, AY], C = [AX, AY - b * U], A = [AX, AY]; let s = '';
    if (mode === 'pyth') {
      s += poly([A, B, [B[0], B[1] + a * U], [A[0], A[1] + a * U]], '#cfe8ff88', '#2b7fd0');
      s += poly([A, C, [C[0] - b * U, C[1]], [A[0] - b * U, A[1]]], '#d6f5d688', '#2e9b3a');
      s += poly([B, C, [C[0] + b * U, C[1] - a * U], [B[0] + b * U, B[1] - a * U]], '#ffe0b288', '#d9822b');
      s += `<text x="${AX + a * U / 2}" y="${AY + a * U / 2 + 5}" text-anchor="middle" font-size="16" fill="#1c5fa3">${AR(a * a)}</text><text x="${AX - b * U / 2}" y="${AY - b * U / 2 + 5}" text-anchor="middle" font-size="16" fill="#1f7a28">${AR(b * b)}</text><text x="${(B[0] + C[0] + b * U) / 2}" y="${(B[1] + C[1] - a * U) / 2 + 5}" text-anchor="middle" font-size="16" fill="#a85a10">${AR(a * a + b * b)}</text>`;
    }
    s += poly([A, B, C], mode === 'pyth' ? 'none' : '#fff6d0', '#222');
    s += `<path d="M${AX + 12},${AY} v-12 h-12" fill="none" stroke="#222"/>`;
    if (mode === 'trig') { const th = Math.atan2(b, a), r = 34; s += `<path d="M${B[0] - r},${B[1]} A${r},${r} 0 0 0 ${B[0] - r * Math.cos(th)},${B[1] - r * Math.sin(th)}" fill="none" stroke="#c0392b" stroke-width="2"/><text x="${B[0] - r - 20}" y="${B[1] - 8}" font-size="16" fill="#c0392b">θ</text>`;
      s += `<text x="${AX + a * U / 2}" y="${AY + 20}" text-anchor="middle" font-size="15">المجاور = ${AR(a)}</text><text x="${AX - 8}" y="${AY - b * U / 2}" text-anchor="end" font-size="15">المقابل = ${AR(b)}</text>`; }
    s += `<circle class="hb" cx="${B[0]}" cy="${B[1]}" r="12" fill="#2b7fd0" stroke="#fff" stroke-width="2" style="cursor:grab" tabindex="-1"/><circle class="hc" cx="${C[0]}" cy="${C[1]}" r="12" fill="#2e9b3a" stroke="#fff" stroke-width="2" style="cursor:grab"/>`;
    svg.innerHTML = s;
    const c2 = a * a + b * b, c = Math.sqrt(c2), int = Number.isInteger(c);
    if (mode === 'pyth') out.innerHTML = `<div>${AR(a)}² + ${AR(b)}² = ${AR(a * a)} + ${AR(b * b)} = <b>${AR(c2)}</b></div><div>الوترُ جـ = ${PQ('√' + c2)}${int || simp(c2)[1] === c2 ? '' : ` = ${PQ(exs(c2))}`} ≈ <b>${dn(c, 2)}</b></div>` + (int ? `<div style="color:#1f7a28"><b>(${AR(Math.min(a, b))} ، ${AR(Math.max(a, b))} ، ${AR(c)}) ثلاثيّةُ فيثاغورس</b></div>` : '<div>الوترُ ليس عددًا صحيحًا، فهذه ليستْ ثلاثيّةَ فيثاغورس.</div>');
    else { const deg = Math.atan2(b, a) * 180 / Math.PI; out.innerHTML = `<div>الوترُ = ${PQ('√' + c2)} ≈ ${dn(c, 2)} ، θ ≈ <b>${dn(deg, 1)}°</b></div><div>جا θ = ${AR(b)}÷${dn(c, 2)} ≈ <b>${dn(b / c, 3)}</b> &nbsp; جتا θ = ${AR(a)}÷${dn(c, 2)} ≈ <b>${dn(a / c, 3)}</b> &nbsp; ظا θ = ${AR(b)}÷${AR(a)} ≈ <b>${dn(b / a, 3)}</b></div>`; }
    sa.value = a; sb.value = b; wire();
  };
  const pt = e => { const r = svg.getBoundingClientRect(); return [(e.clientX - r.left) * W / r.width, (e.clientY - r.top) * H / r.height]; };
  const wire = () => { [['.hb', p => { a = Math.max(1, Math.min(9, Math.round((p[0] - AX) / U))); }], ['.hc', p => { b = Math.max(1, Math.min(9, Math.round((AY - p[1]) / U))); }]].forEach(([sel, f]) => { const h = $(sel, svg); h.onpointerdown = e => { h.setPointerCapture(e.pointerId); h.onpointermove = ev => { f(pt(ev)); draw(); const h2 = $(sel, svg); h2.setPointerCapture && h2.setPointerCapture(e.pointerId); h2.onpointermove = h.onpointermove; h2.onpointerup = () => { h2.onpointermove = null; }; }; h.onpointerup = () => { h.onpointermove = null; }; e.preventDefault(); }; }); };
  sa.oninput = () => { a = +sa.value; draw(); }; sb.oninput = () => { b = +sb.value; draw(); };
  draw();
}

/* ═════════ ٩-٤ نظرية فيثاغورس (ص ١٥٨–١٦٢) ═════════ */
const sqf = n => Math.round(n * 1e9) / 1e9;
/** شكلُ مثلثٍ قائمٍ بسيطٌ: ساقٌ أفقيّة (h) وساقٌ رأسيّة (v) ووتر (c) — النصوصُ كما في الكتاب والمجهولُ حرفٌ */
const FIGT = (h, v, c) => { const t = s => AR(String(s)); return `<svg viewBox="0 0 190 120" style="width:190px;max-width:60%;display:block;margin:4px auto;direction:ltr" role="img" aria-label="مثلثٌ قائمُ الزاوية"><polygon points="20,100 150,100 20,20" fill="#fff6d0" stroke="#222" stroke-width="1.6"/><path d="M20,88 h12 v12" fill="none" stroke="#222"/><text x="85" y="116" text-anchor="middle" font-size="14">${t(h)}</text><text x="8" y="62" text-anchor="middle" font-size="14">${t(v)}</text><text x="95" y="52" text-anchor="start" font-size="14">${t(c)}</text></svg>`; };
/** ضلعٌ مجهول: kind='hyp' (ساقان معلومان) أو 'leg' (وترٌ وساق) — القيمُ مربّعاتُها أعدادٌ صحيحة */
const SIDEQ = (tag, text, sq, o = {}) => { const v = Math.sqrt(sq), [k, r] = simp(sq); const exact = r === 1 ? null : exs(sq); return VX(tag, text, v, { dec: 2, ex: exact || undefined, ...o }); };
const sqTxt = (x, isRad) => isRad ? PQ('√' + x) : dn(x, Number.isInteger(x) ? 0 : 1);
const rt = (L) => L.join(' ، ');
/** هل الأطوالُ تشكّلُ مثلثًا قائمًا؟ sides: [[عرض, مربّع, صحيح?]] */
const clsT = sides => { const s = sides.slice().sort((p, q) => p[1] - q[1]); const lhs = sqf(s[0][1] + s[1][1]), rhs = sqf(s[2][1]); const right = Math.abs(lhs - rhs) < 1e-7; const triple = right && s.every(x => x[2]); return { s, lhs, rhs, right, triple }; };
const TRP = (tag, sides, o = {}) => { const k = clsT(sides), L = rt(sides.map(x => x[3] ? PQ(x[0]) : AR(x[0]))), m = x => (Number.isInteger(x) ? AR(x) : dn(x, 2));
  const why = `جـ = ${k.s[2][3] ? PQ(k.s[2][0]) : AR(k.s[2][0])} (الأكبر) : ${m(k.lhs)} ${k.right ? '=' : '≠'} ${m(k.rhs)}`;
  const text = `${o.pre || 'هل تشكّلُ الأطوالُ الآتيةُ أضلاعَ مثلثٍ قائمِ الزاوية؟'} <b>${L}</b>`;
  if (o.three) return mcq(tag, text + (o.post || ''), ['قائمُ الزاوية، وهي ثلاثيّةُ فيثاغورس', 'قائمُ الزاوية، وليستْ ثلاثيّةَ فيثاغورس', 'ليس قائمَ الزاوية'], k.triple ? 0 : k.right ? 1 : 2, { sol: [why] });
  return mcq(tag, text, ['نعم', 'لا'], k.right ? 0 : 1, { sol: [why + (k.right ? ' ← قائم' : ' ← ليس قائمًا')] }); };
const ints = (...v) => v.map(x => [String(x), x * x, true, false]);
GN.py1 = 'أوجدُ الوترَ في مثلثٍ قائم'; GN.py2 = 'أوجدُ ساقًا في مثلثٍ قائم'; GN.py3 = 'هل الأطوالُ تشكّلُ مثلثًا قائمًا؟';
G.py1 = lv => { const a = rr(2, lv > 1 ? 20 : 12), b = rr(2, lv > 1 ? 20 : 12); return SIDEQ('', `مثلثٌ قائمُ الزاويةِ طولا ساقَيه ${AR(a)} و${AR(b)}. أوجدْ طولَ الوتر (قرّبْ إلى أقربِ جزءٍ من مئة).`, a * a + b * b, { skill: 'py1' }); };
G.py2 = lv => { const b = rr(2, lv > 1 ? 15 : 9), c = b + rr(2, 9); return SIDEQ('', `في مثلثٍ قائمِ الزاويةِ طولُ الوترِ ${AR(c)} وطولُ أحدِ الساقين ${AR(b)}. أوجدْ طولَ الساقِ الأخرى (قرّبْ إلى أقربِ جزءٍ من مئة).`, c * c - b * b, { skill: 'py2' }); };
G.py3 = lv => { const T = [[3, 4, 5], [5, 12, 13], [8, 15, 17], [7, 24, 25], [20, 21, 29], [9, 40, 41]], t = pick(T).slice(), bad = Math.random() < 0.5; if (bad) t[2] += rr(1, 3); return TRP('', ints(...shuf(t)), { three: false }); };
const quadPos = (A, B, C) => { const d = B * B - 4 * A * C; return [(-B + Math.sqrt(d)) / (2 * A), (-B - Math.sqrt(d)) / (2 * A)]; };
const q28 = quadPos(2, 82, 1681 - 7225)[0], q30 = quadPos(1, -98, 2205), q31 = quadPos(1, -66, 1025);
units['9-4'] = { kind: 'lesson', title: 'نظريّةُ فيثاغورس', gens: ['py1', 'py2', 'py3'], idea: 'أحلُّ مسائلَ باستعمالِ نظريّةِ فيثاغورس، وأحدِّدُ إذا كان المثلثُ المُعطى قائمَ الزاويةِ أم لا.',
  vocab: [['الوتر', 'الضلعُ المقابلُ للزاويةِ القائمةِ في المثلثِ القائم، وهو أطولُ الأضلاع.'], ['الساق', 'كلٌّ من الضلعين الآخرَين في المثلثِ القائم.'], ['المعكوس', 'إذا استُبدلَ الفرضُ والنتيجةُ أحدُهما مكانَ الآخرِ في العبارةِ الشرطيّة (إذا كان … فإنّ …) كانتِ النتيجةُ معكوسَ العبارةِ الأصليّة.'], ['ثلاثيّة فيثاغورس', 'مجموعةُ ثلاثةِ أعدادٍ صحيحةٍ موجبةٍ تحقّقُ المعادلةَ جـ² = أ² + ب²، حيث جـ أكبرُ هذه الأعداد.']],
  intro: [
    { h: 'لماذا؟ أبعادُ شاشةِ التلفاز', p: 158, html: '<p>تُقاسُ أجهزةُ التلفازِ بطولِ قطرِ شاشاتِها؛ ويمكنُ استعمالُ نظريّةِ فيثاغورس لإيجادِ طولِ القطرِ إذا كان ارتفاعُ الشاشةِ وعرضُها معلومين.</p>' },
    { h: 'مفهومٌ أساسيّ: نظريّةُ فيثاغورس', p: 158, html: `<p>يُسمّى الضلعُ المقابلُ للزاويةِ القائمةِ في المثلثِ القائمِ <b>وترًا</b>، وهو أطولُ الأضلاع، ويُسمّى كلٌّ من الضلعين الآخَرين <b>ساقًا</b>.</p><p><b>التعبيرُ اللفظيّ:</b> إذا كان المثلثُ قائمَ الزاويةِ فإنّ مربّعَ الوترِ يساوي مجموعَ مربّعَي ضلعَيه (ساقَيه).</p><p><b>الرموز:</b> جـ² = أ² + ب²</p>` },
    { h: 'معكوسُ نظريّةِ فيثاغورس وثلاثيّاتُه', p: 159, html: `<p>إذا كانتِ الأطوالُ أ ، ب ، جـ لأضلاعِ مثلثٍ تحقّقُ المعادلةَ جـ² = أ² + ب² فإنّ المثلثَ قائمُ الزاوية. وإذا كانتْ جـ² ≠ أ² + ب² فلا يكونُ المثلثُ قائمَ الزاوية.</p><p><b>ثلاثيّةُ فيثاغورس:</b> مجموعةٌ من ثلاثةِ أعدادٍ صحيحةٍ موجبةٍ تحقّقُ المعادلةَ جـ² = أ² + ب²، حيثُ جـ أكبرُ هذه الأعداد؛ ومن الأمثلةِ على ذلك «٣ ، ٤ ، ٥» و«٥ ، ١٢ ، ١٣». وتحقّقُ مضاعفاتُ ثلاثيّاتِ فيثاغورس معكوسَ النظريّةِ أيضًا؛ لذا فإنّ «٦ ، ٨ ، ١٠» ثلاثيّةُ فيثاغورس أيضًا.</p>` },
    { h: '🔧 جرّبْ: مثلثٌ قائمٌ تسحبُه بنفسِك (إثراء)', tool: el => triTool(el, 'pyth') }],
  examples: [
    EX('مثال ١: إيجادُ طولِ ضلعٍ في مثلثٍ قائم (أ) الوتر', 158, 'أوجدْ طولَ الضلعِ المجهولِ في كلٍّ ممّا يأتي، وقرِّبِ الحلَّ إلى أقربِ جزءٍ من مئةٍ إذا لزمَ الأمر. (أ) أ = ١٠ ، ب = ٢٤ (ساقان).', [['نظريّةُ فيثاغورس', 'جـ² = أ² + ب²'], ['عوِّضْ', 'جـ² = ١٠² + ٢٤²'], ['بسِّطْ', `جـ² = ${AR(100)} + ${AR(576)} = ${AR(676)}`], ['خذِ الجذرَ التربيعيَّ الموجب', `جـ = ${AR(26)}`]]),
    CF(SIDEQ('١ (أ)', 'مثلثٌ قائمٌ ساقاه ٦ و٨. أوجدْ طولَ الوتر.', 36 + 64), { p: 158 }),
    EX('مثال ١ (ب): إيجادُ ساق', 158, 'الوترُ جـ = ١٥ وأحدُ الساقين أ = ٧. أوجدْ طولَ الساقِ الأخرى ب (قرِّبْ إلى أقربِ جزءٍ من مئة).', [['نظريّةُ فيثاغورس', 'جـ² = أ² + ب²'], ['عوِّضْ', '١٥² = ٧² + ب²'], ['بسِّطْ', `${AR(225)} = ${AR(49)} + ب²`], ['اطرحْ ٤٩ من الطرفين', `${AR(176)} = ب²`], ['الجذرُ التربيعيُّ الموجب', `ب = ${PQ('√176')} = ${PQ(exs(176))} ≈ ${dn(Math.sqrt(176), 2)}`]]),
    CF(SIDEQ('١ (ب)', 'في مثلثٍ قائمٍ الوترُ ١٦ وأحدُ الساقين ١٢. أوجدْ طولَ الساقِ الأخرى (قرّبْ إلى أقربِ جزءٍ من مئة).', 256 - 144), { p: 158 }),
    EX('مثال ٢ (من واقع الحياة): إبحار', 159, 'يكونُ شراعُ الزورقِ النهريِّ على صورةِ مثلثٍ قائمِ الزاويةِ، وتر الشراعِ ٦ م وقاعدتُه ٣ م. أوجدِ ارتفاعَ هذا الشراع.', [['نظريّةُ فيثاغورس', '٦² = ٣² + ع²'], ['بسِّطْ', `${AR(36)} = ${AR(9)} + ع²`], ['اطرحْ ٩ من الطرفين', `${AR(27)} = ع²`], ['الجذرُ التربيعيُّ (الموجب)', `ع = ${PQ('√27')} ≈ ${dn(Math.sqrt(27), 1)}`], ['الجواب', 'ارتفاعُ الشراعِ ٥٫٢ مترٍ تقريبًا']]),
    CF(SIDEQ('٢', 'لنفرضْ أنّ طولَ أطولِ ضلعٍ في الشراعِ ٩ م، وطولَ أقصرِ ضلعٍ فيه ٤ م. أوجدِ ارتفاعَ الشراع (قرّبْ إلى أقربِ جزءٍ من مئة).', 81 - 16), { p: 159 }),
    EX('مثال ٣: التحقّقُ من أنّ المثلثَ قائمُ الزاوية', 159, 'حدِّدْ إذا كانتِ الأطوالُ «٩ ، ١٢ ، ١٦» يمكنُ أن تشكّلَ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا.', [['الضلعُ الأكبرُ ١٦', 'جـ = ١٦ ، أ = ٩ ، ب = ١٢'], ['جـ² = أ² + ب² ؟', `${AR(256)} ؟ ${AR(81)} + ${AR(144)}`], ['بسِّطْ', `${AR(256)} ≠ ${AR(225)}`], ['الجواب', 'المثلثُ ليس قائمَ الزاوية']]),
    CF(TRP('٣ (أ)', ints(30, 40, 50), { pre: 'حدِّدْ إذا كانتِ الأطوالُ الآتيةُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا:' }), { p: 159 }), CF(TRP('٣ (ب)', ints(6, 12, 18), { pre: 'حدِّدْ إذا كانتِ الأطوالُ الآتيةُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا:' }), { p: 159 })],
  ex: [
    ['✅ تأكّد', 160, at(160, [
      SIDEQ('١', FIGT('ب', '٤', '٢١') + 'أوجدْ طولَ الضلعِ المجهولِ ب (قرِّبْ إلى أقربِ جزءٍ من مئة).', 21 * 21 - 16),
      SIDEQ('٢', FIGT('١٩', '٦', 'أ') + 'أوجدْ طولَ الضلعِ المجهولِ أ (قرِّبْ إلى أقربِ جزءٍ من مئة).', 19 * 19 + 36),
      SIDEQ('٣', FIGT('١٢', '٨', 'جـ') + 'أوجدْ طولَ الضلعِ المجهولِ جـ (قرِّبْ إلى أقربِ جزءٍ من مئة).', 144 + 64),
      num('٤ (كرة قدم، أ، مثال ٢)', 'ملعبُ كرةِ قدمٍ مستطيلُ الشكل. إذا كان طولُ قطرِ الملعبِ ١٢٥ م وعرضُه ٧٥ م، فكم طولُه (بالمتر)؟', Math.sqrt(125 * 125 - 75 * 75), { sol: [`الطولُ² = ${AR(125)}² − ${AR(75)}² = ${AR(10000)} ← الطولُ = ١٠٠ م`] }),
      num('٤ (ب)', 'مرّرَ حارسُ المرمى الكرةَ إلى الظهيرِ الأيمنِ الذي يبعدُ عنه ٣٠ م، فركلَها مباشرةً إلى لاعبِ الوسطِ الهجوميِّ الذي يقفُ على مسافةِ ٧٢ م منه (والمسارُ مثلثٌ قائمٌ كما في الشكل). فكم يبعدُ لاعبُ الوسطِ الهجوميُّ عن حارسِ مرماه (بالمتر)؟', Math.sqrt(900 + 5184), { sol: [`${AR(30)}² + ${AR(72)}² = ${AR(6084)} ← ${AR(78)} م`] }),
      TRP('٥ (مثال ٣)', ints(8, 12, 16)), TRP('٦', ints(7, 24, 25)), TRP('٧', ints(15, 25, 45))])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 160, at(160, [
      SIDEQ('٨', FIGT('٢', 'ب', '١٢') + 'أوجدْ طولَ الضلعِ المجهولِ ب.', 144 - 4), SIDEQ('٩', FIGT('√١١', 'جـ', '٢٠') + 'أوجدْ طولَ الضلعِ المجهولِ جـ.', 400 - 11),
      SIDEQ('١٠', FIGT('١٦', 'ب', '٢٦') + 'أوجدْ طولَ الضلعِ المجهولِ ب.', 676 - 256), SIDEQ('١١', FIGT('√٢٣', '√٥', 'جـ') + 'أوجدْ طولَ الضلعِ المجهولِ جـ.', 23 + 5),
      SIDEQ('١٢', FIGT('٧', 'أ', '٢٥') + 'أوجدْ طولَ الضلعِ المجهولِ أ.', 625 - 49), SIDEQ('١٣', FIGT('√٣', '√٣٥', 'أ') + 'أوجدْ طولَ الضلعِ المجهولِ أ (الساقان √٣ و√٣٥).', 3 + 35),
      mcq('١٤ (تلفاز، مثال ٢)', 'أرادَ مهندٌ شراءَ طاولةٍ مستطيلةٍ يضعُ عليها تلفازًا قطرُ قاعدتِه ٢٧ بوصة، وبُعدا الطاولةِ ٢٠ بوصةً و٢٦ بوصة. هل تناسبُ الطاولةُ التلفاز؟', ['نعم', 'لا'], Math.sqrt(400 + 676) > 27 ? 0 : 1, { sol: [`قطرُ الطاولةِ = ${PQ('√1076')} ≈ ${dn(Math.sqrt(1076), 1)} بوصة، وهو أكبرُ من ٢٧ بوصة ← تناسبُ الطاولةُ التلفاز.`] }),
      TRP('١٥', ints(9, 40, 41), { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' }),
      TRP('١٦', [['3', 9, true, false], ['2√10', 40, false, true], ['√41', 41, false, true]], { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' }),
      TRP('١٧', [['√5', 5, false, true], ['7', 49, true, false], ['14', 196, true, false]], { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' }),
      TRP('١٨', [['8', 64, true, false], ['31.5', 992.25, false, false], ['32.5', 1056.25, false, false]], { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' }),
      TRP('١٩', [['√65', 65, false, true], ['6√2', 72, false, true], ['√97', 97, false, true]], { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' }),
      TRP('٢٠', ints(17, 33, 98), { three: true, pre: 'حدِّدْ إذا كانتِ الأطوالُ تشكّلُ أضلاعَ مثلثٍ قائمِ الزاويةِ أم لا، ثم إذا كانتْ ثلاثيّةَ فيثاغورس:' })])],
    ['🧮 مسائلُ متنوّعة', 161, at(161, [
      SIDEQ('٢١ (هندسة، أ)', FIGT('س', '١١', '٢٣') + 'في المثلثِ القائمِ المجاورِ الوترُ ٢٣ وأحدُ الساقين ١١. ما قيمةُ س (قرّبْ إلى أقربِ جزءٍ من مئة)؟', 529 - 121),
      VX('٢١ (ب)', 'ما مساحةُ المثلثِ (قرّبْ إلى أقربِ جزءٍ من عشرة)؟ (المساحةُ = ½ × ١١ × س)', 0.5 * 11 * Math.sqrt(408), { dec: 1, exact: false, unit: 'وحدة مربّعة', sol: [`س = ${PQ('√408')} ≈ ${dn(Math.sqrt(408), 2)} ← المساحةُ = ½ × ١١ × ${dn(Math.sqrt(408), 2)} ≈ ${dn(0.5 * 11 * Math.sqrt(408), 1)}`] }),
      SIDEQ('٢٢', 'من التمثيلِ البيانيِّ: أ(٥ ، ٦) ، ب(−٥ ، −١) ، جـ(٥ ، −١) والمثلثُ أ ب جـ قائمٌ في جـ. أوجدْ طولَ الوتر أ ب (قرّبْ إلى أقربِ جزءٍ من مئة). (قيمٌ تقريبيّة من الرسم)', 10 * 10 + 7 * 7),
      SIDEQ('٢٣', 'من التمثيلِ البيانيِّ: د(−٤ ، ٣) ، هـ(٣ ، ٣) ، و(٣ ، −١) والمثلثُ د هـ و قائمٌ في هـ. أوجدْ طولَ الوتر د و (قرّبْ إلى أقربِ جزءٍ من مئة). (قيمٌ تقريبيّة من الرسم)', 7 * 7 + 4 * 4),
      SIDEQ('٢٤ (هندسة)', 'أوجدْ طولَ قطرِ مكعّبٍ طولُ ضلعِه ٥ سم (قرّبْ إلى أقربِ جزءٍ من مئة). تلميح: أوجدْ أوّلًا قطرَ القاعدةِ ثم قطرَ المكعّب.', 75, { sol: [`قطرُ القاعدةِ² = ٥² + ٥² = ٥٠ ؛ قطرُ المكعّب² = ٥٠ + ٢٥ = ٧٥ ← ${PQ('5√3')} ≈ ${dn(Math.sqrt(75), 2)} سم`] }),
      VX('٢٥ (منزل)', 'يمثّلُ الشكلُ الواجهةَ العلويّةَ لمنزلٍ عرضُها ٢٤ مترًا، وطولُ الضلعين المائلين لها ١٦ مترًا. أوجدْ ارتفاعَ الواجهةِ مقرّبًا إلى أقربِ جزءٍ من عشرةٍ من المتر.', Math.sqrt(256 - 144), { dec: 1, exact: false, unit: 'م', sol: [`نصفُ القاعدةِ ١٢ م: ع² = ١٦² − ١٢² = ١١٢ ← ع ≈ ${dn(Math.sqrt(112), 1)} م`] }),
      SIDEQ('٢٦ (شاحنات)', 'صنعَ أحمدُ منحدرًا خشبيًّا لسحبِ صناديقَ على عربةٍ ذاتِ عجلاتٍ من مخزنِه إلى الشاحنة؛ المسافةُ الأفقيّةُ ٤ م وارتفاعُ الشاحنةِ ١٫٢ م. ما طولُ المنحدر (قرّبْ إلى أقربِ جزءٍ من مئة)؟', 16 + 1.44, { ex: undefined }),
      num('٢٧ (هندسة)', 'أوجدْ طولَ قطرِ مربّعٍ مساحتُه ٢٤٢ سم² (بالسنتيمتر).', Math.sqrt(2 * 242), { sol: ['ضلعُ المربّع² = ٢٤٢ ؛ القطر² = ٢×٢٤٢ = ٤٨٤ ← القطر = ٢٢ سم'] }),
      num('٢٨', 'إذا كان جـ الوترَ في مثلثٍ قائمٍ فأوجدِ الطولَ المجهولَ: أ = س ، ب = س + ٤١ ، جـ = ٨٥. (س = ؟)', q28, { sol: ['س² + (س + ٤١)² = ٨٥² ← ٢س² + ٨٢س − ٥٥٤٤ = ٠ ← س = ٣٦'] }),
      num('٢٩', 'أ = ١٢ ، ب = س − ٢ ، جـ = س. أوجدْ س.', 37, { sol: ['١٤٤ + (س − ٢)² = س² ← ١٤٨ − ٤س = ٠ ← س = ٣٧'] }),
      num('٣٠', 'أ = س − ٤٧ ، ب = س ، جـ = س + ٢. أوجدْ س.', q30[0], { sol: ['(س − ٤٧)² + س² = (س + ٢)² ← س² − ٩٨س + ٢٢٠٥ = ٠ ← س = ٣٥ أو ٦٣؛ س = ٣٥ يعطي ضلعًا سالبًا (−١٢) فيُرفض ← س = ٦٣'] }),
      num('٣١', 'أ = س − ٣٢ ، ب = س − ١ ، جـ = س. أوجدْ س.', q31[0], { sol: ['(س − ٣٢)² + (س − ١)² = س² ← س² − ٦٦س + ١٠٢٥ = ٠ ← س = ٢٥ أو ٤١؛ س = ٢٥ يعطي ضلعًا سالبًا فيُرفض ← س = ٤١'] }),
      VX('٣٢ (هندسة، الساقُ الأقصر)', 'طولُ أحدِ ضلعَي مثلثٍ قائمِ الزاويةِ أقلُّ بمقدارِ ٨ سم عن طولِ الضلعِ الآخر، وطولُ وترِه ٣٠ سم. أوجدْ طولَ الساقِ الأقصر (قرّبْ إلى أقربِ جزءٍ من مئة).', -4 + Math.sqrt(434), { dec: 2, exact: false, unit: 'سم', sol: ['س² + (س + ٨)² = ٩٠٠ ← س² + ٨س − ٤١٨ = ٠ ← س = −٤ + √٤٣٤ ≈ ١٦٫٨٣'] }),
      VX('٣٢ (الساقُ الأخرى)', 'وطولُ الساقِ الأخرى (قرّبْ إلى أقربِ جزءٍ من مئة).', 4 + Math.sqrt(434), { dec: 2, exact: false, unit: 'سم', sol: ['س + ٨ ≈ ٢٤٫٨٣ سم'] }),
      VX('٣٣ (الكعبةُ المشرّفة)', 'بابُ الكعبةِ المشرّفةِ مصنوعٌ من الذهبِ الخالصِ على هيئةِ مستطيلٍ أبعادُه التقريبيّةُ ٣٫٢ م و١٫٧ م. فكم طولُ قطرِه (قرّبْ إلى أقربِ جزءٍ من مئة)؟', Math.sqrt(3.2 * 3.2 + 1.7 * 1.7), { dec: 2, exact: false, unit: 'م', sol: [`${dn(3.2, 1)}² + ${dn(1.7, 1)}² = ${dn(10.24 + 2.89, 2)} ← القطرُ ≈ ${dn(Math.sqrt(13.13), 2)} م`] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 161, at(161, [
      VX('٣٤ (تحدٍّ)', 'أوجدْ قيمةَ س في الشكلِ المجاورِ (مثلثٌ قائمٌ ضلعُه ٨ وقاعدتُه ١٤، وفي داخلِه مثلثٌ قائمٌ آخرُ ضلعُه ٢). قرّبْ إلى أقربِ جزءٍ من مئة.', Math.sqrt(196 - 64 - 4), { dec: 2, ex: exs(128), sol: ['الوترُ² = ١٤² − ٨² = ١٣٢ ؛ س² + ٢² = ١٣٢ ← س² = ١٢٨ ← س = ' + PQ('8√2') + ' ≈ ١١٫٣١'] }),
      open('٣٥ (تبرير)', 'أعطِ مثالًا مضادًّا للعبارةِ الآتية: «تتساوى مساحتا مثلثين قائمَي الزاويةِ إذا تساوى طولا وترَيهما».', 'مثلثٌ ساقاه ٦ و٨ (وترُه ١٠) مساحتُه ٢٤ ، ومثلثٌ قائمٌ آخرُ وترُه ١٠ وساقاه ٥ و' + PQ('√75') + ' مساحتُه ' + dn(0.5 * 5 * Math.sqrt(75), 2) + ' ؛ فالوتران متساويان والمساحتان مختلفتان.')])],
    ['✍️ اكتشفِ الخطأ واكتب', 162, at(162, [
      mcq('٣٦ (اكتشفِ الخطأ)', 'يحاولُ حسامٌ وحازمٌ تحديدَ إن كانتِ الأعدادُ «٣٦ ، ٧٧ ، ٨٥» تشكّلُ ثلاثيّةَ فيثاغورس. فأيُّهما إجابتُه صحيحة؟', ['حسام (نعم)', 'حازم (لا)'], 36 * 36 + 77 * 77 === 85 * 85 ? 0 : 1, { sol: [`${AR(36)}² + ${AR(77)}² = ${AR(1296)} + ${AR(5929)} = ${AR(7225)} = ${AR(85)}² ← حسامٌ صحيح؛ أخطأَ حازمٌ إذ جعلَ ٧٧ هو الوتر (الوترُ أكبرُ الأضلاع).`] }),
      open('٣٧ (اكتب)', 'وضِّحْ كيف تحدِّدُ إن كانتْ أطوالُ ثلاثِ قطعٍ مستقيمةٍ تشكّلُ مثلثًا قائمَ الزاوية.', 'نرتّبُ الأطوالَ ونأخذُ أكبرَها جـ ثم نحسبُ مربّعاتِ الأطوالِ الثلاثة؛ فإن كان مربّعُ الأكبرِ يساوي مجموعَ مربّعَي الآخرَين فالمثلثُ قائمُ الزاوية، وإلا فلا.')])],
    ['📝 تدريبٌ على اختبار', 162, at(162, [
      mcq('٣٨ (هندسة)', 'أوجدِ الطولَ المجهولَ في الشكلِ أدناه (مثلثٌ قائمٌ: الوترُ ١٥ وأحدُ الساقين ٨).', ['−١٧', '−√١٦١', '√١٦١', '١٧'], 2, { sol: [`س² = ${AR(225)} − ${AR(64)} = ${AR(161)} ← ${PQ('√161')}`] }),
      mcq('٣٩', 'ما حلُّ المعادلةِ: س + ١ = √(س + ١) ؟', ['٠ ، ٣', 'صفر', '٣', 'ليس لها حلّ'], 1, { sol: ['بالتربيع: س² + ٢س + ١ = س + ١ ← س² + س = ٠ ← س = ٠ أو س = −١، وكلاهما يحقّقُ المعادلة. للمعادلةِ حلّان: −١ و٠، والخيارُ الواردُ في الكتابِ هو ٠.'] }),
      num('٤٠ (إجابةٌ قصيرة)', 'يتقاضى سبّاكٌ ٤٠ ريالًا عن الساعةِ الأولى إذا عملَ خارجَ محلِّه، بالإضافةِ إلى مبلغِ ٨ ريالاتٍ عن كلِّ نصفِ ساعةٍ إضافيّة. فإذا عملَ السبّاكُ ٤ ساعات، فكم ريالًا يتقاضى؟', 40 + 6 * 8, { sol: ['الساعةُ الأولى ٤٠ ريالًا ، والساعاتُ الثلاثُ المتبقّيةُ = ٦ أنصافِ ساعة × ٨ = ٤٨ ← ٨٨ ريالًا'] })])],
    ['📚 مراجعةٌ تراكميّة', 162, at(162, [
      REQ('٤١ (الدرس ٩-٣)', '√(10س)=10', [10]), REQ('٤٢', '4=2+√(1+√س)', [9], { sol: ['√(١ + √س) = ٢ ← ١ + √س = ٤ ← √س = ٣ ← س = ٩'] }), REQ('٤٣', '√(15-س)=3-√س', [], { sol: ['بتربيعِ الطرفين: ١٥ − س = ٩ − ٦√س + س ← س − ٣√س − ٣ = ٠ ← √س = (٣ + √٢١)/٢ ≈ ٣٫٧٩ وهو أكبرُ من ٣، فيكونُ ٣ − √س سالبًا ← الحلُّ دخيل ← لا يوجدُ حلّ'] }),
      SB('٤٤ (الدرس ٩-٢)', '√18-4√2', '-√2'), SB('٤٥', '3√5-5√3+9√5', '12√5-5√3'), SB('٤٦', '4√3+6√12', '16√3'),
      RX('٤٧ (مهارةٌ سابقة)', `أوجدْ ناتجَ الضربِ: ${PQ('(ب+8)(ب+2)')}`, 'ب^2+10ب+16', { q: '(ب+8)(ب+2)', free: true }), RX('٤٨', `أوجدْ ناتجَ الضربِ: ${PQ('(س-4)(س-9)')}`, 'س^2-13س+36', { q: '(س-4)(س-9)', free: true }), RX('٤٩', `أوجدْ ناتجَ الضربِ: ${PQ('(ص+4)(ص-8)')}`, 'ص^2-4ص-32', { q: '(ص+4)(ص-8)', free: true })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 162, at(162, [
      num('٥٠', 'حُلَّ التناسبَ: س/٥ = ١٢/٣', 20), num('٥١', 'حُلَّ التناسبَ: ١٢/س = ٣/٤', 16), num('٥٢', 'حُلَّ التناسبَ: ١٠/س = ٥/٤', 8), num('٥٣', 'حُلَّ التناسبَ: ٣/٥ = ١٢/(س + ٨)', 12)])]] };

/* ═════════ أداةٌ: المسافةُ بين نقطتين على المستوى الإحداثيّ (إثراء) ═════════ */
function svgDrag(svg, W, H, getPts, onSet, R = 26) {
  const pt = e => { const r = svg.getBoundingClientRect(); return [(e.clientX - r.left) * W / r.width, (e.clientY - r.top) * H / r.height]; };
  let cur = -1;
  svg.addEventListener('pointerdown', e => { const p = pt(e), P = getPts(); let bi = -1, bd = R; P.forEach((q, i) => { const d = Math.hypot(q[0] - p[0], q[1] - p[1]); if (d < bd) { bd = d; bi = i; } }); if (bi >= 0) { cur = bi; svg.setPointerCapture(e.pointerId); e.preventDefault(); } });
  svg.addEventListener('pointermove', e => { if (cur >= 0) onSet(cur, pt(e)); });
  const end = () => { cur = -1; }; svg.addEventListener('pointerup', end); svg.addEventListener('pointercancel', end);
}
const sgn = v => v < 0 ? '−' + AR(-v) : AR(v);
function distTool(el) {
  const U = 20, O = 220, W = 440; const P = [[-4, 3], [3, -2]];
  el.innerHTML = `<div class="g9t"><svg viewBox="0 0 ${W} ${W}" role="img" aria-label="مستوى إحداثيّ فيه نقطتان قابلتان للسحب"></svg><div class="row c"><label>س١ <input class="i0" type="number" min="-10" max="10" value="${P[0][0]}" style="width:64px"></label><label>ص١ <input class="i1" type="number" min="-10" max="10" value="${P[0][1]}" style="width:64px"></label><label>س٢ <input class="i2" type="number" min="-10" max="10" value="${P[1][0]}" style="width:64px"></label><label>ص٢ <input class="i3" type="number" min="-10" max="10" value="${P[1][1]}" style="width:64px"></label></div><div class="out"></div><p class="mut" style="text-align:center;font-size:.85em">اسحبِ النقطتين أو اكتبْ إحداثيّاتِهما.</p></div>`;
  const svg = $('svg', el), out = $('.out', el), ins = [0, 1, 2, 3].map(i => $('.i' + i, el));
  const X = x => O + x * U, Y = y => O - y * U;
  const draw = () => { const [[x1, y1], [x2, y2]] = P; let s = '';
    for (let i = -10; i <= 10; i++) s += `<line x1="${X(i)}" y1="0" x2="${X(i)}" y2="${W}" stroke="${i ? '#e3e8ee' : '#555'}" stroke-width="${i ? 1 : 1.6}"/><line x1="0" y1="${Y(i)}" x2="${W}" y2="${Y(i)}" stroke="${i ? '#e3e8ee' : '#555'}" stroke-width="${i ? 1 : 1.6}"/>`;
    s += `<polyline points="${X(x1)},${Y(y1)} ${X(x2)},${Y(y1)} ${X(x2)},${Y(y2)}" fill="none" stroke="#999" stroke-dasharray="5 4" stroke-width="2"/><line x1="${X(x1)}" y1="${Y(y1)}" x2="${X(x2)}" y2="${Y(y2)}" stroke="#d9534f" stroke-width="3"/>`;
    s += `<circle cx="${X(x1)}" cy="${Y(y1)}" r="9" fill="#2b7fd0" stroke="#fff" stroke-width="2"/><circle cx="${X(x2)}" cy="${Y(y2)}" r="9" fill="#2e9b3a" stroke="#fff" stroke-width="2"/><text x="${X(x1) + 12}" y="${Y(y1) - 10}" font-size="14" fill="#1c5fa3">١</text><text x="${X(x2) + 12}" y="${Y(y2) - 10}" font-size="14" fill="#1f7a28">٢</text>`;
    svg.innerHTML = s; const dx = x2 - x1, dy = y2 - y1, q = dx * dx + dy * dy, d = Math.sqrt(q);
    out.innerHTML = `<div>ف = √((${sgn(x2)} − ${x1 < 0 ? '(' + sgn(x1) + ')' : sgn(x1)})² + (${sgn(y2)} − ${y1 < 0 ? '(' + sgn(y1) + ')' : sgn(y1)})²)</div><div>= √(${dx < 0 ? '(' + sgn(dx) + ')' : sgn(dx)}² + ${dy < 0 ? '(' + sgn(dy) + ')' : sgn(dy)}²) = √(${AR(dx * dx)} + ${AR(dy * dy)}) = ${q ? PQ('√' + q) : '٠'}${q && simp(q)[1] !== q ? ' = ' + PQ(exs(q)) : ''} ≈ <b>${dn(d, 2)}</b></div>`;
    ins.forEach((inp, i) => { if (document.activeElement !== inp) inp.value = P[i >> 1][i & 1]; }); };
  svgDrag(svg, W, W, () => P.map(p => [X(p[0]), Y(p[1])]), (i, p) => { P[i] = [Math.max(-10, Math.min(10, Math.round((p[0] - O) / U))), Math.max(-10, Math.min(10, Math.round((O - p[1]) / U)))]; draw(); });
  ins.forEach((inp, i) => inp.oninput = () => { const v = Math.round(+toW(inp.value)); if (isFinite(v) && Math.abs(v) <= 10) { P[i >> 1][i & 1] = v; draw(); } });
  draw();
}

/* ═════════ اختبار منتصف الفصل (ص ١٦٣) ═════════ */
const SQQ = (tag, text, sq, o = {}) => SIDEQ(tag, text, sq, o);
units.t9m = { kind: 'test', title: 'اختبارُ منتصفِ الفصل', idea: 'الدروس ٩-١ إلى ٩-٤.',
  ex: [['📝 بسِّطْ كلَّ عبارةٍ فيما يأتي (الدرس ٩-١)', 163, at(163, [
    SB('١', '2√25', '10'), SB('٢', '(√12)(√8)', '4√6'), RX('٣', `بسِّطْ: ${PQ('√(72سص^5ع^6)')}`, '6ص^2|ع^3|√(2سص)', { q: '√(72سص^5ع^6)' }),
    SB('٤', '{3;1+√5}', '{3√5-3;4}'), SB('٥', '{1;5-√7}', '{5+√7;18}'),
    mcq('٦ (اختيارٌ من متعدّد)', `أيُّ القيمِ الآتيةِ تساوي ${PQ('√{16;32}')} ؟`, [PQ('{1;2}'), '٢', PQ('{√2;2}'), '٤'], 2, { sol: [`${PQ('√{16;32}')} = ${PQ('√{1;2}')} = ${PQ('{√2;2}')}`] })])],
  ['📝 بسِّطْ كلَّ عبارةٍ فيما يأتي (الدرس ٩-٢)', 163, at(163, [
    SB('٧', '3√2+5√2', '8√2'), SB('٨', '√11-3√11', '-2√11'), SB('٩', '6√2+4√50', '26√2'), SB('١٠', '√27-√48', '-√3'),
    SB('١١', '(4√3)(2√6)', '24√2'), SB('١٢', '(3√20)(2√5)', '60'), SB('١٣', '(√5+√7)(√20+√3)', '10+√15+2√35+√21'),
    SB('١٤ (هندسة)', '(3√2)(6√10)', '36√5', { pre: 'أوجدْ مساحةَ المستطيلِ الذي بُعداه ٣√٢ و٦√١٠' })])],
  ['📝 حُلَّ كلَّ معادلةٍ وتحقّقْ من صحّةِ الحلّ (الدرس ٩-٣)', 163, at(163, [
    REQ('١٥', '√(5س)-1=4', [5]), REQ('١٦', '√(ب-2)=6', [38], { v: 'ب' }), REQ('١٧', '√(15-س)=4', [-1]), REQ('١٨', '√(3س^2-32)=س', [4]), REQ('١٩', '√(2س-1)=2س-7', [5]), REQ('٢٠', '√(س+1)+2=4', [3]),
    VX('٢١ (هندسة)', 'قانونُ المساحةِ الجانبيّةِ لمخروطٍ يُعطى بالصيغةِ م = ط نق √(نق² + ع²) حيثُ نق نصفُ قطرِ القاعدةِ وع ارتفاعُ المخروط. استخدمْ هذه الصيغةَ لحسابِ ارتفاعِ المخروطِ الذي م = ١٢١ سم² ونق = ٣ سم (قرّبْ إلى أقربِ جزءٍ من عشرة؛ التقريبُ من إثراءِ المُعدّ).', Math.sqrt((121 / (3 * Math.PI)) ** 2 - 9), { dec: 1, exact: false, unit: 'سم', sol: ['√(٩ + ع²) = ١٢١ ÷ (٣ط) ≈ ١٢٫٨٤ ← ٩ + ع² ≈ ١٦٤٫٩ ← ع ≈ ١٢٫٥ سم'] })])],
  ['📝 نظريّةُ فيثاغورس (الدرس ٩-٤)', 163, at(163, [
    mcq('٢٢ (اختيارٌ من متعدّد)', 'أيُّ الأطوالِ التاليةِ تشكّلُ أطوالَ أضلاعِ مثلثٍ قائمِ الزاوية؟', ['٩ ، ١٢ ، ١٥', '٦ ، ٦ ، ١٢', '٣ ، ٤ ، ٨', '٣ ، ٥ ، ٣'], clsT([[9, 81], [12, 144], [15, 225]]).right && !clsT([[6, 36], [6, 36], [12, 144]]).right && !clsT([[3, 9], [4, 16], [8, 64]]).right && !clsT([[3, 9], [5, 25], [3, 9]]).right ? 0 : -1, { sol: ['٩² + ١٢² = ٨١ + ١٤٤ = ٢٢٥ = ١٥²'] }),
    SIDEQ('٢٣', FIGT('٣', '٣', '؟') + 'أوجدْ طولَ الضلعِ المجهولِ (قرّبْ إلى أقربِ جزءٍ من عشرة).', 18, { dec: 1 }),
    SIDEQ('٢٤', FIGT('؟', '٥', '١٠') + 'أوجدْ طولَ الضلعِ المجهولِ (قرّبْ إلى أقربِ جزءٍ من عشرة).', 100 - 25, { dec: 1 })])]] };

/* ═════════ ٩-٥ المسافة بين نقطتين (ص ١٦٤–١٦٧) ═════════ */
const pT = (x, y) => `(${sgn(x)} ، ${sgn(y)})`;
const DQ = (tag, p1, p2, o = {}) => SIDEQ(tag, `${o.pre || 'أوجدِ المسافةَ بين النقطتين'} ${pT(...p1)} ، ${pT(...p2)}${o.post || ' (قرّبْ إلى أقربِ جزءٍ من مئةٍ إذا لزمَ الأمر).'}`, (p1[0] - p2[0]) ** 2 + (p1[1] - p2[1]) ** 2, { sol: [`ف = √((${sgn(p2[0])} − ${p1[0] < 0 ? '(' + sgn(p1[0]) + ')' : sgn(p1[0])})² + (${sgn(p2[1])} − ${p1[1] < 0 ? '(' + sgn(p1[1]) + ')' : sgn(p1[1])})²) = √${AR((p1[0] - p2[0]) ** 2 + (p1[1] - p2[1]) ** 2)}`], ...o });
/** قيمُ المتغيّر أ: النقطةُ التي فيها 'أ' في موضعِ س أو ص */
const AVQ = (tag, p1, p2, d2, dshow, o = {}) => { const [P, Q] = p1.includes('أ') ? [p1, p2] : [p2, p1], k = P.indexOf('أ'), c = Q[k], oth = (P[1 - k] - Q[1 - k]) ** 2, rem = d2 - oth; if (rem < 0 || !Number.isInteger(Math.sqrt(rem))) throw new Error('AVQ ' + tag); const r = Math.sqrt(rem), vals = r === 0 ? [c] : [c - r, c + r].sort((a, b) => a - b);
  const sh = p => `(${p.map(v => v === 'أ' ? 'أ' : sgn(v)).join(' ، ')})`;
  return lst(tag, `${o.pre || 'أوجدِ القيمَ الممكنةَ للمتغيّرِ أ'} إذا كانتِ المسافةُ بين النقطتين ${sh(p1)} ، ${sh(p2)} تساوي ${dshow}. (اكتبِ القيمَ مفصولةً بفاصلة)`, vals, { unordered: true, p: o.p, sol: [`(أ ${c < 0 ? '+ ' + AR(-c) : '− ' + AR(c)})² + ${AR(oth)} = ${AR(d2)} ← (أ ${c < 0 ? '+ ' + AR(-c) : '− ' + AR(c)})² = ${AR(rem)} ← أ = ${vals.map(sgn).join(' أو ')}`] }); };
GN.ds1 = 'المسافةُ بين نقطتين'; GN.ds2 = 'قيمةٌ ممكنةٌ لإحداثيّ';
G.ds1 = lv => { const R = lv > 1 ? 12 : 8, p1 = [nz(-R, R), nz(-R, R)], p2 = [nz(-R, R), nz(-R, R)]; if (p1[0] === p2[0] && p1[1] === p2[1]) p2[0]++; return DQ('', p1, p2, { skill: 'ds1' }); };
G.ds2 = lv => { const r = rr(1, 8), c = rr(-6, 6), y1 = rr(-6, 6), dy = nz(-6, 6), d2 = r * r + dy * dy; return AVQ('', ['أ', y1], [rr(-6, 6) === 99 ? 0 : c, y1 + dy], d2, `√${AR(d2)}`, { skill: 'ds2' }); };
units['9-5'] = { kind: 'lesson', title: 'المسافةُ بين نقطتين', gens: ['ds1', 'ds2'], idea: 'أجدُ المسافةَ بين نقطتين في المستوى الإحداثيّ.',
  vocab: [['قانون المسافة بين نقطتين', 'ف = √((س₂ − س₁)² + (ص₂ − ص₁)²)، وهو يعتمدُ على نظريّةِ فيثاغورس.']],
  intro: [
    { h: 'لماذا؟ طائرةُ الإنقاذ', p: 164, html: '<p>تستعملُ طائرةُ الإنقاذِ المروحيّةُ نظامَ تحديدِ المواقعِ العالميِّ (GPS) لحسابِ المسافةِ المباشرةِ بين موقعين. وتستطيعُ التحليلَ لمسافةِ ٩٠٠ كيلومترٍ قبل إعادةِ تزويدِها بالوقود. إذا كانت مهمّةُ الطائرةِ نقلَ شخصٍ من مكّةَ المكرّمةِ إلى الرياض، وإذا افترضنا أنّ المدينةَ المنوّرةَ هي نقطةُ الأصل، ومكّةُ المكرّمةُ عند النقطةِ (٠ ، −٤٠٠)، والرياضُ عند النقطةِ (٨٠٠ ، ٠)، فهل يمكنُ للطائرةِ إكمالُ المهمّةِ دونَ التزوّدِ بالوقودِ في أثناءِ الطريق؟</p>' },
    { h: 'مفهومٌ أساسيّ: المسافةُ بين نقطتين', p: 164, html: `<p><b>التعبيرُ اللفظيّ:</b> المسافةُ ف بين نقطتين إحداثيّاتُهما (س₁ ، ص₁) و(س₂ ، ص₂) يُعبَّرُ عنها بالقانون:</p><p style="text-align:center">${PQ('ف=√((س₂-س₁)^2+(ص₂-ص₁)^2)')}</p><p>يمكنُ استعمالُ هذا القانونِ لإيجادِ المسافةِ بين أيِّ نقطتين على المستوى الإحداثيّ.</p>` },
    { h: 'تحقّقْ من الطائرة', p: 164, html: `<p>المسافةُ بين مكّةَ (٠ ، −٤٠٠) والرياضِ (٨٠٠ ، ٠): ف = ${PQ('√(800^2+400^2)')} = ${PQ('√800000')} = ${PQ('400√5')} ≈ ${dn(Math.sqrt(800000), 1)} كلم، وهي أقلُّ من ٩٠٠ كلم؛ فيمكنُ للطائرةِ إكمالُ المهمّةِ دونَ التزوّد (حسابٌ من إثراءِ المُعدّ).</p>` },
    { h: '🔧 جرّبْ: المسافةُ بين نقطتين (إثراء)', tool: el => distTool(el) }],
  examples: [
    EX('مثال ١: المسافةُ بين نقطتين', 164, 'أوجدِ المسافةَ بين النقطتين (٥ ، ٣) ، (١ ، −٢).', [['قانونُ المسافةِ بين نقطتين', 'ف = √((س₂ − س₁)² + (ص₂ − ص₁)²)'], ['(س₁ ، ص₁) = (٥ ، ٣) ، (س₂ ، ص₂) = (١ ، −٢)', `ف = ${PQ('√((1-5)^2+(-2-3)^2)')}`], ['بسِّطْ', `ف = ${PQ('√((-4)^2+(-5)^2)')}`], ['رَبِّعْ', `ف = ${PQ('√(16+25)')} = ${PQ('√41')}`], ['بسِّطْ', `ف ≈ ${dn(Math.sqrt(41), 1)} تقريبًا`]]),
    CF(DQ('١ (أ)', [4, 2], [-3, -1]), { p: 164 }), CF(DQ('١ (ب)', [-7, -2], [-5, -8]), { p: 164 }),
    EX('مثال ٢ (من واقع الحياة): ترفيه', 165, 'يمتلكُ صالحٌ مسرحًا منزليًّا، ويوضّحُ الشكلُ التلفازَ والمقاعد. يوصي صانعو التلفازِ المشاهدين بالجلوسِ بعيدًا عنه مسافةً لا تقلُّ عن ١٣ قدمًا من أجلِ السلامة. إذا كان طولُ كلِّ مربّعٍ في المستوى المجاورِ ١ قدم، فهل غرفةُ صالحٍ مناسبةٌ لوضعِ التلفازِ بداخلها؟ مقدّمةُ شاشةِ التلفازِ عند النقطةِ (١ ، ١١)، وأولُ مقعدٍ عند النقطةِ (٧ ، ٢).', [['قانونُ المسافةِ', 'ف = √((س₂ − س₁)² + (ص₂ − ص₁)²)'], ['عوِّضْ', `ف = ${PQ('√((7-1)^2+(2-11)^2)')}`], ['بسِّطْ', `ف = ${PQ('√(6^2+(-9)^2)')} = ${PQ('√117')}`], ['≈', `ف ≈ ${dn(Math.sqrt(117), 1)} قدمًا`], ['الجواب', 'لا، اتّساعُ الغرفةِ ليس كافيًا لهذا الجهاز (١٠٫٨ < ١٣).']]),
    CF(mcq('٢', 'يوصي صانعو مكبّراتِ الصوتِ (الميكروفونات) بوضعِها على مسافةٍ لا تقلُّ عن ٨ أقدامٍ من مكانِ الجلوس. فإذا وُضعَ ميكروفونٌ في النقطةِ (٩ ، ٠) ومكانُ الجلوسِ (٧ ، ٢)، فهل غرفةُ صالحٍ مناسبةٌ لوضعِ الجهاز؟', ['نعم', 'لا'], Math.sqrt(8) >= 8 ? 0 : 1, { sol: [`ف = ${PQ('√((9-7)^2+(0-2)^2)')} = ${PQ('√8')} ≈ ${dn(Math.sqrt(8), 2)} < ٨ ← غيرُ مناسبة`] }), { p: 165 }),
    EX('مثال ٣: إيجادُ الإحداثيّ المجهول', 165, 'أوجدِ القيمَ الممكنةَ للمتغيّرِ أ إذا كانتِ المسافةُ بين النقطتين (٤ ، ٧) ، (أ ، ٣) تساوي ٥ وحدات.', [['قانونُ المسافةِ', 'ف = √((س₂ − س₁)² + (ص₂ − ص₁)²)'], ['عوِّضْ', `٥ = ${PQ('√((4-أ)^2+(7-3)^2)')}`], ['بسِّطْ', `٥ = ${PQ('√((4-أ)^2+16)')} = ${PQ('√(أ^2-8أ+32)')}`], ['رَبِّعْ كلا الطرفين', `٢٥ = أ² − ٨أ + ٣٢`], ['اطرحْ ٢٥ من الطرفين', '٠ = أ² − ٨أ + ٧'], ['حلِّلْ', '٠ = (أ − ١)(أ − ٧)'], ['خاصيّةُ الضربِ الصفريّ', 'أ − ١ = ٠ أو أ − ٧ = ٠'], ['حُلَّ كلَّ معادلة', 'أ = ١ أو أ = ٧']]),
    CF(AVQ('٣', [2, 'أ'], [-6, 2], 100, '١٠ وحدات'), { p: 165 })],
  ex: [
    ['✅ تأكّد', 166, at(166, [
      DQ('١ (مثال ١)', [6, -2], [12, 8]), DQ('٢', [4, 8], [-3, -6]), DQ('٣', [-2, -4], [-5, -3]),
      SIDEQ('٤ (مسافات، أ، مثال ٢)', 'منزلُ عمرَ عند النقطةِ (١ ، ٢) والمدرسةُ عند (−٣ ، ١٢)، وطولُ ضلعِ كلِّ مربّعٍ في المستوى الإحداثيّ كيلومترٌ واحد. أوجدِ المسافةَ بين منزلِ عمرَ والمدرسةِ (بالكيلومتر، قرّبْ إلى أقربِ جزءٍ من مئة).', 16 + 100),
      SIDEQ('٤ (ب)', 'المسجدُ يقعُ عند النقطةِ (٠ ، ٠). أوجدِ المسافةَ بين منزلِ عمرَ (١ ، ٢) والمسجد (بالكيلومتر، قرّبْ إلى أقربِ جزءٍ من مئة).', 1 + 4),
      AVQ('٥ (مثال ٣)', [-5, 'أ'], [3, 1], 89, PQ('√89')), AVQ('٦', [6, 'أ'], [5, 0], 17, PQ('√17')), AVQ('٧', [5, 8], ['أ', 2], 45, PQ('3√5')), AVQ('٨', ['أ', 6], [-6, 2], 160, PQ('4√10'))])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 166, at(166, [
      DQ('٩ (مثال ١)', [5, 8], [5, 7]), DQ('١٠', [6, -9], [9, -9]), DQ('١١', [3, -3], [7, 2]), DQ('١٢', [-7, 8], [3, 10]), DQ('١٣', [-11, 9], [3, -4]), DQ('١٤', [-3, 5], [5, -3]),
      VX('١٥ (تحديدُ مواقع، أ: المسافةُ التي قطعها سعد)', 'أرادَ سعدٌ وجمالٌ أن يلتقيا في مطعمِ مشويّاتٍ كما في التمثيلِ المجاور، فاستعملَ سعدٌ قاربَه للوصولِ إلى المطعم، في حين استعملَ جمالٌ سيّارتَه، علمًا بأنّ طولَ ضلعِ كلِّ مربّعٍ كيلومترٌ واحد. (قيمٌ تقريبيّة من الرسم: بيتُ سعد (٣ ، ٥)، المطعم (٣ ، −٥)، بيتُ جمال (−٢ ، ٠)). ما المسافةُ التي قطعها سعد (بالكيلومتر)؟', 10, { dec: 0, exact: false, unit: 'كلم', sol: ['من (٣ ، ٥) إلى (٣ ، −٥): ف = |٥ − (−٥)| = ١٠ كلم (المسافةُ رأسيّة)'] }),
      VX('١٥ (ب)', 'ما المسافةُ التي قطعها جمال (قرّبْ إلى أقربِ جزءٍ من مئة)؟', Math.sqrt(50), { dec: 2, ex: exs(50), unit: 'كلم', sol: [`ف = ${PQ('√((3-(-2))^2+(-5-0)^2)')} = ${PQ('√50')} = ${PQ('5√2')} ≈ ${dn(Math.sqrt(50), 2)} كلم`] }),
      VX('١٥ (جـ)', 'ما النسبةُ بين المسافةِ التي قطعها سعد إلى المسافةِ التي قطعها جمال (قرّبْ إلى أقربِ جزءٍ من مئة)؟', 10 / Math.sqrt(50), { dec: 2, exact: false, sol: [`النسبةُ = ١٠ ÷ ${PQ('5√2')} = ${PQ('√2')} ≈ ${dn(10 / Math.sqrt(50), 2)}`] }),
      AVQ('١٦ (مثال ٣)', [-9, -2], ['أ', 5], 49, '٧'), AVQ('١٧', ['أ', -6], [-5, 2], 100, '١٠'), AVQ('١٨', ['أ', 0], [3, 1], 2, PQ('√2')), AVQ('١٩', [4, 'أ'], [8, 4], 20, PQ('2√5')),
      VX('٢٠', 'أوجدِ المسافةَ بين النقطتين (٤ ، ٢) ، (٦ ، −٢/٣) (قرّبْ إلى أقربِ جزءٍ من مئة).', Math.hypot(2, 2 + 2 / 3), { dec: 2, exact: false }),
      VX('٢١', 'أوجدِ المسافةَ بين النقطتين (٤/٥ ، −١) ، (٢ ، −١/٢) (قرّبْ إلى أقربِ جزءٍ من مئة).', Math.hypot(2 - 0.8, -0.5 + 1), { dec: 2, exact: false }),
      VX('٢٢', 'أوجدِ المسافةَ بين النقطتين (٤√٥ ، ٧) ، (٦√٥ ، ١) (قرّبْ إلى أقربِ جزءٍ من مئة).', Math.hypot(2 * Math.sqrt(5), 6), { dec: 2, ex: exs(56) }),
      VX('٢٣ (هندسة)', 'أوجدْ محيطَ الشكلِ الرباعيِّ أ ب جـ د الذي رؤوسُه أ(−٣ ، −٤) ، ب(−١ ، ٤) ، جـ(٤ ، ٥) ، د(٦ ، −٥)، ثم قرِّبِ الناتجَ إلى أقربِ جزءٍ من عشرة.', Math.sqrt(68) + Math.sqrt(26) + Math.sqrt(104) + Math.sqrt(82), { dec: 1, exact: false, sol: [`أب = √٦٨ ، ب جـ = √٢٦ ، جـ د = √١٠٤ ، د أ = √٨٢ ← المحيطُ ≈ ${dn(Math.sqrt(68) + Math.sqrt(26) + Math.sqrt(104) + Math.sqrt(82), 1)}`] })])],
    ['🧮 مسائلُ تطبيقيّة', 167, at(167, [
      VX('٢٤ (منافذُ المملكة)', 'يقعُ منفذُ حالةِ عمّارَ عند النقطةِ (−٢ ، ٤) ومنفذُ البطحاءِ عند (٥ ، ٠). ما المسافةُ الجويّةُ التقريبيّةُ بين المنفذين بالكيلومتر؟ (مقياسُ الرسم: تمثّلُ كلُّ وحدةٍ على الخارطةِ ٢٠٠ كلم؛ قرّبْ إلى أقربِ كيلومتر).', 200 * Math.sqrt(65), { dec: 0, exact: false, unit: 'كلم', sol: [`ف = ${PQ('√65')} ≈ ${dn(Math.sqrt(65), 2)} وحدة ← × ٢٠٠ ≈ ${dn(200 * Math.sqrt(65), 0)} كلم`] }),
      VX('٢٥ (سياحة، أ)', 'الفندقُ عند (٠ ، ٠) والمتحفُ عند (٢٫٢٥ ، ٣) والمطعمُ عند (٤٫٥ ، ١) والحديقةُ العامّةُ عند (٣٫٥ ، −١) (قيمٌ تقريبيّة من الرسم)، ويمثّلُ طولُ ضلعِ كلِّ مربّعٍ ٥٠٠ م. ما المسافةُ التي يقطعُها الفندقُ إلى المتحفِ بالمتر؟', 500 * Math.hypot(2.25, 3), { dec: 0, exact: false, unit: 'م' }),
      VX('٢٥ (ب)', 'ما المسافةُ بين المتحفِ والمطعمِ بالمتر (قرّبْ إلى أقربِ جزءٍ من عشرة)؟', 500 * Math.hypot(2.25, 2), { dec: 1, exact: false, unit: 'م' }),
      VX('٢٥ (جـ)', 'أوجدِ المسافةَ المباشرةَ من الحديقةِ العامّةِ إلى الفندقِ بالمتر (قرّبْ إلى أقربِ جزءٍ من عشرة).', 500 * Math.hypot(3.5, 1), { dec: 1, exact: false, unit: 'م' })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 167, at(167, [
      mcq('٢٦ (تحدٍّ): هل المثلثُ أ ب جـ قائمُ الزاوية؟', 'إذا كانت أ(−٧ ، ٣) ، ب(٤ ، ٠) ، جـ(−٤ ، ٤) إحداثيّاتِ رؤوسِ مثلث، فهل هو قائمُ الزاوية؟ (الطريقةُ الأولى: قانونُ المسافةِ ومعكوسُ فيثاغورس)', ['نعم', 'لا'], clsT([['', 130], ['', 80], ['', 10]]).right ? 0 : 1, { sol: ['أب² = ١٢١ + ٩ = ١٣٠ ؛ ب جـ² = ٦٤ + ١٦ = ٨٠ ؛ أ جـ² = ٩ + ١ = ١٠ ؛ ٨٠ + ١٠ = ٩٠ ≠ ١٣٠ ← ليس قائمًا. (الطريقةُ الثانية: ميلُ أجـ × ميلُ ب جـ ≠ −١).'] }),
      open('٢٧ (تبرير)', 'فسِّرْ لماذا تكونُ هناك قيمتان ممكنتان عند البحثِ عن الإحداثيّ المجهولِ لنقطةٍ عند إعطاءِ إحداثيّاتِ نقطتين والمسافةِ بينهما.', 'لأنّ معادلةَ المسافةِ بعد التربيعِ تحتوي (أ − ج)² = عدد موجب، وللمعادلةِ التربيعيّةِ حلّان: القيمةُ على جهةٍ من النقطةِ الأخرى والقيمةُ المقابلةُ لها على الجهةِ الأخرى (بُعدُ كلٍّ منهما واحد).')])],
    ['📝 تدريبٌ على اختبار', 167, at(167, [
      num('٢٨ (إجابةٌ قصيرة)', 'انطلقَ قاربان من الموقعِ نفسِه وفي الوقتِ نفسِه كما في التمثيلِ المجاور (قيمٌ تقريبيّة من الرسم: وصلَ الأوّلُ إلى (٣ ، ٤) والثاني إلى (−٦ ، −٨)). ما المسافةُ بينهما؟', 15, { sol: [`ف = √((٣ + ٦)² + (٤ + ٨)²) = √(٨١ + ١٤٤) = √٢٢٥ = ١٥`] })])],
    ['📚 مراجعةٌ تراكميّة (الدرس ٩-٤)', 167, at(167, [
      SIDEQ('٢٩', 'إذا كان جـ يمثّلُ طولَ الوترِ في المثلثِ القائمِ الزاويةِ، فأوجدِ الطولَ المجهولَ: أ = ١٦ ، ب = ٦٣ ، جـ = ؟ (قرّبْ إلى أقربِ جزءٍ من مئة).', 256 + 3969),
      SIDEQ('٣٠ (أ)', 'ب = ٣ ، أ = √١١٢ ، جـ = ؟ (قرّبْ إلى أقربِ جزءٍ من مئة).', 112 + 9),
      SIDEQ('٣٠ (ب)', 'جـ = ١٤ ، أ = ٩ ، ب = ؟ (قرّبْ إلى أقربِ جزءٍ من مئة).', 196 - 81),
      VX('٣١ (طيران، الدرس ٩-٣)', 'يمكنُ تمثيلُ العلاقةِ بين طولِ طائرةٍ (ل) بالأقدامِ والكتلةِ المناسبةِ لأجنحتِها (ب) بالأرطالِ بالمعادلةِ ل = ك√ب حيثُ (ك) ثابتُ التناسب. أوجدْ قيمةَ (ك) لهذه الطائرةِ (طولُها ٢٣٢ قدمًا وكتلةُ أجنحتِها ٨٧٠٠٠٠ رطل) إلى أقربِ جزءٍ من مئة.', 232 / Math.sqrt(870000), { dec: 2, exact: false, sol: ['٢٣٢ = ك√٨٧٠٠٠٠ ← ك = ٢٣٢ ÷ ٩٣٢٫٧ ≈ ٠٫٢٥'] })])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 167, at(167, [
      num('٣٢', 'حُلَّ التناسبَ: ٤/د = ٢/١٠', 20), num('٣٣', 'حُلَّ التناسبَ: ٦/٥ = ف/١٥', 18), num('٣٤', 'حُلَّ التناسبَ: ٢٠/٨ = هـ/٢١', 52.5),
      VX('٣٥', 'حُلَّ التناسبَ: ٦/٧ = ٧/جـ (قرّبْ إلى أقربِ جزءٍ من مئة).', 49 / 6, { dec: 2, exact: false }), VX('٣٦', 'حُلَّ التناسبَ: ١٦/٧ = ٩/م (قرّبْ إلى أقربِ جزءٍ من مئة).', 63 / 16, { dec: 2, exact: false }), VX('٣٧', 'حُلَّ التناسبَ: ب/٢ = ٤٥/٦٨ (قرّبْ إلى أقربِ جزءٍ من مئة).', 90 / 68, { dec: 2, exact: false })])]] };

/* ═════════ أداةٌ: مثلثان متشابهان بمعاملِ تكبير (إثراء) ═════════ */
function simTool(el) {
  let a = 3, b = 4, k = 1.5;
  el.innerHTML = `<div class="g9t"><svg viewBox="0 0 460 260" role="img" aria-label="مثلثان متشابهان"></svg><div class="row c"><label>الساقُ الأفقيّة <input class="sa" type="range" min="2" max="8" value="${a}"></label><label>الساقُ الرأسيّة <input class="sb" type="range" min="2" max="8" value="${b}"></label><label>معاملُ التكبير <input class="sk" type="range" min="0.5" max="3" step="0.5" value="${k}"></label></div><div class="out"></div></div>`;
  const svg = $('svg', el), out = $('.out', el);
  const draw = () => { a = +$('.sa', el).value; b = +$('.sb', el).value; k = +$('.sk', el).value; let s = '';
    const tri = (x0, y0, p, q, U, col, lab) => `<polygon points="${x0},${y0} ${x0 + p * U},${y0} ${x0},${y0 - q * U}" fill="${col}33" stroke="${col}" stroke-width="2"/><path d="M${x0 + 10},${y0} v-10 h-10" fill="none" stroke="${col}"/><text x="${x0 + p * U / 2}" y="${y0 + 16}" text-anchor="middle" font-size="14">${dn(p, p % 1 ? 1 : 0)}</text><text x="${x0 - 6}" y="${y0 - q * U / 2}" text-anchor="end" font-size="14">${dn(q, q % 1 ? 1 : 0)}</text><text x="${x0 + 8}" y="${y0 - q * U - 6}" font-size="14" fill="${col}">${lab}</text>`;
    s += tri(30, 235, a, b, 14, '#2b7fd0', 'المثلثُ ١');
    const U2 = Math.min(14, 190 / (a * k), 200 / (b * k)); s += tri(250, 235, a * k, b * k, U2, '#d9822b', 'المثلثُ ٢');
    svg.innerHTML = s; const c = Math.hypot(a, b), ang = Math.atan2(b, a) * 180 / Math.PI;
    out.innerHTML = `<div>نسبةُ التشابه = <b>${dn(k, 1)}</b> (المثلثُ ٢ مرسومٌ بمقياسٍ مناسبٍ للشاشة)</div><div>الساقُ الأفقيّةُ: ${dn(a * k, 1)} ÷ ${AR(a)} = ${dn(k, 1)} &nbsp; الساقُ الرأسيّةُ: ${dn(b * k, 1)} ÷ ${AR(b)} = ${dn(k, 1)} &nbsp; الوترُ: ${dn(c * k, 2)} ÷ ${dn(c, 2)} = ${dn(k, 1)}</div><div>الزوايا المتناظرةُ متساوية: ${dn(ang, 1)}° ، ${dn(90 - ang, 1)}° ، ٩٠°</div>`; };
  $$('input', el).forEach(i => i.oninput = draw); draw();
}
/** فاحصُ النسبِ المثلثيّة في معملِ ٩-٧ (جدولٌ محسوب) */
function ratioTable(el) {
  const rows = [[2.5, 4], [5, 8], [10, 16], [3, 4], [6, 8], [1, 1]];
  el.innerHTML = `<div class="g9t"><div style="overflow:auto"><table class="tb"><thead><tr><th>ب جـ</th><th>أ جـ</th><th>أ ب (الوتر)</th><th>ب جـ ÷ أ جـ</th><th>ب جـ ÷ أ ب</th><th>أ جـ ÷ أ ب</th><th>الزاوية أ</th><th>الزاوية ب</th></tr></thead><tbody></tbody></table></div><p class="mut" style="font-size:.85em">غيِّرْ أطوالَ الساقين في أيِّ صفٍّ (يوجدُ ثلاثةُ أصفٍّ معطاةٌ في الكتاب وثلاثةٌ لك).</p></div>`;
  const tb = $('tbody', el);
  const draw = () => { tb.innerHTML = rows.map((r, i) => { const [p, q] = r, h = Math.hypot(p, q); return `<tr><td><input class="ans r${i}0" type="number" step="0.5" min="0.5" value="${p}" style="width:70px"></td><td><input class="ans r${i}1" type="number" step="0.5" min="0.5" value="${q}" style="width:70px"></td><td>${dn(h, 2)}</td><td>${dn(p / q, 2)}</td><td>${dn(p / h, 2)}</td><td>${dn(q / h, 2)}</td><td>${dn(Math.atan2(p, q) * 180 / Math.PI, 0)}°</td><td>${dn(Math.atan2(q, p) * 180 / Math.PI, 0)}°</td></tr>`; }).join(''); rows.forEach((r, i) => [0, 1].forEach(j => { const inp = $(`.r${i}${j}`, tb); inp.onchange = () => { const v = +toW(inp.value); if (v > 0 && v < 1000) { r[j] = v; draw(); } }; })); };
  draw();
}
/* ═════════ ٩-٦ المثلثات المتشابهة (ص ١٦٨–١٧٣) ═════════ */
const NV = (tag, text, val, o = {}) => Number.isInteger(Math.round(val * 1e9) / 1e9) ? num(tag, text, Math.round(val), o) : VX(tag, text, val, { dec: 2, exact: false, ...o });
const YN = (tag, text, yes, why, o = {}) => mcq(tag, text, ['نعم، متشابهان', 'لا، ليسا متشابهين'], yes ? 0 : 1, { sol: [why], ...o });
const angTri = (a, b) => 180 - a - b;
const ratioTxt = (p, q) => `${dn(p, p % 1 ? 2 : 0)} ÷ ${dn(q, q % 1 ? 2 : 0)} = ${dn(p / q, 2)}`;
GN.sm1 = 'أوجدُ ضلعًا مجهولًا في مثلثين متشابهين'; GN.sm2 = 'قياساتٌ غيرُ مباشرة (الظلّ)'; GN.sm3 = 'هل المثلثان متشابهان؟ (الأضلاع)';
G.sm1 = lv => { const k = pick([2, 3, 1.5, 2.5, 4]), a = rr(2, 8), b = rr(a + 1, 12), c = rr(b + 1, 15); const which = pick([0, 1, 2]), nm = ['ص', 'ع', 'س'][which]; const A = [a, b, c], S = A.map(x => x * k); const known = [0, 1, 2].filter(i => i !== which);
  return NV('', `△ أ ب جـ ~ △ س ص ع ؛ أ = ${dn(a, 0)} ، ب = ${AR(b)} ، جـ = ${AR(c)} ، ${['س', 'ص', 'ع'][known[0]]} = ${dn(S[known[0]], S[known[0]] % 1 ? 1 : 0)}. أوجدْ ${['س', 'ص', 'ع'][which]}.`, S[which], { skill: 'sm1' }); };
G.sm2 = lv => { const h = pick([1.5, 1.6, 1.2, 1.8]), s = pick([0.6, 0.8, 0.5, 0.9]), S = pick([2.4, 3.2, 4, 5.5, 6]); return NV('', `طولُ شخصٍ ${dn(h, 1)} م وطولُ ظلِّه ${dn(s, 1)} م. فإذا كان طولُ ظلِّ شجرةٍ في اللحظةِ نفسِها ${dn(S, 1)} م، فما ارتفاعُها (بالمتر، قرّبْ إلى أقربِ جزءٍ من مئة)؟`, h * S / s, { skill: 'sm2', unit: 'م' }); };
G.sm3 = lv => { const a = rr(2, 9), b = rr(a, 12), c = rr(b, 14), k = pick([2, 3, 4]), same = Math.random() < 0.5, d = same ? c * k : c * k + rr(1, 3); return YN('', `هل المثلثان اللذان أطوالُ أضلاعِهما (${AR(a)} ، ${AR(b)} ، ${AR(c)}) و(${AR(a * k)} ، ${AR(b * k)} ، ${AR(d)}) متشابهان؟`, same, `النسبُ: ${ratioTxt(a * k, a)} ، ${ratioTxt(b * k, b)} ، ${ratioTxt(d, c)}`, { skill: 'sm3' }); };
units['9-6'] = { kind: 'lesson', title: 'المثلثاتُ المتشابهة', gens: ['sm1', 'sm2', 'sm3'], idea: 'أحدِّدُ ما إذا كان مثلثان متشابهين أم لا، وأجدُ العناصرَ المجهولةَ في مثلثين متشابهين.',
  vocab: [['المثلثات المتشابهة', 'المثلثاتُ التي لها الشكلُ نفسُه، إلّا أنّه ليس من الضروريِّ أن تكونَ لها أطوالُ الأضلاعِ نفسُها. الرمز ~ يُستعملُ ليشيرَ إلى مثلثين متشابهين، وتُكتبُ رؤوسُ المثلثاتِ المتشابهةِ بالترتيبِ للدلالةِ على الأجزاءِ المتناظرة.']],
  intro: [
    { h: 'لماذا؟ ارتفاعُ ساريةِ العلم', p: 168, html: '<p>لقياسِ ارتفاعِ ساريةِ علمِ المدرسةِ يحتاجُ فهدٌ إلى قياسِ طولِ ظلّه وطولِ ظلِّ السارية، ثم استعمالِ المثلثاتِ المتشابهةِ والقياساتِ غيرِ المباشرة.</p>' },
    { h: 'مفهومٌ أساسيّ: المثلثاتُ المتشابهة', p: 168, html: `<p><b>التعبيرُ اللفظيّ:</b> إذا تشابهَ مثلثان، فإنّ قياساتِ زواياهما المتناظرةِ متساوية، وقياساتِ أضلاعِهما المتناظرةِ متناسبة.</p><p><b>مثال:</b> إذا كان △ أ ب جـ ~ △ د هـ و فإنّ ق∠أ = ق∠د ، ق∠ب = ق∠هـ ، ق∠جـ = ق∠و ، و${PQ('{أب;دهـ}={بجـ;هـو}={أجـ;دو}')}.</p><p>يمكنُ استعمالُ المقارنةِ بين قياساتِ الزوايا المتناظرةِ لتحديدِ إنْ كان المثلثان متشابهين، ويمكنُ أيضًا استعمالُ المقارنةِ بين نسبِ أطوالِ الأضلاعِ المتناظرةِ.</p>` },
    { h: 'قراءةُ الرياضيّات', p: 169, html: '<p>ق∠أ تُقرأ: قياسُ الزاويةِ أ.</p>' },
    { h: '🔧 جرّبْ: مثلثان متشابهان ومعاملُ التكبير (إثراء)', tool: el => simTool(el) }],
  examples: [
    EX('مثال ١: تحديدُ المثلثين المتشابهين (بالزوايا)', 168, 'حدِّدْ ما إذا كان المثلثان الآتيان متشابهين أم لا، وبرِّرْ إجابتَك. في المثلثِ الأوّلِ ق∠ب = ١٨٠ − (٥٧ + ٥٧) = ٦٦°. وفي المثلثِ الثاني ق∠و = ٦٦° وق∠د = ق∠هـ = س.', [['قياسُ ∠ب', `${AR(180)} − (${AR(57)} + ${AR(57)}) = ${AR(66)}°`], ['مجموعُ زوايا المثلث ١٨٠', `س + ${AR(66)} + س = ${AR(180)}`], ['اطرحْ ٦٦ من الطرفين', `٢س = ${AR(114)}`], ['اقسمْ على ٢', `س = ${AR(57)}`], ['النتيجة', 'ق∠د = ق∠هـ = ٥٧° ، ق∠و = ق∠ب = ٦٦°؛ وبما أنّ الزوايا المتناظرةَ متساوية فإنّ △ هـ و د ~ △ أ ب جـ']]),
    CF(YN('١', 'حدِّدْ ما إذا كان △ أ ب جـ الذي فيه ق∠أ = ٦٨° ، ق∠ب = ق∠جـ يشابهُ △ د هـ ف حيث ق∠هـ = ق∠ف = ٥٤°. وبرِّرْ إجابتَك.', 68 === 180 - 2 * 54, `ق∠ب = ق∠جـ = (١٨٠ − ٦٨) ÷ ٢ = ٥٦° ، بينما ق∠هـ = ق∠ف = ٥٤° ← الزوايا غيرُ متساوية ← ليسا متشابهين`), { p: 168 }),
    EX('مثال ٢: تحديدُ المثلثين المتشابهين (بالأضلاع)', 169, 'حدِّدْ ما إذا كان △ ف س ز ، △ و س ص متشابهين أم لا، وبرِّرْ إجابتَك (فس = ١٢ ، وس = ٤ ، سز = ١٥ ، س ص = ٥ ، فز = ٩ ، وص = ٣).', [['نسبُ الأضلاعِ المتناظرة', `${PQ('{12;4}')} = ${AR(3)} ، ${PQ('{15;5}')} = ${AR(3)} ، ${PQ('{9;3}')} = ${AR(3)}`], ['النتيجة', 'الأضلاعُ المتناظرةُ متناسبة ← △ ف س ز ~ △ و س ص']]),
    CF(YN('٢', 'حدِّدْ ما إذا كان △ أ ب جـ الذي فيه أب = ٦ ، ب جـ = ١٦ ، أ جـ = ٢٠ يشابهُ △ ع ك ل حيث ع ك = ٣ ، ك ل = ٨ ، ع ل = ٩. وفسِّرْ إجابتَك.', 6 / 3 === 16 / 8 && 16 / 8 === 20 / 9, `${ratioTxt(6, 3)} ، ${ratioTxt(16, 8)} ، ${ratioTxt(20, 9)} ← النسبُ غيرُ متساوية ← ليسا متشابهين`), { p: 169 }),
    EX('مثال ٣: إيجادُ قياساتِ العناصرِ المجهولة', 169, 'أوجدْ قياساتِ العناصرِ المجهولةِ في المثلثين المتشابهين المجاورين: المثلثُ الصغيرُ أضلاعُه ٥ و٧ و٨، وفي المثلثِ الكبيرِ يناظرُ الضلعَ ٥ الضلعُ ١٢٫٥، ويناظرُ الضلعَ ٨ الضلعُ جـ، ويناظرُ الضلعَ ٧ الضلعُ أ.', [['الأضلاعُ المتناظرةُ في المثلثين المتشابهين متناسبة', `${PQ('{أ جـ;ر ل}={ب جـ;ك ر}')}`], ['عوِّضْ', `${PQ('{جـ;8}={12.5;5}')}`], ['اضربْ تبادليًّا', `٥ جـ = ${AR(100)}`], ['اقسمْ على ٥', 'جـ = ٢٠'], ['وبالمثل', `${PQ('{أ;7}={12.5;5}')} ← ٥أ = ${dn(87.5, 1)} ← أ = ${dn(17.5, 1)}`], ['قياساتُ العناصرِ المجهولة', 'جـ = ٢٠ ، أ = ١٧٫٥']]),
    CF(NV('٣ (أ): ب', 'في المثلثين المتشابهين (٢٤ ، ب ، أ) و(٨ ، ٧ ، ١٠) ، زواياهما ٨٧° و٤٣° و٥٠°، أوجدْ ب (الضلعُ المناظرُ للضلعِ ٧).', 7 * 24 / 8), { p: 169 }), CF(NV('٣ (أ): أ', 'وأوجدْ أ (الضلعُ المناظرُ للضلعِ ١٠).', 10 * 24 / 8), { p: 169 }), CF(num('٣ (أ): س', 'وأوجدْ قياسَ الزاويةِ س بالدرجات.', 50), { p: 169 }),
    CF(VX('٣ (ب)', 'في الشكلِ مثلثان قائمان متشابهان: الصغيرُ ساقاه ٧ و٥، والكبيرُ قاعدتُه ١١. أوجدْ طولَ الساقِ المقابلةِ س (قرّبْ إلى أقربِ جزءٍ من مئة).', 5 * 11 / 7, { dec: 2, exact: false, sol: [`${PQ('{5;7}={س;11}')} ← ٧س = ٥٥ ← س ≈ ${dn(55 / 7, 2)}`] }), { p: 169 }),
    EX('مثال ٤ (من واقع الحياة): القياساتُ غيرُ المباشرة', 170, 'أرادَ سلطانُ قياسَ ارتفاعِ ساريةِ العلم، فوقفَ بجانبِها. إذا علمتَ أنّ طولَ سلطان متر و٥٠ سنتمترًا، وطولَ ظلِّه ٦٠ سنتمترًا، وطولَ ظلِّ السارية في تلك اللحظةِ مترانِ و٤٠ سنتمترًا، فما ارتفاعُ السارية؟', [['افهم', 'أوجدِ ارتفاعَ سارية العلم.'], ['خطِّط', 'أشعّةُ الشمسِ تشكّلُ مثلثاتٍ متشابهة؛ نكتبُ تناسبًا بين ارتفاعاتِ الأجسامِ وأطوالِ ظلالِها (س = ارتفاعُ السارية).'], ['التناسب', `${PQ('{س;1.5}={2.4;0.6}')}`], ['اضربْ تبادليًّا', `٠٫٦ س = ${dn(3.6, 1)}`], ['الجواب', 'س = ٦ ← ارتفاعُ ساريةِ العلمِ ٦ أمتار'], ['تحقّق', `${PQ('{6;1.5}')} = ${AR(4)} ، ${PQ('{2.4;0.6}')} = ${AR(4)} ✓`]]),
    CF(NV('٤ (خرائط)', 'مقياسُ الرسمِ على خريطةِ المملكةِ: كلُّ ١ سم تمثّلُ ٢٥٠ كلم. إذا كانتِ المسافةُ بين جدّةَ والمدينةِ المنوّرةِ على الخريطةِ ١٫٦٨ سم تقريبًا، فكم المسافةُ الحقيقيّةُ بينهما (بالكيلومتر)؟', 1.68 * 250, { unit: 'كلم' }), { p: 170 })],
  ex: [
    ['✅ تأكّد', 170, at(170, [
      YN('١ (مثال ١)', 'مثلثان قائمان، في الأول زاويةٌ حادّةٌ ٥٠° وفي الثاني زاويةٌ حادّةٌ ٤٠°. هل هما متشابهان؟', true, 'في الأولِ الزاويةُ الحادّةُ الأخرى ٤٠° فالزوايا ٩٠° ، ٥٠° ، ٤٠° في المثلثين ← متشابهان'),
      YN('٢', 'هل المثلثان اللذان أطوالُ أضلاعِهما (٨ ، ١٢ ، ١٦) و(٢ ، ٣ ، ٤) متشابهان؟', true, `${ratioTxt(8, 2)} ، ${ratioTxt(12, 3)} ، ${ratioTxt(16, 4)} ← متناسبة ← متشابهان`),
      NV('٣ (ص)', '△ أ ب جـ ~ △ س ص ع ؛ أ = ٤ ، ب = ٦ ، جـ = ٨ ، س = ٦. أوجدْ ص.', 9), NV('٣ (ع)', 'وأوجدْ ع.', 12),
      NV('٤ (أ)', '△ أ ب جـ ~ △ س ص ع ؛ س = ٩ ، ص = ١٥ ، ع = ٢١ ، جـ = ٧. أوجدْ أ.', 3), NV('٤ (ب)', 'وأوجدْ ب.', 5),
      NV('٥ (ص)', '△ أ ب جـ ~ △ س ص ع ؛ أ = ٢ ، ب = ٥ ، س = ١٠ ، ع = ٣٠. أوجدْ ص.', 25), NV('٥ (جـ)', 'وأوجدْ جـ.', 6),
      NV('٦ (أ)', '△ أ ب جـ ~ △ س ص ع ؛ ب = ٦ ، جـ = ١٠ ، س = ٣٠ ، ص = ١٥. أوجدْ أ.', 12), NV('٦ (ع)', 'وأوجدْ ع.', 25),
      NV('٧ (أشجار، مثال ٤)', 'ترغبُ مريمُ في إيجادِ ارتفاعِ شجرةٍ في حديقتِها، طولُ ظلِّها مترانِ و٦٥ سنتمترًا. فإذا كان طولُ مريمَ متر و٥٠ سنتمترًا، وطولُ ظلِّها في تلك اللحظةِ ٧٥ سنتمترًا، فما ارتفاعُ الشجرةِ (بالمتر)؟', 1.5 * 2.65 / 0.75, { unit: 'م', sol: [`${PQ('{س;1.5}={2.65;0.75}')} ← ٠٫٧٥ س = ${dn(1.5 * 2.65, 3)} ← س = ${dn(1.5 * 2.65 / 0.75, 1)} م`] })])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 171, at(171, [
      YN('٨ (مثال ١)', 'مثلثٌ متطابقُ الزاويتين المجاورتين للقاعدةِ وزاويةُ رأسِه ٤٢°، ومثلثٌ زاويتان فيه ٥١° و٧٢°. هل هما متشابهان؟', 69 === 51 || false, 'زوايا الأول: ٦٩° ، ٦٩° ، ٤٢°؛ زوايا الثاني: ٥١° ، ٧٢° ، ٥٧° ← غيرُ متساوية ← ليسا متشابهين'),
      YN('٩', 'مثلثان قائمان أضلاعُهما (٣ ، ٤ ، ٥) و(٥ ، ١٢ ، ١٣). هل هما متشابهان؟', false, `${ratioTxt(5, 3)} ، ${ratioTxt(12, 4)} ، ${ratioTxt(13, 5)} ← النسبُ غيرُ متساوية ← ليسا متشابهين`),
      YN('١٠', 'مثلثان أضلاعُهما (٢٠ ، ١٠ ، ٤٠) و(٨ ، ٤ ، ١٦). هل هما متشابهان؟', true, `${ratioTxt(20, 8)} ، ${ratioTxt(10, 4)} ، ${ratioTxt(40, 16)} ← متساويةٌ ← متشابهان`),
      YN('١١', 'مثلثان قائمان، في الأول زاويةٌ حادّةٌ ٣٠° وفي الثاني زاويةٌ حادّةٌ ٥٩°. هل هما متشابهان؟', false, 'الأول: ٣٠° ، ٦٠° ، ٩٠° ؛ الثاني: ٥٩° ، ٣١° ، ٩٠° ← ليسا متشابهين'),
      YN('١٢', 'مثلثٌ أضلاعُه (٥ ، ١٢ ، ١٤) ومثلثٌ أضلاعُه (٢ ، ٦ ، ٧). هل هما متشابهان؟', false, `${ratioTxt(5, 2)} ، ${ratioTxt(12, 6)} ، ${ratioTxt(14, 7)} ← غيرُ متساوية ← ليسا متشابهين`),
      YN('١٣', 'مثلثان متقابلان بالرأسِ: الأولُ زاويتاه ٤٩° و٦٧°، والثاني زاويتاه ٦٧° (متقابلةٌ بالرأس) و٦٤°. هل هما متشابهان؟', true, 'الأول: ٤٩° ، ٦٧° ، ٦٤° ؛ الثاني: ٦٧° ، ٦٤° ، ٤٩° ← متشابهان'),
      NV('١٤ (ت)', '△ م ك هـ ~ △ ر ت و ؛ م = ٢ ، ك = ٧ ، هـ = ٦ ، ر = ٤. أوجدْ ت.', 14), NV('١٤ (و)', 'وأوجدْ و.', 12),
      NV('١٥ (م)', '△ م ك هـ ~ △ ر ت و ؛ ر = ٧٫٥ ، و = ١٥ ، ت = ٢٠ ، هـ = ٦. أوجدْ م.', 7.5 / (15 / 6)), NV('١٥ (ك)', 'وأوجدْ ك.', 20 / (15 / 6)),
      NV('١٦ (ر)', '△ م ك هـ ~ △ ر ت و ؛ م = ٣٫٥ ، ك = ٩ ، ت = ١٣٫٥ ، و = ٩٫٧٥. أوجدْ ر.', 3.5 * 1.5), NV('١٦ (هـ)', 'وأوجدْ هـ.', 9.75 / 1.5),
      NV('١٧ (ر)', '△ م ك هـ ~ △ ر ت و ؛ م = ١٫٤ ، هـ = ٢٫٨ ، و = ٠٫٥٦ ، ت = ٠٫٨٤. أوجدْ ر.', 1.4 * 0.56 / 2.8), NV('١٧ (ك)', 'وأوجدْ ك.', 0.84 / (0.56 / 2.8)),
      num('١٨ (ر)', '△ م ك هـ ~ △ ر ت و ؛ م = √٢ ، ك = √٧ ، ت = √١٤ ، و = √١٠. أوجدْ ر.', 2, { sol: [`النسبةُ = ${PQ('{√14;√7}')} = ${PQ('√2')} ← ر = ${PQ('√2×√2')} = ٢`] }),
      VX('١٨ (هـ)', 'وأوجدْ هـ (قرّبْ إلى أقربِ جزءٍ من مئة).', Math.sqrt(5), { dec: 2, ex: '√5', sol: [`هـ = ${PQ('{√10;√2}')} = ${PQ('√5')}`] }),
      NV('١٩ (ألعاب، مثال ٤)', 'يستعملُ تصميمُ نموذجِ المركباتِ المقياسَ ١ سم : ٠٫٢٤ م من الطولِ الفعليِّ للمركبة. إذا كان للمركبةِ الأصليّةِ نافذةٌ على شكلِ مثلثٍ قائمِ الزاويةِ ارتفاعُها ٠٫٧٦ م فكم سيكونُ ارتفاعُ النافذةِ على النموذجِ (بالسنتيمتر، قرّبْ إلى أقربِ جزءٍ من مئة)؟', 0.76 / 0.24, { unit: 'سم' }),
      NV('٢٠ (جولف)', 'يلعبُ حمدٌ لعبةَ جولفٍ مصغّرةً كما في الشكلِ المجاور (المستطيلُ ١٢٠ × ٦٨ سم، والنقطةُ أ تبعدُ ١٢ سم عن الضلعِ السفليِّ و٤٨ سم عن الضلعِ الأيمن)، ويريدُ قذفَ الكرةِ من أ إلى ت لترتدَّ وتدخلَ الحفرةَ ر. استعملْ تشابهَ المثلثاتِ لتحديدِ بُعدِ نقطةِ الارتدادِ عن الرأسِ ب (س) بالسنتيمتر.', 40, { unit: 'سم', sol: [`${PQ('{56-س;48}={س;120}')} ← ١٢٠(٥٦ − س) = ٤٨س ← ٦٧٢٠ = ١٦٨س ← س = ٤٠`] }),
      NV('٢١ (خرائط)', 'يظهرُ مقياسُ رسمٍ لخريطةِ المملكةِ أنّ ٢٫٥ سم على الخريطةِ تمثّلُ ١٠٠ كيلومترٍ في الواقع. فإذا كانتِ المسافةُ بين مكّةَ المكرّمةِ والمدينةِ المنوّرةِ على الخريطةِ ٨ سم، فما البُعدُ الحقيقيُّ بينهما (بالكيلومتر)؟', 8 / 2.5 * 100, { unit: 'كلم' }),
      NV('٢٢ (مشروعُ المدرسة)', 'خطّطَ معلّمُ التاريخِ لعملِ نموذجٍ للكعبةِ المشرّفةِ على مقياسِ رسمٍ ٥ سم : ٠٫٦ م. فإذا كان الارتفاعُ الفعليُّ للكعبةِ المشرّفةِ ١٤ م، فكم سيكونُ ارتفاعُ النموذجِ (بالسنتيمتر، قرّبْ إلى أقربِ جزءٍ من مئة)؟', 14 / 0.6 * 5, { unit: 'سم' })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 172, at(172, [
      mcq('٢٣ (اكتشفِ الخطأ)', 'قارنتْ رهفُ ونوالُ بين المثلثين المتشابهين المجاورين (△ س ص ز و△ ت و ف، حيثُ الرأسُ ص يناظرُ و، والرأسُ س يناظرُ ت، والرأسُ ز يناظرُ ف). فأيُّهما كانتْ مقارنتُها صحيحة؟', ['رهف: △ س ص ز ~ △ ت و ف', 'نوال: △ س ص ز ~ △ و ف ت'], 0, { sol: ['ترتيبُ الرؤوسِ يجبُ أن يدلَّ على التناظر: س↔ت ، ص↔و ، ز↔ف؛ فالصحيحُ △ س ص ز ~ △ ت و ف (رهف).'] }),
      open('٢٤ (تحدٍّ)', 'المثلثُ س ص ز يشابهُ المثلثين المتشابهين المكوَّنين من القطعةِ المستقيمةِ العموديّةِ الواصلةِ بين ز والقطعةِ المستقيمةِ س ص (ولتكنْ ز و). اكتبْ ثلاثَ عباراتٍ تتعلّقُ بهذين المثلثين، ولِمَ تتشابه؟', '△ س ص ز ~ △ س ز و ~ △ ز ص و (تناظرُ الرؤوس). كلُّ مثلثين منها يشتركان في زاويةٍ حادّةٍ ولكلٍّ منها زاويةٌ قائمةٌ؛ والزاويتان المتناظرتان متساويتان فالثالثةُ متساويةٌ أيضًا.'),
      mcq('٢٥ (تبرير)', 'حدِّدْ ما إذا كانتِ العبارةُ الآتيةُ صحيحةً دائمًا أم أحيانًا أم غيرَ صحيحةٍ أبدًا: «إذا ضُربتْ أطوالُ أضلاعِ مثلثٍ في ٣، فإنّ زوايا المثلثِ بعد تكبيرِه لها نفسُ قياساتِ زوايا المثلثِ الأصلي».', ['صحيحةٌ دائمًا', 'صحيحةٌ أحيانًا', 'غيرُ صحيحةٍ أبدًا'], 0, { sol: ['المثلثُ الناتجُ يشابهُ الأصليَّ بنسبةِ تشابه ٣، والمثلثاتُ المتشابهةُ زواياها المتناظرةُ متساوية ← صحيحةٌ دائمًا.'] }),
      open('٢٦ (مسألةٌ مفتوحة)', 'ارسمْ مثلثًا وسمِّه أ ب جـ، ثم ارسمِ المثلثَ المشابهَ له وسمِّه و ك ر، على أن تكونَ مساحتُه ٤ أمثالِ مساحةِ أ ب جـ. واشرحْ استراتيجيّتَك.', 'مثال: أ ب جـ ساقاه ٣ و٤ (مساحتُه ٦)، و ك ر ساقاه ٦ و٨ (مساحتُه ٢٤ = ٤ × ٦). نسبةُ المساحتين = (نسبةِ التشابه)² ؛ فلكي تكونَ ٤ تكونُ نسبةُ التشابه ٢ فتُضرَبُ الأضلاعُ في ٢.'),
      open('٢٧ (اكتب)', 'لخِّصْ كيف تحدِّدُ أنّ المثلثين متشابهان؟ وكيف تجدُ القياساتِ المجهولةَ فيهما؟', 'نقارنُ الزوايا المتناظرةَ (إن تساوتْ فالمثلثان متشابهان) أو نقارنُ نسبَ الأضلاعِ المتناظرةِ (إن تساوتْ فهما متشابهان). ولإيجادِ ضلعٍ مجهولٍ نكوّنُ تناسبًا بين ضلعين متناظرين معلومين وضلعين متناظرين أحدُهما مجهول، ثم نحلُّ بالضربِ التبادليّ.')])],
    ['📝 تدريبٌ على اختبار', 172, at(172, [
      VX('٢٨', 'أوجدِ المسافةَ بين النقطتين (٢ ، −٤) ، (−٥ ، ٨). يبدو أنّ في خياراتِ الكتابِ خطأً طباعيًّا؛ احسبِ المسافةَ وقرّبْها إلى أقربِ جزءٍ من مئة.', Math.sqrt(193), { dec: 2, ex: exs(193), sol: ['ف = √(٧² + ١٢²) = √١٩٣ ≈ ١٣٫٨٩'] }),
      mcq('٢٩', 'أيُّ المعادلاتِ الآتيةِ تمثّلُ مستقيمًا مقطعُه الصاديُّ −٤ وميلُه ٦؟', ['ص = ٦س − ٤', 'ص = −٤س + ٦', 'ص = −٦س + ٤', 'ص = ٦س + ٤'], 0, { sol: ['ص = م س + ب ، م = ٦ ، ب = −٤'] })])],
    ['📚 مراجعةٌ تراكميّة', 173, at(173, [
      DQ('٣٠ (الدرس ٩-٥)', [0, 3], [1, 9]), DQ('٣١', [-2, 4], [5, 13]), DQ('٣٢', [1, -5], [-1, -5]),
      TRP('٣٣ (الدرس ٩-٤)', ints(3, 4, 5)), TRP('٣٤', ints(8, 10, 12)), TRP('٣٥', ints(10, 24, 26)),
      FQ('٣٦ (مهارةٌ سابقة)', 'حلِّلْ ٤ك² − ١٠٠', '4ك^2-100', '4(ك-5)(ك+5)'), FQ('٣٧', 'حلِّلْ س² + ٦س − ٩ (أو اكتبْ «أولية»)', 'س^2+6س-9', '', { prime: true }), FQ('٣٨', 'حلِّلْ ٩ت³ + ٦٦ت² − ٤٨ت', '9ت^3+66ت^2-48ت', '3ت(3ت-2)(ت+8)')])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 173, at(173, [
      VX('٣٩', 'إذا كان: أ = ٣ ، ب = −٢ ، جـ = ٦ ، فاحسبْ ب ÷ جـ (قرّبْ إلى أقربِ جزءٍ من مئة).', -2 / 6, { dec: 2, exact: false }), VX('٤٠', 'احسبْ ٢أب ÷ جـ.', 2 * 3 * -2 / 6, { dec: 2, exact: false }), VX('٤١', 'احسبْ أجـ ÷ (−٤ب).', 3 * 6 / (-4 * -2), { dec: 2, exact: false }),
      VX('٤٢', 'احسبْ (−٣أجـ) ÷ (٢ب).', -3 * 3 * 6 / (2 * -2), { dec: 2, exact: false }), VX('٤٣', 'احسبْ (−٢ب جـ) ÷ أ.', -2 * -2 * 6 / 3, { dec: 2, exact: false })])]] };

/* ═════════ معمل الجبر ٩-٧ (استكشاف): استقصاءُ النسبِ المثلثيّة (ص ١٧٤) ═════════ */
units.x97 = { kind: 'lab', title: 'معمل الجبر: استقصاءُ النسبِ المثلثيّة', idea: 'أستعملُ ورقةَ المربّعاتِ لاستقصاءِ نسبِ أطوالِ أضلاعِ المثلثاتِ القائمةِ الزاوية، وأكتشفُ علاقتَها بقياساتِ الزوايا.',
  vocab: [],
  intro: [
    { h: 'اجمعِ البيانات', p: 174, html: '<p><b>الخطوة ١:</b> استعملْ مسطرةً وورقةَ مربّعاتٍ لرسمِ عدّةِ مثلثاتٍ قائمةِ الزاويةِ النسبةُ بين ضلعَيها القائمين ٥ : ٨، سمِّ الرؤوسَ أ ، ب ، جـ، حيثُ جـ هي الزاويةُ القائمةُ والرأسُ ب يقابلُ الساقَ الأقصر، والرأسُ أ يقابلُ الساقَ الأطول.</p><p><b>الخطوة ٢:</b> انسخِ الجدولَ أدناه، وأكملِ الأعمدةَ الثلاثةَ الأولى بإيجادِ طولِ الوترِ (الضلع أ ب) في كلِّ مثلثٍ قائمٍ مقرّبًا إلى أقربِ جزءٍ من عشرة.</p><p><b>الخطوة ٣:</b> احسبِ النسبَ وسجِّلْها في العمودين الأوسطين مقرّبةً إلى أقربِ جزءٍ من مئة.</p><p><b>الخطوة ٤:</b> استعملِ المنقلةَ لقياسِ الزاويتين أ ، ب بدقّة، مقرّبًا إلى أقربِ درجة، ثم سجِّلْ قياساتِ الزوايا في الجدول.</p>' },
    { h: '🔧 الجدولُ محسوبًا (إثراء: غيِّرِ الأعدادَ وشاهدِ النسبَ)', tool: el => ratioTable(el) },
    { h: 'جرّبْ: مثلثٌ قائمٌ قابلٌ للسحبِ (إثراء)', tool: el => triTool(el, 'trig', 5, 8) }],
  examples: [], gens: [],
  ex: [['✏️ حلِّلِ النتائجَ وخمِّن', 174, at(174, [
    open('١ (حلِّلِ النتائج)', 'تفحّصْ قياساتِ الزوايا في الجدولِ والنسبَ بين أطوالِ الأضلاع. ماذا تلاحظ؟ اكتبْ جملةً أو جملتين لوصفِ أيِّ نمطٍ تراه.', 'النسبُ المحسوبةُ متساويةٌ في المثلثاتِ كلِّها التي نسبةُ ساقَيها ٥ : ٨ (٠٫٦٢٥ للساقين، ≈ ٠٫٥٣ لنسبةِ الساقِ الأقصرِ إلى الوتر)، وقياسا الزاويتين الحادّتين متساويان في المثلثاتِ كلِّها (≈ ٣٢° و٥٨°)؛ أي أنّ النسبةَ بين أطوالِ الأضلاعِ تعتمدُ على قياساتِ الزوايا فقط لا على حجمِ المثلث.'),
    open('٢ (خمِّن)', 'ما النسبةُ بين طولَي أقصرِ وأطولِ ضلعٍ في مثلثٍ قائمِ الزاويةِ ومشابهٍ للمثلثاتِ التي رسمتَها هنا؟', 'النسبةُ بين الساقين = ٥ ÷ ٨ = ٠٫٦٢٥ لأنّ المثلثاتِ متشابهةٌ (نسبةُ الساقين نفسُها).'),
    num('٣ (خمِّن)', 'إذا كانتْ نسبةُ طولِ أقصرِ ضلعٍ إلى الوترِ في مثلثٍ قائمِ الزاويةِ هي ٠٫٥٣ تقريبًا، فما قياسُ الزاويةِ الحادّةِ الكبرى في المثلثِ القائمِ الزاوية (بالدرجات، لأقربِ درجة)؟', Math.round(90 - Math.asin(0.53) * 180 / Math.PI), { unit: '°', sol: [`الزاويةُ المقابلةُ للضلعِ الأقصر ≈ ${dn(Math.asin(0.53) * 180 / Math.PI, 0)}° (جا⁻¹ ٠٫٥٣) فالكبرى = ٩٠ − ${dn(Math.asin(0.53) * 180 / Math.PI, 0)} = ${dn(90 - Math.round(Math.asin(0.53) * 180 / Math.PI), 0)}°`] })])]] };

/* ═════════ ٩-٧ النسب المثلثية (ص ١٧٥–١٨٠) — الزوايا بالدرجات ═════════ */
const DEG = Math.PI / 180, SIN = d => Math.sin(d * DEG), COS = d => Math.cos(d * DEG), TAN = d => Math.tan(d * DEG), ASIN = x => Math.asin(x) / DEG, ACOS = x => Math.acos(x) / DEG, ATAN = x => Math.atan(x) / DEG;
const TR = (tag, text, p, q, o = {}) => VX(tag, text, p / q, { dec: 3, exact: false, show: `${PQ(`{${p};${q}}`)} ≈ ${dn(p / q, 3)}`, sol: o.sol, p: o.p });
const TRS = (tag, text, val, o = {}) => VX(tag, text, val, { dec: 3, exact: false, show: `${PQ(o.ex || String(val))} ≈ ${dn(val, 3)}`, sol: o.sol, p: o.p });
/** النسبُ الثلاث لزاويةٍ من (المقابل، المجاور، الوتر) */
const T3 = (tag, ang, opp, adj, hyp, extra = {}) => [
  TR(`${tag} (جا ${ang})`, `أوجدْ جا ${ang} (اكتبْه كسرًا أو عددًا عشريًّا مقرَّبًا إلى ٣ منازل).`, opp, hyp, extra), TR(`${tag} (جتا ${ang})`, `وأوجدْ جتا ${ang}.`, adj, hyp, extra), TR(`${tag} (ظا ${ang})`, `وأوجدْ ظا ${ang}.`, opp, adj, extra)];
const T3r = (tag, ang, o2, a2, hy2) => { // ضلعٌ مقابل جذريّ: opp = √o2
  const opp = Math.sqrt(o2), adj = a2, hyp = hy2; return [TRS(`${tag} (جا ${ang})`, `أوجدْ جا ${ang} (عددًا عشريًّا مقرَّبًا إلى ٣ منازل، أو كسرًا بأبسطِ صورة).`, opp / hyp, { ex: `{${exs(o2)};${hyp}}` }), TRS(`${tag} (جتا ${ang})`, `وأوجدْ جتا ${ang}.`, adj / hyp, { ex: `{${adj};${hyp}}` }), TRS(`${tag} (ظا ${ang})`, `وأوجدْ ظا ${ang}.`, opp / adj, { ex: `{${exs(o2)};${adj}}` })]; };
const TV = (tag, fn, d, o = {}) => { const nm = { s: 'جا', c: 'جتا', t: 'ظا' }[fn], f = { s: SIN, c: COS, t: TAN }[fn]; return VX(tag, `استعملِ الحاسبةَ (بنظامِ الدرجات) لإيجادِ قيمةِ ${nm} ${AR(d)}° مقرَّبةً إلى أقربِ جزءٍ من عشرةِ آلاف.`, f(d), { dec: 4, exact: false, p: o.p }); };
/** حلُّ مثلث: مجهولان بالنسبِ المثلثيّة */
const SV = (tag, text, val, unit = 'وحدة', o = {}) => VX(tag, text, val, { dec: 1, exact: false, unit, sol: o.sol, p: o.p });
const IA = (tag, text, ratio, kind, o = {}) => { const v = Math.round({ s: ASIN, c: ACOS, t: ATAN }[kind](ratio)); return num(tag, text, v, { unit: '°', sol: o.sol || [`ق∠ = ${{ s: 'جا', c: 'جتا', t: 'ظا' }[kind]}⁻¹(${dn(ratio, 4)}) ≈ ${dn({ s: ASIN, c: ACOS, t: ATAN }[kind](ratio), 1)}° ≈ ${AR(v)}°`], p: o.p }); };
GN.tg1 = 'جيب وجيب تمام وظلّ زاويةٍ في مثلثٍ قائم'; GN.tg2 = 'ضلعٌ مجهول بالنسبِ المثلثيّة'; GN.tg3 = 'زاويةٌ مجهولةٌ بمعكوسِ النسبةِ المثلثيّة';
G.tg1 = lv => { const T = [[3, 4, 5], [5, 12, 13], [8, 15, 17], [20, 21, 29], [7, 24, 25]], t = pick(T), k = lv > 1 ? rr(1, 3) : 1, [a, b, c] = t.map(x => x * k), w = pick(['s', 'c', 't']), nm = { s: 'جا', c: 'جتا', t: 'ظا' }[w], sw = Math.random() < 0.5, opp = sw ? a : b, adj = sw ? b : a; const [p, q] = { s: [opp, c], c: [adj, c], t: [opp, adj] }[w]; return TR('', `في مثلثٍ قائمِ الزاويةِ أطوالُ أضلاعِه ${AR(a)} و${AR(b)} و${AR(c)}، أوجدْ ${nm} الزاويةِ الحادّةِ التي يقابلُها الضلعُ ${AR(opp)} (كسرًا أو عددًا عشريًّا مقرَّبًا إلى ٣ منازل).`, p, q, { sol: [`${nm} = ${p}/${q}`] }); };
G.tg2 = lv => { const ang = rr(15, 75), s = rr(3, 20), w = pick(['s', 'c', 't']); const f = { s: SIN, c: COS, t: TAN }[w], nm = { s: 'جا', c: 'جتا', t: 'ظا' }[w]; if (w === 's') return SV('', `في مثلثٍ قائمِ الزاويةِ إحدى زاويتيه الحادّتين ${AR(ang)}° والوترُ ${AR(s)}. أوجدْ طولَ الضلعِ المقابلِ لها (قرّبْ إلى أقربِ جزءٍ من عشرة).`, s * f(ang), '', { skill: 'tg2' }); if (w === 'c') return SV('', `في مثلثٍ قائمِ الزاويةِ إحدى زاويتيه الحادّتين ${AR(ang)}° والوترُ ${AR(s)}. أوجدْ طولَ الضلعِ المجاورِ لها (قرّبْ إلى أقربِ جزءٍ من عشرة).`, s * f(ang), '', { skill: 'tg2' }); return SV('', `في مثلثٍ قائمِ الزاويةِ إحدى زاويتيه الحادّتين ${AR(ang)}° والضلعُ المجاورُ لها ${AR(s)}. أوجدْ طولَ الضلعِ المقابلِ لها (قرّبْ إلى أقربِ جزءٍ من عشرة).`, s * f(ang), '', { skill: 'tg2' }); };
G.tg3 = lv => { const a = rr(3, 15), c = a + rr(2, 12); return IA('', `في مثلثٍ قائمِ الزاويةِ طولُ الضلعِ المقابلِ لزاويةٍ حادّةٍ ${AR(a)} وطولُ الوترِ ${AR(c)}. أوجدْ قياسَ هذه الزاويةِ لأقربِ درجة.`, a / c, 's', { skill: 'tg3' }); };
units['9-7'] = { kind: 'lesson', title: 'النسبُ المثلثيّة', gens: ['tg1', 'tg2', 'tg3'], idea: 'أجدُ النسبَ المثلثيّةَ لزواياِ المثلث، وأستعملُ النسبَ المثلثيّةَ لحلِّ المثلثات.',
  vocab: [['حساب المثلثات', 'دراسةُ العلاقةِ بين زوايا المثلثِ وأضلاعِه.'], ['النسبة المثلثية', 'النسبةُ التي تقارنُ بين طولي ضلعين من أضلاعِ المثلثِ القائم. أكثرُها شيوعًا: الجيب، وجيبُ التمام، والظلّ.'], ['الجيب', 'جا أ = طولُ الضلعِ المقابلِ للزاويةِ أ ÷ طولِ الوتر.'], ['جيب التمام', 'جتا أ = طولُ الضلعِ المجاورِ للزاويةِ أ ÷ طولِ الوتر.'], ['الظل', 'ظا أ = طولُ الضلعِ المقابلِ للزاويةِ أ ÷ طولِ الضلعِ المجاورِ للزاويةِ أ.'], ['حل المثلث', 'إيجادُ جميعِ القياساتِ المجهولةِ لأضلاعِ المثلثِ وزواياه.'], ['معكوس الجيب', 'إذا كان جا أ = س فإنّ جا⁻¹ س = ق∠أ.'], ['معكوس جيب التمام', 'إذا كان جتا أ = س فإنّ جتا⁻¹ س = ق∠أ.'], ['معكوس الظل', 'إذا كان ظا أ = س فإنّ ظا⁻¹ س = ق∠أ.']],
  intro: [
    { h: 'لماذا؟ انحدارُ الطريق', p: 175, html: '<p>يعني معدّلُ انحدارِ طريقٍ بنسبة ٢٥٪ أنّ الطريقَ يرتفعُ أو ينحدرُ ٢٥ قدمًا لكلِّ ١٠٠ قدمٍ أفقيًّا. ويمكنُ استعمالُ النسبِ المثلثيّةِ لإيجادِ قياسِ زاويةِ ارتفاعِ الطريقِ أو انحدارِه.</p>' },
    { h: 'مفهومٌ أساسيّ: النسبُ المثلثيّة', p: 175, html: `<table class="tb"><thead><tr><th>التعبيرُ اللفظيّ</th><th>الرموز</th></tr></thead><tbody><tr><td>جيبُ الزاويةِ أ = الضلعُ المقابلُ للزاويةِ أ ÷ الوتر</td><td>${PQ('جا أ={أ;جـ}')} (بالرمزِ المختصر: المقابل ÷ الوتر)</td></tr><tr><td>جيبُ تمامِ الزاويةِ أ = الضلعُ المجاورُ للزاويةِ أ ÷ الوتر</td><td>جتا أ = المجاور ÷ الوتر</td></tr><tr><td>ظلُّ الزاويةِ أ = الضلعُ المقابلُ للزاويةِ أ ÷ الضلعُ المجاورُ للزاويةِ أ</td><td>ظا أ = المقابل ÷ المجاور</td></tr></tbody></table>` },
    { h: 'استعمالُ الحاسبة', p: 176, html: '<p>لإيجادِ قيمةِ نسبةٍ مثلثيّةٍ استعملِ الحاسبةَ بعد التأكّدِ من أنّها في وضعِ <b>الدرجات (mode)</b>. مثلًا جتا ٤٢° ≈ ٠٫٧٤٣١ مقرَّبةً إلى أقربِ جزءٍ من عشرةِ آلاف.</p>' },
    { h: 'مفهومٌ أساسيّ: معكوسُ الدوالِّ المثلثيّة', p: 177, html: '<p>يُعبَّرُ عن قاعدةِ الدالّةِ المثلثيّةِ إذا عُلمَ الجيبُ أو جيبُ التمامِ أو الظلُّ لزاويةٍ حادّةٍ، فيمكنُك إيجادُ قياسِها باستعمالِ معكوسِ النسبِ المثلثيّة: إذا كان جا أ = س فإنّ جا⁻¹ س = ق∠أ ، وإذا كان جتا أ = س فإنّ جتا⁻¹ س = ق∠أ ، وإذا كان ظا أ = س فإنّ ظا⁻¹ س = ق∠أ.</p>' },
    { h: '🔧 جرّبْ: النسبُ المثلثيّةُ لمثلثٍ تسحبُه (إثراء)', tool: el => triTool(el, 'trig', 4, 3) }],
  examples: [
    EX('مثال ١: إيجادُ نسبِ الجيبِ وجيبِ التمامِ والظلّ', 175, 'أوجدْ قيمَ النسبِ الثلاثِ للزاويةِ أ (المقابلُ ٩ ، المجاورُ ب ، الوترُ ١٥).', [['الخطوة ١: نظريّةُ فيثاغورس', 'جـ² = أ² + ب²'], ['عوِّضْ (أ = ٩ ، جـ = ١٥)', '١٥² = ٩² + ب²'], ['ربِّعْ', `${AR(225)} = ${AR(81)} + ب²`], ['اطرحْ ٨١ من الطرفين', `${AR(144)} = ب²`], ['أوجدِ الجذرَ التربيعيَّ لكلا الطرفين', 'ب = ١٢'], ['الخطوة ٢: النسب', `جا أ = ${PQ('{9;15}')} = ${PQ('{3;5}')} ، جتا أ = ${PQ('{12;15}')} = ${PQ('{4;5}')} ، ظا أ = ${PQ('{9;12}')} = ${PQ('{3;4}')}`]]),
    ...T3('١', 'ب', 12, 9, 15, { p: 175 }).map(q => CF(q, { p: 175 })),
    EX('مثال ٢: استعمالُ الحاسبةِ لإيجادِ قيمِ العبارات', 176, 'استعملِ الحاسبةَ لإيجادِ جتا ٤٢° إلى أقربِ جزءٍ من عشرةِ آلاف.', [['اضغطْ على المفاتيح', 'جتا ٤٢ ثم enter (والحاسبةُ بوضعِ الدرجات)'], ['النتيجة', `جتا ٤٢° ≈ ${dn(COS(42), 4)}`]]),
    CF(TV('٢ (أ)', 's', 31, { p: 176 }), { p: 176 }), CF(TV('٢ (ب)', 't', 76, { p: 176 }), { p: 176 }), CF(TV('٢ (جـ)', 'c', 55, { p: 176 }), { p: 176 }),
    EX('مثال ٣: حلُّ المثلث', 176, 'حُلَّ المثلثَ القائمَ الزاويةِ مقرِّبًا طولَ كلِّ ضلعٍ إلى أقربِ جزءٍ من عشرة (ق∠ب = ٤١° ، الضلعُ المقابلُ للزاويةِ ب = ٦).', [['الخطوة ١: ق∠أ', `${AR(180)} − (${AR(90)} + ${AR(41)}) = ${AR(49)}°`], ['الخطوة ٢: أوجدْ أ (المجاورَ للزاويةِ ب) بالظلّ', `ظا ٤١° = ${PQ('{6;أ}')} ← أ = ${PQ('{6;ظا 41°}')} ≈ ${dn(6 / TAN(41), 1)}`], ['الخطوة ٣: أوجدْ جـ (الوترَ) بالجيب', `جا ٤١° = ${PQ('{6;جـ}')} ← جـ = ${PQ('{6;جا 41°}')} ≈ ${dn(6 / SIN(41), 1)}`], ['القياساتُ المجهولة', `ق∠أ = ٤٩° ، أ ≈ ${dn(6 / TAN(41), 1)} ، جـ ≈ ${dn(6 / SIN(41), 1)}`]]),
    CF(SV('٣ (أ): ب جـ', 'حُلَّ المثلثَ القائمَ في جـ: ق∠أ = ٣٥° والوترُ ٧. أوجدْ طولَ الضلعِ المقابلِ للزاويةِ أ (قرّبْ إلى أقربِ جزءٍ من عشرة).', 7 * SIN(35), '', { p: 176 }), { p: 176 }), CF(SV('٣ (أ): أ جـ', 'وأوجدْ طولَ الضلعِ المجاورِ للزاويةِ أ.', 7 * COS(35), '', { p: 176 }), { p: 176 }), CF(num('٣ (أ): ق∠ب', 'وأوجدْ ق∠ب بالدرجات.', 55, { unit: '°' }), { p: 176 }),
    CF(SV('٣ (ب): الوتر', 'حُلَّ المثلثَ القائمَ في جـ: ق∠أ = ٥١° والضلعُ ب جـ (المقابلُ للزاويةِ أ) = ١١. أوجدْ طولَ الوترِ (قرّبْ إلى أقربِ جزءٍ من عشرة).', 11 / SIN(51), '', { p: 176 }), { p: 176 }), CF(SV('٣ (ب): أ جـ', 'وأوجدْ طولَ الضلعِ أ جـ.', 11 / TAN(51), '', { p: 176 }), { p: 176 }),
    EX('مثال ٤ (من واقع الحياة): إيجادُ طولِ الضلعِ المجهول', 177, 'تمرين: يضعُ المدرّبُ جهازَ التمرينِ الرياضيِّ مائلًا بمقدارِ ١٠°، فإذا كان طولُ سطحِ السيرِ على الجهازِ ٢ م، فكم يجبُ رفعُ نهايتِه عن الأرضِ بالسنتيمترات تقريبًا؟', [['تعريفُ الجيب', `جا ١٠° = ${PQ('{هـ;2}')}`], ['اضربْ كلا الطرفين في ٢', 'هـ = ٢ × جا ١٠°'], ['استعملِ الحاسبة', `هـ ≈ ${dn(2 * SIN(10), 2)} م`], ['الجواب', `٠٫٣٥ × ١٠٠ = ٣٥ سم تقريبًا`]]),
    CF(SV('٤ (لوحُ التزلّج)', 'ما طولُ لوحِ تزلّجٍ يصنعُ مع سطحِ الأرضِ زاويةً قياسُها ٢٥° ويرتفعُ طرفُه ٢ م؟ (بالمتر، قرّبْ إلى أقربِ جزءٍ من عشرة)', 2 / SIN(25), 'م', { p: 177 }), { p: 177 }),
    EX('مثال ٥: إيجادُ قياسِ الزاويةِ المجهولة', 177, 'أوجدْ ق∠ص إلى أقربِ درجةٍ (الضلعُ المجاورُ للزاويةِ ص = ٨ والوترُ = ١٩).', [['نعلمُ طولَ الضلعِ المجاورِ للزاويةِ ص وقياسَ الوترِ', 'نستعملُ جيبَ التمام'], ['تعريفُ جيبِ التمام', `جتا ص = ${PQ('{8;19}')}`], ['استعملِ الحاسبةَ البيانيّةَ ودالّةَ جتا⁻¹', `جتا⁻¹ (٨÷١٩) ≈ ${dn(ACOS(8 / 19), 1)}°`], ['الجواب', `ق∠ص ≈ ${AR(Math.round(ACOS(8 / 19)))}°`]]),
    CF(IA('٥', 'أوجدْ ق∠س مقرَّبًا إلى أقربِ درجةٍ إذا كان س ص = ١٤ (الوتر) ، ص ع = ٥ (المقابلُ للزاويةِ س).', 5 / 14, 's', { p: 177 }), { p: 177 })],
  ex: [
    ['✅ تأكّد', 178, at(178, [
      ...T3('١ (مثال ١)', 'أ', 3, 4, 5), ...T3('٢', 'أ', 5, 12, 13), ...T3('٣', 'أ', 36, 77, 85),
      TV('٤ (مثال ٢)', 's', 37), TV('٥', 'c', 23), TV('٦', 't', 14), TV('٧', 'c', 82),
      SV('٨ (مثال ٣): هـ د', 'في المثلثِ القائمِ في د: ق∠هـ = ٢٤° وف د = ١٤ (المقابل). أوجدْ هـ د (قرّبْ إلى أقربِ جزءٍ من عشرة).', 14 / TAN(24)), SV('٨ (فهـ)', 'وأوجدْ فهـ (الوتر).', 14 / SIN(24)),
      SV('٩: ر ق', 'المثلثُ قائمٌ في ر: ق∠ب = ٣٠° وب ر = ٥ (المجاور). أوجدْ ر ق (المقابل) (قرّبْ إلى أقربِ جزءٍ من عشرة).', 5 * TAN(30)), SV('٩: ب ق', 'وأوجدْ ب ق (الوتر).', 5 / COS(30)),
      SV('١٠: س ع', 'المثلثُ قائمٌ في س: ق∠ع = ٦٠° وو س = ٩ (المقابل). أوجدْ س ع (قرّبْ إلى أقربِ جزءٍ من عشرة).', 9 / TAN(60)), SV('١٠: و ع', 'وأوجدْ و ع (الوتر).', 9 / SIN(60)),
      SV('١١ (تزلّجٌ على الجليد، مثال ٤)', 'في موقعٍ للتزلّجِ على أحدِ التلالِ كان ارتفاعُ التلّةِ الرأسيِّ ١٠٠٠ م، وزاويةُ ميلِها عن مستوى الأرضِ ١٨°. قدِّرْ طولَ (ر) (بالمتر، قرّبْ إلى أقربِ جزءٍ من عشرة).', 1000 / SIN(18), 'م'),
      IA('١٢ (مثال ٥)', 'المثلثُ قائمٌ في ع: س ع = ١٢ ، ع ص = ٨ (المقابلُ للزاويةِ س). أوجدْ ق∠س لأقربِ درجة.', 8 / 12, 't'), IA('١٣', 'المثلثُ قائمٌ في ص: ص س = ٦ (المجاورُ للزاويةِ س) والوترُ س ع = ١٥. أوجدْ ق∠س لأقربِ درجة.', 6 / 15, 'c'), IA('١٤', 'المثلثُ قائمٌ في ص: ص ع = ١٣ (المقابلُ للزاويةِ س) والوترُ س ع = ٢٤. أوجدْ ق∠س لأقربِ درجة.', 13 / 24, 's')])],
    ['✏️ تدرّبْ وحُلَّ المسائل', 178, at(178, [
      ...T3('١٥ (مثال ١)', 'ب', 15, 8, 17), ...T3('١٦', 'ب', 5, 12, 13), ...T3r('١٧', 'ب', 240, 4, 16),
      TV('١٨ (مثال ٢)', 't', 2), TV('١٩', 's', 89), TV('٢٠', 'c', 44), TV('٢١', 't', 45), TV('٢٢', 's', 73), TV('٢٣', 'c', 90), TV('٢٤', 's', 30), TV('٢٥', 't', 60)])],
    ['🧮 مسائلُ تطبيقيّة', 179, at(179, [
      SV('٢٦ (مثال ٣): سع', 'المثلثُ قائمٌ في ع: ق∠س = ٤٧° وع ص = ١٦ (المقابل). أوجدْ س ع (قرّبْ إلى أقربِ جزءٍ من عشرة).', 16 / TAN(47)), SV('٢٦: سص', 'وأوجدْ س ص (الوتر).', 16 / SIN(47)),
      SV('٢٧: ك ل', 'المثلثُ قائمٌ في ك: ق∠ل = ٦٨° وج ل = ٩ (الوتر). أوجدْ ك ل (قرّبْ إلى أقربِ جزءٍ من عشرة).', 9 * COS(68)), SV('٢٧: ج ك', 'وأوجدْ ج ك.', 9 * SIN(68)),
      SV('٢٨: رب', 'المثلثُ قائمٌ في ب: ق∠ج = ١٤° وج ب = ٧ (المجاور). أوجدْ ر ب (قرّبْ إلى أقربِ جزءٍ من عشرة).', 7 * TAN(14)), SV('٢٨: جر', 'وأوجدْ ج ر (الوتر).', 7 / COS(14)),
      SV('٢٩ (سلّمٌ كهربائيّ، مثال ٤)', 'يبلغُ طولُ السلّمِ الكهربائيِّ في أحدِ الأسواقِ الكبيرةِ ٣٥ مترًا، وقياسُ الزاويةِ التي يكوّنُها مع الأرضِ ٢٩°. أوجدِ ارتفاعَ السلّم (بالمتر، قرّبْ إلى أقربِ جزءٍ من عشرة).', 35 * SIN(29), 'م'),
      IA('٣٠ (مثال ٥)', 'المثلثُ قائمٌ في ك: ك ل = ٦ (المقابلُ للزاويةِ ج) وك ج = ١٠. أوجدْ ق∠ج لأقربِ درجة.', 6 / 10, 't'), IA('٣١', 'المثلثُ قائمٌ في ك: ج ك = ٥ (المجاورُ للزاويةِ ج) والوترُ ج ل = ١٦. أوجدْ ق∠ج لأقربِ درجة.', 5 / 16, 'c'), IA('٣٢', 'المثلثُ قائمٌ في ك: ج ك = ١١ (المجاورُ للزاويةِ ج) والوترُ ج ل = ١٧. أوجدْ ق∠ج لأقربِ درجة.', 11 / 17, 'c'),
      SV('٣٣ (وقفُ الملكِ عبدِ العزيز)', 'يصلُ ارتفاعُ أبراجِ وقفِ الملكِ عبدِ العزيزِ المطلّةِ على المسجدِ الحرامِ إلى ٤٠٠ متر. ينظرُ عمّارٌ إلى أعلى الأبراجِ بزاويةِ ٥٥°. فكم بُعدُ عمّارٍ عن قاعدةِ الأبراج (بالمتر، قرّبْ إلى أقربِ جزءٍ من عشرة)؟', 400 / TAN(55), 'م'),
      IA('٣٤ (غابات)', 'يقدّرُ حارسُ غابةٍ ارتفاعَ شجرةٍ بنحو ٥٠ مترًا. فإذا كان الحارسُ يقفُ على بعدِ ٣٠ مترًا من قاعدةِ الشجرة، فما مقياسُ الزاويةِ التي يشكّلُها مع قمّةِ الشجرة (لأقربِ درجة)؟', 50 / 30, 't'),
      VX('٣٥ (جتا أ = ٣/٤: جا أ)', 'في المثلثِ القائمِ افرضْ أنّ أ زاويةٌ حادّةٌ، وجتا أ = ٣/٤. أوجدْ جا أ (قرّبْ إلى أقربِ جزءٍ من مئةٍ أو اكتبْه جذريًّا بأبسطِ صورة).', Math.sqrt(7) / 4, { dec: 2, ex: '{√7;4}', sol: [`المقابل = ${PQ('√(16-9)')} = ${PQ('√7')} ← جا أ = ${PQ('{√7;4}')}`] }),
      VX('٣٥ (ظا أ)', 'وأوجدْ ظا أ.', Math.sqrt(7) / 3, { dec: 2, ex: '{√7;3}', sol: [`ظا أ = ${PQ('{√7;3}')}`] }),
      VX('٣٦ (جا أ = ٢/٧: ظا أ)', 'افرضْ أنّ جا أ = ٢/٧. أوجدْ ظا أ (قرّبْ إلى أقربِ جزءٍ من مئةٍ أو اكتبْه جذريًّا بأبسطِ صورة).', 2 / Math.sqrt(45), { dec: 2, ex: '{2√5;15}', sol: [`المجاور = ${PQ('√(49-4)')} = ${PQ('3√5')} ← ظا أ = ${PQ('{2;3√5}')} = ${PQ('{2√5;15}')}`] }),
      VX('٣٦ (جتا أ)', 'وأوجدْ جتا أ.', Math.sqrt(45) / 7, { dec: 2, ex: '{3√5;7}', sol: [`جتا أ = ${PQ('{3√5;7}')}`] }),
      open('٣٧ (تمثيلاتٌ متعدّدة، أ: جدوليًّا)', 'تكتشفُ في هذه المسألةِ العلاقةَ بين دوالِّ الجيبِ ودوالِّ جيبِ التمام. انقلِ الجدولَ وأكملْه مستعملًا المثلثاتِ الثلاثةَ: أ ب جـ (٣ ، ٤ ، ٥) ، هـ ك ل (٥ ، ١٢ ، ١٣) ، س ص ز (٩ ، ٤٠ ، ٤١).', 'للمثلثِ ٣-٤-٥: جا أ = ٤/٥ ، جتا أ = ٣/٥ ، جا²أ + جتا²أ = ١٦/٢٥ + ٩/٢٥ = ١. وللمثلثِ ٥-١٢-١٣: جا ل = ٥/١٣ ، جتا ل = ١٢/١٣ ، المجموعُ = ٢٥/١٦٩ + ١٤٤/١٦٩ = ١. وللمثلثِ ٩-٤٠-٤١: جا س = ٩/٤١ ، جتا س = ٤٠/٤١ ، المجموعُ = ٨١/١٦٨١ + ١٦٠٠/١٦٨١ = ١.'),
      num('٣٧ (ب: لفظيًّا)', 'خمِّنْ علاقةَ مجموعِ مربّعَي الجيبِ وجيبِ التمامِ لزاويةٍ حادّةٍ في مثلثٍ قائمِ الزاويةِ: كم يساوي جا²أ + جتا²أ ؟', 1, { sol: ['جا²أ + جتا²أ = (المقابل² + المجاور²) ÷ الوتر² = الوتر² ÷ الوتر² = ١'] }),
      SV('٣٨ (غوّاصات)', 'إذا نزلتْ غوّاصةٌ مسافةَ ٣ أميالٍ قطريًّا بزاويةٍ مقدارُها ١٠° مع قاعِ محيط، فكم يصبحُ بُعدُها عن سطحِ الماء (بالميل، قرّبْ إلى أقربِ جزءٍ من عشرة)؟ ', 3 * SIN(10), 'ميل', { sol: ['الارتفاعُ = ٣ × جا ١٠° ≈ ٠٫٥٢ ميل ≈ ٠٫٥'] })])],
    ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 180, at(180, [
      open('٣٩ (تحدٍّ): حلّ المثلث', 'حُلَّ المثلثَ القائمَ الزاويةِ في الشكلِ المجاور، حيثُ الزاويتان الحادّتان (١٢أ + ٧)° و(١٦أ − ٣)°، والأضلاعُ جـ + ٧ و جـ و ٣جـ − ٢. أوجدْ قيمةَ أ، ثم قيمةَ جـ، ثم أطوالَ الأضلاعِ وقياسَ الزاويتين.', 'الزاويتان الحادّتان متتامّتان: (١٢أ + ٧) + (١٦أ − ٣) = ٩٠ ← ٢٨أ + ٤ = ٩٠ ← أ = ٤٣/١٤ ≈ ٣٫٠٧ ؛ فالزاويتان ≈ ٤٣٫٩° و٤٦٫١°. ثم بنظريّةِ فيثاغورس: جـ² + (جـ + ٧)² = (٣جـ − ٢)² ← ٧جـ² − ٢٦جـ − ٤٥ = ٠ ← (٧جـ + ٩)(جـ − ٥) = ٠ ← جـ = ٥ (يُهملُ الحلُّ السالب) ← الأضلاعُ ٥ و١٢ و١٣. تنبيه: قياساتُ الزوايا المحسوبةُ من العباراتِ لا تتّسقُ تمامًا مع أطوالِ الأضلاعِ في شكلِ الكتاب.'),
      open('٤٠ (تبرير)', 'استعملْ تعريفَ الجيبِ وجيبِ التمامِ في تعريفِ نسبةِ الظلّ.', 'ظا أ = المقابل ÷ المجاور = (المقابل ÷ الوتر) ÷ (المجاور ÷ الوتر) = جا أ ÷ جتا أ.'),
      open('٤١ (مسألةٌ مفتوحة)', 'اكتبْ مسألةً تستعملُ فيها نسبةَ جيبِ التمامِ لإيجادِ قياسِ زاويةٍ مجهولةٍ في مثلثٍ قائمِ الزاويةِ، ثم حُلَّها.', 'مثال: في مثلثٍ قائمٍ الضلعُ المجاورُ لزاويةٍ حادّةٍ ٦ والوترُ ١٠ ؛ جتا أ = ٦/١٠ ← أ = جتا⁻¹ ٠٫٦ ≈ ٥٣°.'),
      mcq('٤٢ (تبرير)', 'إذا كان جيبُ زاويةٍ وجيبُ تمامِها متساويين، فماذا تستنتجُ عن المثلث؟', ['المثلثُ قائمُ الزاويةِ متطابقُ الضلعين (زاويتاه الحادّتان ٤٥°)', 'المثلثُ مختلفُ الأضلاع', 'المثلثُ منفرجُ الزاوية'], 0, { sol: ['جا أ = جتا أ ← المقابل = المجاور ← المثلثُ قائمٌ ومتطابقُ الضلعين ← أ = ٤٥°'] }),
      open('٤٣ (اكتب)', 'وضِّحْ كيف يمكنُ استعمالُ النسبِ المثلثيّةِ لإيجادِ أطوالِ الأضلاعِ المجهولةِ في مثلثٍ عُلمَ فيه قياسُ زاويةٍ حادّةٍ وطولُ أحدِ الأضلاع.', 'نحدِّدُ الضلعَ المعلومَ (مقابلٌ أو مجاورٌ أو وتر) والضلعَ المطلوب، ثم نختارُ النسبةَ (جا أو جتا أو ظا) التي تربطُ بينهما، ونكتبُ المعادلةَ ونحلُّها لإيجادِ الضلعِ المجهول باستعمالِ الحاسبة.')])],
    ['📝 تدريبٌ على اختبار', 180, at(180, [
      mcq('٤٤', 'أيُّ المتباينات الآتيةِ تعبّرُ عن التمثيلِ البيانيِّ أدناه (نقطتان مصمتتان عند −٢ و٤ والتظليلُ بينهما)؟', ['−٢ ≤ س ≤ ٤', '−٢ < س < ٤', 'س ≤ ٤ أو س ≥ −٢', 'س < ٤ أو س > −٢'], 0, { sol: ['الدائرتان مصمتتان (≤) والتظليلُ بينهما ← −٢ ≤ س ≤ ٤'] }),
      num('٤٥ (إجابةٌ قصيرة)', 'يتقاضى مندوبُ مبيعاتٍ ٦٤٠٠٠ ريالٍ راتبًا سنويًّا، إضافةً إلى ٥٪ من قيمةِ المبيعاتِ التي يبيعُها. ما قيمةُ المبيعاتِ التي عليه بيعُها ليزيدَ دخلُه السنويُّ حتى ٩٠٠٠٠ ريال؟', (90000 - 64000) / 0.05, { sol: ['٦٤٠٠٠ + ٠٫٠٥ م = ٩٠٠٠٠ ← ٠٫٠٥ م = ٢٦٠٠٠ ← م = ٥٢٠٠٠٠ ريال'] })])],
    ['📚 مراجعةٌ تراكميّة (الدرس ٩-٦)', 180, at(180, [
      NV('٤٦ (د)', '△ أ ب جـ ~ △ د ف هـ ؛ أ = ١٦ ، ب = ١٢ ، جـ = ٨ ، ف = ٦. أوجدْ د (المناظرُ لـ أ).', 16 * 6 / 12), NV('٤٦ (هـ)', 'وأوجدْ هـ (المناظرُ لـ جـ).', 8 * 6 / 12),
      NV('٤٧ (أ)', '△ أ ب جـ ~ △ د ف هـ ؛ د = ٩ ، ف = ٦ ، هـ = ٤ ، ب = ١٨. أوجدْ أ.', 9 * 18 / 6), NV('٤٧ (جـ)', 'وأوجدْ جـ.', 4 * 18 / 6),
      NV('٤٨ (د)', '△ أ ب جـ ~ △ د ف هـ ؛ أ = ٣٦ ، ب = ٢١ ، هـ = ١١ ، ف = ١٤. أوجدْ د.', 36 * 14 / 21), NV('٤٨ (جـ)', 'وأوجدْ جـ.', 11 * 21 / 14)])],
    ['➡️ استعدّ للدرسِ اللاحق (مهارةٌ سابقة)', 180, at(180, [
      mcq('٤٩ (ح (زرقاء))', 'اختيرتْ عشوائيًّا كرةٌ من كيسٍ يحوي ٩ كراتٍ حمراء و٦ كراتٍ زرقاء و٥ كراتٍ صفراء. ما احتمالُ أن تكونَ الكرةُ زرقاء؟', [`${PQ('{6;20}')} = ${PQ('{3;10}')}`, `${PQ('{9;20}')}`, `${PQ('{3;4}')}`, `${PQ('{1;4}')}`], 0, { sol: ['عددُ الكراتِ ٢٠، منها ٦ زرقاء ← ٦/٢٠ = ٣/١٠'] }),
      mcq('٥٠ (ح (حمراء))', 'ما احتمالُ أن تكونَ الكرةُ حمراء؟', [`${PQ('{6;20}')}`, `${PQ('{9;20}')}`, `${PQ('{3;4}')}`, `${PQ('{1;4}')}`], 1, { sol: ['٩/٢٠'] }),
      mcq('٥١ (ح (ليستْ صفراء))', 'ما احتمالُ أن لا تكونَ الكرةُ صفراء؟', [`${PQ('{6;20}')}`, `${PQ('{9;20}')}`, `${PQ('{3;4}')}`, `${PQ('{1;4}')}`], 2, { sol: ['١٥/٢٠ = ٣/٤'] })])]] };

/* ═════════ اختبار الفصل ٩ (ص ١٨١) ═════════ */
units.t9c = { kind: 'test', title: 'اختبارُ الفصل', idea: 'مراجعةُ الفصلِ التاسع كاملًا.',
  ex: [['📝 بسِّطْ كلَّ عبارةٍ فيما يأتي', 181, at(181, [
    SB('١', '5√36', '30'), SB('٢', '{3;1-√2}', '-3-3√2'), SB('٣', '2√3+7√3', '9√3'), SB('٤', '(3√6)(5√2)', '30√3'),
    mcq('٥ (هندسة)', `أوجدْ مساحةَ المستطيلِ الذي بُعداه ${PQ('2√14')} و${PQ('√7')}.`, [PQ('14√2'), PQ('98√2'), '١٤', PQ('7√2')], 0, { sol: [`${PQ('2√14×√7')} = ${PQ('2√98')} = ${PQ('14√2')}`] })])],
  ['📝 حُلَّ كلَّ معادلةٍ فيما يأتي وتحقّقْ من صحّةِ الحلّ', 181, at(181, [
    REQ('٦', '√(10س)=20', [40]), REQ('٧', '√(4س-3)=6-س', [3]),
    VX('٨ (تغليف)', 'حجمُ علبةِ شوكولاتةٍ أسطوانيّةٍ ١٦٢ سنتمترًا مكعّبًا. وتُستعملُ المعادلةُ نق = √(ح/(ط ع)) لإيجادِ نصفِ قطرِ العلبة، حيثُ (نق) نصفُ قطرِ الأسطوانةِ، (ع) ارتفاعُها، (ح) حجمُها. فإذا كان ارتفاعُ الأسطوانةِ ٨٫٢٥ سنتمترات، فأوجدْ نصفَ قطرِها (قرّبْ إلى أقربِ جزءٍ من مئة).', Math.sqrt(162 / (Math.PI * 8.25)), { dec: 2, exact: false, unit: 'سم' })])],
  ['📝 أوجدْ طولَ الضلعِ المجهولِ وقرّبِ الناتجَ إلى أقربِ جزءٍ من عشرةٍ إذا لزمَ الأمر', 181, at(181, [
    SIDEQ('٩', FIGT('٨', '٦', 'جـ') + 'أوجدْ جـ.', 64 + 36, { dec: 1 }), SIDEQ('١٠', FIGT('ب', '٤', '١٠') + 'أوجدْ ب.', 100 - 16, { dec: 1 })])],
  ['📝 أوجدِ المسافةَ بين كلِّ نقطتين فيما يأتي', 181, at(181, [
    DQ('١١', [2, 3], [3, 5]), DQ('١٢', [-3, 4], [-2, -3]), DQ('١٣', [3, 2], [-1, -1]), DQ('١٤', [-4, -6], [-7, 1])])],
  ['📝 مسائلُ تطبيقيّةٌ وهندسيّة', 181, at(181, [
    VX('١٥ (خدمةُ التوصيل، أ)', 'يقدّمُ أحدُ مطاعمِ الوجباتِ السريعةِ خدمةَ توصيلٍ مجانيّةً إلى أيِّ موقعٍ ضمن دائرةٍ نصفُ قطرِها ١٠ كلم من المطعم. فقطعَ الشخصُ الذي سيوصلُ الوجباتِ ٣٢ شارعًا شمالًا، ثم ٤٥ شارعًا شرقًا لإيصالِ الطلب، علمًا بأنّ البُعدَ بين كلِّ شارعين في هذه المدينةِ هو ١/٦ كلم. ما بُعدُ الموقعِ عن المطعمِ بالكيلومتر (قرّبْ إلى أقربِ جزءٍ من مئة)؟', Math.hypot(32 / 6, 45 / 6), { dec: 2, exact: false, unit: 'كلم', sol: [`الشمال = ${AR(32)} ÷ ٦ ≈ ${dn(32 / 6, 2)} كلم ، الشرق = ${AR(45)} ÷ ٦ = ${dn(7.5, 1)} كلم ← ${PQ('√((32/6)^2+7.5^2)')} ≈ ${dn(Math.hypot(32 / 6, 7.5), 2)} كلم`] }),
    mcq('١٥ (أ)', 'هل الموقعُ خارجَ نطاقِ الخدمةِ المجانيّة؟', ['نعم', 'لا'], Math.hypot(32 / 6, 7.5) > 10 ? 0 : 1, { sol: [`${dn(Math.hypot(32 / 6, 7.5), 2)} < ١٠ ← الموقعُ داخلَ نطاقِ الخدمةِ المجانيّة (لا)`] }),
    open('١٥ (ب)', 'صفْ موقعين للتوصيلِ يكونُ البُعدُ بينهما ١٠ كلم تقريبًا.', 'مثال: موقعٌ على بعدِ ٦ كلم شمالًا و٨ كلم شرقًا من المطعمِ (٦² + ٨² = ١٠²)، فيكونُ بُعدُه ١٠ كلم بالضبط. '),
    NV('١٦ (أ): سع', '△ أ ب جـ ~ △ س ص ع ؛ أ ب = ٤ ، ب جـ = ٣ ، أ جـ = ٢ ، ص ع = ٤٫٥. أوجدْ س ص (المناظرُ لـ أ ب).', 4 * 4.5 / 3), NV('١٦ (ب)', 'وأوجدْ س ع (المناظرُ لـ أ جـ).', 2 * 4.5 / 3),
    ...T3('١٧', 'أ', 4, 3, 5), IA('١٨', 'المثلثُ قائمٌ في ص: ص ع = ٩ (المقابلُ للزاويةِ س) والوترُ س ع = ١٥. أوجدْ ق∠س لأقربِ درجة.', 9 / 15, 's')])]] };

/* ═════════ الاختبار التراكمي (ص ١٨٢–١٨٣) ═════════ */
const cl = clsT([[12, 144], [16, 256], [24, 576]]);
units.t9x = { kind: 'test', title: 'الاختبار التراكمي', idea: 'اختبارٌ يشملُ ما درستَه في الفصولِ السابقةِ والفصل ٩.',
  ex: [['🔘 اختيارٌ من متعدّد: اقرأْ كلَّ سؤالٍ وحدِّدِ الإجابةَ الصحيحة', 182, at(182, [
    mcq('١ (الدرس ٩-٢)', `بسِّطْ ${PQ('{1;4+√2}')}`, [PQ('{4+√2;14}'), PQ('{2-√2;7}'), PQ('{4-√2;14}'), PQ('{2+√2;7}')], 2, { sol: [`${PQ('{1;4+√2}')} × ${PQ('{4-√2;4-√2}')} = ${PQ('{4-√2;14}')}`] }),
    mcq('٢ (الدرس ٩-٢)', `ما مساحةُ المثلثِ القائمِ الذي ساقاه ${PQ('3√2+√5')} و${PQ('2√2+√5')}؟`, [PQ('3√2+10√5'), PQ('17+5√10'), PQ('12√2+8√5'), PQ('8.5+2.5√10')], 3, { sol: [`½(${PQ('3√2+√5')})(${PQ('2√2+√5')}) = ½(${AR(12)} + ${PQ('5√10')} + ${AR(5)}) = ${PQ('8.5+2.5√10')}`] }),
    mcq('٣ (الدرس ٩-٣)', 'يُحسبُ طولُ راسمِ المخروطِ (ل) بالعلاقةِ ل = √(ع² + نق²) حيثُ نق نصفُ قطرِ القاعدةِ وع ارتفاعُ المخروط. استعملْ هذه العلاقةَ لإيجادِ نق إذا كان ل = ١٤ وع = ١٠.', ['٩٫٤', '٦٫٣', '٩٫٨', '١٠٫٢'], 2, { sol: [`نق = √(${AR(196)} − ${AR(100)}) = ${PQ('√96')} ≈ ${dn(Math.sqrt(96), 1)}`] }),
    mcq('٤ (الدرس ٩-٤)', 'أيُّ الأطوالِ التاليةِ لا تمثّلُ أطوالَ أضلاعِ مثلثٍ قائمِ الزاوية؟', ['١٢ ، ١٦ ، ٢٤', '١٠ ، ٢٤ ، ٢٦', '٢٤ ، ٤٥ ، ٥١', '١٨ ، ٢٤ ، ٣٠'], cl.right ? -1 : 0, { sol: [`١٢² + ١٦² = ${AR(400)} ≠ ${AR(576)} = ٢٤² ← ليستْ قائمة`] }),
    mcq('٥ (مهارةٌ سابقة)', 'أيُّ ممّا يأتي لا يُعدُّ عاملًا من عواملِ س⁴ − ١٦؟', ['س − ٢', 'س + ٢', 'س² + ٤', 'س + ٤'], 3, { sol: ['س⁴ − ١٦ = (س − ٢)(س + ٢)(س² + ٤)؛ فالعاملُ س + ٤ ليس من عواملِها'] })])],
  ['✍️ إجابةٌ قصيرة: أجبْ عن الأسئلةِ الآتية', 183, at(183, [
    num('٦ (مهارةٌ سابقة)', 'ما عددُ المرّاتِ التي تتقاطعُ فيها الدالّةُ ص = س² − ٤س + ١٠ مع محورِ السينات؟', 0, { sol: ['المميِّز = ١٦ − ٤٠ = −٢٤ < ٠ ← لا تقطعُ المحورَ ← ٠'] }),
    FQ('٧', 'حلِّلْ كثيرةَ الحدودِ ٢س⁴ − ٣٢ تحليلًا تامًّا', '2س^4-32', '2(س^2+4)(س+2)(س-2)'),
    open('٨ (مهارةٌ سابقة)', 'بسِّطِ العبارةَ ((−٢ر⁻²هـ⁵ن²) ÷ (٥ر⁵هـ²ن⁻³))⁻².', '(−٢/٥)⁻² × ر¹⁴ × هـ⁻⁶ × ن⁻¹⁰ = ' + PQ('{25ر^14;4هـ^6ن^10}'), { sol: ['داخلَ القوس: (−٢/٥) ر⁻⁷ هـ³ ن⁵ ؛ ثم الأسُّ −٢: ٢٥/٤ × ر¹⁴ × هـ⁻⁶ × ن⁻¹⁰ = ٢٥ر¹⁴ / (٤هـ⁶ن¹⁰)'] }),
    FQ('٩ (خاصيةُ التوزيع)', 'حلِّلْ ٣س ص² − ٦س² ص ع + ٣س ص باستعمالِ خاصيّةِ التوزيع', '3سص^2-6س^2صع+3سص', '3سص(ص-2سع+1)'),
    FQ('١٠', 'حلِّلْ ثلاثيّةَ الحدودِ: ٢س² + ٣س − ٩', '2س^2+3س-9', '(2س-3)(س+3)')])],
  ['📝 إجاباتٌ مطوّلة', 183, at(183, [
    VX('١١ (أ)', 'حدّدتْ هدى مواقعَ بعضِ الأماكنِ في حيِّها في المستوى الإحداثيِّ المبيَّنِ أدناه، حيثُ الوحدةُ = ٢٫٥ ميل. أوجدِ المسافةَ الحقيقيّةَ بين المدرسةِ (٤ ، ٥) والمسجدِ (٥ ، −٥) مقرَّبةً إلى أقربِ جزءٍ من عشرة إذا لزم. (قيمٌ تقريبيّة من الرسم)', 2.5 * Math.hypot(1, 10), { dec: 1, exact: false, unit: 'ميل', sol: [`المسافةُ بالوحدات = ${PQ('√(1^2+10^2)')} = ${PQ('√101')} ≈ ${dn(Math.sqrt(101), 2)} ← × ٢٫٥ ≈ ${dn(2.5 * Math.sqrt(101), 1)} ميل`] }),
    lst('١١ (ب)', 'إذا وقعَ منزلُ هدى في منتصفِ المسافةِ بين المدرسةِ (٤ ، ٥) والمجمّعِ التجاريِّ (−٣ ، −٤)، فأوجدْ إحداثيّاتِ موقعِ منزلِ هدى موضّحًا خطواتِ الحلّ (اكتبِ الإحداثيَّ السينيَّ ثم الصاديَّ مفصولين بفاصلة).', [0.5, 0.5], { sol: [`نقطةُ المنتصف = ((٤ + (−٣)) ÷ ٢ ، (٥ + (−٤)) ÷ ٢) = (٠٫٥ ، ٠٫٥)`] })])]] };

export { rparse, reqv, rsimple, reval, judgeR, judgeV, judgeSol };
export default { units, gens: G, gnames: GN, skills: GN };
