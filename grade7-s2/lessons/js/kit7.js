// أدواتٌ مشتركةٌ لكتابِ الصفّ الأول المتوسّط (الجزء الأوّل)
import { AR, fmt, rnd, pick, shuf } from './mathkit.js';
import { tbl, num, lst, mcq, ch, open, fld, exq, txt, cmp, fnq } from './engine.js';
import { R, evalExpr, fr, steps, stepsHTML, gcd, varsOf } from './algebra.js';
export { R, fr, evalExpr, steps, stepsHTML, gcd, rnd, pick, shuf, AR, fmt };

export const KB = (t, h) => `<div class="keybox"><b class="t">${t}</b>${h}</div>`;
export const A = s => AR(String(s));
export const T2 = (h, rows) => tbl([h, ...rows], { headRow: true });
export const Z = n => fmt(n);                          // عددٌ صحيحٌ بإشارتِه (السالبُ يسارَ الرقم)
export const sg = n => (n > 0 ? '+' : '') + n;          // للنصوصِ المحضة
export const ex = (s, vars) => evalExpr(s, vars);       // حسابُ عبارة
export const r6 = x => Math.round(x * 1e6) / 1e6;

/* حلُّ معادلةٍ خطّيّةٍ بمتغيّرٍ واحد: يُحسبُ الحلُّ آليًّا (للتحقّق الرياضيّ) */
export function solveLin(eq, v = 'س') {
  const [l, r] = eq.split('='); const f = x => evalExpr(l, { [v]: x }) - evalExpr(r, { [v]: x });
  const b = f(0), a = f(1) - b;
  if (Number.isFinite(b) && Number.isFinite(a) && Math.abs(a) > 1e-12 && Math.abs(f(2) - b - 2 * a) < 1e-9) return r6(-b / a);
  let x = 1.7; for (let i = 0; i < 200; i++) { const h = 1e-6, d = (f(x + h) - f(x - h)) / (2 * h); if (!Number.isFinite(d) || Math.abs(d) < 1e-12) { x += 0.37; continue; } const nx = x - f(x) / d; if (Math.abs(nx - x) < 1e-12) { x = nx; break; } x = nx; }
  if (!Number.isFinite(x) || Math.abs(f(r6(x))) > 1e-6) throw new Error('تعذّر حلُّ المعادلة: ' + eq); return r6(x);
}
export const checkEq = (eq, x, v = 'س') => { const [l, r] = eq.split('='); const a = r6(evalExpr(l, { [v]: x })), b = r6(evalExpr(r, { [v]: x })); return `${R(l.replace(new RegExp(v, 'g'), `(${x})`))} = ${fmt(a)} ${a === b ? '✓' : '✗'}`; };
/* سؤالُ حلِّ معادلة: الإجابةُ تُحسبُ بالكود */
export const eqQ = (tag, eq, o = {}) => { eq = N(eq); const v = o.v ? N(o.v) : (eq.split('=').flatMap(varsOf)[0] || 'س'), x = solveLin(eq, v); o = { ...o, v }; return num(tag, o.text || `حلَّ المعادلة: ${R(eq)}`, x, { skill: 'eq', sol: [`${v} = ${fmt(x)}`, 'التحقّق: ' + checkEq(eq, x, v)], hints: ['استعملِ العمليّةَ العكسيّةَ لعزلِ المتغيّر.', 'ما تفعلُه في طرفٍ افعلْه في الطرفِ الآخر.'], ...o }); };
/* سؤالُ قيمةِ عبارةٍ عدديّةٍ مع خطواتِ ترتيبِ العمليّات */
export const calcQ = (tag, e, o = {}) => { const v = r6(evalExpr(e, o.vars)); return num(tag, o.text || `أوجدْ قيمةَ العبارة: ${R(e)}`, v, { skill: o.skill || 'calc', calc: o.vars ? null : e, sol: o.vars ? [`${R(e)} = ${fmt(v)}`] : undefined, unit: o.unit, hints: o.hints, p: o.p }); };
/* قيمةُ عبارةٍ جبريّةٍ عند قيمةٍ للمتغيّر */
const N = s => String(s).replace(/ـ/g, '');
export const evalQ = (tag, e, vars0, o = {}) => { e = N(e); const vars = Object.fromEntries(Object.entries(vars0).map(([a, b]) => [N(a), b])); const v = r6(evalExpr(e, vars)); const used = Object.keys(vars).filter(k => e.includes(k)); let sub = e; used.forEach(k => { sub = sub.split(k).join(`(${vars[k]})`); }); return num(tag, o.text || `أوجدْ قيمةَ العبارة ${R(e)} عندما ${used.map(k => `${k} = ${fmt(vars[k])}`).join('، ')}`, v, { skill: o.skill || 'evalx', sol: [`${R(sub)} = ${fmt(v)}`], ...o }); };
/* صحيح/خطأ وما شابه */
export const tf = (tag, text, ok, o = {}) => ch(tag, text, ['صحيحة', 'خاطئة'], ok ? 0 : 1, o);
/* مثالٌ محلولٌ بخطواتٍ مكتوبة: خطواتُه [اسم، html] */
export const W = (tag, p, text, ws, o = {}) => ({ tag, p, text, ws, ...o });
/* «تحقّق من فهمك» */
export const cfu = (P, p) => ({ ...P, cfu: true, p: p ?? P.p, tag: P.tag });
export const FOUR = (ask, plan, solve, check) => [['افهمْ', ask], ['خطّطْ', plan], ['حُلَّ', solve], ['تحقّقْ', check]];
export const unitsOf = () => ({});
/* أسّ */
export const pw = (b, e) => `${A(b)}<sup>${A(e)}</sup>`;

/* مثالٌ محلولٌ لعبارةٍ عدديّةٍ: الخطواتُ تُحسبُ آليًّا والتعليلُ مكتوب */
export const stepW = (e, notes = []) => steps(e).map((h, i) => [i ? 'الخطوة ' + AR(i) : 'العبارة', i ? `${h}<div class="meta">${notes[i - 1] || ''}</div>` : h]);

/* آلةُ الدالّة: اختر قاعدةً وأدخلْ قيمةً لترى المخرَج وتُبنى جدولُ الدالّة */
import { $ , $$ } from './engine.js';
import { parseNum, ansInput } from './mathkit.js';
export function funcTool(el, rules = ['3*س', '2*س+1', 'س+4', '5*س-2']) {
  el.innerHTML = `<div class="row c"><span>القاعدة: ص =</span><select class="ftr">${rules.map(r => `<option value="${r}">${R(r)}</option>`).join('')}</select></div>
  <div class="row c"><span>أدخِلْ قيمةً لـ س:</span>${ansInput('س', '90px')}<button class="btn sm">جرّبْ ⚙️</button><button class="btn s sm" data-clr>مسح الجدول</button></div>
  <div class="fbox"></div><table class="tb gct" style="direction:rtl"><tr><th>س (المدخلات)</th><th>ص (المخرجات)</th></tr></table>`;
  const inp = $('input', el), T = $('.gct', el), fb = $('.fbox', el);
  const go = () => { const x = parseNum(inp.value); if (isNaN(x)) { fb.textContent = 'اكتبْ عددًا أوّلًا.'; return; } const r = $('.ftr', el).value, y = r6(evalExpr(r.replace(/ـ/g, ''), { 'س': x })); T.insertAdjacentHTML('beforeend', `<tr><td>${fmt(x)}</td><td>${fmt(y)}</td></tr>`); fb.innerHTML = `${R(r)} عندما س = ${fmt(x)} ← ص = <b>${fmt(y)}</b>`; inp.value = ''; };
  $('button.btn.sm', el).onclick = go; inp.addEventListener('keydown', e => e.key === 'Enter' && go());
  $('[data-clr]', el).onclick = () => { $$('tr', T).slice(1).forEach(r => r.remove()); fb.textContent = ''; };
}
/* جدولُ دالّةٍ: سؤالٌ قائمةُ المخرجات (والمدى) */
export const tableQ = (tag, rule, xs, o = {}) => { const vn = varsOf(rule)[0] || 'س'; const ys = xs.map(x => r6(evalExpr(rule, { [vn]: x }))); return lst(tag, o.text || `أكملِ الجدولَ ثمّ اكتبِ المدى (المخرجات): ص = ${R(rule)} عندما س = ${xs.map(A).join('، ')}`, ys, { skill: 'ftable', sol: [`المجال: {${xs.map(A).join('، ')}}`, `المدى: {${ys.map(x => fmt(x)).join('، ')}}`, ...xs.map((x, i) => `${R(rule.split(vn).join(`(${x})`))} = ${fmt(ys[i])}`)], ...o }); };

/* ───── الأعدادُ الصحيحة ───── */
import { nlSVG } from './kit5.js';
export { nlSVG };
/* تغليفُ الأعدادِ السالبةِ المكتوبةِ نصًّا (−٥) بعزلٍ يسارِيّ كي لا تنقلبَ الإشارةُ في الفقراتِ العربيّة */
const NEGRE = /−([0-9٠-٩][0-9٠-٩٫.,]*)/g;
export const fixNegs = o => {
  if (typeof o === 'string') return o.replace(NEGRE, '⁦−$1⁩').replace(/⁦⁦/g, '⁦').replace(/⁩⁩/g, '⁩');
  if (Array.isArray(o)) return o.map(fixNegs);
  if (o && typeof o === 'object' && Object.getPrototypeOf(o) === Object.prototype) { const r = {}; for (const k in o) r[k] = (typeof o[k] === 'function') ? o[k] : fixNegs(o[k]); return r; }
  return o;
};
/* خطُّ الأعدادِ التفاعليّ: أدخلْ عددًا صحيحًا لترى موقعَه وقيمتَه المطلقة */
export function intLine(el, lo = -10, hi = 10) {
  const pts = [];
  el.innerHTML = `<div class="row c"><span>أدخِلْ عددًا صحيحًا من ${fmt(lo)} إلى ${fmt(hi)}:</span>${ansInput('عدد', '90px', 'num')}<button class="btn sm">ضعْه على الخطّ</button><button class="btn s sm" data-clr>مسح</button></div><div class="il"></div><div class="fbox meta"></div>`;
  const inp = $('input', el), box = $('.il', el), fb = $('.fbox', el);
  const draw = () => { box.innerHTML = nlSVG(lo, hi, 1, pts.map(v => [v, v === 0 ? '٠' : v > 0 ? '+' + A(v) : '−' + A(-v), v < 0 ? '#c0401a' : v > 0 ? '#1f6f8b' : '#444'])); };
  const go = () => { const v = parseNum(inp.value); if (isNaN(v) || v % 1 || v < lo || v > hi) { fb.textContent = `اكتبْ عددًا صحيحًا بين ${fmt(lo)} و${fmt(hi)}.`; return; } pts.push(v); draw(); fb.innerHTML = `${fmt(v)} يبعدُ ${A(Math.abs(v))} ${Math.abs(v) <= 2 ? 'وحدتين' : 'وحداتٍ'} عن الصفر، فقيمتُه المطلقةُ |${fmt(v)}| = <b>${A(Math.abs(v))}</b>. ${v > 0 ? 'عددٌ موجب' : v < 0 ? 'عددٌ سالب' : 'الصفرُ ليس موجبًا ولا سالبًا'}.`; inp.value = ''; };
  $('button.btn.sm', el).onclick = go; inp.addEventListener('keydown', e => e.key === 'Enter' && go()); $('[data-clr]', el).onclick = () => { pts.length = 0; draw(); fb.textContent = ''; };
  draw();
}
/* مقارنةٌ بين عددين صحيحين: سؤالُ اختيار */
export const cmpZ = (tag, a, b, o = {}) => ch(tag, o.text || `ضعْ الإشارةَ المناسبة: ${Z(a)} ◻ ${Z(b)}`, ['&lt;', '&gt;', '='], a < b ? 0 : a > b ? 1 : 2, { skill: 'cmpZ', sol: [`${Z(a)} ${a < b ? '&lt;' : a > b ? '&gt;' : '='} ${Z(b)}` + (a !== b ? ` (العددُ الأيمنُ على خطِّ الأعداد هو الأكبر)` : '')], ...o });
export const zq = (tag, text, v, o = {}) => num(tag, text, v, { skill: 'zint', ...o });
/* ترتيبُ أعدادٍ صحيحة (قائمة) */
export const sortZ = (tag, arr, desc = false, o = {}) => { const v = arr.slice().sort((x, y) => desc ? y - x : x - y); return lst(tag, o.text || `رتّبِ الأعدادَ ${arr.map(Z).join('، ')} من ${desc ? 'الأكبرِ إلى الأصغر' : 'الأصغرِ إلى الأكبر'} (افصلْ بينها بفاصلة):`, v, { skill: 'sortZ', sol: [`الترتيب: ${v.map(Z).join('، ')}`], ...o }); };

/* ───── المستوى الإحداثيّ ───── */
export const quadrant = (x, y) => x === 0 && y === 0 ? 'نقطة الأصل' : y === 0 ? 'محور السينات' : x === 0 ? 'محور الصادات' : x > 0 && y > 0 ? 'الربع الأول' : x < 0 && y > 0 ? 'الربع الثاني' : x < 0 && y < 0 ? 'الربع الثالث' : 'الربع الرابع';
export const pair = (x, y) => `(${fmt(x)} ، ${fmt(y)})`;
export function planeSVG(pts = [], o = {}) {
  const n = o.n || 6, s = o.s || 26, W = (2 * n + 2) * s, c = W / 2; const X = v => c + v * s, Y = v => c - v * s;
  let g = `<rect width="${W}" height="${W}" fill="#fbfcff"/>`;
  for (let i = -n; i <= n; i++) { g += `<line x1="${X(i)}" y1="${Y(-n)}" x2="${X(i)}" y2="${Y(n)}" stroke="#dfe6ee"/><line x1="${X(-n)}" y1="${Y(i)}" x2="${X(n)}" y2="${Y(i)}" stroke="#dfe6ee"/>`; if (i) g += `<text x="${X(i)}" y="${Y(0) + 13}" font-size="10" text-anchor="middle" fill="#556">${i}</text><text x="${X(0) - 5}" y="${Y(i) + 3}" font-size="10" text-anchor="end" fill="#556">${i}</text>`; }
  g += `<line x1="${X(-n - .7)}" y1="${Y(0)}" x2="${X(n + .7)}" y2="${Y(0)}" stroke="#223" stroke-width="2"/><line x1="${X(0)}" y1="${Y(-n - .7)}" x2="${X(0)}" y2="${Y(n + .7)}" stroke="#223" stroke-width="2"/>`;
  g += `<text x="${X(n + .7)}" y="${Y(0) - 6}" font-size="12" font-weight="800" text-anchor="end">محور السينات</text><text x="${X(0) + 6}" y="${Y(n + .7) + 10}" font-size="12" font-weight="800">محور الصادات</text>`;
  if (o.quads) g += [['الأول', 1, 1], ['الثاني', -1, 1], ['الثالث', -1, -1], ['الرابع', 1, -1]].map(([t, a, b]) => `<text x="${X(a * (n - 1.2))}" y="${Y(b * (n - 1.2))}" font-size="13" fill="#99a" text-anchor="middle">${t}</text>`).join('');
  pts.forEach(([x, y, t, col = '#c0401a']) => { g += `<circle cx="${X(x)}" cy="${Y(y)}" r="5" fill="${col}"/>` + (t ? `<text x="${X(x) + 7}" y="${Y(y) - 7}" font-size="13" font-weight="800" fill="${col}">${t}</text>` : ''); });
  return `<svg viewBox="0 0 ${W} ${W}" class="plane" style="direction:ltr;width:100%;max-width:${Math.min(W, 420)}px;display:block;margin:6px auto" data-n="${n}" data-s="${s}">${g}</svg>`;
}
/* مهمّةُ تعيينِ نقاطٍ على المستوى الإحداثيّ بالنقر */
export const plotTask = (tag, text, targets, o = {}) => ({ tag, text, ...o, ans: { type: 'task', show: targets.map(t => `${t[2] || ''}${pair(t[0], t[1])}`).join('، '), run: (el, cb) => {
  const n = 6, s = 26, W = (2 * n + 2) * s; const placed = [];
  el.innerHTML = `<div class="meta">المسْ المستوى لتعيّنَ كلَّ نقطة (أقربُ تقاطعٍ). المطلوب: ${targets.map(t => `<b>${t[2] || ''}${pair(t[0], t[1])}</b>`).join('، ')}</div><div class="pl"></div><div class="row c"><button class="btn sm" data-ok>تحقّقْ ✓</button><button class="btn s sm" data-clr>مسح</button></div><div class="fbox"></div>`;
  const box = $('.pl', el), fb = $('.fbox', el);
  const draw = () => { box.innerHTML = planeSVG(placed.map(p => [p[0], p[1], '', '#1f6f8b']), { n, s, quads: true }); const sv = $('svg', box); sv.style.touchAction = 'manipulation'; sv.style.cursor = 'crosshair'; sv.addEventListener('click', e => { const r = sv.getBoundingClientRect(), k = W / r.width; const x = Math.round(((e.clientX - r.left) * k - W / 2) / s), y = Math.round((W / 2 - (e.clientY - r.top) * k) / s); if (Math.abs(x) > n || Math.abs(y) > n) return; if (placed.some(p => p[0] === x && p[1] === y)) return; placed.push([x, y]); draw(); fb.textContent = `وضعتَ النقطةَ ${pair(x, y)}`; }); };
  draw();
  $('[data-ok]', el).onclick = () => { const ok = targets.every(t => placed.some(p => p[0] === t[0] && p[1] === t[1])) && placed.length === targets.length; cb(ok, ok ? '' : `المطلوبُ ${targets.length} ${targets.length > 2 ? 'نقاط' : 'نقطتان'} بدقّة؛ تذكّرْ: السينيُّ أوّلًا (يمينًا أو يسارًا) ثم الصاديُّ (أعلى أو أسفل).`); };
  $('[data-clr]', el).onclick = () => { placed.length = 0; draw(); fb.textContent = ''; };
} } });

/* مهمّةُ تمثيلِ معادلةٍ خطّيّةٍ: يعيّنُ الطالبُ نقاطًا (٣ فأكثر) كلُّها تحقّقُ القاعدة */
export const lineTask = (tag, text, rule, o = {}) => { const vn = (rule.match(/[ء-ي]/) || ['س'])[0]; const f = x => r6(evalExpr(rule, { [vn]: x }));
  const good = []; for (let x = -6; x <= 6; x++) { const y = f(x); if (Number.isInteger(y) && Math.abs(y) <= 6) good.push([x, y]); }
  return { tag, text, ...o, ans: { type: 'task', show: `نقاطٌ مثل ${good.slice(0, 4).map(p => pair(p[0], p[1])).join('، ')}`, run: (el, cb) => {
    const n = 6, s = 26, W = (2 * n + 2) * s; const placed = [];
    el.innerHTML = `<div class="meta">المسِ المستوى لتعيّنَ ٣ نقاطٍ على الأقلِّ تحقّقُ المعادلةَ، ثمّ اضغطْ «ارسمِ المستقيم».</div><div class="pl"></div><div class="row c"><button class="btn sm" data-ok>ارسمِ المستقيم ✓</button><button class="btn s sm" data-clr>مسح</button></div><div class="fbox" aria-live="polite"></div>`;
    const box = $('.pl', el), fb = $('.fbox', el);
    const draw = (line) => { let g = planeSVG(placed.map(p => [p[0], p[1], '', '#1f6f8b']), { n, s, quads: false }); if (line) { const X = v => W / 2 + v * s, Y = v => W / 2 - v * s; g = g.replace('</svg>', `<line x1="${X(-n)}" y1="${Y(f(-n))}" x2="${X(n)}" y2="${Y(f(n))}" stroke="#c0401a" stroke-width="2.5" clip-path="inset(0)"/></svg>`); } box.innerHTML = g; const sv = $('svg', box); sv.style.touchAction = 'manipulation'; sv.style.cursor = 'crosshair'; sv.addEventListener('click', e => { const r = sv.getBoundingClientRect(), k = W / r.width; const x = Math.round(((e.clientX - r.left) * k - W / 2) / s), y = Math.round((W / 2 - (e.clientY - r.top) * k) / s); if (Math.abs(x) > n || Math.abs(y) > n || placed.some(p => p[0] === x && p[1] === y)) return; placed.push([x, y]); draw(); fb.textContent = `النقطةُ ${pair(x, y)}`; }); };
    draw();
    $('[data-ok]', el).onclick = () => { if (placed.length < 3) return cb(false, 'عيّنْ ٣ نقاطٍ على الأقل.'); const bad = placed.find(p => f(p[0]) !== p[1]); if (bad) return cb(false, `النقطةُ ${pair(bad[0], bad[1])} لا تحقّقُ المعادلةَ؛ عوّضْ عن س لتجدَ ص.`); draw(true); cb(true, ''); };
    $('[data-clr]', el).onclick = () => { placed.length = 0; draw(); fb.textContent = ''; };
  } } }; };
