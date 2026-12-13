// الفصل السابع: الاحتمالات (ص ٦٢–٩١) — المحتوى من الكتاب؛ كلُّ إجابةٍ تُحسبُ بالكود؛ ما ليس في الكتاب يُوسمُ «إثراء».
import { AR, fmt, rnd, pick, shuf, toW, parseList, parseNum } from './mathkit.js';
import { $, $$, tbl, num, lst, mcq, ch, open, fld, exq, fnq, cmp, frq, star, pageUrl } from './engine.js';
import { crop } from './kit8.js';
import { sum, mean, median, modes, range, sorted, chartSVG, graphTask, dotTask } from './stats.js';

const units = {}; const G = {}; const GN = {};
const A = s => AR(String(s));
const KB = (t, h) => `<div class="keybox"><b class="t">${t}</b>${h}</div>`;
const T2 = (h, rows) => tbl([h, ...rows], { headRow: true });
const S = (title, html) => [title, html];
const W = (tag, text, ws, o = {}) => ({ tag, text, ws, ...o });
const cfu = (P, p) => ({ ...P, cfu: true, p: p ?? P.p });
const r2 = v => Math.round(v * 100) / 100;
const r1 = v => Math.round(v * 10) / 10;
const D1 = v => AR(String(v).replace('.', '٫'));
const L = a => a.map(fmt).join('، ');
const modelQ = (tag, text, model, o = {}) => open(tag, text, model, o);
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a);
const kvTab = (h1, h2, rows) => T2([h1, h2], rows.map(r => [r[0], A(r[1])]));
const rawTab = (rows, h1, h2) => kvTab(h1, h2, rows);
const vals = rows => rows.map(r => r[1]);
const rdata = (n, lo, hi) => Array.from({ length: n }, () => rnd(lo, hi));
const red = (f, t) => { const g = gcd(f, t) || 1; return [f / g, t / g]; };
const fs = (f, t) => { const [a, b] = red(f, t); return b === 1 ? String(a) : `${a}/${b}`; };       // قيمةُ الإجابة
const ft = (f, t) => { const [a, b] = red(f, t); return b === 1 ? A(a) : `${A(a)}/${A(b)}`; };      // نصٌّ للعرض
const pct = (f, t) => { const v = Math.round(f / t * 1000) / 10; return AR(String(v).replace('.', '.')).replace(/٫/g, ','); };
/* ح(حادثة) = عددُ النواتجِ المطلوبةِ ÷ العددِ الكليِّ للنواتج */
const pq = (tag, text, fav, tot, o = {}) => frq(tag, text, fs(fav, tot), { simplest: true, ...o, sol: o.sol || [`ح = عددُ النواتجِ المطلوبةِ ÷ العددِ الكليِّ للنواتج = ${A(fav)}/${A(tot)}${red(fav, tot)[1] !== tot ? ' = ' + ft(fav, tot) : ''}`] });
/* عددُ النواتجِ بمبدأ العدِّ الأساسيّ: حاصلُ ضربِ عددِ نواتجِ كلِّ مرحلة */
const cq = (tag, text, factors, o = {}) => { const v = factors.reduce((a, b) => a * b, 1); return num(tag, text, v, { sol: [`${factors.map(A).join(' × ')} = ${A(v)}`], ...o }); };
const prod = f => f.reduce((a, b) => a * b, 1);
const cartesian = (...ls) => ls.reduce((acc, l) => acc.flatMap(a => l.map(b => [...a, b])), [[]]);
const comp = (f, t) => t - f;
const pctOf = (p, v) => p * v / 100;

/* ───────── رسومٌ: القرصُ الدوّار ───────── */
const SPCOL = ['#e53935', '#fdd835', '#43a047', '#1e88e5', '#8e24aa', '#fb8c00', '#26a69a', '#8d6e63'];
function spinSVG(labs, cols, o = {}) {
  const n = labs.length, R = 66, c = 75, pt = (a, r) => [c + r * Math.sin(a), c - r * Math.cos(a)];
  let s = `<svg class="spn" viewBox="0 0 150 150" width="${o.w || 170}" role="img" aria-label="${o.alt || 'قرصٌ دوّارٌ مقسّمٌ إلى ' + AR(n) + ' أقسامٍ متطابقة'}" style="max-width:100%"><g class="rot" style="transform-origin:75px 75px;transition:transform .9s cubic-bezier(.2,.7,.2,1);transform:rotate(${o.rot || 0}deg)">`;
  for (let i = 0; i < n; i++) { const a0 = 2 * Math.PI * i / n, a1 = 2 * Math.PI * (i + 1) / n, [x0, y0] = pt(a0, R), [x1, y1] = pt(a1, R), [tx, ty] = pt((a0 + a1) / 2, R * .66);
    s += n === 1 ? '' : `<path d="M${c} ${c}L${x0.toFixed(1)} ${y0.toFixed(1)}A${R} ${R} 0 ${n === 2 ? 1 : 0} 1 ${x1.toFixed(1)} ${y1.toFixed(1)}Z" fill="${cols[i % cols.length]}" stroke="#333" stroke-width="1.2"/><text x="${tx.toFixed(1)}" y="${(ty + 4).toFixed(1)}" text-anchor="middle" font-size="${n > 8 ? 8 : 12}" font-weight="700" fill="#111" style="paint-order:stroke;stroke:#fff;stroke-width:2.5px">${labs[i]}</text>`; }
  return s + `</g><polygon points="75,2 69,14 81,14" fill="#222"/><circle cx="75" cy="75" r="4" fill="#222"/></svg>`;
}
const wheel = (labs, o = {}) => spinSVG(labs.map(x => typeof x === 'number' ? AR(x) : x), o.cols || SPCOL, o);
/* أداةٌ: أدِرِ القرصَ وقارنِ التكرارَ التجريبيَّ بالاحتمالِ النظريّ */
function spinTool(el, labs, ev) {
  const n = labs.length, hits = Array(n).fill(0); let tot = 0, rot = 0;
  const favN = labs.filter((_, i) => ev.fav(i)).length;
  el.innerHTML = `<div class="q">اضغطْ «أدِرْ» لتدويرِ القرص، ثم قارنْ بينَ النسبةِ التجريبيّةِ لوقوعِ الحادثةِ «${ev.name}» والاحتمالِ النظريّ. جرّبْ «١٠٠ مرّة» لترى كيفَ تقتربُ النسبتان.</div>
  <div style="display:flex;gap:14px;flex-wrap:wrap;align-items:center"><div class="spw">${spinSVG(labs, SPCOL, { w: 190 })}</div><div style="flex:1;min-width:200px"><div class="row"><button class="btn s sm" data-a="one">أدِرْ</button> <button class="btn s sm" data-a="hun">١٠٠ مرّة</button> <button class="btn sm" data-a="rst">إعادة</button></div><div class="meta" data-r="out" aria-live="polite" style="margin-top:8px"></div></div></div>`;
  const out = () => { const h = hits.reduce((a, b, i) => a + (ev.fav(i) ? b : 0), 0);
    $('[data-r="out"]', el).innerHTML = tot ? `عددُ المرّات: <b>${AR(tot)}</b> — وقعتِ الحادثةُ «${ev.name}» <b>${AR(h)}</b> مرّة<br>النسبةُ التجريبيّة = ${AR(h)}/${AR(tot)} ≈ <b>${AR(Math.round(h / tot * 100))}٪</b><br>الاحتمالُ النظريّ = ${ft(favN, n)} = <b>${AR(Math.round(favN / n * 1000) / 10).replace('.', ',')}٪</b>` : `الاحتمالُ النظريّ للحادثةِ «${ev.name}» = ${ft(favN, n)}. أدِرِ القرصَ لترى النتائج.`; };
  $('[data-a="one"]', el).onclick = () => { const k = Math.floor(Math.random() * n); rot = rot - (rot % 360) + 1080 - ((k + .5) * 360 / n); $('.rot', el).style.transform = `rotate(${rot}deg)`; hits[k]++; tot++; out(); };
  $('[data-a="hun"]', el).onclick = () => { for (let i = 0; i < 100; i++) hits[Math.floor(Math.random() * n)]++; tot += 100; out(); };
  $('[data-a="rst"]', el).onclick = () => { hits.fill(0); tot = 0; out(); };
  out();
}
/* ───────── مقياسُ الاحتمال (ص ٧٧) ───────── */
const PSC = [[0, 'مستحيل', '٠'], [.25, 'أقلُّ احتمالًا', '١/٤'], [.5, 'احتمالُ وقوعِه كاحتمالِ عدمِ وقوعِه', '١/٢'], [.75, 'أكثرُ احتمالًا', '٣/٤'], [1, 'أكيد', '١']];
function probLine(p, o = {}) {
  const x = 20 + p * 260, id = 'pg' + (o.id || 0);
  return `<svg viewBox="0 0 300 78" width="${o.w || 320}" style="max-width:100%" role="img" aria-label="مقياسُ الاحتمالِ من ٠ إلى ١"><defs><linearGradient id="${id}" x1="0" x2="1"><stop offset="0" stop-color="#d32f2f"/><stop offset=".35" stop-color="#fbc02d"/><stop offset=".6" stop-color="#43a047"/><stop offset="1" stop-color="#5e35b1"/></linearGradient></defs><rect x="20" y="30" width="260" height="10" rx="5" fill="url(#${id})"/>
  ${[0, .25, .5, .75, 1].map((v, i) => `<line x1="${20 + v * 260}" x2="${20 + v * 260}" y1="26" y2="44" stroke="#333"/><text x="${20 + v * 260}" y="58" text-anchor="middle" font-size="10">${['٠', '١/٤', '١/٢', '٣/٤', '١'][i]}</text>`).join('')}
  <text x="20" y="20" font-size="9" text-anchor="middle" fill="#b71c1c">مستحيل</text><text x="280" y="20" font-size="9" text-anchor="middle" fill="#4527a0">أكيد</text>
  <polygon points="${x},46 ${x - 6},70 ${x + 6},70" fill="#111"/></svg>`;
}
function probTool(el, evs) {
  el.innerHTML = `<div class="q">اختر حادثةً لترى موقعَها على مقياسِ الاحتمال، وكيف تُكتبُ كسرًا اعتياديًّا وعشريًّا ونسبةً مئويّة.</div><div class="row"><select class="ans" style="width:auto;max-width:100%" aria-label="اختر الحادثة">${evs.map((e, i) => `<option value="${i}">${e[0]}</option>`).join('')}</select></div><div data-r="sc" style="margin-top:8px"></div><div class="meta" data-r="tx" aria-live="polite"></div>`;
  const draw = () => { const [t, f, tot] = evs[+$('select', el).value]; const p = f / tot; $('[data-r="sc"]', el).innerHTML = probLine(p, { id: 'T' });
    $('[data-r="tx"]', el).innerHTML = `ح = ${A(f)}/${A(tot)}${red(f, tot)[1] !== tot ? ' = ' + ft(f, tot) : ''} = <b>${AR(Math.round(p * 1000) / 1000).replace('.', ',')}</b> = <b>${AR(Math.round(p * 1000) / 10).replace('.', ',')}٪</b> — ${p === 0 ? 'حادثةٌ مستحيلة' : p === 1 ? 'حادثةٌ أكيدة' : p < .5 ? 'احتمالُ وقوعِها أقلُّ من احتمالِ عدمِ وقوعِها' : p === .5 ? 'احتمالُ وقوعِها كاحتمالِ عدمِ وقوعِها' : 'احتمالُ وقوعِها أكبرُ من احتمالِ عدمِ وقوعِها'}`; };
  $('select', el).onchange = draw; draw();
}
/* ───────── الرسمُ الشجريّ + مبدأُ العدّ ───────── */
function treeSVG(stages, o = {}) {
  const leaves = cartesian(...stages.map(s => s.map((_, i) => i)));
  if (leaves.length > 36) return '<div class="meta">عددُ النواتجِ كبيرٌ جدًّا على الرسمِ الشجريّ؛ استعملْ مبدأَ العدِّ الأساسيّ.</div>';
  const dy = 25, dx = 66, H = leaves.length * dy + 20; const outT = leaves.map(l => l.map((j, k) => stages[k][j]).join(' '));
  const lastW = 0, leafW = Math.max(...outT.map(x => x.length)) * 6.6 + 6, padL = leafW + lastW + 10, Wd = padL + stages.length * dx + 30;
  /* رسمٌ مبسّط: نحسبُ الإحداثيّاتِ بالتكرار */
  const nodes = []; const rec = (lvl, prefix, px, py) => { if (lvl === stages.length) { const idx = leaves.findIndex(l => l.join() === prefix.join()); return 10 + idx * dy + dy / 2; }
    const kids = stages[lvl].map((lab, i) => { const y = rec(lvl + 1, [...prefix, i], 0, 0); return { lab, i, y }; }); const my = kids.reduce((a, k) => a + k.y, 0) / kids.length; nodes.push({ lvl, prefix, kids, my }); return my; };
  const rootY = rec(0, [], 0, 0); const X = l => padL + (stages.length - l) * dx; let svg = '';
  const ymap = {}; nodes.forEach(n => ymap[n.prefix.join()] = n.my);
  const yOf = pre => { const k = pre.join(); if (k in ymap) return ymap[k]; return 10 + leaves.findIndex(l => l.join() === k) * dy + dy / 2; };
  nodes.forEach(n => n.kids.forEach(k => { const cp = [...n.prefix, k.i], y2 = yOf(cp); svg += `<line x1="${X(n.lvl)}" y1="${n.my}" x2="${X(n.lvl + 1)}" y2="${y2}" stroke="#1565c0" stroke-width="1.3"/><text x="${X(n.lvl + 1) + 3}" y="${y2 - 4}" font-size="12" text-anchor="end">${k.lab}</text>`; }));
  const outs = outT.map((t, i) => `<text x="${X(stages.length) - 8}" y="${10 + i * dy + dy / 2 + 4}" font-size="11.5" text-anchor="start" fill="#2e7d32">${t}</text>`).join('');
  return `<svg viewBox="0 0 ${Wd} ${H}" width="${Math.min(Wd, 520)}" style="max-width:100%" role="img" aria-label="رسمٌ شجريٌّ يبيّنُ ${AR(leaves.length)} ناتجًا ممكنًا">${svg}${outs}</svg>`;
}
const outcomesTable = (stages, heads) => { const L = cartesian(...stages); return `<table class="tb"><tr>${heads.map(h => `<th>${h}</th>`).join('')}</tr>${L.map(r => `<tr>${r.map(c => `<td>${c}</td>`).join('')}</tr>`).join('')}</table>`; };
/* أداةُ مبدأِ العدّ: غيِّرْ عددَ الخياراتِ في كلِّ مرحلةٍ وشاهدِ الشجرةَ وحاصلَ الضرب */
function countTool(el, names, init) {
  const k = init.slice(); const ITM = ['أ', 'ب', 'ج', 'د', 'هـ', 'و'];
  el.innerHTML = `<div class="q">غيِّرْ عددَ الخياراتِ في كلِّ مرحلةٍ بالزرَّين + و −، وراقبْ عددَ النواتجِ الكليِّ وحاصلَ الضرب.</div><div data-r="ctl"></div><div class="meta" data-r="res" aria-live="polite" style="font-size:1.05em;margin:6px 0"></div><div data-r="tr" style="overflow:auto"></div>`;
  const draw = () => { $('[data-r="ctl"]', el).innerHTML = names.map((nm, i) => `<div class="row" style="margin:3px 0"><b style="min-width:90px;display:inline-block">${nm}</b><button class="btn sm" data-i="${i}" data-d="-1" aria-label="أنقصْ عددَ ${nm}">−</button> <b style="min-width:24px;display:inline-block;text-align:center">${AR(k[i])}</b> <button class="btn sm" data-i="${i}" data-d="1" aria-label="زِدْ عددَ ${nm}">+</button></div>`).join('');
    $$('[data-d]', el).forEach(b => b.onclick = () => { const i = +b.dataset.i, v = k[i] + +b.dataset.d; if (v >= 1 && v <= 6) { k[i] = v; draw(); } });
    $('[data-r="res"]', el).innerHTML = `عددُ النواتجِ = ${k.map(AR).join(' × ')} = <b>${AR(prod(k))}</b>`;
    $('[data-r="tr"]', el).innerHTML = treeSVG(k.map((c, s) => ITM.slice(0, c).map(x => x + AR(s + 1)))); };
  draw();
}

/* ───────── مولّداتٌ: الحوادثُ والاحتمالات ───────── */
const isPrime = n => n > 1 && Array.from({ length: n - 1 }, (_, i) => i + 2).every(d => d === n || n % d);
G.pcards = () => { const n = pick([12, 15, 20, 24, 25, 30]), k = pick([3, 4, 5, 6]), m = rnd(4, n - 3);
  const EV = [[`عددٌ زوجيّ`, x => x % 2 === 0], [`من مضاعفاتِ العدد ${AR(k)}`, x => x % k === 0], [`عددٌ أوّليّ`, x => isPrime(x)], [`عددٌ أقلُّ من ${AR(m)}`, x => x < m], [`ليس من مضاعفاتِ العدد ${AR(k)}`, x => x % k !== 0]];
  const [nm, f] = pick(EV), fav = Array.from({ length: n }, (_, i) => i + 1).filter(f).length;
  return pq('', `رُقّمتْ ${AR(n)} بطاقةً بالأعداد ١ ، ٢ ، ... ، ${AR(n)}. سُحبتْ بطاقةٌ عشوائيًّا. أوجدْ ح(${nm}) في أبسطِ صورة.`, fav, n, { skill: 'pcards' }); };
G.pbag = () => { const c = [['حمراء', rnd(2, 9)], ['زرقاء', rnd(2, 9)], ['خضراء', rnd(1, 8)], ['صفراء', rnd(1, 6)]], t = c.reduce((a, x) => a + x[1], 0), i = rnd(0, 3), neg = Math.random() < .4;
  return pq('', `يحتوي كيسٌ على ${c.map(x => `${AR(x[1])} كراتٍ ${x[0]}`).join('، ')}. سُحبتْ كرةٌ عشوائيًّا. أوجدْ ح(${neg ? 'ليستْ ' : ''}${c[i][0]}) في أبسطِ صورة.`, neg ? t - c[i][1] : c[i][1], t, { skill: 'pbag' }); };
G.pcomp = () => { const p = pick([10, 15, 20, 25, 30, 35, 40, 45, 60, 65, 70, 80, 85]); return num('', `إذا كانَ احتمالُ سقوطِ الأمطارِ غدًا ${AR(p)}٪ ، فما احتمالُ عدمِ سقوطِها (بالنسبةِ المئويّة)؟`, 100 - p, { unit: '٪', skill: 'pcomp', sol: [`ح(ليس أ) = ١ − ح(أ) → ١٠٠٪ − ${AR(p)}٪ = ${AR(100 - p)}٪`] }); };
GN.pcards = 'احتمالُ حادثةٍ في بطاقاتٍ مرقّمة'; GN.pbag = 'احتمالُ سحبِ كرةٍ من كيس'; GN.pcomp = 'الحادثةُ المتمّمة';

/* ═════════ التهيئة (ص ٧٥) ═════════ */
units.t7r = { kind: 'test', title: 'التهيئة', idea: 'أراجعُ الضربَ وكتابةَ الكسورِ في أبسطِ صورةٍ قبلَ بدءِ الفصل.',
  ex: [['🧮 الاختبارُ السريع', 75, [
    num('١', 'أوجدْ ناتجَ الضرب: ٧ × ١٥', 7 * 15, { sol: ['٧ × ١٥ = ١٠٥'] }), num('٢', 'أوجدْ ناتجَ الضرب: ٦ × ٢٤', 6 * 24, { sol: ['٦ × ٢٤ = ١٤٤'] }),
    num('٣', 'أوجدْ ناتجَ الضرب: ٦ × ٥ × ٤ × ٣', 6 * 5 * 4 * 3, { sol: ['٦ × ٥ = ٣٠ ، ٣٠ × ٤ = ١٢٠ ، ١٢٠ × ٣ = ٣٦٠'] }), num('٤', 'أوجدْ ناتجَ الضرب: ٧ × ٦ × ٥', 7 * 6 * 5, { sol: ['٧ × ٦ = ٤٢ ، ٤٢ × ٥ = ٢١٠'] }),
    num('٥', 'أوجدْ ناتجَ الضرب: ٨ × ٧ × ٦', 8 * 7 * 6, { sol: ['٨ × ٧ = ٥٦ ، ٥٦ × ٦ = ٣٣٦'] }), num('٦', 'أوجدْ ناتجَ الضرب: ١٠ × ٩ × ٨ × ٧', 10 * 9 * 8 * 7, { sol: ['١٠ × ٩ = ٩٠ ، ٩٠ × ٨ = ٧٢٠ ، ٧٢٠ × ٧ = ٥٠٤٠'] }),
    num('٧', 'أعمال: يتقاضى سلمانُ ٥٠ ريالًا في الساعة. إذا عملَ ٥ ساعاتٍ يوميًّا، فكم يكونُ دخلُه في ٧ أيام؟', 50 * 5 * 7, { unit: 'ريال', sol: ['٥٠ × ٥ × ٧ = ٢٥٠ × ٧ = ١٧٥٠ ريالًا'] }),
    frq('٨', 'اكتبِ الكسرَ ٨/١٢ في أبسطِ صورة.', fs(8, 12), { sol: ['القاسمُ المشتركُ الأكبرُ ٤ ← ٨/١٢ = ٢/٣'] }), frq('٩', 'اكتبِ الكسرَ ٣/١٨ في أبسطِ صورة.', fs(3, 18), { sol: ['القاسمُ المشتركُ الأكبرُ ٣ ← ٣/١٨ = ١/٦'] }),
    frq('١٠', 'اكتبِ الكسرَ ٤/٩ في أبسطِ صورة.', fs(4, 9), { sol: ['٤ و٩ لا يشتركانِ في عاملٍ غيرِ ١ ، فالكسرُ في أبسطِ صورةٍ أصلًا.'] }), frq('١١', 'اكتبِ الكسرَ ٥/١٥ في أبسطِ صورة.', fs(5, 15), { sol: ['القاسمُ المشتركُ الأكبرُ ٥ ← ٥/١٥ = ١/٣'] }),
    frq('١٢', 'نوم: إذا كانَ معدّلُ نومِ الشابِّ اليافعِ ٨ ساعاتٍ يوميًّا، فما نسبةُ ما ينامُه من اليوم؟ (في أبسطِ صورة)', fs(8, 24), { sol: ['اليومُ ٢٤ ساعة ← ٨/٢٤ = ١/٣'] })]]], gens: [] };

/* ═════════ ٧-١ الحوادثُ والاحتمالات (ص ٧٦–٨٠) ═════════ */
const CELL = ['شوكولاتة', 'فانيليا', 'توت', 'عاديّة'];
const JOBS = [['فنّي', 6], ['محاسب', 4], ['سائق', 3], ['مهندس', 1]];
const MARB = [['زرقاء', 7], ['سوداء', 5], ['حمراء', 12], ['برتقالية', 6]];
const LET8 = ['م', 'ن', 'و', 'ب', 'ق', 'ر', 'س', 'ت'];
const SOX = [[5, 8, 1, 3], [1, 8, 4, 5], [2, 8, 1, 4]]; /* ح(أسود)=٥/٨ مقابل ١/٣ ، ... */
const survey = [['صفر', 6], ['١–٢', 15], ['٣ أو أكثر', 4]];
const PARTS = { m: 25, f: 15, ta: 10, mk: 16, jd: 14 };
const AGES26 = [1, 3, 5, 5, 6, 7, 8, 8, 10, 10, 10, 12, 12, 12, 12, 12, 15, 15, 15, 15, 16, 18, 20, 20, 25, 35];
const PCOL = ['#e85a4f', '#3a7ae0', '#2f8f4a', '#f0a020', '#8a4ad8', '#1aa3a3', '#c8407a', '#6a8a1a', '#8d6e63'];
/* تمثيلٌ بالقطاعاتِ الدائريّة: rows = [[التسمية، النسبة]] */
function pieSVG(rows, o = {}) {
  const tot = rows.reduce((s, r) => s + r[1], 0), cx = 100, cy = 100, R = 88; let a0 = -Math.PI / 2, g = '';
  rows.forEach(([nm, v], i) => {
    const a1 = a0 + v / tot * 2 * Math.PI, c = PCOL[i % PCOL.length];
    if (rows.length === 1 || v / tot > 0.9999) g += `<circle cx="${cx}" cy="${cy}" r="${R}" fill="${c}" stroke="#fff" stroke-width="2"/>`;
    else g += `<path d="M${cx} ${cy}L${(cx + R * Math.cos(a0)).toFixed(2)} ${(cy + R * Math.sin(a0)).toFixed(2)}A${R} ${R} 0 ${a1 - a0 > Math.PI ? 1 : 0} 1 ${(cx + R * Math.cos(a1)).toFixed(2)} ${(cy + R * Math.sin(a1)).toFixed(2)}Z" fill="${c}" stroke="#fff" stroke-width="2"/>`;
    const am = (a0 + a1) / 2; if (v / tot >= 0.06) g += `<text x="${(cx + R * 0.62 * Math.cos(am)).toFixed(1)}" y="${(cy + R * 0.62 * Math.sin(am) + 4).toFixed(1)}" text-anchor="middle" font-size="12" font-weight="800" fill="#fff" style="paint-order:stroke;stroke:#0006;stroke-width:2px">${AR(Math.round(v / tot * 1000) / 10).replace('.', '٫')}٪</text>`;
    a0 = a1;
  });
  return `<div class="chbox pie" style="text-align:center">${o.title ? `<b>${o.title}</b>` : ''}<svg class="chsvg" viewBox="0 0 200 200" style="max-width:230px;direction:ltr" role="img" aria-label="${o.title || 'تمثيلٌ بالقطاعات الدائرية'}">${g}</svg><div style="display:flex;flex-wrap:wrap;gap:4px 12px;justify-content:center;font-size:.85em">${rows.map(([nm, v], i) => `<span><i style="display:inline-block;width:11px;height:11px;border-radius:2px;background:${PCOL[i % PCOL.length]};margin-inline-end:4px"></i>${nm} (${AR(Math.round(v / tot * 1000) / 10).replace('.', '٫')}٪)</span>`).join('')}</div></div>`;
}
/* أداةٌ: احسبْ زاويةَ كلِّ قطاعٍ ثمّ يُرسمُ التمثيل. rows = [[التسمية، النسبةُ المئويّة]] */
function pieTool(el, rows, o = {}, done) {
  const ang = rows.map(r => Math.round(r[1] * 3.6));
  el.innerHTML = `<div class="q">احسبْ قياسَ زاويةِ كلِّ قطاع: النسبةُ ÷ ١٠٠ × ٣٦٠° (قرّبْ إلى أقربِ درجة) ثم اضغطْ «تحقّق».</div><table class="tb"><tr><th>الفئة</th><th>النسبةُ المئويّة</th><th>قياسُ الزاوية (°)</th></tr>${rows.map((r, i) => `<tr><td>${r[0]}</td><td>${AR(r[1]).replace('.', '٫')}٪</td><td><input class="ans pa" data-i="${i}" data-kp="num" inputmode="none" autocomplete="off" style="width:80px" placeholder="°"></td></tr>`).join('')}</table><div class="row"><button class="btn sm" data-a="chk">تحقّق ✓</button><span class="meta">مجموعُ الزوايا يساوي ٣٦٠°</span></div><div class="fb"></div><div class="pm"></div>`;
  $('[data-a="chk"]', el).onclick = () => {
    const bad = []; $$('.pa', el).forEach((inp, i) => { const v = parseNum(inp.value); const ok = !isNaN(v) && Math.abs(v - rows[i][1] * 3.6) <= 1.01; inp.style.outline = ok ? '2px solid #2e9d57' : '2px solid #d33'; if (!ok) bad.push(rows[i][0]); });
    if (bad.length) { $('.fb', el).innerHTML = '✗ راجعْ حسابَ: ' + bad.join('، '); done && done(false, 'راجعْ حسابَ زوايا: ' + bad.join('، ')); return; }
    $('.fb', el).innerHTML = `✓ الزوايا: ${ang.map(a => AR(a) + '°').join(' + ')} = ${AR(ang.reduce((s, x) => s + x, 0))}°. هذا هو التمثيلُ بالقطاعاتِ الدائريّة:`; $('.pm', el).innerHTML = pieSVG(rows, { title: o.title }); $('[data-a="chk"]', el).disabled = true; done && done(true);
  };
}
const pieTask = (tag, text, rows, o = {}) => ({ tag, text, ans: { type: 'task', show: 'زوايا القطاعات: ' + rows.map(r => `${r[0]} ← ${AR(Math.round(r[1] * 3.6))}°`).join('، '), run: (el, cb) => pieTool(el, rows, { title: o.gtitle }, cb) }, html: o.html, p: o.p, skill: 'pie', sol: o.sol || ['الزاويةُ = النسبةُ المئويّةُ × ٣٦٠°: ' + rows.map(r => `${r[0]}: ${AR(r[1]).replace('.', '٫')}٪ ← ${AR(Math.round(r[1] * 3.6))}°`).join('، ')], hints: ['حوّلِ النسبةَ المئويّةَ إلى كسرٍ عشريّ ثم اضربْها في ٣٦٠°.', 'تحقّقْ بأنّ مجموعَ الزوايا ٣٦٠°.'] });
const pct1 = (n, t) => Math.round(n / t * 1000) / 10;
const countsRows = (rows) => { const t = rows.reduce((s, r) => s + r[1], 0); return rows.map(r => [r[0], pct1(r[1], t)]); };
const medOf = a => { const s = sorted(a), n = s.length; return n % 2 ? s[(n - 1) / 2] : (s[n / 2 - 1] + s[n / 2]) / 2; };
function five(data) { const s = sorted(data), n = s.length, h = Math.floor(n / 2), lo = s.slice(0, h), hi = s.slice(n - h), q1 = medOf(lo), q3 = medOf(hi), iqr = q3 - q1, a = q1 - 1.5 * iqr, b = q3 + 1.5 * iqr, outs = s.filter(x => x < a - 1e-9 || x > b + 1e-9), inn = s.filter(x => x >= a - 1e-9 && x <= b + 1e-9); return { s, n, min: s[0], max: s[n - 1], q1, med: medOf(s), q3, iqr, lo: a, hi: b, outs, wl: inn[0], wh: inn[inn.length - 1], range: s[n - 1] - s[0] }; }
const dispQ = (tag, text, data, o = {}) => { const f = five(data); return fld(tag, text, [['المدى', f.range], ['الوسيط', f.med], ['الربيعُ الأدنى', f.q1], ['الربيعُ الأعلى', f.q3], ['المدى الربيعيّ', f.iqr]], { sol: [`الترتيب: ${L(f.s)}`, `المدى = ${fmt(f.max)} − ${fmt(f.min)} = ${fmt(f.range)}`, `الوسيط = ${fmt(f.med)} ، الربيعُ الأدنى = ${fmt(f.q1)} ، الربيعُ الأعلى = ${fmt(f.q3)}`, `المدى الربيعيّ = ${fmt(f.q3)} − ${fmt(f.q1)} = ${fmt(f.iqr)}`], hints: ['رتّبِ البياناتِ تصاعديًّا ثم قسّمْها إلى نصفين.', 'المدى الربيعيّ = الربيعُ الأعلى − الربيعُ الأدنى.'], skill: 'quart', ...o }); };
const outlQ = (tag, text, data, o = {}) => { const f = five(data); const mk = f.outs.length ? (a, b, c, d) => lst(a, b, c, d) : (a, b, c, d) => num(a, b, 0, d); return mk(tag, text, f.outs, { unordered: true, sol: [`الربيعان: ${fmt(f.q1)} و${fmt(f.q3)} ← المدى الربيعيّ ${fmt(f.iqr)} ← ١٫٥ × ${fmt(f.iqr)} = ${fmt(r2(1.5 * f.iqr))}`, `الحدُّ الأدنى = ${fmt(f.q1)} − ${fmt(r2(1.5 * f.iqr))} = ${fmt(r2(f.lo))} ، الحدُّ الأعلى = ${fmt(f.q3)} + ${fmt(r2(1.5 * f.iqr))} = ${fmt(r2(f.hi))}`, `القيمُ المتطرّفة: ${f.outs.length ? L(f.outs) : 'لا يوجد'}`], ...o }); };
const stemRows = (data, base = 10) => { const s = sorted(data), a = Math.floor(s[0] / base), b = Math.floor(s[s.length - 1] / base), R = []; for (let k = a; k <= b; k++) R.push([k, s.filter(v => Math.floor(v / base) === k).map(v => Math.round((v - k * base) * 10) / 10)]); return R; };
const lf = (arr, sep = ' ') => arr.map(AR).join(sep);
function stemHTML(data, o = {}) {
  const R = stemRows(data, o.base || 10);
  return `<div class="chbox"><table class="tb" style="direction:rtl;min-width:200px"><caption style="font-weight:800">${o.title || ''}</caption><tr><th style="width:56px">الساق</th><th style="text-align:right">الورقة</th></tr>${R.map(([k, a]) => `<tr><td style="font-weight:800;text-align:center;border-left:3px solid #223">${AR(k)}</td><td style="text-align:right;letter-spacing:.18em">${a.length ? lf(a) : '—'}</td></tr>`).join('')}</table><div class="meta">${o.key || 'مفتاح: ' + AR(R[0][0]) + ' | ' + AR(R[0][1][0] ?? 0) + ' = ' + AR(R[0][0] * (o.base || 10) + (R[0][1][0] ?? 0))}</div></div>`;
}
function stemDual(a, b, o = {}) {
  const all = [...a, ...b], lo = Math.floor(Math.min(...all) / 10), hi = Math.floor(Math.max(...all) / 10), row = (arr, k) => sorted(arr.filter(v => Math.floor(v / 10) === k)).map(v => v - k * 10);
  let t = ''; for (let k = lo; k <= hi; k++) { const A1 = row(a, k), B1 = row(b, k); t += `<tr><td style="text-align:right;letter-spacing:.18em">${A1.length ? lf(A1) : '—'}</td><td style="font-weight:800;text-align:center;border-inline:3px solid #223">${AR(k)}</td><td style="text-align:left;letter-spacing:.18em;direction:ltr">${B1.length ? lf(B1.slice().reverse()) : '—'}</td></tr>`; }
  return `<div class="chbox"><table class="tb" style="min-width:260px"><caption style="font-weight:800">${o.title || ''}</caption><tr><th style="text-align:right">${o.la || 'المجموعة (أ)'}</th><th>الساق</th><th style="text-align:left">${o.lb || 'المجموعة (ب)'}</th></tr>${t}</table><div class="meta">${o.key || ''}</div></div>`;
}
const parseLeaves = s => (String(s).replace(/[٠-٩]/g, d => '٠١٢٣٤٥٦٧٨٩'.indexOf(d)).match(/\d+(\.\d+)?/g) || []).map(Number);
function stemTool(el, data, o = {}, done) {
  const R = stemRows(data, o.base || 10);
  el.innerHTML = `<div class="q">اكتبْ أوراقَ كلِّ ساقٍ مرتّبةً تصاعديًّا ومفصولةً بمسافة (الساقُ = الخانةُ الأكبر، والورقةُ = الآحاد)، ثم اضغطْ «تحقّق».</div><table class="tb"><tr><th>الساق</th><th>الأوراق</th></tr>${R.map(([k], i) => `<tr><td style="font-weight:800;text-align:center">${AR(k)}</td><td><input class="ans sl" data-i="${i}" data-kp="list" inputmode="none" autocomplete="off" style="width:220px" placeholder="الأوراق"></td></tr>`).join('')}</table><div class="row"><button class="btn sm" data-a="chk">تحقّق ✓</button><span class="meta">اتركِ الخانةَ فارغةً إن لم تكنْ هناك أوراق.</span></div><div class="fb"></div><div class="pm"></div>`;
  $('[data-a="chk"]', el).onclick = () => {
    const bad = []; $$('.sl', el).forEach((inp, i) => { const got = parseLeaves(inp.value), want = R[i][1], ok = got.length === want.length && got.every((x, j) => Math.abs(x - want[j]) < 1e-9); inp.style.outline = ok ? '2px solid #2e9d57' : '2px solid #d33'; if (!ok) bad.push(AR(R[i][0])); });
    if (bad.length) { $('.fb', el).innerHTML = '✗ راجعِ الساقَ: ' + bad.join('، '); done && done(false, 'راجعِ أوراقَ الساق: ' + bad.join('، ')); return; }
    $('.fb', el).innerHTML = '✓ أحسنت! هذا هو التمثيلُ بالساقِ والورقة:'; $('.pm', el).innerHTML = stemHTML(data, o); done && done(true, 'أحسنت!');
  };
}
const stemTask = (tag, text, data, o = {}) => ({ tag, text, ans: { type: 'task', show: 'تمثيلٌ بالساقِ والورقةِ صحيح', run: (el, cb) => stemTool(el, data, o, cb) }, html: o.html, p: o.p, skill: 'stem', sol: o.sol || [`الترتيب: ${L(sorted(data))}`, stemHTML(data, o)], hints: ['ساقُ العددِ هي الخانةُ الأكبرُ (العشرات)، وورقتُه خانةُ الآحاد.', 'رتّبِ الأوراقَ تصاعديًّا في كلِّ سطرٍ، وأعطِ مفتاحًا للقراءة.'] });
/* تسطيح مجموعات التمارين التي تحوي قوائمَ متداخلة */
const flatEx = u => { u.ex.forEach(g => { g[2] = g[2].flat(); }); };

/* ═════════ أدواتٌ إضافيّة ═════════ */
const REP = ['التمثيلُ بالأعمدة', 'الصندوقُ وطرفاه', 'القطاعاتُ الدائريّة', 'المدرجُ التكراريّ', 'التمثيلُ بالخطوط', 'التمثيلُ بالنقاط', 'الساقُ والورقة', 'أشكالُ فِنّ'];
const repQ = (tag, text, idx, why, o = {}) => mcq(tag, text, REP, idx, { sol: [`الأنسب: <b>${REP[idx]}</b> — ${why}`], ...o });
/* عدد النواتج برسمٍ شجريّ: stages = [[تسميات المرحلة ١], [المرحلة ٢], ...] */
const treeQ = (tag, text, stages, o = {}) => { const n = prod(stages.map(s => s.length)), outs = cartesian(...stages); return num(tag, text, n, { sol: [`عددُ النواتج = ${stages.map(s => A(s.length)).join(' × ')} = ${A(n)}`, treeSVG(stages), ...(n <= 24 ? ['النواتج: ' + outs.map(x => x.join(' ')).join('، ')] : [])], hints: ['ارسمْ فرعًا لكلِّ خيارٍ في كلِّ مرحلة، ثم عُدَّ النواتجَ في نهايةِ الأفرع.'], skill: 'tree', ...o }); };
const fracs = (n, d) => { const g = gcd(n, d); return [n / g, d / g]; };
const fmul = (a, b, c, d) => { const [n, m] = fracs(a * c, b * d); return [n, m]; };
const frMul = (tag, text, a, b, c, d, o = {}) => { const [n, m] = fmul(a, b, c, d); return frq(tag, text, `${n}/${m}`, { simplest: true, sol: [`${A(a)}/${A(b)} × ${A(c)}/${A(d)} = ${A(a * c)}/${A(b * d)}${m !== b * d ? ` = ${A(n)}/${A(m)}` : ''}`], ...o }); };
const frSimp = (tag, text, a, b, o = {}) => { const [n, m] = fracs(a, b); return frq(tag, text, `${n}/${m}`, { simplest: true, sol: [`القاسمُ المشتركُ الأكبرُ = ${A(gcd(a, b))} ← ${A(a)}/${A(b)} = ${A(n)}/${A(m)}`], ...o }); };
const pctQ = (tag, text, p, v, o = {}) => num(tag, text, p * v / 100, { sol: [`${A(p)}٪ من ${A(v)} = ${D1(p / 100)} × ${A(v)} = ${D1(r2(p * v / 100))}`], ...o });
const dropsTab = (rows, h1, h2) => kvTab(h1, h2, rows);

/* ═════════ التهيئة (ص ٦٣) ═════════ */
units.t7r = { kind: 'test', title: 'التهيئة', idea: 'أراجعُ كتابةَ الكسورِ في أبسطِ صورةٍ وضربَ الكسورِ والنسبةَ المئويّةَ قبلَ بدءِ الفصل.',
  ex: [['📝 الاختبارُ السريع', 63, [
    frSimp('١', 'اكتبْ كلَّ كسرٍ اعتياديٍّ مما يأتي في أبسطِ صورة: ٤٨/٧٢', 48, 72, { p: 63 }), frSimp('٢', 'اكتبْ في أبسطِ صورة: ٣٥/٦٠', 35, 60, { p: 63 }), frSimp('٣', 'اكتبْ في أبسطِ صورة: ٢١/٩٩', 21, 99, { p: 63 }),
    frSimp('٤', 'رحلة: قادَ محمدٌ سيّارتَه لمدّةِ ٤ ساعاتٍ في رحلةٍ عائليّةٍ استغرقتْ ١٨ ساعة. اكتبْ هذا الجزءَ من الوقتِ على صورةِ كسرٍ اعتياديٍّ في أبسطِ صورة.', 4, 18, { p: 63 }),
    frMul('٥', 'أوجدْ ناتجَ الضربِ واكتبْه في أبسطِ صورة: ٨/٩ × ٣/٤', 8, 9, 3, 4, { p: 63 }), frMul('٦', 'أوجدْ ناتجَ الضربِ في أبسطِ صورة: ١/٢ × ٥/٦', 1, 2, 5, 6, { p: 63 }),
    frMul('٧', 'أوجدْ ناتجَ الضربِ في أبسطِ صورة: ٢/٧ × ٢/٤', 2, 7, 2, 4, { p: 63 }), frMul('٨', 'أوجدْ ناتجَ الضربِ في أبسطِ صورة: ٤/٦ × ٧/٨', 4, 6, 7, 8, { p: 63 }),
    pctQ('٩', 'حلَّ كلَّ مسألةٍ مما يأتي (الدرس ٤-٤): أوجدْ ٣٥٪ من ٩٠.', 35, 90, { p: 63 }), pctQ('١٠', 'أوجدْ ٤٢٪ من ٣٤٠.', 42, 340, { p: 63 }),
    pctQ('١١', 'ما قيمةُ ٦٠٪ من ٢٢٠؟', 60, 220, { p: 63 }), pctQ('١٢', 'ما قيمةُ ٥٪ من ٧٢؟', 5, 72, { p: 63 }),
    num('١٣', 'دراسةٌ مسحيّة: أجرتْ معلّمةٌ مسحًا شملَ ١٤٤ طالبةً من طالباتِ المدرسة، فوجدتْ أنّ حوالي ٣٤٪ منهنّ يفضّلنَ تناولَ السلطةِ في أثناءِ وجبةِ الغداء. فكم طالبةً تفضّلُ السلطة؟ (قرّبْ إلى أقربِ عددٍ صحيح؛ الدرس ٤-٤)', Math.round(0.34 * 144), { sol: [`٣٤٪ × ١٤٤ = ${D1(r2(0.34 * 144))} ≈ ${A(Math.round(0.34 * 144))} طالبةً`], p: 63 })]]], gens: [] };

/* ═════════ ٧-١ عدّ النواتج ═════════ */
const MENU = [['حساء', 'سلطة'], ['لحم', 'دجاج', 'سمك'], ['كعك', 'مثلجات']];
const menuAll = cartesian(...MENU);
units['7-1'] = { kind: 'lesson', title: 'عدّ النواتج', idea: 'أحسبُ عددَ النواتجِ باستعمالِ الرسمِ الشجريِّ أو مبدأِ العدِّ الأساسيّ.',
  vocab: [['الناتج', 'هو أيُّ واحدٍ من الخياراتِ الممكنةِ لتجربةٍ ما.'], ['الحادثة', 'ناتجٌ واحد أو مجموعةٌ من النواتج.'], ['فضاء العينة', 'القائمةُ المنظّمةُ للنواتجِ التي تساعدُ على إيجادِ العددِ الكلّيِّ لنواتجِ الحوادثِ الممكنة.'], ['الرسم الشجري', 'إحدى طرقِ إيجادِ فضاءِ العيّنة.'], ['مبدأ العد الأساسي', 'إذا كانَ عددُ النواتجِ الممكنةِ للحادثةِ أ هو س، وللحادثةِ ب هو ص، فإنّ عددَ النواتجِ الممكنةِ للحادثةِ أ متبوعةً بالحادثةِ ب هو: س × ص.'], ['الحادثة العشوائية', 'حادثةٌ فُرَصُ حدوثِ جميعِ نواتجِها متساوية.'], ['الاحتمال', 'احتمالُ الحادثةِ العشوائيّةِ يساوي نسبةَ عددِ نواتجِ الحادثةِ إلى العددِ الكلّيِّ للنواتج.']],
  readyText: 'مطعم: يمكنُ لروّادِ أحدِ المطاعمِ اختيارُ وجبةِ الطعامِ من القائمةِ المجاورة: المقبّلات (حساء، سلطة)، الطبقُ الرئيسيّ (لحم، دجاج، سمك)، الحلوى (كعك، مثلّجات).',
  readyMount: el => { el.innerHTML = T2(['المقبّلات', 'الطبقُ الرئيسيّ', 'الحلوى'], [['حساء', 'لحم', 'كعك'], ['سلطة', 'دجاج', 'مثلّجات'], ['', 'سمك', '']]); },
  ready: [fld('١', 'ما عددُ اختياراتِ المقبّلاتِ؟ الطبقِ الرئيسيّ؟ الحلوى؟', [['المقبّلات', 2], ['الطبقُ الرئيسيّ', 3], ['الحلوى', 2]], { sol: ['المقبّلات: حساء ، سلطة (٢) — الطبقُ الرئيسيّ: لحم ، دجاج ، سمك (٣) — الحلوى: كعك ، مثلّجات (٢)'], p: 64 }),
    modelQ('٢', 'ضعْ قائمةً بالوجباتِ المختلفةِ جميعِها التي يقدّمُها المطعم.', `الوجباتُ الـ ${A(menuAll.length)}: ` + menuAll.map(x => x.join('، ')).join(' | '), { p: 64 })],
  intro: [{ h: 'الناتجُ والحادثةُ وفضاءُ العيّنة', p: 64, html: '<p><b>الناتج</b>: هو أيُّ واحدٍ من الخياراتِ الممكنةِ لتجربةٍ ما، وهناك ١٢ ناتجًا عندَ اختيارِ وجبةِ الطعامِ المكوّنةِ من: المقبّلاتِ والطبقِ الرئيسيّ والحلوى. أمّا <b>الحادثة</b> فهي ناتجٌ واحدٌ أو مجموعةٌ من النواتج.</p><p>وتُسمّى القائمةُ المنظّمةُ للنواتجِ التي تساعدُ على إيجادِ العددِ الكلّيِّ لنواتجِ الحوادثِ الممكنةِ <b>بفضاءِ العيّنة</b>. واستعمالُ <b>الرسمِ الشجريّ</b> هو أحدُ طرقِ إيجادِ فضاءِ العيّنة.</p>' },
    { h: 'مبدأُ العدّ الأساسيّ', p: 65, html: '<p>ويمكنُ أيضًا إيجادُ العددِ الكلّيِّ للنواتجِ باستعمالِ الضرب، وتُسمّى هذه الطريقةُ <b>مبدأَ العدِّ الأساسيّ</b>.</p>' + KB('مبدأ العدّ الأساسيّ', 'إذا كانَ عددُ النواتجِ الممكنةِ للحادثةِ أ هو س، وللحادثةِ ب هو ص، فإنّ عددَ النواتجِ الممكنةِ للحادثةِ أ متبوعةً بالحادثةِ ب هو: س × ص.') },
    { h: 'الحادثةُ العشوائيّةُ والاحتمال', p: 65, html: '<p>يُطلقُ على الحادثةِ <b>حادثةً عشوائيّة</b> إذا كانتْ فُرَصُ حدوثِ جميعِ نواتجِها متساوية، وفي هذه الحالةِ <b>احتمالُ</b> الحادثةِ يساوي نسبةَ عددِ نواتجِ الحادثةِ إلى العددِ الكلّيِّ للنواتج.</p>' + KB('احتمالُ الحادثة', 'ح(حادثة) = عددُ النواتجِ المطلوبة ÷ العددُ الكلّيُّ للنواتج') },
    { h: '🔍 جرّبْ بنفسك: مبدأُ العدّ والرسمُ الشجريّ', tool: el => countTool(el, ['المقبّلات', 'الطبقُ الرئيسيّ', 'الحلوى'], [2, 3, 2]) }],
  examples: [
    W('مثال ١: استعمالُ الرسمِ الشجريّ (مطعم)', 'مطعم: استعملِ الرسمَ الشجريَّ لتحديدِ عددِ الوجباتِ الممكنةِ في المثالِ السابق.' + treeSVG(MENU), [S('الرسمُ الشجريّ', 'لكلِّ مقبّلٍ ثلاثةُ أطباقٍ رئيسيّة، ولكلِّ طبقٍ حلوَيان؛ وبذلك يوجدُ ١٢ وجبةَ طعامٍ مختلفةً في قائمةِ الطعام.'), S('النواتج', menuAll.map(x => x.join('، ')).join('<br>'))], { p: 64 }),
    cfu(treeQ('تحقّق من فهمك (أ)', 'استعملِ الرسمَ الشجريَّ لتحديدِ عددِ النواتجِ عندَ إلقاءِ قطعةٍ نقديّةٍ مرّتين.', [['كتابة', 'شعار'], ['كتابة', 'شعار']], { p: 64 }), 64),
    W('مثال ٢: استعمالُ مبدأِ العدّ الأساسيّ (المسجدُ الحرام)', 'المسجدُ الحرام: استعملِ المعلوماتِ التي على يمينِ الصفحةِ لتحديدِ عددِ الطرقِ المختلفةِ لدخولِ ثلاثةِ أشخاصٍ إلى المسجدِ الحرام. هناك ١٥٥ بابًا لدخولِ المسجدِ الحرام.', [S('مبدأ العدّ', `عددُ الطرقِ = ${A(155)} × ${A(155)} × ${A(155)} = ${A(155 ** 3)}. يوجدُ ${A(155 ** 3)} طريقةً لدخولِ ثلاثةِ أشخاصٍ إلى المسجدِ الحرام.`)], { p: 65 }),
    cfu(cq('تحقّق من فهمك (ب): غذاء', 'يقدّمُ أحدُ المطاعمِ ٣ أصنافٍ من الطعامِ بخمسةِ أنواعٍ من التوابل، وهذه الأصنافُ قد تكونُ باللحمِ أو بدونه. فما عددُ خياراتِ الطعامِ الممكنة؟', [3, 5, 2], { p: 65 }), 65),
    W('مثال ٣: إيجادُ الاحتمال (صفوف)', 'صفوف: يتكوّنُ جدولُ يومِ الإثنينِ للصفِّ الثاني المتوسّطِ من موادّ: الرياضيّات، والعلوم، والدراساتِ الاجتماعيّة، والدراساتِ الإسلاميّة، والتربيةِ البدنيّة، ولغتي، واللغةِ الإنجليزيّة. فما احتمالُ أن تكونَ الحصصُ الثلاثُ الأولى هي الرياضيّات، والتربيةُ البدنيّة، والدراساتُ الاجتماعيّة بالترتيب؟', [S('عددُ النواتج', `${A(7)} × ${A(6)} × ${A(5)} = ${A(210)} ناتجًا ممكنًا، وفرصةٌ واحدةٌ لأن تكونَ الحصصُ الثلاثُ الأولى هي الرياضيّات والتربيةُ البدنيّةُ والدراساتُ الاجتماعيّةُ بالترتيب.`), S('الاحتمال', `ح(الرياضيّات، التربيةُ البدنيّة، الدراساتُ الاجتماعيّة) = ${A(1)}/${A(210)} ≈ ${D1(0.005)} أو النسبةُ المئويّةُ ${D1(0.5)}٪.`)], { p: 65 }),
    cfu(pq('تحقّق من فهمك (جـ): مكعّبا أرقام', 'ما احتمالُ أن يكونَ مجموعُ العددينِ الظاهرينِ هو ١٢ عندَ رميِ مكعّبَي الأرقام؟', cartesian([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]).filter(x => x[0] + x[1] === 12).length, 36, { p: 65, sol: ['عددُ النواتجِ الكلّيّ = ٦ × ٦ = ٣٦ ، والمجموعُ ١٢ يحدثُ بطريقةٍ واحدةٍ فقط (٦ ، ٦) ← ح = ١/٣٦'] }), 65)],
  ex: [['✍️ تأكّد', 66, [
    treeQ('١', 'استعملِ الرسمَ الشجريَّ لتحديدِ جميعِ النواتجِ الممكنةِ عندَ رميِ مكعّبِ أرقامٍ (١–٦) مرّتين.', [[1, 2, 3, 4, 5, 6].map(A), [1, 2, 3, 4, 5, 6].map(A)], { p: 66 }),
    num('٢', 'تقنية: يستعملُ موظّفو إحدى الشركاتِ رمزًا للدخولِ إلى شبكةِ المعلوماتِ الخاصّةِ بالشركة، فإذا كانَ الرمزُ يتكوّنُ من حرفينِ هجائيَّين يليهما أربعةُ أرقام، فما عددُ الرموزِ الممكنةِ للموظّفين؟ (نفترضُ ٢٨ حرفًا هجائيًّا والأرقامَ ٠–٩ مع جوازِ التكرار)', 28 * 28 * 10 ** 4, { sol: [`${A(28)} × ${A(28)} × ${A(10)} × ${A(10)} × ${A(10)} × ${A(10)} = ${A(28 * 28 * 10 ** 4)}`], p: 66 }),
    pq('٣', 'ألعاب: سُحبتْ كرةٌ من صندوقٍ يحوي كراتٍ مرقّمةً (٠–٩)، وسُجّلَ الرقم، ثم أُعيدتِ الكرةُ إلى الصندوق، فإذا سُحبتْ هذه الكرةُ أربعَ مرّات، فما احتمالُ تسجيلِ الرقمِ ١١١١؟', 1, 10 ** 4, { sol: [`عددُ النواتجِ = ${A(10)} × ${A(10)} × ${A(10)} × ${A(10)} = ${A(10 ** 4)} ، وناتجٌ واحدٌ مطلوب ← ح = ١/١٠٠٠٠`], p: 66 })]],
  ['✍️ تدرّبْ وحلَّ المسائل', 66, [
    treeQ('٤', 'حدّدْ جميعَ النواتجِ الممكنةِ باستعمالِ الرسمِ الشجريّ: إلقاءُ قطعةٍ نقديّةٍ من الفئاتِ الآتية: ريال، ½ ريال، ¼ ريال.', [['ك', 'ش'], ['ك', 'ش'], ['ك', 'ش']], { p: 66 }),
    treeQ('٥', 'رميُ مكعّبِ الأرقامِ وقطعةٍ نقود.', [[1, 2, 3, 4, 5, 6].map(A), ['كتابة', 'شعار']], { p: 66 }),
    treeQ('٦', 'سحبُ كرةٍ بيضاءَ أو حمراءَ من الأحجامِ: صغيرة، متوسّطة، كبيرة، وكبيرة جدًّا.', [['صغيرة', 'متوسّطة', 'كبيرة', 'كبيرة جدًّا'], ['بيضاء', 'حمراء']], { p: 66 }),
    treeQ('٧', 'مبيعاتُ محلٍّ لعصائرِ البرتقالِ والتفّاحِ والفراولة، بحجمين: صغيرٍ وكبير.', [['برتقال', 'تفّاح', 'فراولة'], ['صغير', 'كبير']], { p: 66 }),
    cq('٨', 'استعملْ مبدأَ العدِّ لإيجادِ عددِ النواتجِ الممكنةِ: اختيارُ أحدِ أيّامِ الأسبوعِ عشوائيًّا ورميُ حجرِ نرد.', [7, 6], { p: 66 }),
    cq('٩', 'رميُ مكعّبِ أرقامٍ ٣ مرّات.', [6, 6, 6], { p: 66 }), cq('١٠', 'حلُّ خمسةِ أسئلةٍ من نوعِ الصوابِ والخطأِ في الاختبارِ التاريخ.', [2, 2, 2, 2, 2], { p: 66 }),
    cq('١١', 'حلُّ خمسةِ أسئلةٍ من نوعِ الاختيارِ من متعدّدٍ ذي أربعةِ خيارات.', [4, 4, 4, 4, 4], { p: 66 }),
    cq('١٢', 'حلوى: يصنعُ محلُّ حلوى خمسةَ أحجامٍ للكعك، وبأربعِ نكهات، وأربعةِ أنواعٍ من الكريمةِ المغطّاة. فكم أنواعَ الكعكِ التي تُصنعُ في المحل؟', [5, 4, 4], { p: 66 }),
    num('١٣', 'سيّارات: تتكوّنُ لوحةُ أرقامِ السيّاراتِ في المملكةِ العربيّةِ السعوديّةِ من ثلاثةِ أحرفٍ وأربعةِ أرقام. فكم لوحةَ أرقامٍ يمكنُ إصدارُها؟ (نفترضُ ٢٨ حرفًا والأرقامَ ٠–٩ مع جوازِ التكرار — إثراء: في الواقعِ تُستعملُ ١٧ حرفًا فقط)', 28 ** 3 * 10 ** 4, { sol: [`${A(28)} × ${A(28)} × ${A(28)} × ${A(10)}⁴ = ${A(28 ** 3 * 10 ** 4)}`], p: 66 }),
    (() => { const H = ['وردةٌ حمراء', 'زنبقةٌ صفراء'], N = ['قرنفلةٌ صفراء', 'زنبقةٌ حمراء', 'جاردينيا بيضاء', 'أقحوانٌ بنفسجيّ'], col = s => s.includes('حمراء') ? 'ح' : s.includes('صفراء') ? 'ص' : s.includes('بيضاء') ? 'ب' : 'ن', fav = cartesian(H, N).filter(x => col(x[0]) === col(x[1])).length; return pq('١٤', 'ورداتٌ: تريدُ كلٌّ من هديل ونجلاء إهداءَ وردةٍ واحدةٍ لوالدتهما. فإذا كانتْ هديلُ تفضّلُ الورودَ الحمراءَ والزنابقَ الصفراء، في حين تفضّلُ أختُها نجلاءُ القرنفلَ الأصفرَ والزنبقَ الأحمرَ والجاردينيا البيضاءَ والأقحوانَ البنفسجيّ؛ فما احتمالُ أن تختارَ الاثنتانِ وردتينِ من اللونِ نفسِه؟', fav, 8, { sol: [`خياراتُ هديل ٢ وخياراتُ نجلاء ٤ ← ${A(8)} نواتج.`, `من اللونِ نفسِه: (وردةٌ حمراء، زنبقةٌ حمراء) و(زنبقةٌ صفراء، قرنفلةٌ صفراء) ← ${A(fav)} ناتجانِ ← ح = ${A(fav)}/${A(8)} = ١/٤`], p: 66 }); })()]],
  ['✍️ تدرّبْ وحلَّ المسائل (تابع)', 67, [
    pq('١٥', 'أرقامُ هاتف: تدلُّ الأرقامُ الثلاثةُ الأولى من أرقامِ الهاتفِ في إحدى الدولِ على المدينةِ التي يعيشُ فيها المُستخدِم، أمّا الأرقامُ الأربعةُ الباقيةُ فهي عشوائيّة. فما احتمالُ أن تمثّلَ الأرقامُ الأربعةُ الأخيرةُ العامَ الهجريَّ الحالي؟', 1, 10 ** 4, { sol: ['الأرقامُ الأربعةُ عشوائيّةٌ: عددُ النواتجِ = ١٠ × ١٠ × ١٠ × ١٠ = ١٠٠٠٠ ، وناتجٌ واحدٌ مطلوب ← ح = ١/١٠٠٠٠'], p: 67 }),
    num('١٦', 'إلكترونيّات: استعملِ الجدولَ المجاورَ الخاصَّ بجهازِ تخزينٍ إلكترونيّ. ما عددُ اختياراتِ هذا النوعِ من الأجهزةِ اعتمادًا على السعةِ التخزينيّةِ واللون؟', 4 * 8, { html: T2(['السعةُ التخزينيّة', 'اللون'], [['٢٥٦ ميجابايت', 'أزرق ، بنفسجيّ'], ['٥١٢ ميجابايت', 'أحمر ، زهريّ'], ['١ جيجابايت', 'أخضر ، فضّيّ'], ['٢٫٥ جيجابايت', 'أبيض ، أسود']]), sol: [`${A(4)} سعاتٍ × ${A(8)} ألوانٍ = ${A(32)}`], p: 67 }),
    num('١٧', 'إذا أضفنا نوعًا آخرَ من أنواعِ الأجهزةِ الإلكترونيّة (له السعاتُ والألوانُ نفسُها)، فكم يصبحُ عددُ الاختياراتِ المتوفّرة؟', 2 * 4 * 8, { sol: [`${A(2)} × ${A(4)} × ${A(8)} = ${A(64)}`], p: 67 }),
    (() => { const B1 = ['أخضر', 'أزرق', 'أحمر', 'أصفر'], B2 = ['أحمر', 'بنفسجيّ', 'أزرق'], all = cartesian(B1, B2), html = crop(67, [105, 470, 355, 600], 'الكيسان في الكتاب (ص ٦٧)', 300) + '<div class="meta">الكيسُ الأوّل: أخضر ، أزرق ، أحمر ، أصفر. الكيسُ الثاني: أحمر ، بنفسجيّ ، أزرق.</div>';
      return [pq('١٨', 'إذا سُحبتْ كرةٌ واحدةٌ من كلٍّ من الكيسينِ المجاورين، فاستعملِ الرسمَ الشجريَّ للإجابةِ عن السؤالينِ ١٨ ، ١٩: ما احتمالُ أن تكونَ إحدى الكراتِ على الأقلِّ زرقاء؟', all.filter(x => x.includes('أزرق')).length, all.length, { html, sol: [treeSVG([B1, B2]), `النواتجُ ${A(all.length)} ، وفيها كرةٌ زرقاءُ على الأقلّ: ${A(all.filter(x => x.includes('أزرق')).length)} ← ح = ٦/١٢ = ١/٢`], p: 67 }),
        pq('١٩', 'ما احتمالُ أن تكونَ إحدى الكراتِ على الأقلِّ صفراء؟', all.filter(x => x.includes('أصفر')).length, all.length, { html, sol: [`الكرةُ الصفراءُ في الكيسِ الأوّلِ فقط: ${A(all.filter(x => x.includes('أصفر')).length)} نواتجَ من ${A(all.length)} ← ح = ٣/١٢ = ١/٤`], p: 67 })]; })(),
    (() => { const ALL = cartesian(['لحم', 'دجاج'], ['أبيض', 'أصفر'], ['تفّاحة', 'برتقالة', 'موزة'], ['عصير', 'ماء', 'لبن']), ht = 'يقدّمُ أحدُ المطاعمِ وجباتِ غداءٍ لطلابِ الصفِّ الثاني المتوسّط، تتكوّنُ كلُّ وجبةٍ من لحمٍ أو دجاج، وأرزٍ أبيضَ أو أصفر، وتفّاحةٍ أو برتقالةٍ أو موزة، وعلبةِ عصيرٍ أو ماءٍ أو لبن.'; return [
      num('٢٠', 'غداء: ' + ht + ' ما عددُ الاختياراتِ المختلفةِ لوجبةِ الغداء؟', ALL.length, { sol: [`${A(2)} × ${A(2)} × ${A(3)} × ${A(3)} = ${A(ALL.length)}`], p: 67 }),
      num('٢١', 'ما عددُ الاختياراتِ التي تحتوي على تفّاحة؟', ALL.filter(x => x[2] === 'تفّاحة').length, { sol: [`${A(2)} × ${A(2)} × ${A(1)} × ${A(3)} = ${A(ALL.filter(x => x[2] === 'تفّاحة').length)}`], p: 67 }),
      pq('٢٢', 'إذا تمَّ اختيارُ وجبةِ غداءٍ عشوائيًّا، فما احتمالُ أن تحتويَ هذه الوجبةُ على موزة؟', ALL.filter(x => x[2] === 'موزة').length, ALL.length, { p: 67 }),
      pq('٢٣', 'ما احتمالُ أن يحصلَ الطالبُ على وجبةِ غداءٍ تحتوي على أرزٍ أبيضَ ولبن؟', ALL.filter(x => x[1] === 'أبيض' && x[3] === 'لبن').length, ALL.length, { p: 67 })]; })(),
    modelQ('٢٤', 'مسألةٌ مفتوحة: أعطِ مثالًا لموقفٍ له ١٥ ناتجًا ممكنًا.', 'مثلًا: اختيارُ قميصٍ من ٣ ألوانٍ وبنطالٍ من ٥ أنواع: ٣ × ٥ = ١٥ ناتجًا؛ أو رميُ حجرِ نردٍ ثم اختيارُ بطاقةٍ من ٥ بطاقات…', { tag: 'مسألة مفتوحة', p: 67 }),
    num('٢٥', 'الحسُّ العدديّ: يقدّمُ مطعمٌ ثلاثةَ أحجامٍ من الفطائر: صغيرة ومتوسّطة وكبيرة، ويستعملُ لذلك نوعينِ من الجبنِ وأربعةَ أنواعٍ من الخلطة. إذا أضيفَ إلى القائمةِ الحجمُ الكبيرُ جدًّا، فبكم يزيدُ عددُ أنواعِ الفطائر؟', 4 * 2 * 4 - 3 * 2 * 4, { sol: [`قبلَ الإضافة: ${A(3)} × ${A(2)} × ${A(4)} = ${A(24)} ، وبعدَها: ${A(4)} × ${A(2)} × ${A(4)} = ${A(32)} ← الزيادةُ ${A(8)}`], p: 67 }),
    modelQ('٢٦', 'تحدٍّ: اكتبِ الصيغةَ الجبريّةَ لإيجادِ عددِ نواتجِ رميِ مكعّبِ الأرقامِ س مرّة.', 'عددُ النواتجِ = ٦ × ٦ × … × ٦ (س مرّة) = ٦^س. مثلًا: س = ٢ ← ٣٦ ، س = ٣ ← ٢١٦.', { tag: 'تحدٍّ', p: 67 }),
    modelQ('٢٧', 'اكتبْ: اذكرْ مزيّةً واحدةً لتفضيلِ استعمالِ الرسمِ الشجريِّ على مبدأِ العدِّ الأساسيّ.', 'الرسمُ الشجريُّ يُظهرُ جميعَ النواتجِ وليس عددَها فقط، فيمكنُ منه تحديدُ الحوادثِ المطلوبةِ وعدُّها بسهولة.', { tag: 'اكتبْ', p: 67 })]],
  ['🎯 تدريبٌ على الاختبار', 68, [
    ch('٢٨', 'يقدّمُ مطعمُ فطائرَ متنوّعة، بحيثُ يختارُ الزبائنُ ما يفضّلونَ من بينِ نوعينِ من الخبزِ وثلاثةِ أنواعٍ من اللحوم. أيُّ الجداولِ الآتيةِ يمكنُ أن يمثّلَ جميعَ الفطائرِ المختلفةِ التي يقدّمُها المطعم؟', ['الجدولُ (أ): ٤ صفوف', 'الجدولُ (ب): ٩ صفوف', 'الجدولُ (جـ): ٦ صفوف', 'الجدولُ (د): ٣ صفوف'], 2, { html: crop(68, [315, 215, 905, 625], 'الجداولُ الأربعةُ في الكتاب (ص ٦٨)', 560), sol: [`${A(2)} × ${A(3)} = ${A(6)} فطائرَ مختلفة ← الجدولُ ذو ٦ صفوفٍ (جـ): أبيض/بُرّ × عجل/غنم/دجاج.`], p: 68 })]],
  ['🔁 مراجعةٌ تراكميّة', 68, [
    repQ('٢٩', 'حدّدِ التمثيلَ الأنسبَ لكلِّ موقفٍ (الدرس ٦-٨): بيانُ نسبةِ الآيس كريمِ المبيعةِ من كلِّ نكهةٍ إلى مجملِ المبيعات.', 2, 'مقارنةُ جزءٍ من البياناتِ بالنسبةِ إلى المجموع.', { p: 68 }),
    repQ('٣٠', 'بيانُ أعدادِ الأشخاصِ الذينَ يحضرونَ الندواتِ الثقافيّةَ وفقًا لأعمارِهم ضمنَ فئاتٍ متساويةٍ لأعمارِهم.', 3, 'بياناتٌ موزّعةٌ في فئاتٍ متساوية.', { p: 68 }),
    stemTask('٣١', 'إحصاء: مثّلْ بالساقِ والورقةِ مجموعةَ البياناتِ: {١٢ ، ١٥ ، ١٨ ، ٢١ ، ١٤ ، ٣٧ ، ٢٧ ، ٩} (الدرس ٦-٧)', [12, 15, 18, 21, 14, 37, 27, 9], { title: 'تمثيلٌ بالساقِ والورقة', key: 'المفتاح: ٢|١ = ٢١', p: 68 })]],
  ['🧩 الاستعدادُ للدرسِ اللاحق', 68, [
    frMul('٣٢', 'مهارةٌ سابقة: أوجدْ ناتجَ الضربِ في كلٍّ مما يأتي: ٣/٨ × ٤/٥', 3, 8, 4, 5, { p: 68 }), frMul('٣٣', '٧/١٢ × ٣/١٤', 7, 12, 3, 14, { p: 68 }), frMul('٣٤', '٥/٦ × ٣/١٠', 5, 6, 3, 10, { p: 68 }), frMul('٣٥', '٩/١٠ × ٢/٣', 9, 10, 2, 3, { p: 68 })]]],
  gens: ['count', 'pdie'] };
Object.assign(G, {
  count: () => { const k = rnd(2, 4), f = Array.from({ length: k }, () => rnd(2, 6)); return cq('', `يتكوّنُ طلبٌ من ${k === 2 ? 'مرحلتين' : k === 3 ? 'ثلاثِ مراحل' : 'أربعِ مراحل'} فيها ${f.map(A).join(' و')} خياراتٍ على الترتيب. ما عددُ الطلباتِ المختلفةِ الممكنة؟`, f, { skill: 'count' }); },
  pdie: () => { const t = rnd(2, 12), fav = cartesian([1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6]).filter(x => x[0] + x[1] === t).length; return pq('', `رُمي مكعّبا أرقام. ما احتمالُ أن يكونَ مجموعُ العددينِ الظاهرينِ ${A(t)}؟ (في أبسطِ صورة)`, fav, 36, { skill: 'pdie' }); }
});
Object.assign(GN, { count: 'مبدأُ العدّ الأساسيّ', pdie: 'احتمالُ مجموعِ مكعّبَي أرقام' });
units['7-1'].ex.forEach(g => { g[2] = g[2].flat(); });

/* ═════════ ٧-٢ احتمال الحوادث المركبة ═════════ */
const frAns = (tag, text, n, d, o = {}) => frq(tag, text, `${fracs(n, d).join('/')}`, { simplest: true, ...o });
const mulTxt = (a, b, c, d) => { const [n, m] = fmul(a, b, c, d); return `${A(a)}/${A(b)} × ${A(c)}/${A(d)} = ${A(a * c)}/${A(b * d)}${m !== b * d ? ` = ${A(n)}/${A(m)}` : ''}`; };
const dec = (tag, text, p, q, o = {}) => num(tag, text, r2(p * q), { sol: [`${D1(p)} × ${D1(q)} = ${D1(r2(p * q))}`], ...o });
const dep = (tag, text, a, b, c, d, o = {}) => frMul(tag, text, a, b, c, d, { sol: [mulTxt(a, b, c, d)], ...o });
const DIE = [1, 2, 3, 4, 5, 6];
const BAG8 = ['حمراء', 'حمراء', 'صفراء', 'صفراء', 'خضراء', 'خضراء', 'زرقاء', 'بنفسجيّة'];
const bagFig = crop(72, [135, 85, 275, 235], 'كيسُ الكراتِ في الكتاب (ص ٧٢)', 170);
const dieBag = (tag, text, fd, fb, o = {}) => { const all = cartesian(DIE, BAG8), f = all.filter(x => fd(x[0]) && fb(x[1])).length; return pq(tag, 'رميُ حجرِ النردِ وسحبُ كرةٍ من الكيس (٢ حمراء، ٢ صفراء، ٢ خضراء، ١ زرقاء، ١ بنفسجيّة): ' + text, f, all.length, { html: bagFig, sol: [`ح(الأوّل) × ح(الثاني) ← عددُ النواتجِ المطلوبةِ ${A(f)} من ${A(all.length)}`], p: 72, ...o }); };
units['7-2'] = { kind: 'lesson', title: 'احتمال الحوادث المركبة', idea: 'أجدُ احتمالَ حادثتينِ مستقلّتينِ وحادثتينِ غيرِ مستقلّتين.',
  vocab: [['الحادثتان المستقلتان', 'حادثتان لا تؤثّرُ نتيجةُ إحداهما في نتيجةِ الأخرى.'], ['الحادثتان غير المستقلتين', 'حادثتان تؤثّرُ نتيجةُ إحداهما في نتيجةِ الأخرى.'], ['الحادثة المركبة', 'حادثةٌ مكوّنةٌ من حادثتينِ بسيطتينِ أو أكثر.']],
  readyText: 'أزياء: في خزانةِ ملابسِ زيدٍ ستُّ قطعٍ: ثوب، غترة، عقال، لباسٌ رياضيّ، حذاء، قميص؛ وثلاثةُ أزواجٍ من الجواربِ بألوانٍ مختلفة: أزرق، أبيض، رماديّ. يختارُ زيدٌ قطعةً من ملابسِه وزوجَ جواربَ عشوائيًّا.',
  ready: [frAns('١', 'ما احتمالُ أن يختارَ زيدٌ الثوب؟', 1, 6, { p: 69 }), frAns('٢', 'ما احتمالُ أن يختارَ الجواربَ الزرقاء؟', 1, 3, { p: 69 }),
    frMul('٣', 'ما حاصلُ ضربِ الاحتمالينِ في ١ و ٢؟', 1, 6, 1, 3, { p: 69 }),
    num('٤', 'ارسمْ شجرةً لجميعِ النواتج: كم ناتجًا ممكنًا لاختيارِ قطعةٍ وزوجِ جوارب؟ وما احتمالُ اختيارِ الثوبِ والجواربِ الزرقاء معًا؟ (اكتبْ عددَ النواتج)', 18, { sol: ['٦ × ٣ = ١٨ ناتجًا، وناتجٌ واحدٌ مطلوب ← ١/١٨ وهو يساوي ناتجَ ضربِ الاحتمالين ١/٦ × ١/٣.'], p: 69 })],
  intro: [{ h: 'الحوادثُ المستقلّة', p: 69, html: '<p>إذا لم تؤثّرْ نتيجةُ حادثةٍ في نتيجةِ حادثةٍ أخرى فإنّ الحادثتينِ <b>مستقلّتان</b>.</p>' + KB('احتمالُ حادثتينِ مستقلّتين', 'ح(أ و ب) = ح(أ) × ح(ب)') },
    { h: 'الحوادثُ غيرُ المستقلّة', p: 70, html: '<p>إذا أثّرتْ نتيجةُ حادثةٍ في نتيجةِ حادثةٍ أخرى فإنّ الحادثتينِ <b>غيرُ مستقلّتين</b>، مثلُ سحبِ بطاقتينِ دونَ إرجاعِ الأولى.</p>' + KB('احتمالُ حادثتينِ غيرِ مستقلّتين', 'ح(أ و ب) = ح(أ) × ح(ب بعدَ أ)') },
    { h: '🔍 جرّبْ بنفسك: دوّارٌ ونردٌ', tool: el => probTool(el, [['ظهورُ الكتابةِ والعددِ ٣ عندَ رميِ قطعةٍ ومكعّب', 1, 12], ['ظهورُ الشعارِ وعددٍ فرديّ', 3, 12], ['سحبُ حرفِ علّةٍ ثم الوقوفُ على حرفِ علّةٍ (مثال ١)', 2, 21], ['ظهورُ ٦ على المكعّبِ الأوّلِ و٦ على الثاني', 1, 36]]) }],
  examples: [
    W('مثال ١: حادثتان مستقلّتان (بطاقاتٌ ودوّار)', 'بطاقاتٌ ودوّار: في صندوقٍ ٧ بطاقاتٍ عليها الحروف: ب ، و ، ج ، ع ، أ ، ص ، س ، وقرصٌ دوّارٌ مقسّمٌ إلى ٦ قطاعاتٍ متطابقة عليها الحروف: ب ، ج ، و ، س ، ص ، أ. إذا سُحبتْ بطاقةٌ واحدةٌ عشوائيًّا ثم أُدير القرصُ الدوّار، فما احتمالُ أن تكونَ البطاقةُ المسحوبةُ والحرفُ الذي يشيرُ إليه المؤشّرُ حرفَ علّة؟', [S('الحادثتان مستقلّتان', 'سحبُ البطاقةِ لا يؤثّرُ في نتيجةِ الدوّار.'), S('احتمالُ الحرفِ علّة', `ح(بطاقة) = ${A(2)}/${A(7)} (و ، أ) ، ح(دوّار) = ${A(2)}/${A(6)} = ${A(1)}/${A(3)} (و ، أ)`), S('الضرب', `ح(حرف علّة ثم حرف علّة) = ${A(2)}/${A(7)} × ${A(1)}/${A(3)} = ${A(2)}/${A(21)}`)], { p: 69 }),
    cfu(frMul('تحقّق من فهمك (أ)', 'ما احتمالُ أن تكونَ البطاقةُ المسحوبةُ والحرفُ الذي يشيرُ إليه المؤشّرُ كلاهما الحرفَ «أ»؟', 1, 7, 1, 6, { p: 69 }), 69),
    cfu(frMul('تحقّق من فهمك (ب)', 'ما احتمالُ أن تكونَ البطاقةُ المسحوبةُ والحرفُ الذي يشيرُ إليه المؤشّرُ الحرفَ نفسَه؟ (الحروفُ المشتركةُ ٦ من ٧: ٦ نواتجَ مطلوبةً من ٤٢)', 6, 7, 1, 6, { sol: ['لكلِّ حرفٍ مشتركٍ احتمالُ ١/٧ × ١/٦ = ١/٤٢ ، والحروفُ المشتركةُ ٦ ← ٦/٤٢ = ١/٧'], p: 69 }), 69),
    W('مثال ٢: اختبارٌ (دوّارٌ ومكعّبُ أرقام)', 'دوّارٌ من ٥ ألوانٍ متطابقةِ القطاعاتِ ومكعّبُ أرقامٍ (١–٦). ما احتمالُ أن يقفَ المؤشّرُ على اللونِ الأزرق ويظهرَ العددُ ٣ أو ٤ على المكعّب؟ (أ ٣/١١ ، ب ١/٤ ، جـ ١/١٥ ، د ١/٣٠)', [S('الحلّ', `ح(أزرق) = ${A(1)}/${A(5)} ، ح(٣ أو ٤) = ${A(2)}/${A(6)} = ${A(1)}/${A(3)} ← ${A(1)}/${A(5)} × ${A(1)}/${A(3)} = ${A(1)}/${A(15)} ← الإجابةُ جـ`)], { p: 70 }),
    cfu(ch('تحقّق من فهمك (جـ)', 'رُمي مكعّبا أرقامٍ. ما احتمالُ أن يظهرَ العددُ ٢ أو ٤ على الأوّل والعددُ ٥ على الثاني؟', ['١/٣', '١/٢', '١/١٢', '١/١٨'], 3, { sol: [`${A(2)}/${A(6)} × ${A(1)}/${A(6)} = ${A(2)}/${A(36)} = ${A(1)}/${A(18)} ← د`], p: 70 }), 70),
    W('مثال ٣: حادثتان غيرُ مستقلّتين (فواكه)', 'فواكه: في سلّةٍ ٤ برتقالات و ٧ موزات و ٥ تفّاحات. إذا أخذتْ سارةُ فاكهتينِ عشوائيًّا الواحدةَ تلوَ الأخرى دونَ إرجاعِ الأولى، فما احتمالُ أن تكونَ كلتاهما تفّاحة؟', [S('عددُ الفواكه', `${A(4)} + ${A(7)} + ${A(5)} = ${A(16)}`), S('الضرب', `ح(تفّاحة ثم تفّاحة) = ${A(5)}/${A(16)} × ${A(4)}/${A(15)} = ${A(20)}/${A(240)} = ${A(1)}/${A(12)}`)], { p: 70 }),
    cfu(dep('تحقّق من فهمك (أ): موزتان', 'في المثالِ ٣ ما احتمالُ أن تكونَ الفاكهتانِ موزتين؟', 7, 16, 6, 15, { p: 70 }), 70),
    cfu(dep('تحقّق من فهمك (ب): برتقالة ثم تفّاحة', 'برتقالةٌ ثم تفّاحة؟', 4, 16, 5, 15, { p: 70 }), 70),
    cfu(dep('تحقّق من فهمك (جـ): تفّاحة ثم موزة', 'تفّاحةٌ ثم موزة؟', 5, 16, 7, 15, { p: 70 }), 70),
    cfu(dep('تحقّق من فهمك (د): برتقالتان', 'برتقالتان؟', 4, 16, 3, 15, { p: 70 }), 70)],
  ex: [['✍️ تأكّد', 71, [
    frMul('١', 'رميُ قطعةِ نقودٍ ومكعّبِ أرقامٍ: ما احتمالُ ظهورِ الكتابةِ والعددِ ٣؟', 1, 2, 1, 6, { p: 71 }),
    frMul('٢', 'رميُ قطعةِ نقودٍ ومكعّبِ أرقامٍ: ما احتمالُ ظهورِ الشعارِ وعددٍ فرديّ؟', 1, 2, 3, 6, { p: 71 }),
    ch('٣', 'اختبار: رُمي مكعّبُ أرقامٍ وأُدير دوّارٌ فيه ٣ ألوانٍ متطابقةِ القطاعات (أحمر، أزرق، أخضر). ما احتمالُ ظهورِ عددٍ زوجيٍّ والوقوفِ على الأحمر؟', ['٢/٥', '١/٣', '١/٦', '١/١٢'], 2, { sol: [`${A(3)}/${A(6)} × ${A(1)}/${A(3)} = ${A(3)}/${A(18)} = ${A(1)}/${A(6)} ← جـ`], p: 71 }),
    dep('٤', 'سُحبتْ بطاقتانِ من تسعِ بطاقاتٍ مرقّمةٍ من ١ إلى ٩ دونَ إرجاعٍ: ما احتمالُ أن تكونَ كلتاهما زوجيّة؟', 4, 9, 3, 8, { p: 71 }),
    dep('٥', 'ما احتمالُ أن يكونَ الأوّلُ أقلَّ من ٤ والثاني أكبرَ من ٤ (دونَ إرجاع)؟', 3, 9, 5, 8, { p: 71 })]],
  ['✍️ تدرّبْ وحلَّ المسائل', 71, [
    dieBag('٦', 'ما احتمالُ ظهورِ العددِ ١ وسحبِ كرةٍ حمراء؟', x => x === 1, c => c === 'حمراء'),
    dieBag('٧', 'ما احتمالُ ظهورِ العددِ ٣ وسحبِ كرةٍ بنفسجيّة؟', x => x === 3, c => c === 'بنفسجيّة'),
    dieBag('٨', 'ما احتمالُ ظهورِ عددٍ زوجيٍّ وسحبِ كرةٍ صفراء؟', x => x % 2 === 0, c => c === 'صفراء'),
    dieBag('٩', 'ما احتمالُ ظهورِ عددٍ فرديٍّ وسحبِ كرةٍ غيرِ خضراء؟', x => x % 2 === 1, c => c !== 'خضراء'),
    dieBag('١٠', 'ما احتمالُ ظهورِ عددٍ أقلَّ من ٤ وسحبِ كرةٍ زرقاء؟', x => x < 4, c => c === 'زرقاء'),
    dieBag('١١', 'ما احتمالُ ظهورِ عددٍ أكبرَ من ١ وسحبِ كرةٍ حمراء؟', x => x > 1, c => c === 'حمراء'),
    dep('١٢', 'جوارب: في درجٍ ١٨ زوجًا من الجواربِ الزرقاءِ و ٢٤ زوجًا من الجواربِ السوداء. أُخذَ زوجانِ بلا إرجاع: ما احتمالُ أن يكونا أسودين؟', 24, 42, 23, 41, { p: 72 }),
    frMul('١٣', 'رُمي مكعّبا أرقامٍ مرّتين: ما احتمالُ أن يكونَ المجموعُ ٦ في المرّةِ الأولى ثم ١٠ في الثانية؟ (احتمالُ المجموعِ ٦ هو ٥/٣٦ والمجموعِ ١٠ هو ٣/٣٦)', 5, 36, 3, 36, { p: 72 })]],
  ['✍️ تدرّبْ وحلَّ المسائل (تابع)', 72, [
    dep('١٤', 'زيّ مدرسيّ: في صفٍّ ٥ طلّابٍ بالزيّ الأزرق و ٧ بالأصفر و ٤ بالأحمر و ٤ بالأخضر. اختيرَ طالبانِ عشوائيًّا بلا إرجاع: ما احتمالُ أن يكونَ كلاهما بالأزرق؟', 5, 20, 4, 19, { p: 72 }),
    dep('١٥', 'ما احتمالُ أن يكونَ الأوّلُ بالأخضرِ والثاني بالأصفر؟', 4, 20, 7, 19, { p: 72 }),
    dep('١٦', 'ما احتمالُ أن يكونَ الأوّلُ بالأحمرِ والثاني بالأزرق؟', 4, 20, 5, 19, { p: 72 }),
    dep('١٧', 'ما احتمالُ أن يكونَ الأوّلُ بالأصفرِ والثاني بالأزرق؟', 7, 20, 5, 19, { p: 72 }),
    dep('١٨', 'ما احتمالُ أن يكونَ كلاهما بالأخضر؟', 4, 20, 3, 19, { p: 72 }),
    dep('١٩', 'ما احتمالُ ألّا يكونَ أيٌّ منهما بالأحمر؟', 16, 20, 15, 19, { sol: ['غيرُ الأحمرِ ١٦ من ٢٠ ثم ١٥ من ١٩: ١٦/٢٠ × ١٥/١٩ = ٢٤٠/٣٨٠ = ١٢/١٩'], p: 72 }),
    dec('٢٠', 'رياضة: يمارسُ ٥٦٪ من الطلّابِ المشيَ و ٤٤٪ لا يمارسونه. وفي موادّ المدرسةِ المفضّلة: الإنجليزيّة ١٦٪ ، التربيةُ البدنيّة ١٣٪ ، الرياضيّات ٢٨٪ ، اللغةُ العربيّة ٧٪ ، العلوم ٢١٪ ، الاجتماعيّات ١٥٪. اختيرَ طالبٌ عشوائيًّا: ما احتمالُ أن يمارسَ المشيَ وتكونَ مادّتُه المفضّلةُ العلوم؟ (اكتبْه عددًا عشريًّا)', 0.56, 0.21, { p: 72 }),
    dec('٢١', 'ما احتمالُ ألّا يمارسَ المشيَ وألّا تكونَ مادّتُه المفضّلةُ الإنجليزيّةَ أو الرياضيّات؟', 0.44, r2(1 - 0.16 - 0.28), { sol: ['ليسَتْ إنجليزيّةً ولا رياضيّاتٍ: ١ − ٠٫١٦ − ٠٫٢٨ = ٠٫٥٦ ← ٠٫٤٤ × ٠٫٥٦ = ٠٫٢٤٦٤'], p: 72 }),
    dep('٢٢', 'كتب: في مكتبةٍ ٦ كتبٍ أدبيّة و ٤ دينيّة و ٣ شعريّة و ٢ تاريخيّة و ١ علميّ (١٦ كتابًا). أُخذَ كتابانِ بلا إرجاع: ما احتمالُ ألّا يكونَ أيٌّ منهما أدبيًّا؟ وهل الحادثتانِ مستقلّتان؟ (غيرُ مستقلّتين)', 10, 16, 9, 15, { p: 72 }),
    dec('٢٣', 'اختبارٌ لغويّ: احتمالُ أن يجيبَ طالبٌ إجابةً صحيحةً عن كلِّ سؤالٍ ٦٠٪. ما احتمالُ إجابتِه عن سؤالينِ متتاليينِ إجابتينِ صحيحتين؟', 0.6, 0.6, { p: 72 }),
    dep('٢٤', 'نقود: في كيسٍ ٨ قطعٍ من فئةِ نصفِ الريالِ و ٦ قطعٍ من فئةِ الريال. سُحبتْ قطعتانِ بلا إرجاع: ما احتمالُ أن تكونا من فئةِ نصفِ الريال؟ هل الحادثتانِ مستقلّتان؟ (لا)', 8, 14, 7, 13, { p: 72 }),
    frMul('٢٥', 'مسابقة: يخفي أحدُ عشرةِ صناديقَ مفتاحًا. ما احتمالُ ألّا يختارَ المتسابقونَ الثلاثةُ الأوائلُ صندوقَ المفتاح؟ (٩/١٠ × ٨/٩ × ٧/٨)', 9 * 8, 10 * 9, 7, 8, { sol: ['٩/١٠ × ٨/٩ × ٧/٨ = ٥٠٤/٧٢٠ = ٧/١٠'], p: 72 }),
    frMul('٢٦', 'دومينو: ٢٨ قطعةً منها ٧ قطعٍ مزدوجة، تُوزَّعُ عشوائيًّا على ٤ لاعبين. ما احتمالُ أن يأخذَ لاعبٌ ٤ قطعٍ مزدوجة؟ (٧/٢٨ × ٦/٢٧ × ٥/٢٦ × ٤/٢٥)', 7 * 6, 28 * 27, 5 * 4, 26 * 25, { sol: ['٧/٢٨ × ٦/٢٧ × ٥/٢٦ × ٤/٢٥ = ٨٤٠/٤٩١٤٠٠ = ١/٥٨٥'], p: 72 }),
    dec('٢٧', 'احتمالُ أن يصلَ القطارُ في موعدِه ٠٫٨ واحتمالُ أن يجدَ مقعدًا ٠٫٣. ما احتمالُ الحادثتينِ معًا؟', 0.8, 0.3, { p: 72 })]],
  ['🧠 مسائلُ مهاراتِ التفكيرِ العليا', 73, [
    modelQ('٢٨', 'مسألةٌ مفتوحة: كيسٌ فيه ٩ كراتٍ بثلاثةِ ألوان: اقترحْ عددَ كلِّ لونٍ، ثم أوجدِ احتمالَ سحبِ كرةٍ حمراءَ ثم زرقاءَ مع الإرجاع.', 'مثلًا: ٣ حمراء و ٣ زرقاء و ٣ خضراء؛ ح(حمراء) = ٣/٩ = ١/٣ ، وبالإرجاعِ ح(حمراء ثم زرقاء) = ١/٣ × ١/٣ = ١/٩. يُقبلُ أيُّ توزيعٍ مجموعُه ٩ كراتٍ مع حسابٍ صحيحٍ للاحتمال.', { tag: 'مسألة مفتوحة', p: 73 }),
    frMul('٢٩', 'اكتشفِ الخطأ: سُحبتْ كرتانِ مع الإرجاعِ من كيسٍ فيه ٥ كراتٍ ٢ منها حمراء. قالتْ سارةُ إنّ احتمالَ سحبِ حمراءَ مرّتينِ ٤/٢٥ ، وقالتْ منالُ إنّه ٢/٢٠. من منهما على صواب؟ أوجدْ الاحتمالَ الصحيح.', 2, 5, 2, 5, { sol: ['سارةُ على صواب: ٢/٥ × ٢/٥ = ٤/٢٥؛ أمّا منالُ فاستعملتْ ٢/٥ × ١/٤ كأنّ الكرةَ لم تُرجَع.'], p: 73 }),
    ch('٣٠', 'تبرير: هل العبارةُ «احتمالُ حدوثِ حادثتينِ مستقلّتينِ معًا أقلُّ من ١ دائمًا» صحيحة؟', ['صحيحة دائمًا', 'خاطئة: يكونُ ١ إذا كان احتمالُ كلٍّ منهما ١'], 1, { sol: ['إذا كان ح(أ) = ١ و ح(ب) = ١ فإنّ ح(أ و ب) = ١ × ١ = ١ ، فالعبارةُ خاطئة.'], p: 73 }),
    modelQ('٣١', 'اكتبْ: ما الفرقُ بينَ الحادثتينِ المستقلّتينِ وغيرِ المستقلّتين؟ مع مثالٍ لكلٍّ منهما.', 'المستقلّتان لا تؤثّرُ نتيجةُ إحداهما في الأخرى (رميُ قطعةٍ ونرد)، وغيرُ المستقلّتينِ تؤثّرُ (سحبُ كرتينِ بلا إرجاع) ولذلك يتغيّرُ العددُ الكلّيُّ في الحسابِ الثاني.', { tag: 'اكتبْ', p: 73 })]],
  ['🎯 تدريبٌ على الاختبار', 73, [
    ch('٣٢', 'كلٌّ من عبدِ الله وسعد يسحبُ بطاقةً من أربعِ بطاقاتٍ مرقّمةٍ ١ ، ٢ ، ٣ ، ٤ دونَ إرجاع. إذا سحبَ عبدُ الله البطاقةَ ٤ ، فما احتمالُ أن يسحبَ سعدٌ البطاقةَ ٢؟', ['١/٢', '١/٣', '١/٤', '١/٥'], 1, { sol: ['بقيتْ ٣ بطاقاتٍ منها واحدةٌ مرقّمةٌ ٢ ← ١/٣ ← ب'], p: 73 }),
    ch('٣٣', 'قرصٌ دوّارٌ ٨ قطاعاتٍ عليها: ١ ، ٢ ، ٢ ، ٣ ، ٣ ، ٣ ، ٣ ، ٤ وقرصٌ ثانٍ ٤ قطاعاتٍ: أحمر ، أحمر ، أزرق ، أبيض. ما احتمالُ الوقوفِ على العددِ ٢ ثم على الأبيض؟', ['١/١٦', '١/٤', '٢/٥', '٣/٥'], 0, { sol: [`${A(2)}/${A(8)} × ${A(1)}/${A(4)} = ${A(1)}/${A(4)} × ${A(1)}/${A(4)} = ${A(1)}/${A(16)} ← أ`], p: 73 })]],
  ['🔁 مراجعةٌ تراكميّة', 74, [
    cq('٣٤', 'ملابس: لدى فيصلٍ ٤ قمصانٍ و ٥ سراويلَ و ٣ سترات. كم زيًّا مختلفًا يمكنُه ارتداؤه؟ (الدرس ٧-١)', [4, 5, 3], { p: 74 }),
    modelQ('٣٥', 'التلفاز: أعمارُ المشاهدين: ١٨–٢٤ سنة ٣٣٪ ، ٢٥–٣٤ ٢٩٪ ، ٣٥–٤٤ ١٤٪ ، ٤٥–٥٤ ١٤٪ ، ٥٥ فأكثر ١٠٪. حدّدِ التمثيلَ الأنسبَ وارسمْه (الدرس ٦-٨).', 'الأنسبُ: التمثيلُ بالقطاعاتِ الدائريّة لأنّه يقارنُ أجزاءً بالكلّ (المجموع ١٠٠٪). زوايا القطاعات: ١١٨٫٨° ، ١٠٤٫٤° ، ٥٠٫٤° ، ٥٠٫٤° ، ٣٦°.', { p: 74 })]],
  ['🧩 الاستعدادُ للدرسِ اللاحق', 74, [
    frSimp('٣٦', 'اكتبْ في أبسطِ صورة: ٥٢/١٢٠', 52, 120, { p: 74 }), frSimp('٣٧', '٣٣/٩٠', 33, 90, { p: 74 }), frSimp('٣٨', '٤٩/٧٠', 49, 70, { p: 74 }), frSimp('٣٩', '٢٤/٨٨', 24, 88, { p: 74 })]]],
  gens: ['pind', 'pdep'] };
flatEx(units['7-2']);
Object.assign(G, {
  pind: () => { const a = rnd(1, 5), b = rnd(a + 1, 8), c = rnd(1, 5), d = rnd(c + 1, 8); return frMul('', `حادثتانِ مستقلّتانِ: ح(أ) = ${A(a)}/${A(b)} و ح(ب) = ${A(c)}/${A(d)}. أوجدْ ح(أ و ب) في أبسطِ صورة.`, a, b, c, d, { skill: 'pind' }); },
  pdep: () => { const n = rnd(8, 20), a = rnd(2, n - 3), k = rnd(1, 1); return dep('', `في صندوقٍ ${A(n)} كرةً منها ${A(a)} حمراء. سُحبتْ كرتانِ بلا إرجاع. ما احتمالُ أن تكونَ كلتاهما حمراء؟ (في أبسطِ صورة)`, a, n, a - 1, n - 1, { skill: 'pdep' }); }
});
Object.assign(GN, { pind: 'الحادثتانِ المستقلّتان', pdep: 'الحادثتانِ غيرُ المستقلّتين' });

/* ═════════ ٧-٣ الاحتمال النظري والتجريبي ═════════ */
const SUMF = [[2, 2], [3, 2], [4, 5], [5, 2], [6, 10], [7, 12], [8, 13], [9, 7], [10, 2], [11, 2], [12, 1]];
const SUMTOT = SUMF.reduce((a, x) => a + x[1], 0);
const COIN3 = [['ككك', 3], ['ككش', 6], ['كشك', 5], ['كشش', 10], ['ششش', 6], ['ششك', 5], ['شكش', 10], ['شكك', 5]];
const coinTab = T2(['الناتج', 'التكرار'], COIN3.map(r => [r[0], A(r[1])]));
const freqTab = (rows, h1, h2) => T2([h1, h2], rows.map(r => [r[0], A(r[1])]));
const SPN = [8, 5, 9, 4, 10, 6, 5, 3];
const SPNtot = SPN.reduce((a, b) => a + b, 0);
const BOOKS = [['دينيّة', 48], ['علميّة', 33], ['أدبيّة', 28], ['عامّة', 11]];
const WEB = [['البحثُ عن المعلومات', 32], ['الألعاب', 13], ['المواقعُ العلميّة', 10], ['البريدُ الإلكترونيّ', 9], ['الصحف', 7], ['المواقعُ الحكوميّة', 4], ['المنتديات', 3], ['المواقعُ الشرعيّة', 2]];
const SAND = [['جبن', 22], ['لحم', 19], ['دجاج', 30], ['بيض', 16], ['لبنة', 13]];
const SUBJ = [['الرياضيّات', 72], ['العلوم', 38], ['الإنجليزيّة', 36], ['العربيّة', 32], ['الاجتماعيّات', 22]];
const SP5 = [['١', 20], ['٢', 10], ['٣', 2], ['٤', 40], ['٥', 8]];
const exp = (tag, text, f, t, o = {}) => frAns(tag, text, f, t, { sol: [`الاحتمالُ التجريبيّ = عددُ مراتِ وقوعِ الحادثةِ ÷ عددِ التجارب = ${A(f)}/${A(t)}${fracs(f, t)[1] !== t ? ' = ' + fracs(f, t).map(A).join('/') : ''}`], ...o });
const predQ = (tag, text, f, t, N, o = {}) => { const v = f / t * N; return num(tag, text, Math.round(v * 100) / 100, { sol: [`المتوقَّع = ${A(f)}/${A(t)} × ${A(N)} = ${D1(Math.round(v * 100) / 100)}${Number.isInteger(v) ? '' : ' ≈ ' + A(Math.round(v))}`], ...o }); };
const sumFig = chartSVG(SUMF.map(r => [String(r[0]), r[1]]), { kind: 'bar', title: 'مجموعُ العددينِ عندَ رميِ مكعّبَي أرقامٍ ٥٨ مرّة', step: 2, labels: true, x: 'المجموع', y: 'التكرار' });
const D25 = [115, 117, 111, 121, 110, 127, 116, 126, 105, 115, 100, 103, 122, 130, 101, 100, 108, 130];
units['7-3'] = { kind: 'lesson', title: 'الاحتمال النظري والاحتمال التجريبي', idea: 'أميّزُ بينَ الاحتمالِ النظريِّ والتجريبيِّ، وأستعملُ الاحتمالَ التجريبيَّ للتنبّؤ.',
  vocab: [['الاحتمال النظري', 'نسبةُ عددِ النواتجِ المطلوبةِ إلى عددِ النواتجِ الكلّيِّ الممكنةِ في تجربةٍ ما.'], ['الاحتمال التجريبي', 'نسبةُ عددِ مراتِ وقوعِ حادثةٍ إلى عددِ مراتِ إجراءِ التجربة.'], ['التجربة', 'عمليةٌ نلاحظُ نتائجَها.']],
  readyText: 'نشاطُ الاستعداد: في كيسٍ ١٠ كراتٍ ملوّنةٍ. سُحبتْ كرةٌ ٥٠ مرّةً مع إرجاعِها في كلِّ مرّة، وسُجّلتِ الألوان. قارنْ بينَ ما يُتوقَّعُ نظريًّا وما حدثَ فعلًا.',
  ready: [modelQ('١', 'كيف تتوقّعُ عددَ مرّاتِ ظهورِ لونٍ تشكّلُ كراتُه ٣ من ١٠ كراتٍ في ٥٠ سحبة؟', 'نظريًّا: ٣/١٠ × ٥٠ = ١٥ مرّة تقريبًا؛ وقد يختلفُ الناتجُ التجريبيُّ قليلًا عنه.', { p: 75 })],
  intro: [{ h: 'الاحتمالُ النظريّ', p: 75, html: '<p>يعتمدُ <b>الاحتمالُ النظريّ</b> على نواتجِ التجربةِ المتساويةِ في فرصةِ الحدوث. مثلًا احتمالُ ظهورِ مجموعٍ ١ عندَ رميِ مكعّبَي أرقام = ١/٣٦.</p>' },
    { h: 'الاحتمالُ التجريبيّ', p: 76, html: '<p><b>الاحتمالُ التجريبيّ</b> نسبةٌ تعتمدُ على نتائجِ تجاربَ فعليّة.</p>' + KB('الاحتمالُ التجريبيّ', 'ح(حادثة) = عددُ مراتِ وقوعِ الحادثة ÷ العددُ الكلّيُّ للتجارب') },
    { h: '🔍 جرّبْ بنفسك: أدِرِ القرص', tool: el => spinTool(el, ['١', '٢', '٣', '٤', '٥', '٦', '٧', '٨'], { name: 'العددُ ٥', fav: i => i === 4 }) },
    { h: 'إثراء: كلّما زادتِ التجاربُ اقتربَ التجريبيُّ من النظريّ (إثراء)', p: 76, html: '<p>عندَ تكرارِ التجربةِ مراتٍ كثيرةً يقتربُ الاحتمالُ التجريبيُّ من النظريّ. (هذه فكرةٌ للإثراء وليستْ من نصِّ الكتاب)</p>' }],
  examples: [
    W('مثال ١: الاحتمالُ النظريّ', 'أوجدِ الاحتمالَ النظريَّ لأن يكونَ مجموعُ العددينِ الظاهرينِ ١ عندَ رميِ مكعّبَي أرقام؟', [S('الحلّ', `لا يمكنُ أن يكونَ المجموعُ ١ (أقلُّ مجموعٍ ٢) ، لذا ح = ٠. وللمجموعِ ٢ ناتجٌ واحدٌ هو (١ ، ١) ← ${A(1)}/${A(36)}.`)], { p: 75 }),
    W('مثال ٢: الاحتمالُ التجريبيّ (مكعّبا أرقام)', 'رُمي مكعّبا أرقامٍ ٥٨ مرّةً وسُجّلَ مجموعُ العددينِ في كلِّ مرّة كما في المدرّج. أوجدِ الاحتمالَ التجريبيَّ لأن يكونَ المجموعُ ١٢.' + sumFig, [S('الحلّ', `ح(١٢) = ${A(1)}/${A(SUMTOT)} (مجموعُ التكراراتِ ${A(SUMTOT)})`)], { p: 76 }),
    cfu(exp('تحقّق من فهمك (أ): المجموعُ الأكثرُ تكرارًا', 'ما المجموعُ الذي حدثَ أكثرَ مرّات؟ وما احتمالُه التجريبيّ؟ (اكتبْ الاحتمالَ كسرًا)', 13, 58, { html: sumFig, sol: ['المجموعُ ٨ حدثَ ١٣ مرّةً ← ح = ١٣/٥٨'], p: 76 }), 76),
    W('مثال ٣: الاحتمالُ التجريبيّ (ساعاتٌ)', 'سُئلَ ٣٠٠ شخصٍ عن الأداةِ التي يستعملونها لمعرفةِ الوقت: الساعةُ الحائطيّة ٥٨ ، ساعةُ اليد ٥٧ ، الجوّال ١٨٥. ما الاحتمالُ التجريبيُّ لأن يستعملَ شخصٌ الجوّال؟', [S('الحلّ', `ح(جوّال) = ${A(185)}/${A(300)} = ${A(37)}/${A(60)} ≈ ${A(62)}٪`)], { p: 77 }),
    cfu(exp('تحقّق من فهمك (ب): ساعةُ اليد', 'ما الاحتمالُ التجريبيُّ لأن يستعملَ الشخصُ ساعةَ اليد؟', 57, 300, { p: 77, sol: ['٥٧/٣٠٠ = ١٩/١٠٠ = ١٩٪'] }), 77),
    W('مثال ٤: التنبّؤ', 'مصابيح: احتمالُ أن يكونَ المصباحُ معيبًا ٨/١١. كم مصباحًا يجبُ إنتاجُه للحصولِ على ١٠٠٠٠ مصباحٍ معيب؟', [S('الحلّ', `${A(8)}/${A(11)} × س = ${A(10000)} ← س = ${A(10000)} × ${A(11)}/${A(8)} = ${A(13750)} مصباحًا`)], { p: 77 }),
    cfu(predQ('تحقّق من فهمك (جـ)', 'احتمالُ أن يكونَ الشخصُ أعسرَ تجريبيًّا ١٨/١٥٠. كم أعسرَ يُتوقَّعُ في ٢٥٠٠ شخص؟', 18, 150, 2500, { p: 77 }), 77)],
  ex: [['✍️ تأكّد', 78, [
    frAns('١', 'ألقى سعيدٌ ٣ قطعٍ نقديّةٍ ٥٠ مرّةً وسجّلَ النتائجَ في الجدول (ك: كتابة ، ش: شعار). ما الاحتمالُ النظريُّ لظهورِ شعارينِ بالضبط؟', 3, 8, { html: coinTab, sol: ['عددُ النواتجِ ٢×٢×٢ = ٨ ، وشعاران بالضبط: (كشش ، شكش ، ششك) ← ٣/٨'], p: 78 }),
    exp('٢', 'ما الاحتمالُ التجريبيُّ لظهورِ شعارينِ بالضبط؟', 25, 50, { html: coinTab, sol: ['كشش ١٠ + شكش ١٠ + ششك ٥ = ٢٥ من ٥٠ ← ١/٢'], p: 78 }),
    modelQ('٣', 'صِفْ سببَ اختلافِ الاحتمالِ التجريبيِّ عن النظريّ في السؤالينِ السابقين.', 'الاحتمالُ التجريبيُّ يعتمدُ على نتائجِ ٥٠ محاولةً فعليّةً قد تتأثّرُ بالصدفة، والنظريُّ يعتمدُ على تساوي فرصِ النواتج؛ ويقتربانِ كلّما زادَ عددُ التجارب.', { p: 78 }),
    frAns('٤', 'كتبٌ: اختارَ ١٢٠ طالبًا كتبًا: دينيّة ٤٨ ، علميّة ٣٣ ، أدبيّة ٢٨ ، عامّة ١١. ما الاحتمالُ التجريبيُّ لاختيارِ كتابٍ دينيّ؟', 48, 120, { html: freqTab(BOOKS, 'نوعُ الكتاب', 'التكرار'), p: 78 }),
    predQ('٥', 'كم طالبًا متوقَّعًا يختارُ كتابًا أدبيًّا من بينِ ٩٠ طالبًا؟', 28, 120, 90, { p: 78 })]],
  ['✍️ تدرّبْ وحلَّ المسائل', 78, [
    exp('٦', 'فازَ فريقٌ في ٢٤ مباراةً من ٣٠ مباراةً. ما الاحتمالُ التجريبيُّ لفوزِه؟', 24, 30, { p: 78 }),
    predQ('٧', 'كم مباراةً يُتوقَّعُ أن يفوزَ بها الفريقُ في ٥٠ مباراة؟', 24, 30, 50, { p: 78 }),
    exp('٨', 'أُجيبَ عن ١٢٠ سؤالًا صحيحًا من ٢٠٠ سؤال. ما الاحتمالُ التجريبيّ؟', 120, 200, { p: 78 }),
    exp('٩', 'استعمالُ الإنترنت: ٨٠ شخصًا: بحثٌ ٣٢ ، ألعابٌ ١٣ ، مواقعُ علميّةٌ ١٠ ، بريدٌ ٩ ، صحفٌ ٧ ، حكوميّةٌ ٤ ، منتدياتٌ ٣ ، شرعيّةٌ ٢. ما احتمالُ اختيارِ مواقعَ علميّة؟', 10, 80, { html: freqTab(WEB, 'الاستعمال', 'العدد'), p: 79 }),
    predQ('١٠', 'كم شخصًا من ١٠٠ يُتوقَّعُ أن يستعملَ المواقعَ الحكوميّة؟', 4, 80, 100, { p: 79 }),
    exp('١١', 'سيّارات: ٣٥ من ٨٠ سيّارةً بيضاءُ اللون. ما الاحتمالُ التجريبيّ؟', 35, 80, { p: 79 }),
    predQ('١٢', 'سباحة: يفضّلُ ٢٤ من ٩٠ طالبًا السباحة. كم طالبًا من ٣٠٠ يُتوقَّعُ أن يفضّلَها؟', 24, 90, 300, { p: 79 }),
    frAns('١٣', 'قرصٌ دوّارٌ من ٨ قطاعاتٍ أُدير ٥٠ مرّةً (التكرار: ١: ٨ ، ٢: ٥ ، ٣: ٩ ، ٤: ٤ ، ٥: ١٠ ، ٦: ٦ ، ٧: ٥ ، ٨: ٣). ما الاحتمالُ النظريُّ لوقوفِه على ٥؟', 1, 8, { html: freqTab(SPN.map((v, i) => [A(i + 1), v]), 'العدد', 'التكرار'), p: 79 }),
    exp('١٤', 'ما الاحتمالُ التجريبيُّ للوقوفِ على ٥؟', 10, 50, { p: 79 }),
    predQ('١٥', 'كم مرّةً يُتوقَّعُ الوقوفُ على ٣ في ٢٠٠ إدارة؟', 9, 50, 200, { p: 79 }),
    modelQ('١٦', 'ما العددانِ الأقلُّ تكرارًا؟ وما احتمالُهما التجريبيّ معًا؟', 'العددُ ٨ (٣ مرّات) والعددُ ٤ (٤ مرّات) ← معًا ٧/٥٠.', { p: 79 }),
    predQ('١٧', 'شطائر: ١٠٠ شطيرةٍ بيعتْ: جبن ٢٢ ، لحم ١٩ ، دجاج ٣٠ ، بيض ١٦ ، لبنة ١٣. كم شطيرةَ لحمٍ يُتوقَّعُ بيعُها من ٣٥٠ شطيرة؟', 19, 100, 350, { html: freqTab(SAND, 'الشطيرة', 'العدد'), p: 79 }),
    modelQ('١٨', 'مسألةٌ مفتوحة: ٢٥٠ شخصًا ٤٠٪ منهم يفضّلونَ اللونَ الأزرق. كم شخصًا يفضّلُه؟ اشرحْ.', '٤٠٪ × ٢٥٠ = ١٠٠ شخص.', { tag: 'مسألة مفتوحة', p: 79 }),
    frAns('١٩', 'تحدٍّ: ٧٥ من ٢٠٠ طالبٍ يفضّلونَ الرياضيّات، و٢٨٠ من ٤٠٠ يفضّلونَ العلوم. ما احتمالُ أن يفضّلَ طالبٌ الرياضيّاتِ وآخرُ العلومَ (مستقلّان)؟', 75 * 280, 200 * 400, { sol: ['٧٥/٢٠٠ × ٢٨٠/٤٠٠ = ٢١٠٠٠/٨٠٠٠٠ = ٢١/٨٠'], p: 79 }),
    modelQ('٢٠', 'اكتبْ: لماذا يُستعملُ الاحتمالُ التجريبيُّ للتنبّؤ؟', 'لأنّه يعتمدُ على بياناتٍ حقيقيّةٍ جُمعتْ من تجاربَ فعليّة، فنقدّرُ منها ما سيحدثُ في عيّنةٍ أكبر.', { tag: 'اكتبْ', p: 79 })]],
  ['🎯 تدريبٌ على الاختبار', 79, [
    ch('٢١', 'أُجريَ استبيانٌ على ٢٠٠ طالبٍ عن موادِّهم الأصعب: رياضيّات ٧٢ ، علوم ٣٨ ، إنجليزيّة ٣٦ ، عربيّة ٣٢ ، اجتماعيّات ٢٢. ما احتمالُ أن يختارَ طالبٌ اللغةَ العربيّةَ مادّةً أصعب؟', ['٨/٢٥', '٩/٥٠', '٤/٢٥', '٤/٥٠'], 2, { html: freqTab(SUBJ, 'المادّة', 'العدد'), sol: ['٣٢/٢٠٠ = ٤/٢٥ ← جـ'], p: 79 }),
    exp('٢٢', 'قرصٌ دوّارٌ أُدير ٨٠ مرّةً (١: ٢٠ ، ٢: ١٠ ، ٣: ٢ ، ٤: ٤٠ ، ٥: ٨). ما الاحتمالُ التجريبيُّ للوقوفِ على ٥؟', 8, 80, { html: freqTab(SP5, 'العدد', 'التكرار'), p: 79 })]],
  ['🔁 مراجعةٌ تراكميّة', 79, [
    dep('٢٣', 'سُحبتْ بطاقتانِ بلا إرجاعٍ من ٨ بطاقاتٍ مرقّمةٍ ١–٨: ما احتمالُ سحبِ ٨ ثم ٤؟', 1, 8, 1, 7, { p: 79 }),
    dep('٢٤', 'ما احتمالُ سحبِ عددٍ زوجيٍّ ثم عددٍ فرديّ؟', 4, 8, 4, 7, { p: 79 }),
    cq('٢٥', 'عسلٌ ولبن: ٤ أنواعٍ من العسلِ و٣ أنواعٍ من اللبن. كم تشكيلةً ممكنة؟', [4, 3], { p: 79 }),
    dispQ('٢٦', 'إحصاء: أوجدِ المدى والوسيطَ والربيعَينِ والمدى الربيعيّ لكميّاتِ المياهِ: ' + L(D25), D25, { p: 79 }),
    outlQ('٢٧', 'ما القيمُ المتطرّفةُ (إن وُجدت) في البياناتِ نفسها؟', D25, { p: 79 })]],
  ['🧩 الاستعدادُ للدرسِ اللاحق', 79, [
    num('٢٨', 'استراتيجيةُ حلِّ المسألة (العمل عكسيًّا): فدوى لديها مبلغٌ؛ أضافتْ ٧ ريالاتٍ ثم ضاعفتْه فصار ٣٦ ريالًا (٣٦ ÷ ٢ = ١٨ ، ١٨ − ٧ = ١١). ما المبلغُ الأصليّ؟', 11, { sol: ['نعكسُ العمليّات: ٣٦ ÷ ٢ = ١٨ ثم ١٨ − ٧ = ١١ ريالًا. (نصُّ المسألةِ مُعادُ الصياغةِ من ملخّصِ الكتاب)'], p: 79 })]]],
  gens: ['pexp', 'ppred'] };
flatEx(units['7-3']);
Object.assign(G, {
  pexp: () => { const t = pick([20, 25, 40, 50, 60, 80, 100]), f = rnd(2, t - 3); return exp('', `أُجريتْ تجربةٌ ${A(t)} مرّةً وحدثتِ الحادثةُ ${A(f)} مرّة. ما الاحتمالُ التجريبيّ؟ (في أبسطِ صورة)`, f, t, { skill: 'pexp' }); },
  ppred: () => { const t = pick([20, 25, 40, 50]), f = rnd(2, t - 3), N = pick([100, 200, 400, 500, 1000]); return predQ('', `وقعتْ حادثةٌ ${A(f)} مرّةً في ${A(t)} تجربةً. كم مرّةً يُتوقَّعُ أن تقعَ في ${A(N)} تجربة؟`, f, t, N, { skill: 'ppred' }); }
});
Object.assign(GN, { pexp: 'الاحتمالُ التجريبيّ', ppred: 'التنبّؤُ بالاحتمالِ التجريبيّ' });

/* ═════════ اختبار منتصف الفصل (ص ٨٠) ═════════ */
const PENS = [['سوداء', 3], ['حمراء', 2], ['صفراء', 4], ['برتقاليّة', 2], ['خضراء', 3]];
const penTot = 14, penN = n => PENS.find(p => p[0] === n)[1];
const penTab = freqTab(PENS, 'اللون', 'العدد');
const penDep = (tag, text, a, b, o = {}) => { const A1 = penN(a[0]), A2 = penN(b[0]) - (a[0] === b[0] ? 1 : 0); return dep(tag, 'أقلامٌ في صندوق: ٣ سوداء ، ٢ حمراء ، ٤ صفراء ، ٢ برتقاليّة ، ٣ خضراء (١٤ قلمًا). سُحبَ قلمانِ بلا إرجاع. ' + text, A1, penTot, A2, penTot - 1, { html: penTab, p: 80, ...o }); };
units.t7m = { kind: 'test', title: 'اختبار منتصف الفصل', idea: 'أختبرُ ما تعلّمتُه في الدروسِ ٧-١ إلى ٧-٣.',
  ex: [['📝 اختبارُ منتصفِ الفصل', 80, [
    treeQ('١', 'سفر: يمكنُ السفرُ من المدينةِ أ إلى جـ بالحافلةِ أو الطائرة، ومن جـ إلى ب بالحافلةِ أو الطائرةِ أو القطار. ارسمْ شجرةً وأوجدْ عددَ الطرقِ الممكنةِ للسفرِ من أ إلى ب.', [['حافلة', 'طائرة'], ['حافلة', 'طائرة', 'قطار']], { p: 80 }),
    cq('٢', 'قرصٌ دوّارٌ فيه ٥ قطاعاتٍ وآخرُ فيه ٣ (أ ، ب ، جـ). كم ناتجًا ممكنًا عندَ إدارةِ القرصين؟', [5, 3], { p: 80 }),
    penDep('٣', 'ما احتمالُ أن يكونَ كلاهما أسود؟', ['سوداء'], ['سوداء']),
    penDep('٤', 'ما احتمالُ أن يكونَ كلاهما أخضر؟', ['خضراء'], ['خضراء']),
    penDep('٥', 'ما احتمالُ أن يكونَ الأوّلُ أصفرَ والثاني أخضر؟', ['صفراء'], ['خضراء']),
    dep('٦', 'أقلامٌ (الصندوقُ نفسُه): ما احتمالُ ألّا يكونَ أيٌّ منهما برتقاليًّا؟', 12, 14, 11, 13, { html: penTab, p: 80 }),
    dep('٧', 'ما احتمالُ ألّا يكونَ أيٌّ منهما أحمرَ أو أصفر؟ (الباقي ٨ أقلامٍ: سوداء ٣ ، برتقاليّة ٢ ، خضراء ٣)', 8, 14, 7, 13, { html: penTab, p: 80 }),
    ch('٨', 'عشرُ بطاقاتٍ مرقّمةٍ ١–١٠: سُحبتْ بطاقتانِ مع الإرجاع. ما احتمالُ أن تكونَ كلتاهما زوجيّة؟', ['١/٥', '٢/٩', '١/٤', '٣/٨'], 2, { sol: ['٥/١٠ × ٥/١٠ = ١/٤ ← جـ'], p: 80 }),
    predQ('٩', 'في ٢٢٥ تجربةٍ ظهرَ حدثٌ ١٣٥ مرّة. كم مرّةً يُتوقَّعُ ظهورُه في ٨٠ تجربة؟', 135, 225, 80, { p: 80 }),
    frAns('١٠', 'ما الاحتمالُ النظريُّ لظهورِ الشعارِ عندَ رميِ قطعةِ نقد؟', 1, 2, { p: 80 }),
    ch('١١', 'في كيسٍ ٣٦ كرةً، واحتمالُ سحبِ كرةٍ زرقاءَ ٤/٩. كم كرةً زرقاءَ في الكيس؟', ['٤', '٨', '١٦', '١٨'], 2, { sol: ['٤/٩ × ٣٦ = ١٦ ← جـ'], p: 80 })]]], gens: [] };
units.t7m.ex.forEach(g => { g[2] = g[2].flat(); });

/* ═════════ ٧-٤ تمثيل المسألة ═════════ */
units['7-4'] = { kind: 'lesson', title: 'استراتيجية حل المسألة: تمثيل المسألة', idea: 'أحلُّ المسائلَ بتمثيلِ الموقفِ عمليًّا أو بالمحاكاة.',
  vocab: [['تمثيل المسألة', 'استراتيجيةٌ نُمثّلُ فيها الموقفَ بأدواتٍ أو رسومٍ أو محاكاةٍ للوصولِ إلى الحلّ.']],
  intro: [{ h: 'استراتيجيةُ حلِّ المسألةِ: تمثيلُ المسألة', p: 81, html: '<p><b>مصطفى:</b> سأتقدّمُ إلى اختبارٍ في اللغةِ العربيّة، فهل تعتقدُ أنّ طريقةَ إلقاءِ قطعةٍ نقديّةٍ ستكونُ طريقةً جيّدةً لحلِّ (٥) أسئلةٍ من نوعِ الصوابِ أو الخطأ؟ <b>مهمّتك:</b> مثّلِ المسألةَ لتحديدِ ما إذا كانَ إلقاءُ قطعةٍ نقديّةٍ طريقةً جيّدةً لإجابةِ أسئلةٍ من نوعِ الصوابِ أو الخطأ.</p><p><b>افهمْ:</b> عددُ أسئلةِ الصوابِ أو الخطأ في الاختبارِ (٥)؛ يمكنُكَ القيامُ بالتجربةِ لاختبارِ ما إذا كانَ إلقاءُ القطعةِ طريقةً جيّدةً للحصولِ على علامةٍ جيّدة.</p><p><b>خطّط:</b> ألقِ قطعةً نقديّةً ٥ مرّات، فتكونُ الإجابةُ صحيحةً إذا ظهرتِ الكتابة، وخطأً إذا ظهرَ الشعار، وكرّرِ المحاولةَ ٣ مرّات.</p><p><b>حلّ:</b> افترضْ أنّ الإجاباتِ الصحيحةَ للاختبارِ هي: صواب ، خطأ ، خطأ ، صواب ، خطأ. ضعْ دائرةً حولَ الإجاباتِ التي تتّفقُ مع الإجاباتِ الصحيحةِ في كلِّ محاولة. بما أنّ المحاولاتِ أعطتْ ٢ ، ٣ ، ٢ إجاباتٍ صحيحةً من أسئلةِ الاختبارِ المكوَّنِ من ٥ أسئلة، فإنّ إلقاءَ القطعةِ النقديّةِ لإجابةِ أسئلةِ الصوابِ والخطأِ ليس طريقةً جيّدةً للحصولِ على علامةٍ جيّدةٍ في الاختبار.</p><p><b>تحقّق:</b> تحقّقْ بإعادةِ المحاولةِ عدّةَ مرّات.</p>' + crop(81, [155, 715, 680, 845], 'جدولُ المحاولاتِ في الكتاب (ص ٨١)', 460) },
    { h: '🔍 جرّبْ بنفسك: محاكاةُ التخمين (إثراء)', tool: el => { el.innerHTML = '<div class="q">إثراء: خمّنْ إجاباتِ ٥ أسئلةِ صوابٍ وخطأ بإلقاءِ قطعةٍ افتراضيّة، وقارنْها بالإجاباتِ الصحيحة: صواب ، خطأ ، خطأ ، صواب ، خطأ.</div><div class="row"><button class="btn s sm" data-a="go">أعِدِ المحاولة</button></div><div data-r="o" class="meta" aria-live="polite"></div>'; const key = [1, 0, 0, 1, 0]; const run = () => { const g = key.map(() => Math.random() < .5 ? 1 : 0), m = g.filter((x, i) => x === key[i]).length; el.querySelector('[data-r="o"]').innerHTML = `تخمينُك: ${g.map(x => x ? 'صواب' : 'خطأ').join('، ')} ← تطابقتْ ${A(m)} من ٥`; }; el.querySelector('[data-a="go"]').onclick = run; run(); } }],
  examples: [], 
  ex: [['✍️ حلِّ المسائل', 82, [
    modelQ('١', 'اذكرْ مزيّةً واحدةً لاستعمالِ استراتيجيةِ «تمثيلِ المسألة» لحلِّ المسائل.', 'تحوّلُ الموقفَ إلى تجربةٍ عمليّةٍ أو رسمٍ نُشاهدُ نتائجَه ونعدُّ حالاتِه بسهولة.', { p: 81 }),
    modelQ('٢', 'اكتبْ مسألةً يمكنُ حلُّها باستراتيجيةِ «تمثيلِ المسألة»، ثم استعملِ الاستراتيجيةَ لحلِّها وفسّرْ إجابتك.', 'مثلًا: كم طريقةً لتوزيعِ ٣ كتبٍ على ٢ رفّين؟ نُمثّلُ بالأوراقِ ونعدُّ التوزيعات فنجدُ ٨ طرق (٢ × ٢ × ٢)؛ ونفسّرُ بأنّ كلَّ كتابٍ له خياران.', { tag: 'اكتبْ', p: 81 }),
    num('٣', 'نقود: اشترى أحمدُ عصيرَ تفّاحٍ وقطعَ شوكولاتةٍ بـ ٤٥٫٥ ريالًا، ودفعَ للبائعِ ٥٠ ريالًا، فبكم طريقةٍ يمكنُ أن يستردَّ الباقيَ إذا كانَ لدى البائعِ قطعٌ من الفئتينِ: ريال ، ½ ريال؟', 5, { sol: ['الباقي ٥٠ − ٤٥٫٥ = ٤٫٥ ريالًا. عددُ الريالاتِ الصحيحةِ ٠ ، ١ ، ٢ ، ٣ ، ٤ والباقي أنصافٌ ← ٥ طرق.'], p: 82 }),
    num('٤', 'رياضة: طولُ ملعبٍ ٨٤ قدمًا، فإذا ركضَ مبارك ٢٠ قدمًا إلى الأمامِ و ٨ أقدامٍ إلى الخلف، فكم مرّةً أخرى عليه أن يكرّرَ العمليّةَ حتى يصلَ إلى نهايةِ الملعب؟', 6, { sol: ['بعدَ كلِّ دورةٍ يتقدّمُ ١٢ قدمًا صافيًا: ١٢ ، ٢٤ ، ٣٦ ، ٤٨ ، ٦٠ ، ٧٢. بعدَ الدورةِ الأولى يحتاجُ ٦ دوراتٍ أخرى ليصلَ (٧٢ + ٢٠ = ٩٢ ≥ ٨٤).'], p: 82 }),
    num('٥', 'مكتبة: أرادَ ماهرٌ أن يرتّبَ خمسةَ كتبٍ لديه على الرفّ، بحيثُ يكونُ كتابُ التفسيرِ أوّلَها وكتابُ الاجتماعيّاتِ آخرَها، فبكم طريقةٍ يمكنُ ترتيبُ الكتبِ الخمسةِ على الرفّ؟', 6, { sol: ['الباقي ٣ كتبٍ تُرتَّبُ بـ ٣ × ٢ × ١ = ٦ طرق.'], p: 82 }),
    num('٦', 'قياس: صمّمَ فهدٌ حديقةَ منزلِه على شكلِ مستطيلٍ على أن يكونَ محيطُها يساوي ٢¼ مرّةً من محيطِ المستطيلِ الظاهرِ في الصورة (٨ م × ١٦ م). أوجدْ محيطَ الحديقة (م).', 108, { sol: ['المحيط = ٢ × (١٦ + ٨) = ٤٨ م ← ٢٫٢٥ × ٤٨ = ١٠٨ م'], p: 82 }),
    lst('٧', 'جبر: أكملِ النمطَ الآتي: ١٠٠ ، ٩٨ ، ٩٤ ، □ ، ٨٠ ، □ (اكتبِ العددَينِ الناقصين)', [88, 70], { sol: ['الفروق: −٢ ، −٤ ، −٦ ، −٨ ، −١٠ ← ٨٨ و ٧٠'], p: 82 }),
    num('٨', 'نقود: في اليومِ الأوّلِ للعيدِ كانَ مع نورةَ مبلغٌ من المال، أقرضتْ أختَها منه ٥٠ ريالًا، ثم صرفتْ نصفَ الباقي. وفي اليومِ الثاني للعيدِ أعطاها عمُّها ١٠٠ ريال، وبعدَ أن صرفتْ ٩٠ ريالًا بقيَ معها ١١٠ ريالات. فما المبلغُ الذي كانَ مع نورةَ في اليومِ الأوّل؟', 250, { sol: ['نعملُ عكسيًّا: ١١٠ + ٩٠ = ٢٠٠ ؛ ٢٠٠ − ١٠٠ = ١٠٠ ؛ ١٠٠ × ٢ = ٢٠٠ ؛ ٢٠٠ + ٥٠ = ٢٥٠ ريالًا.'], p: 82 }),
    num('٩', 'زيّ: ما عددُ الخياراتِ التي يمكنُ لقاسمٍ أن يختارَ بها زيَّه من بينِ: غترةٍ بيضاءَ أو حمراءَ أو سكريّة مع ثوبٍ أبيضَ أو بنّيٍّ أو أسود؟', 9, { sol: ['٣ × ٣ = ٩'], p: 82 }),
    num('١٠', 'اصطفاف: تقفُ علياءُ وفاطمةُ ومها وعبيرُ في خطٍّ مستقيم. فبكم طريقةٍ يمكنُ ترتيبُ هؤلاءِ البنات؟', 24, { sol: ['٤ × ٣ × ٢ × ١ = ٢٤'], p: 82 }),
    modelQ('١١', 'ألعاب: بالاعتمادِ على الرسمِ أدناه، كيف تقارنُ بينَ زائري المدينةِ (أ) والمدينةِ (هـ)؟' + crop(82, [175, 615, 470, 895], 'زائرو خمسِ مدنِ ألعاب (ص ٨٢)', 300), 'زوّارُ أ يزيدونَ على زوّارِ هـ بمقدارِ ١٦٫٦ − ٨٫٩ = ٧٫٧ ألفًا، أي ما يقاربُ ضعفَهم تقريبًا (١٦٫٦ ÷ ٨٫٩ ≈ ١٫٩).', { p: 82 }),
    modelQ('١٢', 'الحسُّ العدديّ: إذا كانَ احتمالُ سحبِ كرةٍ زرقاءَ من صندوقٍ هو ٢/٥ ، واحتمالُ سحبِ كرةٍ حمراءَ هو ٣/١٠ ، وكانَ عددُ الكراتِ الخضراءِ مثلَيْ عددِ الكراتِ الصفراءِ في الصندوق. فأعطِ إمكانيّةً واحدةً لأعدادِ الكراتِ في الصندوق.', 'ح(أخضر أو أصفر) = ١ − ٢/٥ − ٣/١٠ = ٣/١٠ ، منها الأصفرُ ١/١٠ والأخضرُ ٢/١٠. مثلًا ٢٠ كرةً: زرقاء ٨ ، حمراء ٦ ، خضراء ٤ ، صفراء ٢.', { p: 82 })]]],
  gens: [] };
flatEx(units['7-4']);

/* ═════════ ٧-٥ استعمال المعاينة في التنبؤ ═════════ */
const SAMPT = T2(['نوعُ العيّنة', 'الوصف', 'مثال'], [['عشوائيّةٌ بسيطة', 'يُختارُ كلُّ فردٍ بفرصةٍ متساوية', 'سحبُ أسماءٍ من وعاء'], ['طبقيّة', 'يُقسَمُ المجتمعُ إلى مجموعاتٍ ويُختارُ عشوائيًّا من كلٍّ منها', 'اختيارُ طالبٍ من كلِّ صفّ'], ['منتظمة', 'يُختارُ الأفرادُ وفقَ نمطٍ ثابت', 'كلُّ العنصرِ العاشر'], ['ملائمة (متحيّزة)', 'تُختارُ من هم أسهلُ وصولًا', 'سؤالُ المارّةِ بجانبك'], ['استجابةٌ طوعيّة (متحيّزة)', 'يختارُ الأفرادُ المشاركةَ بأنفسهم', 'استبيانٌ مجلّيّ اختياريّ']]);
const accQ = (tag, text, ok, why, o = {}) => ch(tag, text, ['عيّنةٌ ممثِّلة (دقيقة)', 'عيّنةٌ متحيّزة (غيرُ دقيقة)'], ok ? 0 : 1, { sol: [why], ...o });
const CDS = [['ألعاب', 340], ['مسابقات', 135], ['مغامرات', 106], ['محاضرات', 104], ['أخرى', 76]];
units['7-5'] = { kind: 'lesson', title: 'استعمال المعاينة في التنبؤ', idea: 'أميّزُ العيّناتِ الممثِّلةَ من المتحيّزة، وأتنبّأُ بسلوكِ المجتمعِ من العيّنة.',
  vocab: [['المجتمع', 'المجموعةُ الكاملةُ التي تُدرَسُ.'], ['العينة', 'جزءٌ من المجتمعِ يُختارُ للدراسة.'], ['العينة غير المتحيزة', 'عيّنةٌ تمثّلُ المجتمعَ جيّدًا (عشوائيّة بسيطة ، طبقيّة ، منتظمة).'], ['العينة المتحيزة', 'عيّنةٌ لا تمثّلُ المجتمعَ جيّدًا (ملائمة ، استجابة طوعيّة).']],
  readyText: 'أسئلةُ الاستعداد: فكّرْ في كيفيّةِ اختيارِ عيّنةٍ تمثّلُ مجموعةً كبيرةً.',
  ready: [modelQ('١', 'ما الذي يجعلُ العيّنةَ ممثِّلةً للمجتمع؟', 'أن يكونَ لكلِّ فردٍ فرصةٌ متساويةٌ في الاختيار، وأن تشملَ أنواعَ المجتمعِ المختلفة.', { p: 83 }),
    modelQ('٢', 'لماذا قد يكونُ سؤالُ أصدقائِك فقط عن رياضةٍ مفضّلةٍ غيرَ دقيق؟', 'لأنّ أصدقاءَك يشبهونَك في الاهتماماتِ فلا يمثّلونَ جميعَ الطلّاب.', { p: 83 }),
    modelQ('٣', 'كيف تحصلُ على نتيجةٍ دقيقةٍ عن رأيِ ٥٠٠ طالبٍ دونَ سؤالِهم جميعًا؟', 'أسألُ عيّنةً عشوائيّةً منهم ثم أعمّمُ النسبةَ على الجميع.', { p: 83 })],
  intro: [{ h: 'أنواعُ العيّنات', p: 83, html: '<p>العيّناتُ <b>غيرُ المتحيّزة</b>: العشوائيّةُ البسيطة ، والطبقيّة ، والمنتظمة. أمّا <b>المتحيّزة</b>: الملائمةُ واستجابةُ التطوّع.</p>' + SAMPT },
    { h: '🔍 جرّبْ بنفسك: عيّنةٌ عشوائيّة (إثراء)', tool: el => { const N = 100, p = .4; el.innerHTML = '<div class="q">إثراء: مجتمعٌ من ١٠٠ طالبٍ يفضّلُ ٤٠٪ منهم الرياضة. اسحبْ عيّنةً عشوائيّةً وقارنْ نسبتَها بنسبةِ المجتمع.</div><div class="row"><button class="btn s sm" data-a="s10">عيّنةُ ١٠</button> <button class="btn s sm" data-a="s30">عيّنةُ ٣٠</button></div><div data-r="o" class="meta" aria-live="polite"></div>'; const run = n => { let c = 0; for (let i = 0; i < n; i++) if (Math.random() < p) c++; el.querySelector('[data-r="o"]').innerHTML = `في العيّنةِ (${A(n)}): ${A(c)} يفضّلونَ ← ${A(Math.round(c / n * 100))}٪ (نسبةُ المجتمعِ ${A(40)}٪)`; }; el.querySelector('[data-a="s10"]').onclick = () => run(10); el.querySelector('[data-a="s30"]').onclick = () => run(30); } }],
  examples: [
    W('مثال ١: عيّنةٌ دقيقة', 'لتحديد «نوعِ العصيرِ المفضّلِ عندَ الزبائن» تمَّ اختيارُ الأشخاص: العاشرِ ومضاعفاتِ العشرةِ ممّن يدخلونَ إلى المتجر، وقد فضّلَ سبعونَ شخصًا من المئةِ والخمسينَ الذين اختاروا عصيرَ البرتقال، فاستنتجَ البائعُ أنّ نصفَ الزبائنِ تقريبًا يفضّلونَ عصيرَ البرتقال. حدِّد ما إذا كانَ الاستنتاجُ دقيقًا أم لا، وبرِّر إجابتَك.', [S('الحلّ', 'الاستنتاجُ دقيق؛ حيثُ إنّ المجتمعَ هم الزبائن، والعيّنةُ كانتْ عشوائيّةً منتظمة، وهي عيّنةٌ غيرُ متحيّزة.')], { p: 84 }),
    W('مثال ٢: عيّنةٌ غيرُ دقيقة', 'لتحديد «ماذا يفضّلُ الشخصُ أن يعملَ في وقتِ فراغه»، تمَّ اختيارُ زبائنِ متجرٍ للتجهيزاتِ الرياضيّة، فوُجدَ أنّ ٨٥٪ منهم يفضّلونَ ممارسةَ الرياضة، وبذلك استُنتجَ أنّ معظمَ الناسِ يفضّلونَ ممارسةَ الرياضةِ في وقتِ فراغهم. حدِّد ما إذا كانَ الاستنتاجُ دقيقًا أم لا، وبرِّر إجابتَك.', [S('الحلّ', 'الاستنتاجُ غيرُ دقيق؛ لأنّه من الطبيعيِّ أن يفضّلَ زبائنُ المتجرِ الرياضيِّ ممارسةَ الرياضةِ أكثرَ في وقتِ فراغِهم، لذا فهي عيّنةٌ متحيّزة، وهي من نوعِ العيّنةِ الملائمة؛ لأنّ جميعَ الأشخاصِ الذين أُجريتْ عليهمُ الدراسةُ قد اختيروا من مكانٍ واحد.')], { p: 84 }),
    cfu(accQ('تحقّق من فهمك (أ): الشاعر المفضّل', 'سألتْ محطّةُ إذاعةٍ المستمعينَ عن الشاعرِ المفضّلِ لديهم من بينِ شاعرين، ففضّلَ ٧٢٪ منهم الشاعرَ الأوّل، فاستنتجتِ الإذاعةُ أنّ الشاعرَ الأوّلَ هو الذي سيفوزُ بجائزةِ أفضلِ شاعر. حدِّد ما إذا كانَ الاستنتاجُ دقيقًا أم لا.', false, 'الاستنتاجُ غيرُ دقيق؛ فمستمعو المحطّةِ الذين يجيبونَ طوعًا عيّنةٌ متحيّزة.', { p: 84 }), 84),
    cfu(accQ('تحقّق من فهمك (ب): جوائز المسرحيّة', 'لتوزيعِ جوائزَ على جمهورِ إحدى المسرحيّات، كُتبتْ جميعُ أرقامِ المقاعدِ في بطاقاتٍ ووُضعتْ في صندوقٍ وسُحبتِ البطاقاتُ الفائزةُ دونَ النظرِ إليها، فاستنتجَ وائلٌ أنّ لديه فرصةً جيّدةً مثلَ غيرِه للحصولِ على الجائزة. حدِّد ما إذا كانَ الاستنتاجُ دقيقًا أم لا.', true, 'الاستنتاجُ دقيق؛ فالسحبُ عشوائيٌّ فلكلِّ مقعدٍ الفرصةُ نفسُها.', { p: 84 }), 84),
    W('مثال ٣: مخازن', 'يبيعُ أحدُ المخازنِ أربعةَ أنواعٍ رئيسةٍ من الألعاب، ولمعرفةِ نوعِ الألعابِ المفضّلةِ قامَ موظّفُ المخزنِ بدراسةٍ إحصائيّةٍ على ٥٠ زبونًا عشوائيًّا، فكانتِ النتائجُ كما في الجدولِ المجاور، فإذا أرادَ المخزنُ طلبَ ٤٥٠ لعبةً جديدة، فكم يفضّلُ أن يكونَ عددُ الألعابِ الإلكترونيّة؟', [S('أوّلًا', 'العيّنةُ هنا عشوائيّةٌ بسيطة؛ لأنّه تمَّ اختيارُ الزبائنِ عشوائيًّا لذلك فإنّ العيّنةَ ممثّلة.'), S('ثانيًا', `نسبةُ الزبائنِ الذين يفضّلونَ الألعابَ الإلكترونيّةَ = ${A(25)}/${A(50)} = ${A(50)}٪؛ لذا أوجدْ ${A(50)}٪ من ${A(450)}: ${D1(0.5)} × ${A(450)} = ${A(225)}، فيكونُ على المخزنِ طلبُ ${A(225)} لعبةٍ إلكترونيّةً تقريبًا.`)], { html: freqTab([['ألعابٌ إلكترونيّة', 25], ['دراجاتٌ هوائيّة', 10], ['أحذيةُ تزلّج', 8], ['ألعابٌ ذهنيّة', 7]], 'النوع', 'العدد'), p: 85 }),
    cfu(pctQ('تحقّق من فهمك (جـ): سباحة', 'سألَ مدرّبُ سباحةٍ طلّابَه المتدرّبينَ إذا كانوا يرغبونَ في تدريباتٍ متقدّمةٍ في السباحة، فأبدى ٦٠٪ منهم رغبتَهم في ذلك، فإذا كانَ عددُ أعضاءِ النادي الرياضيِّ هو ٨٧٠ عضوًا، فما عددُ الأعضاءِ الراغبينَ في التدريباتِ المتقدّمةِ الذي يتوقّعُه المدرّب؟', 60, 870, { p: 85 }), 85)],
  ex: [['✍️ تأكّد', 85, [
    accQ('١', 'اختيرتْ ١٠٠ عائلةٍ من منطقةِ أبها عشوائيًّا، لتحديدِ معدّلِ صرفِ العائلةِ السعوديّةِ على الكهرباء، فأجابتْ ٨٥ عائلةً منهم بأنّهم ينفقونَ عليها أقلَّ من ٣٠٠ ريالٍ شهريًّا. فاستنتجَ الباحثُ أنّ معدّلَ صرفِ العائلةِ السعوديّةِ على الكهرباءِ أقلُّ من ٣٠٠ ريالٍ في الشهر. حدِّد ما إذا كانتِ الاستنتاجاتُ الآتيةُ دقيقةً أم لا، ووضّحْ إجابتَك.', false, 'الاستنتاجُ غيرُ دقيق؛ العيّنةُ من منطقةٍ واحدةٍ لا تمثّلُ العائلاتِ السعوديّةَ كلَّها فهي متحيّزة.', { p: 85 }),
    accQ('٢', 'اختيرَ شخصٌ عشوائيًّا من كلِّ دائرةٍ في شركةٍ لتحديدِ أولويّاتِ الموظّفين، فكانتِ الخدمةُ الصحّيّةُ أهمَّ الأولويّاتِ لـ ٦٧٪ منهم، فاستنتجَ المديرُ أنّ الخدمةَ الصحّيّةَ يجبُ أن تشملَ جميعَ الموظّفين.', true, 'الاستنتاجُ دقيق؛ العيّنةُ عشوائيّةٌ من كلِّ دائرةٍ (طبقيّةٌ) فهي غيرُ متحيّزة.', { p: 85 }),
    num('٣', 'حواسيب: عندما أرادَ خالدٌ شراءَ جهازِ حاسوب، اختارَ عيّنةً عشوائيّةً من زبائنِ متجرِ لبيعِ الحواسيب، وسجّلَ النتائجَ في الجدولِ المجاور (حاسوبٌ محمول ٧ ، حاسوبٌ منزليّ ٣). فإذا أجرى خالدٌ الدراسةَ على ١٥٠ شخصًا، فكم عددُ الذين فضّلوا الحواسيبَ المحمولة؟', 105, { html: freqTab([['حاسوبٌ محمول', 7], ['حاسوبٌ منزليّ', 3]], 'نوعُ الجهاز', 'العدد'), sol: [`${A(7)}/${A(10)} × ${A(150)} = ${A(105)}`], p: 85 })]],
  ['✍️ تدرّبْ وحلَّ المسائل', 86, [
    accQ('٤', 'لتقييمِ مدى صلاحيّةِ منتَج، قامَ صانعُو هواتفَ نقّالةٍ باختيارِ الهاتفِ الذي ترتيبُه ٥٠ ومضاعفاتِ الـ ٥٠ في خطِّ إنتاج، فوجدوا أنّه من بينِ ٢٠٠ هاتفٍ كانَ هناك ٤ هواتفَ تالفة، فاستنتجَ المديرُ من ذلكَ أنّ ٢٪ من الهواتفِ المنتَجةِ ستكونُ تالفة.', true, 'الاستنتاجُ دقيق؛ العيّنةُ منتظمةٌ (كلُّ هاتفٍ خمسين) فهي غيرُ متحيّزة، و ٤/٢٠٠ = ٢٪.', { p: 86 }),
    accQ('٥', 'أجرتْ نوالُ دراسةً إحصائيّةً على زميلاتِها في جماعةِ الفنونِ بالمدرسة؛ لتحديدِ عددِ الطالباتِ اللواتي سيشاركنَ في معرضِ الأشغالِ اليدويّة، فأبدتْ جميعُ صديقاتِها الرغبةَ في الاشتراك، لذا افترضتْ نوالُ أنّ جميعَ الطالباتِ في مدرستِها سيشتركنَ في المعرض.', false, 'الاستنتاجُ غيرُ دقيق؛ زميلاتُ جماعةِ الفنونِ عيّنةٌ ملائمةٌ متحيّزةٌ لا تمثّلُ جميعَ الطالبات.', { p: 86 }),
    accQ('٦', 'طلبتْ إحدى المجلّاتِ من قرّائِها تعبئةَ استبانةٍ وإعادتَها إليها لتحديدِ أفضلِ المناطقِ السياحيّةِ لديهم، فأبدى معظمُ القرّاءِ الذين أجابوا تفضيلَهم منطقةَ عسير، لذلك قرّرتِ المجلّةُ كتابةَ مقالٍ عن هذه المنطقة.', false, 'الاستنتاجُ غيرُ دقيق؛ القرّاءُ الذين يعيدونَ الاستبانةَ طوعًا عيّنةٌ متحيّزة.', { p: 86 }),
    accQ('٧', 'لمعرفةِ رأيِ الناسِ في أنظمةِ المرورِ الجديدة، تمَّ اختيارُ ٢٠ شخصًا عشوائيًّا من كلِّ مدينة، فتبيّنَ أنّ ٤٢٪ منهم لم يؤيّدوها (نعم ٣٠٪ ، لا ٤٢٪ ، غيرُ متأكّد ٢٨٪). لذلك استنتجَ المسؤولونَ أنّهم في حاجةٍ إلى حملةٍ لتوعيةِ المواطنينَ بهذه الأنظمة.', true, 'الاستنتاجُ دقيق؛ العيّنةُ عشوائيّةٌ من كلِّ مدينةٍ فهي غيرُ متحيّزة.', { html: freqTab([['نعم', '٣٠٪'], ['لا', '٤٢٪'], ['غيرُ متأكّد', '٢٨٪']], 'هل تؤيّدُ أنظمةَ المرورِ الجديدة؟', 'النسبة'), p: 86 }),
    accQ('٨', 'أرادتْ زينبُ شراءَ علبتَي لبنٍ مختلفتينِ لعملِ تجربة، فأغمضتْ عينيها واختارتْ واحدة، ثمَّ مشتْ خطوتينِ واختارتْ علبةً أخرى.', false, 'العيّنةُ ملائمةٌ وليستْ عشوائيّةً: العلبتانِ قريبتانِ من المكانِ نفسِه فلا تمثّلانِ كلَّ العلب، فهي متحيّزة.', { p: 86 }),
    accQ('٩', 'سألَ المعلّمُ طلبتَه الخمسةَ الجالسينَ في الصفِّ الأماميِّ في غرفةِ الصفِّ عن رغبتِهم في الاشتراكِ في يومِ النشاطِ المدرسيّ، فأجابوا بالموافقة. فاستنتجَ من ذلكَ أنّ جميعَ طلّابِ المدرسةِ سيشاركونَ في يومِ النشاط.', false, 'الاستنتاجُ غيرُ دقيق؛ خمسةُ طلّابٍ جالسونَ في مكانٍ واحدٍ عيّنةٌ ملائمةٌ صغيرةٌ متحيّزة.', { p: 86 }),
    predQ('١٠', 'أخبار: اختارَ مشرفُ المقصفِ المدرسيِّ الطالبَ الذي ترتيبُه ١٠ ومضاعفاتِ الـ ١٠ في طابورِ المقصفِ المدرسيّ، ثمَّ سألَهم عن الطريقةِ المناسبةِ لديهم للاطّلاعِ على الأخبارِ المحلّيّة، فكانتِ النتائجُ كما في الجدولِ المجاور. إذا كانَ عددُ طلّابِ المدرسةِ ٦٨٠، فكم تتوقّعُ أن يكونَ عددُ الذين يفضّلونَ الاطّلاعَ على المواقعِ الإلكترونيّةِ لمعرفةِ الأخبارِ المحلّيّة؟', 16, 36, 680, { html: freqTab([['المواقعُ الإلكترونيّة', 16], ['الصحف', 12], ['المذياع', 5], ['أحاديثُ الناس', 3]], 'الأسلوب', 'العدد'), sol: [`${A(16)}/${A(36)} × ${A(680)} = ${D1(r2(16 / 36 * 680))} ≈ ${A(302)}`], p: 86 })]],
  ['✍️ تدرّبْ وحلَّ المسائل (تابع)', 87, [
    predQ('١١', 'سفر: أُجريتْ دراسةٌ عشوائيّةٌ على أشخاصٍ في مركزٍ تجاريّ، فأظهرتْ أنّ ٢٢ منهم يفضّلونَ السفرَ مع العائلةِ بالسيّارة و ١٨ يفضّلونَ السفرَ بالطائرة و ٤ يفضّلونَ السفرَ بالحافلة، فكم تتوقّعُ أن يكونَ عددُ الأشخاصِ الذين يفضّلونَ السفرَ بالطائرةِ من الأشخاصِ الـ ٥٠٠ الذين أُجريتْ عليهمُ الدراسة؟', 18, 44, 500, { sol: [`${A(18)}/${A(44)} × ${A(500)} = ${D1(r2(18 / 44 * 500))} ≈ ${A(205)}`], p: 87 }),
    modelQ('١٢', 'مطارات: أرادتْ إدارةُ أحدِ المطاراتِ إنشاءَ مقهى إنترنت في قاعةِ القادمين، فأجرتْ دراسةً على ٥٠٠ مسافرٍ في المطارِ عشوائيًّا، فاعتبرَ ٤٢٥ منهم أنّ إنشاءَ المقهى فكرةٌ جيّدة، فهل يجبُ على إدارةِ المطارِ اعتمادُ هذه الفكرة؟ وضّحْ إجابتَك.', 'نعم؛ العيّنةُ عشوائيّةٌ فهي غيرُ متحيّزة، ونسبةُ التأييدِ ٤٢٥/٥٠٠ = ٨٥٪ مرتفعة.', { p: 87 }),
    modelQ('١٣', 'نشاطات: أرادَ بشّارٌ إجراءَ دراسةٍ إحصائيّةٍ على الطلّابِ الراغبينَ في المشاركةِ في أنشطةِ المدرسة، صِفْ طريقةَ اختيارِ عيّنةٍ صادقةٍ ينبغي استعمالُها.', 'عيّنةٌ غيرُ متحيّزة، مثل: اختيارُ ٣٠ طالبًا عشوائيًّا من سجلِّ أسماءِ طلّابِ المدرسةِ كلِّهم (أو كلِّ طالبٍ عاشرٍ في القائمة).', { p: 87 }),
    num('١٤', 'أقراصٌ مدمجة: يوضّحُ الجدولُ المجاورُ استجابةَ ١٠٠٠ زبونٍ بخصوصِ أنواعِ الأقراصِ المدمجةِ المفضّلةِ لديهم. اعتمادًا على نتائجِ الدراسةِ الإحصائيّة، إذا قامَ التاجرُ بطلبِ ٢٥٠٠ قرصٍ مدمجٍ من مختلفِ الأنواع، فما عددُ أقراصِ الألعابِ التي عليهِ أن يطلبَها؟', 850, { html: chartSVG(CDS, { kind: 'bar', labels: true, step: 100, title: 'أنواعُ الأقراصِ المدمجةِ المفضّلة' }), sol: ['٣٤٠/١٠٠٠ × ٢٥٠٠ = ٨٥٠ (القيمُ مقروءةٌ من الشكل؛ مجموعُها ٧٦١ وفي الكتابِ ١٠٠٠ زبون)'], p: 87 }),
    accQ('١٥', 'أقراصٌ مدمجة: اعتمادًا على نتائجِ الدراسةِ الإحصائيّة، استنتجَ التاجرُ أنّ ٢٥٪ من الزبائنِ سيشترونَ أقراصَ المسابقاتِ أو المغامرات، فهل هذا الاستنتاجُ دقيق؟ وضّحْ إجابتَك.', true, 'نعم؛ (١٣٥ + ١٠٦) ÷ ١٠٠٠ = ٢٤٫١٪ وهي قريبةٌ من ٢٥٪، فالاستنتاجُ دقيق.', { p: 87 }),
    ch('١٦', 'دراساتٌ إحصائيّة: يمكنُ اعتبارُ الدراسةِ الإحصائيّةِ متحيّزةً إذا كانتْ تحتوي على كلماتٍ لها تأثيرٌ في استجابةِ الأشخاص. وضّحْ إذا كانَ السؤالُ متحيّزًا أم لا: «نظرًا للازدحامِ السكّانيّ، هل هناكَ ضرورةٌ لبناءِ مدرسةٍ جديدة؟»', ['متحيّز', 'غيرُ متحيّز'], 0, { sol: ['العبارةُ «نظرًا للازدحامِ السكّانيّ» توجّهُ الإجابةَ نحوَ «نعم» فالسؤالُ متحيّز.'], p: 87 }),
    ch('١٧', 'وضّحْ إذا كانَ السؤالُ متحيّزًا أم لا: «ما نوعُ الطعامِ الذي تفضّلُ تناولَه عندَ مشاهدةِ التلفاز؟»', ['متحيّز', 'غيرُ متحيّز'], 1, { sol: ['سؤالٌ محايدٌ لا يحتوي كلماتٍ توجّهُ الإجابة فهو غيرُ متحيّز.'], p: 87 }),
    ch('١٨', 'وضّحْ إذا كانَ السؤالُ متحيّزًا أم لا: قرأتَ كتابَ «صورٌ من حياةِ الصحابة» المحبَّبَ إلى الناس، فهل أحببتَ هذا الكتاب؟', ['متحيّز', 'غيرُ متحيّز'], 0, { sol: ['عبارةُ «المحبَّبِ إلى الناس» توجّهُ الإجابةَ نحوَ «نعم» فالسؤالُ متحيّز.'], p: 87 }),
    ch('١٩', 'وضّحْ إذا كانَ السؤالُ متحيّزًا أم لا: «اذكرْ فريقَ كرةِ القدمِ المفضّلَ لديك.»', ['متحيّز', 'غيرُ متحيّز'], 1, { sol: ['سؤالٌ مباشرٌ بلا كلماتٍ مؤثّرة فهو غيرُ متحيّز.'], p: 87 }),
    modelQ('٢٠', 'تحدٍّ: كيفَ يمكنُ للكلماتِ المستعملةِ في السؤالِ ونبرةِ الصوتِ أن تؤثّرَ في الأشخاصِ المشتركينَ في الدراسةِ الإحصائيّة؟ أعطِ مثالينِ على الأقلّ.', 'تجعلُ المشاركَ يميلُ إلى إجابةٍ معيّنة؛ مثل: «الرائع» ، «السيّئ» ، «ألا توافق» ، «من المؤكّد أنّ…»، ونبرةُ الصوتِ المتحمّسةُ أو الساخرةِ تفعلُ الأثرَ نفسَه.', { tag: 'مسائل مهارات التفكير العليا', p: 87 }),
    modelQ('٢١', 'اكتبْ: قارنْ بينَ إجراءِ الدراسةِ الإحصائيّةِ والاحتمالِ التجريبيّ.', 'الدراسةُ الإحصائيّةُ تجمعُ بياناتٍ من عيّنةِ مجتمعٍ موجودٍ لتتنبّأَ بسلوكِه، أمّا التجربةُ فنُجريها نحنُ ونكرّرُها لحسابِ الاحتمالِ التجريبيّ.', { tag: 'اكتبْ', p: 87 })]],
  ['🎯 تدريبٌ على الاختبار', 88, [
    ch('٢٢', 'أجرتْ خديجةُ دراسةً مسحيّةً حولَ المادّةِ المفضّلةِ عندَ طالباتِ مدرستِها، فسألتْ جميعَ طالباتِ النادي الأدبيِّ في المدرسة، وكانتِ النتائجُ كما في الجدول (لغتي ١٢ ، رياضيّات ٥ ، علوم ٣ ، دراساتٌ اجتماعيّة ٨). ووفقًا لهذه النتائجِ استنتجتْ أنّ مادّةَ لغتي هي المادّةُ المفضّلةُ عندَ طالباتِ مدرستِها. لماذا يُعدُّ هذا الاستنتاجُ غيرَ دقيق؟', ['طالباتُ النادي الأدبيِّ يجتمعنَ في أيّامٍ محدّدةٍ فقط', 'يجبُ على خديجةَ أن تسألَ طالباتِ فصلِها فقط', 'يجبُ إجراءُ الدراسةِ يوميًّا خلالَ أسبوع', 'العيّنةُ لا تمثّلُ طالباتِ المدرسة'], 3, { sol: ['طالباتُ النادي الأدبيِّ عيّنةٌ ملائمةٌ متحيّزةٌ لا تمثّلُ جميعَ طالباتِ المدرسة ← د'], p: 88 }),
    ch('٢٣', 'حدّدَ سلمانُ أنّ ٦٠٪ من طلّابِ الصفِّ الثاني المتوسّطِ يُحضرونَ معهم مظلّاتِهم عندما تتوقّعُ الهيئةُ العامّةُ للأرصادِ سقوطَ الأمطار. إذا علمتَ أنّ عددَ طلّابِ الصفِّ الثاني المتوسّطِ في مدرسةِ سلمانَ هو ١٥٠ طالبًا، فأيُّ الجملِ الآتيةِ لا تتّفقُ مع بياناتِ سلمان؟', ['أقلُّ من ٢/٥ طلّابِ الثاني المتوسّطِ يُحضرونَ مظلّاتِهم في الأيّامِ التي يُتوقَّعُ سقوطُ الأمطارِ فيها', '٩٠ طالبًا من طلّابِ الثاني المتوسّطِ يُحضرونَ مظلّاتِهم في الأيّامِ التي يُتوقَّعُ سقوطُ المطرِ فيها', 'أكثرُ من ١/٢ طلّابِ الثاني المتوسّطِ يُحضرونَ مظلّاتِهم في الأيّامِ التي يُتوقَّعُ سقوطُ الأمطارِ فيها', '٦٠ طالبًا من طلّابِ الثاني المتوسّطِ لا يُحضرونَ مظلّاتِهم في الأيّامِ التي يُتوقَّعُ سقوطُ الأمطارِ فيها'], 0, { sol: ['٦٠٪ × ١٥٠ = ٩٠ يُحضرون و ٦٠ لا يُحضرون؛ و ٦٠٪ أكبرُ من ٢/٥ = ٤٠٪ فالعبارةُ (أ) لا تتّفقُ مع البيانات.'], p: 88 })]],
  ['🔁 مراجعةٌ تراكميّة', 88, [
    cq('٢٤', 'بيتزا: يقدّمُ مطعمٌ للبيتزا حجمينِ مختلفينِ منها، وأحدَ نوعينِ من الجبن، وأربعةَ أنواعٍ مختلفةٍ من الإضافات. استعملْ استراتيجيّةَ تمثيلِ المسألةِ لإيجادِ عددِ خياراتِ البيتزا التي يقدّمُها هذا المطعم. (الدرس ٧-٤)', [2, 2, 4], { p: 88 }),
    exp('٢٥', 'كرةُ سلّة: في أثناءِ التدريب، سجّلَ محمّدٌ ٨٠ هدفًا من ١٠٠ رميةٍ حرّةٍ في لعبةِ كرةِ السلّة. ما الاحتمالُ التجريبيُّ لأن يسجّلَ محمّدٌ من ضربةٍ حرّة؟ (الدرس ٧-٣)', 80, 100, { p: 88 })]]],
  gens: ['psamp', 'ppred'] };
units['7-5'].ex.forEach(g => { g[2] = g[2].flat().filter(Boolean); });
Object.assign(G, { psamp: () => { const o = pick([['سؤالُ كلِّ شخصٍ عاشرٍ يدخلُ المركزَ التجاريّ', 1, 'عيّنةٌ منتظمة'], ['سؤالُ أصدقائِك المقرّبينَ فقط', 0, 'عيّنةٌ ملائمة متحيّزة'], ['سحبُ ٣٠ اسمًا عشوائيًّا من سجلِّ المدرسة', 1, 'عيّنةٌ عشوائيّة'], ['نشرُ استبيانٍ يجيبُ عنه من يشاء', 0, 'استجابةٌ طوعيّة متحيّزة'], ['اختيارُ طالبٍ عشوائيًّا من كلِّ صفّ', 1, 'عيّنةٌ طبقيّة']]); return accQ('', `هل العيّنةُ دقيقة؟ ${o[0]}.`, !!o[1], o[2], { skill: 'psamp' }); } });
GN.psamp = 'العيّناتُ الدقيقةُ والمتحيّزة';

/* ═════════ اختبار الفصل (ص ٨٩) ═════════ */
const BOX = [['زرقاء', 4], ['حمراء', 7], ['صفراء', 6], ['خضراء', 8], ['بيضاء', 3]];
const boxTab = freqTab(BOX, 'اللون', 'العدد');
const bx = (n) => BOX.find(b => b[0] === n)[1];
const bxD = (tag, text, a, b, o = {}) => { const x1 = a.reduce((s, n) => s + bx(n), 0), x2 = b.reduce((s, n) => s + bx(n), 0) - (a.join() === b.join() && a.length === 1 ? 1 : 0); return dep(tag, 'صندوقٌ فيه ٤ كراتٍ زرقاء و ٧ حمراء و ٦ صفراء و ٨ خضراء و ٣ بيضاء (٢٨ كرة). سُحبتْ كرتانِ بلا إرجاع. ' + text, x1, 28, x2, 27, { html: boxTab, p: 89, ...o }); };
const DOC = [['٠–١٠', 38], ['١١–٢٠', 26], ['٢١–٤٠', 10], ['أكثرُ من ٤٠', 6]];
units.t7c = { kind: 'test', title: 'اختبار الفصل', idea: 'أراجعُ كلَّ ما تعلّمتُه في الفصلِ السابع.',
  ex: [['📝 اختبارُ الفصل', 89, [
    cq('١', 'شعار: ترغبُ إحدى الشركاتِ في تصميمِ شعارٍ لها، فإذا كانَ لديها الخياراتُ: ٥ خلفيّاتٍ مختلفة ، ٣ ألوان ، ٢ إطارٌ خارجيّ ، فبكم طريقةٍ مختلفةٍ يمكنُ تصميمُ الشعار؟', [5, 3, 2], { p: 89 }),
    ch('٢', 'موسى وإبراهيمُ ضمنَ طلّابِ الفصلِ الستّةِ الراغبينَ في الانضمامِ للنشاطِ المدرسيّ، فإذا اختارتِ المدرسةُ طالبينِ منهم عشوائيًّا، فما احتمالُ أن يتمَّ اختيارُ موسى وإبراهيمَ معًا؟', ['١/٣', '١/١٥', '١/٣٠', '١/٦٠'], 1, { sol: ['اختيارُ طالبينِ من ستّةٍ دونَ ترتيب: عددُ الأزواجِ الممكنةِ ٦ × ٥ ÷ ٢ = ١٥ ، وهناك زوجٌ واحدٌ مناسب ← ١/١٥ ← ب'], p: 89 }),
    bxD('٣', 'ما احتمالُ أن تكونَ الكرتانِ زرقاوين؟', ['زرقاء'], ['زرقاء']),
    bxD('٤', 'ما احتمالُ أن تكونَ الأولى حمراءَ والثانيةُ بيضاء؟', ['حمراء'], ['بيضاء']),
    bxD('٥', 'ما احتمالُ أن تكونَ الأولى بيضاءَ والثانيةُ خضراء؟', ['بيضاء'], ['خضراء']),
    dep('٦', 'ما احتمالُ أن تكونَ الكرتانِ غيرَ صفراوينِ وغيرَ حمراوين؟ (الباقي ١٥ كرةً: زرقاء ٤ ، خضراء ٨ ، بيضاء ٣)', 15, 28, 14, 27, { html: boxTab, sol: ['١٥/٢٨ × ١٤/٢٧ = ٢١٠/٧٥٦ = ٥/١٨'], p: 89 }),
    exp('٧', 'رُميتْ قطعتانِ ٢٠ مرّة: بلا شعار ٤ مرّات ، شعارٌ واحد ٩ ، شعاران ٧. ما الاحتمالُ التجريبيُّ لظهورِ شعارين؟', 7, 20, { p: 89 }),
    exp('٨', 'ما الاحتمالُ التجريبيُّ لظهورِ شعارٍ واحدٍ فقط؟', 9, 20, { p: 89 }),
    treeQ('٩', 'ارسمْ شجرةً لنواتجِ رميِ قطعتينِ نقديّتين.', [['كتابة', 'شعار'], ['كتابة', 'شعار']], { p: 89 }),
    modelQ('١٠', 'قارنْ بينَ الاحتمالِ التجريبيِّ لشعارينِ (٧/٢٠) والنظريِّ (١/٤).', 'التجريبيُّ ٧/٢٠ = ٣٥٪ أكبرُ من النظريِّ ١/٤ = ٢٥٪ بفارقِ ١٠٪ بسببِ الصدفةِ في ٢٠ محاولةً فقط.', { p: 89 }),
    cq('١١', 'ملابس: لدى متجرٍ قمصانٌ بأحجامٍ مختلفة: كبير ، متوسّط ، صغير ، وبألوانٍ مختلفة: أزرق وأسود وأبيض. فما عددُ أنواعِ القمصانِ الموجودةِ في المتجر؟', [3, 3], { p: 89 }),
    predQ('١٢', 'أطبّاءٌ: عددُ ساعاتِ المناوبةِ لـ ٨٠ طبيبًا: ٠–١٠: ٣٨ ، ١١–٢٠: ٢٦ ، ٢١–٤٠: ١٠ ، أكثرُ من ٤٠: ٦. كم من ٨٦٤ طبيبًا يُتوقَّعُ أن تكونَ مناوبتُه ٢١–٤٠ ساعة؟', 10, 80, 864, { html: freqTab(DOC, 'الساعات', 'عددُ الأطباء'), p: 89 }),
    ch('١٣', 'أرادَ المعلّمُ معرفةَ رغبةِ طلّابِ الصفِّ في المشاركةِ بزيارةِ المتحف. فما الطريقةُ التي يستعملُها للدراسةِ الإحصائيّةِ لتكونَ صادفة (دقيقة)؟', ['يسألُ الطلّابَ المشاركينَ في النادي الفنّيّ', 'يسألُ أهالي الطلّاب', 'يسألُ الطلّابَ الذين ترتيبُهم العاشرُ ومضاعفاتُ العشرةِ من الصفّ', 'يقومُ بالإعلانِ عن الرحلةِ ويطلبُ إلى الطلّابِ أن يخبروه عن آرائهم'], 2, { sol: ['اختيارُ كلِّ عاشرٍ من قائمةِ الصفِّ عيّنةٌ منتظمةٌ غيرُ متحيّزة ← جـ'], p: 89 }),
    modelQ('١٤', 'سُئلَ جمهورٌ في مباراةِ كرةِ طائرةٍ فأجابَ ٧٢٪ بأنّ الكرةَ الطائرةَ أفضلُ رياضة. هل الاستنتاجُ بأنّ معظمَ الناسِ يفضّلونَها صحيح؟', 'لا؛ العيّنةُ متحيّزةٌ لأنّها اختيرتْ من جمهورِ مباراةِ كرةِ طائرة.', { p: 89 })]]], gens: [] };
units.t7c.ex.forEach(g => { g[2] = g[2].flat(); });

/* ═════════ الاختبار التراكمي (٧) ═════════ */
const JUICE = [['برتقال', 3], ['ليمون', 12], ['أناناس', 6], ['تفّاح', 3]];
units.t7x = { kind: 'test', title: 'الاختبار التراكمي (٧)', idea: 'اختبارٌ تراكميٌّ على الفصلينِ ٦ و ٧ بصيغةِ الاختبارات المعياريّة.',
  ex: [['📝 الاختبارُ التراكميّ', 90, [
    ch('١', 'سألَ ماجدٌ طلّابَ فصلِه عن أنواعِ العصائرِ المفضّلةِ لديهم (برتقال ٣ ، ليمون ١٢ ، أناناس ٦ ، تفّاح ٣). أيُّ التمثيلاتِ الآتيةِ يعرضُ هذه البيانات؟', ['أ: أناناس ٥٠٪ ، ليمون ٢٥٪ ، برتقال ١٢٫٥٪ ، تفّاح ١٢٫٥٪', 'ب: ليمون ٤٠٪ ، أناناس ٢٥٪ ، تفّاح ٢٠٪ ، برتقال ١٥٪', 'جـ: ليمون ٤٠٪ ، برتقال ٢٥٪ ، أناناس ٢٠٪ ، تفّاح ١٥٪', 'د: ليمون ٥٠٪ ، أناناس ٢٥٪ ، برتقال ١٢٫٥٪ ، تفّاح ١٢٫٥٪'], 3, { html: freqTab(JUICE, 'العصير', 'العدد') + crop(90, [540, 610, 920, 1065], 'التمثيلاتُ الأربعةُ في الكتاب (ص ٩٠)', 560), sol: ['المجموع ٢٤: ليمون ١٢/٢٤ = ٥٠٪ ، أناناس ٦/٢٤ = ٢٥٪ ، برتقال ٣/٢٤ = ١٢٫٥٪ ، تفّاح ٣/٢٤ = ١٢٫٥٪ ← د'], p: 90 }),
    ch('٢', 'كانَ معدّلُ درجاتِ دعاءَ في الرياضيّاتِ ٨٢. أيُّ الطالباتِ فيما يأتي لها المعدّلُ نفسُه؟', ['آمنة: مجموعُ درجاتِها ٤٩٢ في ٦ اختبارات', 'رغد: مجموعُ درجاتِها ٣٥٢ في ٤ اختبارات', 'إيناس: مجموعُ درجاتِها ٤٦٨ في ٦ اختبارات', 'زينة: مجموعُ درجاتِها ٣٤٤ في ٤ اختبارات'], 0, { sol: ['٤٩٢ ÷ ٦ = ٨٢ ، ٣٥٢ ÷ ٤ = ٨٨ ، ٤٦٨ ÷ ٦ = ٧٨ ، ٣٤٤ ÷ ٤ = ٨٦ ← آمنة'], p: 90 }),
    ch('٣', 'إذا كانَ احتمالُ أن يسجّلَ رائدٌ هدفًا في مباراةٍ هو ٣/٥ ، فكم هدفًا تتوقّعُ أن يسجّلَ في ٦٠ مباراة؟', ['٥٠', '٣٦', '٣٠', '٢٤'], 1, { sol: ['٣/٥ × ٦٠ = ٣٦ ← ب'], p: 90 }),
    ch('٤', 'يوضّحُ الجدولُ في الكتابِ جميعَ النواتجِ الممكنةِ لثلاثةِ مفاتيحَ كهربائيّةٍ (مفتوحٌ أو مغلق). إذا اختيرتْ عيّنةٌ عشوائيّةٌ، فأيُّ العباراتِ صحيحة؟', ['احتمالُ أن تكونَ المفاتيحُ الكهربائيّةُ كلُّها مفتوحةً هو الاحتمالُ نفسُه لأن تكونَ كلُّها مغلقة', 'احتمالُ أن يكونَ مفتاحٌ كهربائيٌّ واحدٌ مفتوحًا أكبرُ من احتمالِ أن يكونَ هناك مفتاحانِ مفتوحان', 'احتمالُ أن يكونَ لمفتاحينِ النتائجُ نفسُها بالضبطِ هو ١/٢', 'احتمالُ أن يكونَ مفتاحٌ واحدٌ على الأقلِّ مفتوحًا أكبرُ من احتمالِ أن يكونَ مفتاحٌ واحدٌ على الأقلِّ مغلقًا'], 0, { html: crop(91, [525, 300, 815, 495], 'جدولُ نواتجِ المفاتيحِ الثلاثة (ص ٩١)', 360), sol: ['النواتجُ ٨: مفتوحةٌ كلُّها ١/٨ ومغلقةٌ كلُّها ١/٨ ← أ صحيحة. مفتاحٌ مفتوحٌ واحد ٣/٨ ومفتاحانِ مفتوحان ٣/٨ فـ ب خاطئة. تطابقُ مفتاحينِ بالضبط (والثالثُ مختلف) ٦/٨ = ٣/٤ فـ ج خاطئة. على الأقلِّ مفتوحٌ ٧/٨ وعلى الأقلِّ مغلقٌ ٧/٨ فـ د خاطئة.'], p: 91 }),
    predQ('٥', 'في عيّنةٍ ٣٢ شخصًا فضّلَ ١٤ منهم رياضةً ما. كم يُتوقَّعُ أن يفضّلَها من ٨٨٠ شخصًا؟', 14, 32, 880, { sol: [`${A(14)}/${A(32)} × ${A(880)} = ${A(385)}`], p: 90 })]],
  ['📝 الاختبارُ التراكميّ (تابع)', 91, [
    (() => { const html = 'علبةٌ فيها (١٥) قطعةَ كعكٍ متماثلة، ٥ منها محشوّةٌ بالمكسّرات و ٥ بالتمر و ٥ بالعسل. سُحبتْ كعكتانِ عشوائيًّا بلا إرجاع.'; return [
      dep('٦ (أ)', html + ' ما احتمالُ أن تكونَ كلتاهما بالمكسّرات؟', 5, 15, 4, 14, { sol: ['٥/١٥ × ٤/١٤ = ٢٠/٢١٠ = ٢/٢١'], p: 91 }),
      dep('٦ (ب)', 'ما احتمالُ سحبِ كعكةٍ محشوّةٍ بالعسلِ من الكعكِ المتبقّي في العلبةِ بعدَ سحبِ كعكتينِ محشوّتينِ بالمكسّرات؟', 5, 13, 1, 1, { sol: ['الباقي ١٣ كعكةً منها ٥ بالعسل ← ٥/١٣'], p: 91 })]; })(),
    modelQ('جدولُ المساعدة', 'إذا لم تستطعْ حلَّ السؤال فارجعْ إلى الدرس: س١ ← ٦-٣ ، س٢ ← ٦-٤ ، س٣ ← ٧-٣ ، س٤ ← ٧-٢ ، س٥ ← ٧-٥ ، س٦ ← ٧-٢.', 'ارجعْ إلى الدروسِ المذكورةِ في الجدول.', { p: 91, tag: 'مساعدة' })]]], gens: [] };
units.t7x.ex.forEach(g => { g[2] = g[2].flat(); });
export default { units, gens: G, gnames: GN, skills: GN };
