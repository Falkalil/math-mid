// أدواتُ الصفّ الثالث المتوسط: عرضُ المعادلات، المستوى الإحداثيّ، فاحصُ حلولِ المعادلات، ومعاملُ الجبر التفاعليّة
import { AR, fmt, toW, rnd, pick, shuf, ansInput, parseNum } from './mathkit.js';
import { evalExpr, parseFrac } from './algebra.js';
import { $, $$, star, toast, fnq, mcq, ch, open, num, tbl, fld } from './engine.js';

/* ═════════ عرضُ المعادلاتِ والمتباينات ═════════
   الصيغة: أرقامٌ لاتينيّة، {أ;ب} كسرٌ مُكدّس، |…| قيمةٌ مطلقة، ^ أسّ، <= >= أقلُّ/أكبرُ من أو يساوي */
const OPS = { '+': '+', '-': '−', '−': '−', '*': '×', '×': '×', '/': '÷', '÷': '÷', '=': '=', '<': '<', '>': '>', '≤': '≤', '≥': '≥', '≠': '≠' };
function tk(s) {
  s = String(s).replace(/<=/g, '≤').replace(/>=/g, '≥').replace(/!=/g, '≠');
  let h = '', m; const re = /\s*(\d+(?:\.\d+)?|[ء-ي]ـ?|[+\-−*×/÷=<>≤≥≠]|[()\[\]|]|\^\d+|\{[^{}]*\}|∅)/gy; re.lastIndex = 0;
  let prev = '';
  while ((m = re.exec(s))) {
    const t = m[1];
    if (/^\d/.test(t)) h += `<b class="n">${AR(t)}</b>`;
    else if (/^[ء-ي]/.test(t)) h += `<b class="n v">${t === 'ج' ? 'جـ' : t === 'ه' ? 'هـ' : t}</b>`;
    else if (t[0] === '^') h += `<sup>${AR(t.slice(1))}</sup>`;
    else if (t[0] === '{') { const [a, b] = t.slice(1, -1).split(';'); h += `<span class="fr"><b>${tk(a)}</b><b>${tk(b)}</b></span>`; }
    else if (t === '(' || t === ')' || t === '[' || t === ']') h += `<i class="pr">${t === '[' ? '(' : t === ']' ? ')' : t}</i>`;
    else if (t === '|') h += '<i class="pr abs">|</i>';
    else if (t === '∅') h += '<b class="n">∅</b>';
    else if ((t === '-' || t === '−') && (prev === '' || /^[-−+*×\/÷=<>≤≥≠(\[]$/.test(prev))) h += '<i class="op neg">−</i>';
    else h += `<i class="op">${OPS[t]}</i>`;
    prev = t;
  }
  return h;
}
export const Q = s => `<span class="mx">${tk(s)}</span>`;
/* حلّ معادلةٍ خطيّةٍ بمتغيّرٍ واحد: { k: 'one'|'none'|'all', x } — تُكتبُ المعادلةُ بالصيغةِ البرمجيّة (ضربٌ ضمنيّ مسموح) */
export function solveLin(eq, v = 'س') {
  const [L, Rr] = eq.split('='); const f = s => evalExpr(L, { [v]: s }) - evalExpr(Rr, { [v]: s });
  const c = f(0), a = f(1) - c; if (Math.abs(a) < 1e-9) return Math.abs(c) < 1e-9 ? { k: 'all' } : { k: 'none' };
  return { k: 'one', x: Math.round(-c / a * 1e9) / 1e9 };
}
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a);
export function fracText(x) { if (Number.isInteger(x)) return AR(x < 0 ? '−' + (-x) : x); for (let d = 2; d <= 24; d++) { const n = Math.round(x * d); if (Math.abs(n / d - x) < 1e-9) { const g = gcd(n, d); return (n < 0 ? '−' : '') + `<span class="fr"><b>${AR(Math.abs(n) / g)}</b><b>${AR(d / g)}</b></span>`; } } return fmt(x); }
const NONE = /^(لا|∅|فاي|لايوجد)/, ALL = /(جميع|كل|متطابق|الحقيقي|ح$)/;
/** سؤالُ «حُلَّ المعادلة»: يقبلُ عددًا أو كسرًا، و«لا يوجد حل» و«جميع الأعداد الحقيقية» */
export function solQ(tag, eq, o = {}) {
  const v = o.v || 'س', S = solveLin(eq, v), [L, Rr] = eq.split('=');
  const show = S.k === 'none' ? 'لا يوجد حل (∅)' : S.k === 'all' ? 'جميع الأعداد الحقيقية (متطابقة)' : `${v} = ${fracText(S.x)}`;
  const judge = raw => { raw = toW(String(raw)).replace(/[−–]/g, '-').replace(/\s+/g, ' ').trim().replace(/^[ء-ي]ـ?\s*=\s*/, '').replace(/\{|\}/g, '');
    if (S.k === 'none') return { ok: NONE.test(raw.replace(/ /g, '')) || /لا يوجد/.test(raw), msg: /^-?[\d.\/]+$/.test(raw) ? 'جرّبْ تعويضَ هذا العددِ في المعادلة: هل يتساوى الطرفان؟' : '' };
    if (S.k === 'all') return { ok: ALL.test(raw), msg: 'جرّبْ أكثرَ من عددٍ في المعادلة، ماذا تلاحظ؟' };
    const f = parseFrac(raw); if (!f) return { empty: true, msg: 'اكتبِ العددَ أو الكسرَ (مثل ٣/٢) أو «لا يوجد حل».' };
    const ok = Math.abs(f.v - S.x) < 1e-6; return { ok, msg: ok ? '' : /[^\d.\/\- ]/.test(raw) ? '' : 'عوّضْ إجابتَك في المعادلةِ الأصليّة وتحقّقْ.' }; };
  return fnq(tag, o.text || `حُلَّ المعادلة: ${Q(o.disp || eq)}`, judge, show, { kp: 'num', ph: 'مثل: ٣ أو ٣/٢', hints: ['استعملِ العمليّاتِ العكسيّةَ على طرفَي المعادلةِ لعزلِ المتغيّر.'], sol: o.sol || solSteps(eq, S, v), ...o, sol: o.sol || solSteps(eq, S, v) });
}
export function solSteps(eq, S, v = 'س') {
  if (S.k === 'none') return [`${Q(eq)} ← بعدَ التبسيطِ يصبحُ الطرفانِ غيرَ متساويين دائمًا، فلا يوجدُ حلّ: ∅`];
  if (S.k === 'all') return [`${Q(eq)} ← بعدَ التبسيطِ يتساوى الطرفانِ دائمًا، فالمعادلةُ متطابقةٌ وحلُّها جميعُ الأعدادِ الحقيقية`];
  const [L, Rr] = eq.split('='); const chk = evalExpr(L, { [v]: S.x });
  return [`${v} = ${fracText(S.x)}`, `التحقّق: نعوّضُ ${fracText(S.x)} في المعادلة: الطرفُ الأيمنُ = ${fmt(chk)} = الطرفُ الأيسر ✓`];
}
/** جدولُ خطواتِ حلٍّ كما في الكتاب: صفوفٌ [العبارة، السبب] */
export const stepTbl = rows => `<table class="tb stp">${rows.map(([e, w]) => `<tr><td class="eq">${Q(e)}</td><td class="why">${w}</td></tr>`).join('')}</table>`;
/** سؤالُ معادلةِ مستقيمٍ مكتوبةٍ بصيغةِ ص = م س + ب (يقبلُ أيَّ صيغةٍ مكافئة) */
export function lineQ(tag, text, m, b, o = {}) {
  const vx = o.x || 'س', vy = o.y || 'ص';
  const judge = raw => { raw = toW(String(raw)).replace(/[−–]/g, '-').replace(/\s+/g, ''); const p = raw.split('='); if (p.length !== 2) return { empty: true, msg: `اكتبْ المعادلةَ هكذا: ${vy} = ${vx.repeat(1)} …` };
    const L = p[0] === vy ? p[1] : p[1] === vy ? p[0] : null; if (!L) return { empty: true, msg: `اعزلْ ${vy} في طرفٍ واحد.` };
    try { const g = s => evalExpr(L, { [vx]: s }); const ok = [0, 1, 2, -3].every(s => Math.abs(g(s) - (m * s + b)) < 1e-6); return { ok, msg: ok ? '' : 'راجعْ الميلَ والمقطع.' }; } catch (e) { return { empty: true, msg: 'تأكّدْ من كتابةِ المعادلة.' }; } };
  return fnq(tag, text, judge, lineText(m, b, vx, vy), { kp: 'num', ph: 'مثل: ص = ٢س + ٣', ...o });
}
export const lineEq = (m, b, x = 'س', y = 'ص') => { const mm = m === 1 ? '' : m === -1 ? '-' : (Number.isInteger(m) ? m : m); const t = m === 0 ? '' : `${mm}${x}`; const bb = b === 0 ? '' : (b > 0 && t ? '+' : '') + b; return `${y}=${t}${bb || (t ? '' : '0')}`; };
export const lineText = (m, b, x = 'س', y = 'ص') => { const mm = m === 1 ? '' : m === -1 ? '-' : (Number.isInteger(m) ? String(m) : (() => { for (let d = 2; d <= 12; d++) { const n = Math.round(m * d); if (Math.abs(n / d - m) < 1e-9) { const g = gcd(Math.abs(n), d); return '{' + n / g + ';' + d / g + '}'; } } return String(m); })()); const t = m === 0 ? '' : `${mm}${x}`; const bb = b === 0 ? '' : (b > 0 && t ? '+' : '') + b; return y + ' = ' + (t + bb || '0'); };
export const lineHTML = (m, b, x, y) => Q(lineText(m, b, x, y));

/* ═════════ المستوى الإحداثيّ (SVG) ═════════
   o: { x:[min,max], y:[min,max], lines:[{m,b,c,dash,label}|{vx}], pts:[[x,y,label,color]], segs:[[x1,y1,x2,y2,c]], w, h, grid, shade } */
export function plane(o = {}) {
  const [x0, x1] = o.x || [-6, 6], [y0, y1] = o.y || [-6, 6], W = o.w || 360, H = o.h || Math.round(W * (y1 - y0) / (x1 - x0)), pad = 22;
  const sx = v => pad + (v - x0) / (x1 - x0) * (W - 2 * pad), sy = v => H - pad - (v - y0) / (y1 - y0) * (H - 2 * pad);
  const st = o.step || 1; let g = `<rect width="${W}" height="${H}" fill="#fff"/>`;
  for (let v = Math.ceil(x0 / st) * st; v <= x1; v += st) g += `<line x1="${sx(v)}" y1="${sy(y0)}" x2="${sx(v)}" y2="${sy(y1)}" stroke="${v === 0 ? '#2b3a4f' : '#dfe5ee'}" stroke-width="${v === 0 ? 1.6 : 1}"/>` + (v !== 0 && (o.nums !== false) ? `<text x="${sx(v)}" y="${sy(0) + 13}" font-size="10" text-anchor="middle" fill="#55606f">${AR(v < 0 ? '−' + (-v) : v)}</text>` : '');
  for (let v = Math.ceil(y0 / st) * st; v <= y1; v += st) g += `<line x1="${sx(x0)}" y1="${sy(v)}" x2="${sx(x1)}" y2="${sy(v)}" stroke="${v === 0 ? '#2b3a4f' : '#dfe5ee'}" stroke-width="${v === 0 ? 1.6 : 1}"/>` + (v !== 0 && (o.nums !== false) ? `<text x="${sx(0) - 5}" y="${sy(v) + 3.5}" font-size="10" text-anchor="end" fill="#55606f">${AR(v < 0 ? '−' + (-v) : v)}</text>` : '');
  g += `<text x="${W - 6}" y="${sy(0) - 6}" font-size="13" font-weight="800" text-anchor="end" fill="#2b3a4f">${o.xn || 'س'}</text><text x="${sx(0) + 8}" y="13" font-size="13" font-weight="800" fill="#2b3a4f">${o.yn || 'ص'}</text>`;
  (o.shade || []).forEach(s => { g += `<polygon points="${s.pts.map(p => sx(p[0]) + ',' + sy(p[1])).join(' ')}" fill="${s.c || '#2f5d8a'}" opacity=".12"/>`; });
  (o.lines || []).forEach(l => { const c = l.c || '#2f5d8a'; let a, b2, c2, d;
    if (l.vx !== undefined) { a = l.vx; b2 = y0; c2 = l.vx; d = y1; } else { a = x0; b2 = l.m * x0 + l.b; c2 = x1; d = l.m * x1 + l.b; }
    g += `<line x1="${sx(a)}" y1="${sy(b2)}" x2="${sx(c2)}" y2="${sy(d)}" stroke="${c}" stroke-width="2.6" stroke-linecap="round" ${l.dash ? 'stroke-dasharray="7 5"' : ''}/>`;
    if (l.label) g += `<text x="${sx(l.lx ?? (x1 - .3))}" y="${sy(l.vx !== undefined ? y1 - .6 : l.m * (l.lx ?? (x1 - .3)) + l.b) - 6}" font-size="11" font-weight="800" text-anchor="end" fill="${c}">${l.label}</text>`; });
  (o.segs || []).forEach(s => g += `<line x1="${sx(s[0])}" y1="${sy(s[1])}" x2="${sx(s[2])}" y2="${sy(s[3])}" stroke="${s[4] || '#c0561a'}" stroke-width="2.2" stroke-dasharray="${s[5] ? '4 3' : ''}"/>`);
  (o.pts || []).forEach(p => g += `<circle cx="${sx(p[0])}" cy="${sy(p[1])}" r="${p[4] || 5}" fill="${p[3] || '#c0561a'}" stroke="#fff" stroke-width="1.5"/>` + (p[2] ? `<text x="${sx(p[0]) + 8}" y="${sy(p[1]) - 7}" font-size="11" font-weight="800" fill="#2b3a4f">${p[2]}</text>` : ''));
  return `<svg class="pln" viewBox="0 0 ${W} ${H}" style="width:100%;max-width:${o.max || 400}px;direction:ltr;display:block;margin:6px auto;border:1px solid #cfd8e3;border-radius:10px;touch-action:none" data-x0="${x0}" data-x1="${x1}" data-y0="${y0}" data-y1="${y1}" data-w="${W}" data-h="${H}">${g}</svg>`;
}
/** خطُّ الأعدادِ للمتباينات: { from, to, ints:[{at,open,dir:'l'|'r'}] } */
export function numLine(o = {}) {
  const [a, b] = o.r || [-6, 6], W = 420, H = 64, pad = 22, sx = v => pad + (v - a) / (b - a) * (W - 2 * pad); let g = `<line x1="${pad - 8}" y1="34" x2="${W - pad + 8}" y2="34" stroke="#2b3a4f" stroke-width="2"/>`;
  for (let v = a; v <= b; v++) g += `<line x1="${sx(v)}" y1="28" x2="${sx(v)}" y2="40" stroke="#2b3a4f"/><text x="${sx(v)}" y="58" font-size="11" text-anchor="middle" fill="#55606f">${AR(v < 0 ? '−' + (-v) : v)}</text>`;
  (o.segs || []).forEach(s => { const L = s.l === undefined ? a - .6 : s.l, Rr = s.r === undefined ? b + .6 : s.r; g += `<line x1="${sx(L)}" y1="34" x2="${sx(Rr)}" y2="34" stroke="#c0561a" stroke-width="5" stroke-linecap="round"/>`;
    if (s.l !== undefined) g += `<circle cx="${sx(s.l)}" cy="34" r="6" fill="${s.lo ? '#fff' : '#c0561a'}" stroke="#c0561a" stroke-width="2.5"/>`; if (s.r !== undefined) g += `<circle cx="${sx(s.r)}" cy="34" r="6" fill="${s.ro ? '#fff' : '#c0561a'}" stroke="#c0561a" stroke-width="2.5"/>`; });
  (o.pts || []).forEach(p => g += `<circle cx="${sx(p)}" cy="34" r="6" fill="#c0561a"/>`);
  return `<svg viewBox="0 0 ${W} ${H}" style="width:100%;max-width:${o.max || 460}px;direction:ltr;display:block;margin:6px auto">${g}</svg>`;
}

/* ═════════ بطاقةُ «أداةٌ مساعدة»: روابطُ خارجيّةٌ تُفتحُ في نافذةٍ جديدة ═════════ */
export const EXT = { eq: ['محرّر المعادلات العربي', 'https://claude.ai/artifact/2edn1jpowbcpRVsK87sPuy', '✏️'], board: ['السبّورة الذكيّة (تصميم أ. حسن الزهراني)', 'https://claude.ai/artifact/Q6mhwxy3nBNtd4mPwMs16W', '🧑‍🏫'] };
export function helpCard(why, keys = ['eq', 'board']) {
  return { h: '🧰 أداةٌ مساعدة', tool: el => { el.innerHTML = `<p class="meta">${why}</p><div class="row c">${keys.map(k => `<button class="btn s sm" data-ext="${k}">${EXT[k][2]} ${EXT[k][0]} ↗</button>`).join('')}</div><div class="fb ext-fb"></div><p class="meta" style="font-size:12px">تُفتحُ الأداةُ في نافذةٍ جديدة، وتحتاجُ إلى اتّصالٍ بالإنترنت.</p>`;
    $$('[data-ext]', el).forEach(b => b.onclick = () => { const e = EXT[b.dataset.ext], fb = $('.ext-fb', el); if (navigator.onLine === false) { fb.innerHTML = '📡 لا يتوفّرُ اتّصالٌ بالإنترنتِ الآن. تعملُ دروسُ الكتابِ دونَ اتّصال، وهذه الأداةُ تحتاجُ إليه؛ جرّبْها عندَ عودةِ الاتّصال.'; return; } fb.textContent = ''; const w = window.open(e[1], '_blank'); if (w) { try { w.opener = null; } catch (x) {} } if (!w) fb.innerHTML = 'تعذّرَ فتحُ النافذة. اسمحْ بالنوافذِ المنبثقةِ لهذا الموقع.'; }); } };
}

/* ═════════ أدواتٌ تفاعليّة ═════════ */
const css = (el, s) => { el.style.cssText += s; return el; };
const sgn = v => v < 0 ? '−' + AR(-v) : AR(v);
/** معملُ الجبر: ميزانٌ لمعادلةٍ أ س + ب = ج س + د (قيمةُ س الصحيحةُ مخفيّة). طبّقِ العمليّةَ نفسَها على الطرفين فيبقى الميزانُ متّزنًا */
export function balanceTool(el, eq0 = { a: 2, b: 3, c: 0, d: 11 }) {
  const X0 = (eq0.d - eq0.b) / (eq0.a - eq0.c); let E = { ...eq0 }, hist = [], skew = 0, solved = false;
  const F = n => Math.abs(n - Math.round(n)) < 1e-9 ? Math.round(n) : Math.round(n * 100) / 100;
  el.innerHTML = `<div class="bal9"><div class="beq" style="text-align:center;font-size:22px;margin:4px"></div><svg viewBox="0 0 460 250" style="width:100%;max-width:520px;display:block;margin:auto"></svg>
    <div class="row c"><select class="bop" aria-label="العملية"><option value="+">أجمعُ</option><option value="-" selected>أطرحُ</option><option value="*">أضربُ في</option><option value="/">أقسمُ على</option></select>
    <input class="ans bn" value="1" inputmode="decimal" aria-label="العدد" style="width:70px"><select class="bwh" aria-label="الحد"><option value="k">عددًا ثابتًا</option><option value="x">حدَّ س (ك·س)</option></select>
    <select class="bto" aria-label="الطرف"><option value="b">على الطرفين</option><option value="l">الأيسرِ فقط</option><option value="r">الأيمنِ فقط</option></select></div>
    <div class="row c"><button class="btn sm bgo">طبّق</button><button class="btn s sm bun">↶ تراجع</button><button class="btn s sm brs">إعادة</button></div><div class="bmsg fb" style="text-align:center"></div></div>`;
  const svg = $('svg', el), msg = $('.bmsg', el);
  const pieces = (a, b) => { const p = [], A = F(a), B = F(b);
    if (A !== 0) { if (Number.isInteger(A) && Math.abs(A) <= 5) for (let i = 0; i < Math.abs(A); i++) p.push(['x', A < 0]); else p.push(['xn', A]); }
    if (B !== 0) { if (Number.isInteger(B) && Math.abs(B) <= 10) for (let i = 0; i < Math.abs(B); i++) p.push(['u', B < 0]); else p.push(['un', B]); } return p; };
  const tiles = (p, cx, base) => { let s = '', x = cx - 70, y = base; p.forEach(q => { const w = q[0] === 'x' ? 28 : q[0] === 'u' ? 16 : 54; if (x + w > cx + 72) { x = cx - 70; y -= 30; }
      if (q[0] === 'x') s += `<rect x="${x}" y="${y - 26}" width="26" height="26" rx="5" fill="${q[1] ? '#b4541a' : '#2f5d8a'}"/><text x="${x + 13}" y="${y - 8}" font-size="15" font-weight="800" fill="#fff" text-anchor="middle">${q[1] ? '−س' : 'س'}</text>`;
      else if (q[0] === 'u') s += `<rect x="${x}" y="${y - 16}" width="14" height="14" rx="3" fill="${q[1] ? '#e3a0a0' : '#e6c35c'}" stroke="#a88820"/>`;
      else s += `<rect x="${x}" y="${y - 26}" width="52" height="26" rx="6" fill="${q[0] === 'xn' ? '#2f5d8a' : '#e6c35c'}"/><text x="${x + 26}" y="${y - 8}" font-size="14" font-weight="800" fill="${q[0] === 'xn' ? '#fff' : '#3a2a00'}" text-anchor="middle">${q[0] === 'xn' ? sgn(q[1]) + 'س' : sgn(q[1])}</text>`;
      x += w + 3; }); return s; };
  const side2 = (a, b) => { a = F(a); b = F(b); const t = a ? (a === 1 ? '' : a === -1 ? '-' : a) + 'س' : ''; const u = b ? (b > 0 && t ? '+' : '') + b : ''; return (t + u) || '0'; };
  const draw = () => {
    const th = -Math.max(-12, Math.min(12, skew * 14)), rad = th * Math.PI / 180, px = 230, py = 70, lx = px - 150 * Math.cos(rad), ly = py - 150 * Math.sin(rad), rx = px + 150 * Math.cos(rad), ry = py + 150 * Math.sin(rad), drop = 62;
    svg.innerHTML = `<polygon points="230,70 206,222 254,222" fill="#6a5a46"/><rect x="186" y="222" width="88" height="12" rx="5" fill="#4a3b2a"/>
      <line x1="${lx}" y1="${ly}" x2="${rx}" y2="${ry}" stroke="#4a3b2a" stroke-width="9" stroke-linecap="round"/><circle cx="230" cy="70" r="7" fill="#8a7a66"/>
      ${[[lx, ly, E.a, E.b], [rx, ry, E.c, E.d]].map(([x, y, a, b]) => `<line x1="${x}" y1="${y}" x2="${x - 70}" y2="${y + drop}" stroke="#8a7a66"/><line x1="${x}" y1="${y}" x2="${x + 70}" y2="${y + drop}" stroke="#8a7a66"/><rect x="${x - 76}" y="${y + drop}" width="152" height="7" rx="3" fill="#8a7a66"/>${tiles(pieces(a, b), x, y + drop)}`).join('')}`;
    $('.beq', el).innerHTML = Q(`${side2(E.a, E.b)} = ${side2(E.c, E.d)}`);
  };
  const step = () => {
    const op = $('.bop', el).value, k = parseNum($('.bn', el).value), wh = $('.bwh', el).value, to = $('.bto', el).value;
    if (isNaN(k) || (op === '/' && k === 0)) { msg.textContent = 'اكتبْ عددًا صحيحًا (غيرَ صفرٍ عندَ القسمة).'; return; }
    hist.push({ ...E, skew }); const sides = to === 'b' ? ['l', 'r'] : [to];
    sides.forEach(sd => { const ka = sd === 'l' ? 'a' : 'c', kb = sd === 'l' ? 'b' : 'd';
      if (op === '+') { wh === 'x' ? E[ka] += k : E[kb] += k; } else if (op === '-') { wh === 'x' ? E[ka] -= k : E[kb] -= k; } else if (op === '*') { E[ka] *= k; E[kb] *= k; } else { E[ka] /= k; E[kb] /= k; } });
    Object.keys(E).forEach(q => E[q] = F(E[q]));
    const L = E.a * X0 + E.b, Rr = E.c * X0 + E.d; skew = Math.abs(L - Rr) < 1e-7 ? 0 : (L - Rr) / Math.max(1, Math.abs(L) + Math.abs(Rr)) * 3;
    msg.innerHTML = skew ? '⚠️ اختلَّ التوازن! لم تُجرِ العمليّةَ نفسَها على الطرفين. اضغطْ «تراجع».' : (to === 'b' ? '✓ بقيَ الميزانُ متّزنًا لأنّك أجريتَ العمليّةَ نفسَها على الطرفين.' : '');
    draw(); if (!skew && E.a === 1 && E.c === 0 && !solved) { solved = true; msg.innerHTML = `🎉 عزلتَ المتغيّر: <b>س = ${fmt(E.d - E.b)}</b>. عوّضْ في المعادلةِ الأصليّةِ للتحقّق!`; star(2, 'حللتَ المعادلةَ بالميزان'); }
  };
  $('.bgo', el).onclick = step; $('.bun', el).onclick = () => { const h = hist.pop(); if (h) { skew = h.skew; delete h.skew; E = h; solved = false; msg.textContent = ''; draw(); } };
  $('.brs', el).onclick = () => { E = { ...eq0 }; hist = []; skew = 0; solved = false; msg.textContent = ''; draw(); };
  const note = document.createElement('p'); note.className = 'meta'; note.innerHTML = 'اختر العمليّةَ والعددَ والحدّ، ثم «طبّق». لإزالةِ حدٍّ ثابتٍ اطرحْه (أو اجمعْه) من الطرفين؛ ولإزالةِ معاملِ س اقسمْ على المعامل. جرّبْ أيضًا تطبيقَ العمليّةِ على طرفٍ واحدٍ لترى الميزانَ يختلّ!'; el.appendChild(note); draw();
}
/** راسمُ الدوالّ الخطيّة بالميلِ والمقطع: اسحبْ النقطتين لتغييرِ المقطعِ والميل */
export function lineTool(el, init = { m: 1, b: 1 }, o = {}) {
  let m = init.m, b = init.b; const Rg = o.range || 6;
  el.innerHTML = `<div class="lt9"><div class="ltsvg"></div><div class="ltinfo"></div><div class="row c"><label>الميل م <input type="range" class="lm" min="-5" max="5" step="0.5" value="${m}"></label><label>المقطع ب <input type="range" class="lb" min="-5" max="5" step="1" value="${b}"></label></div></div>`;
  const box = $('.ltsvg', el), info = $('.ltinfo', el);
  const draw = () => {
    box.innerHTML = plane({ x: [-Rg, Rg], y: [-Rg, Rg], lines: [{ m, b }], pts: [[0, b, 'المقطع ص', '#c0561a', 7], [1, m + b, '', '#2b7a78', 7]], segs: [[0, b, 1, b, '#2b7a78', 1], [1, b, 1, m + b, '#2b7a78', 1]], w: 360, max: 380 });
    info.innerHTML = `<div class="row c" style="font-size:19px">${lineHTML(m, b)}</div><div class="meta" style="text-align:center">الميلُ = ${Q(`${m}`)} (التغيّرُ الرأسيّ ÷ التغيّرُ الأفقيّ) — المقطعُ الصاديّ = ${Q(`${b}`)}</div>` + tbl([['س', ...[-2, -1, 0, 1, 2].map(x => AR(x < 0 ? '−' + (-x) : x))], ['ص', ...[-2, -1, 0, 1, 2].map(x => { const y = m * x + b; return AR((y < 0 ? '−' : '') + Math.abs(y)); })]]);
    $('.lm', el).value = m; $('.lb', el).value = b; bind();
  };
  const bind = () => { const sv = $('svg', box), R0 = Rg; const pt = e => { const r = sv.getBoundingClientRect(), W = +sv.dataset.w, H = +sv.dataset.h, pad = 22, x = (e.clientX - r.left) / r.width * W, y = (e.clientY - r.top) / r.height * H; return [(x - pad) / (W - 2 * pad) * 2 * R0 - R0, R0 - (y - pad) / (H - 2 * pad) * 2 * R0]; };
    let drag = 0; sv.onpointerdown = e => { const [x, y] = pt(e); drag = Math.hypot(x - 0, y - b) < 1.2 ? 1 : Math.hypot(x - 1, y - (m + b)) < 1.2 ? 2 : 0; if (drag) { sv.setPointerCapture(e.pointerId); e.preventDefault(); } };
    sv.onpointermove = e => { if (!drag) return; const [x, y] = pt(e); if (drag === 1) b = Math.max(-5, Math.min(5, Math.round(y))); else m = Math.max(-5, Math.min(5, Math.round((y - b) * 2) / 2)); draw(); }; sv.onpointerup = sv.onpointercancel = () => { drag = 0; }; };
  $('.lm', el).oninput = e => { m = +e.target.value; draw(); }; $('.lb', el).oninput = e => { b = +e.target.value; draw(); }; draw();
  const n = document.createElement('p'); n.className = 'meta'; n.innerHTML = 'اسحبْ النقطةَ البرتقاليّةَ لتغييرِ المقطع، والنقطةَ الخضراءَ لتغييرِ الميل، أو استعملِ المنزلقين.'; el.appendChild(n);
}
/** جدولُ قيمٍ ↔ تمثيلٌ بيانيّ: أكملِ الجدولَ فتظهرُ النقاطُ على المستوى */
export function tableGraphTool(el, rules = [[1, 2], [2, -1], [-1, 3], [0.5, 1]]) {
  let cur = 0; const X = [-2, -1, 0, 1, 2];
  const draw = () => { const [m, b] = rules[cur], got = el._got || {};
    el.innerHTML = `<div class="tg9"><div class="row c">القاعدةُ: ${lineHTML(m, b)} <button class="btn s sm" data-n="1">🎲 قاعدةٌ أخرى</button></div>
    <table class="tb tgt"><tr><th>س</th>${X.map(x => `<td>${AR(x < 0 ? '−' + (-x) : x)}</td>`).join('')}</tr><tr><th>ص</th>${X.map((x, i) => `<td>${got[i] ? AR((m * x + b < 0 ? '−' : '') + Math.abs(m * x + b)) : `<input class="ans" data-i="${i}" inputmode="decimal" style="width:54px;padding:2px 4px">`}</td>`).join('')}</tr></table>
    <div class="row c"><button class="btn sm" data-c="1">تحقّق ✓</button><button class="btn s sm" data-l="1">صلِ النقاط</button></div><div class="fb"></div>${plane({ x: [-6, 6], y: [-6, 8], lines: el._line ? [{ m, b }] : [], pts: X.filter((x, i) => got[i]).map(x => [x, m * x + b, '(' + AR(x < 0 ? '−' + (-x) : x) + '،' + AR(m * x + b < 0 ? '−' + Math.abs(m * x + b) : m * x + b) + ')']), w: 340, max: 380 })}</div>`;
    $('[data-n]', el).onclick = () => { cur = (cur + 1) % rules.length; el._got = {}; el._line = false; draw(); };
    $('[data-c]', el).onclick = () => { let all = true, bad = 0; $$('input[data-i]', el).forEach(inp => { const i = +inp.dataset.i, v = parseNum(inp.value); if (inp.value === '') return; if (Math.abs(v - (m * X[i] + b)) < 1e-6) { (el._got ||= {})[i] = 1; } else bad++; }); draw(); $('.fb', el).innerHTML = bad ? '✗ بعضُ القيمِ غيرُ صحيحة: عوّضْ قيمةَ س في القاعدة.' : (Object.keys(el._got || {}).length === 5 ? '🎉 اكتملَ الجدول! اضغطْ «صلِ النقاط» لترى الخطَّ المستقيم.' : ''); };
    $('[data-l]', el).onclick = () => { el._line = true; draw(); if (Object.keys(el._got || {}).length === 5) star(2, 'ربطتَ الجدولَ بالتمثيل'); };
  }; el._got = {}; draw();
}
/** نظامُ معادلتين: غيّرْ مقطعَ وميلَ كلِّ مستقيمٍ وشاهدْ نقطةَ التقاطع */
export function systemTool(el, init = { m1: 1, b1: 1, m2: -1, b2: 5 }) {
  let { m1, b1, m2, b2 } = init;
  el.innerHTML = `<div class="st9"><div class="sts"></div><div class="stt"></div><div class="row c"><label style="color:#2f5d8a">م١ <input type="range" class="a1" min="-4" max="4" step="1" value="${m1}"></label><label style="color:#2f5d8a">ب١ <input type="range" class="c1" min="-8" max="8" step="1" value="${b1}"></label><label style="color:#c0561a">م٢ <input type="range" class="a2" min="-4" max="4" step="1" value="${m2}"></label><label style="color:#c0561a">ب٢ <input type="range" class="c2" min="-8" max="8" step="1" value="${b2}"></label></div></div>`;
  const draw = () => { let pts = [], txt; if (m1 === m2) txt = b1 === b2 ? 'المستقيمان منطبقان: <b>عددٌ لا نهائيٌّ من الحلول</b> (النظامُ متسق وغيرُ مستقل).' : 'المستقيمان متوازيان: <b>لا يوجد حلّ</b> (النظامُ غيرُ متسق).'; else { const x = (b2 - b1) / (m1 - m2), y = m1 * x + b1; pts = [[x, y, `(${fmt(Math.round(x * 100) / 100)}، ${fmt(Math.round(y * 100) / 100)})`]]; txt = `المستقيمان يتقاطعان في نقطةٍ واحدة: <b>حلٌّ وحيد</b> (س، ص) = (${fmt(Math.round(x * 100) / 100)}، ${fmt(Math.round(y * 100) / 100)})`; }
    $('.sts', el).innerHTML = plane({ x: [-8, 8], y: [-8, 8], lines: [{ m: m1, b: b1, c: '#2f5d8a' }, { m: m2, b: b2, c: '#c0561a' }], pts: pts.map(p => [p[0], p[1], p[2], '#2b7a78', 6]), w: 360, max: 380 });
    $('.stt', el).innerHTML = `<div class="row c" style="font-size:18px"><span style="color:#2f5d8a">${lineHTML(m1, b1)}</span><span style="color:#c0561a">${lineHTML(m2, b2)}</span></div><div class="fb" style="text-align:center">${txt}</div>`; };
  [['a1', v => m1 = v], ['c1', v => b1 = v], ['a2', v => m2 = v], ['c2', v => b2 = v]].forEach(([c, f]) => $('.' + c, el).oninput = e => { f(+e.target.value); draw(); }); draw();
}
/** المتباينةُ على خطِّ الأعداد: اختر الرمزَ والعددَ */
export function inequalityTool(el) {
  let c = 2, op = '≥', v = 'س';
  el.innerHTML = `<div class="iq9"><div class="row c" style="font-size:22px"><span class="iqt"></span></div><div class="iqn"></div><div class="row c"><span>الرمز:</span>${['<', '≤', '>', '≥'].map(s => `<button class="btn s sm" data-op="${s}">${s}</button>`).join('')}<label>العدد <input type="range" class="iqc" min="-5" max="5" step="1" value="${c}"></label></div><div class="meta" style="text-align:center">الدائرةُ المفرغةُ تعني أنّ العددَ ليس حلًّا (&lt; أو &gt;)، والمملوءةُ تعني أنّه حلّ (≤ أو ≥).</div></div>`;
  const draw = () => { $('.iqt', el).innerHTML = Q(`${v} ${op} ${c}`); const open_ = op === '<' || op === '>', lt = op === '<' || op === '≤'; $('.iqn', el).innerHTML = numLine({ segs: [lt ? { r: c, ro: open_ } : { l: c, lo: open_ }] }); $$('[data-op]', el).forEach(b => b.style.outline = b.dataset.op === op ? '3px solid #2f5d8a' : ''); };
  $$('[data-op]', el).forEach(b => b.onclick = () => { op = b.dataset.op; draw(); }); $('.iqc', el).oninput = e => { c = +e.target.value; draw(); }; draw();
}
export { num, mcq, ch, open, fld, fnq };

/* ═════════ المتباينات الخطية ═════════ */
const FLIP = { '<': '>', '>': '<', '<=': '>=', '>=': '<=' };
const normOp = s => s.replace(/≤/g, '<=').replace(/≥/g, '>=').replace(/＜/g, '<').replace(/＞/g, '>');
export const fq = x => { if (Number.isInteger(x)) return String(x); for (let d = 2; d <= 24; d++) { const n = Math.round(x * d); if (Math.abs(n / d - x) < 1e-9) { const g = gcd(Math.abs(n), d); return `{${n / g};${d / g}}`; } } return String(+x.toFixed(4)); };
export function splitIneq(s) { s = normOp(s); const m = s.match(/(<=|>=|<|>)/); if (!m) throw new Error('no op'); const i = m.index; return [s.slice(0, i), m[1], s.slice(i + m[1].length)]; }
/** حلُّ متباينةٍ خطيّةٍ: يعيدُ {k:'one',op,x} أو {k:'all'} أو {k:'none'} */
export function solveIneq(s, v = 'س') {
  const [L, op, R] = splitIneq(s), f = x => evalExpr(L, { [v]: x }) - evalExpr(R, { [v]: x }), b = f(0), a = f(1) - b;
  if (Math.abs(a) < 1e-12) { const t = op === '<' ? b < 0 : op === '>' ? b > 0 : op === '<=' ? b <= 0 : b >= 0; return { k: t ? 'all' : 'none' }; }
  return { k: 'one', op: a > 0 ? op : FLIP[op], x: Math.round(-b / a * 1e9) / 1e9 };
}
export const opSym = op => op.replace('<=', '≤').replace('>=', '≥');
export const ineqShow = (S, v = 'س') => S.k === 'none' ? 'لا يوجد حل (∅)' : S.k === 'all' ? 'جميع الأعداد الحقيقية' : Q(`${v}${S.op}${fq(S.x)}`);
/** سؤالُ «حُلَّ المتباينة»: يقبلُ س ≥ ٢٠ أو ٢٠ ≤ س أو {س | س ≥ ٢٠} */
export function ineqQ(tag, text, ineq, o = {}) {
  const v = o.v || 'س', S = solveIneq(ineq, v);
  const judge = raw => { raw = normOp(toW(String(raw)).replace(/[−–]/g, '-').replace(/\s+/g, '')); if (raw.includes('|')) raw = raw.split('|').pop(); raw = raw.replace(/[{}]/g, '');
    if (S.k === 'none') return { ok: NONE.test(raw) || /لايوجد/.test(raw), msg: '' }; if (S.k === 'all') return { ok: ALL.test(raw), msg: '' };
    let m = raw.match(new RegExp('^' + v + '(<=|>=|<|>)(.+)$')), op, val;
    if (m) { op = m[1]; val = m[2]; } else { m = raw.match(new RegExp('^(.+?)(<=|>=|<|>)' + v + '$')); if (!m) return { empty: true, msg: `اكتبْ الحلَّ هكذا: ${v} ≥ ٣ (أو ${v} > ٣ ، ${v} ≤ ٣ ، ${v} < ٣).` }; op = FLIP[m[2]]; val = m[1]; }
    const f = parseFrac(val); if (!f) return { empty: true, msg: 'اكتبِ العددَ أو الكسرَ (مثل ٣/٢).' };
    const okv = Math.abs(f.v - S.x) < 1e-6, oko = op === S.op; return { ok: okv && oko, msg: okv && !oko ? (op.length !== S.op.length ? 'القيمةُ صحيحة؛ انتبهْ: هل العددُ نفسُه ضمنَ الحلّ (≤ ، ≥) أم لا (< ، >)؟' : 'القيمةُ صحيحة لكنّ اتجاهَ المتباينةِ خاطئ: تذكّرْ أنّه ينعكسُ عند الضربِ أو القسمةِ على عددٍ سالب.') : !okv ? 'راجعْ خطواتِ الحلّ.' : '' }; };
  return fnq(tag, text || `حُلَّ المتباينة: ${Q(ineq)}`, judge, ineqShow(S, v), { kp: 'num', ph: 'مثل: س ≥ ٣', sol: o.sol || ineqSteps(ineq, S, v), hints: ['تعاملْ مع المتباينةِ كالمعادلة، لكنْ اعكسْ اتجاهَها عند الضربِ أو القسمةِ على عددٍ سالب.'], ...o });
}
export function ineqSteps(s, S, v = 'س') { if (S.k !== 'one') return [S.k === 'all' ? 'تتحقّقُ المتباينةُ لجميعِ الأعدادِ الحقيقيّة.' : 'لا يوجدُ عددٌ يحقّقُ المتباينة.']; return [`${Q(s)} ← نعزلُ ${v} بالعملياتِ العكسيّة`, `الحلُّ: ${ineqShow(S, v)}`, `مجموعةُ الحلّ: {${v} | ${Q(`${v}${S.op}${fq(S.x)}`)}}`]; }

/* ═════════ المتباينات المركّبة: اتحادٌ أو تقاطعٌ لفترات ═════════ */
const inIv = (x, s) => (s.l === undefined || (s.lo ? x > s.l + 1e-9 : x >= s.l - 1e-9)) && (s.r === undefined || (s.ro ? x < s.r - 1e-9 : x <= s.r + 1e-9));
export const ivShow = (segs, v = 'س') => segs.length === 0 ? 'لا يوجد حل (∅)' : segs.some(s => s.l === undefined && s.r === undefined) ? 'جميع الأعداد الحقيقية' : segs.map(s => s.l !== undefined && s.r !== undefined ? Q(`${fq(s.l)}${s.lo ? '<' : '<='}${v}${s.ro ? '<' : '<='}${fq(s.r)}`) : s.l !== undefined ? Q(`${v}${s.lo ? '>' : '>='}${fq(s.l)}`) : Q(`${v}${s.ro ? '<' : '<='}${fq(s.r)}`)).join(' أو ');
export function ivLine(segs, o = {}) {
  const fin = segs.flatMap(s => [s.l, s.r]).filter(x => x !== undefined); let a = Math.floor(Math.min(...(fin.length ? fin : [0]), 0)) - 2, b = Math.ceil(Math.max(...(fin.length ? fin : [0]), 0)) + 2; if (b - a > 24) { const st = Math.ceil((b - a) / 12); a = Math.floor(a / st) * st; b = Math.ceil(b / st) * st; }
  return numLine({ r: o.r || [a, b], segs: segs.filter(s => s.l !== undefined || s.r !== undefined || true) });
}
function parseSetPred(raw, v) {
  raw = normOp(toW(String(raw)).replace(/[−–]/g, '-').replace(/\s+/g, '')); if (raw.includes('|')) raw = raw.split('|').pop(); raw = raw.replace(/[{}()]/g, '').replace(/∪/g, 'أو').replace(/∩/g, 'و');
  const mode = raw.includes('أو') ? 'or' : 'and', parts = raw.split(mode === 'or' ? 'أو' : 'و').filter(Boolean); if (!parts.length) return null;
  const atoms = []; for (const p of parts) { const t = p.split(/(<=|>=|<|>)/); const num = s => { const f = parseFrac(s); return f ? f.v : NaN; };
    const cmp = (a, op, b) => op === '<' ? a < b - 1e-9 : op === '>' ? a > b + 1e-9 : op === '<=' ? a <= b + 1e-9 : a >= b - 1e-9;
    if (t.length === 3) { if (t[0] === v) { const c = num(t[2]); if (isNaN(c)) return null; atoms.push(x => cmp(x, t[1], c)); } else if (t[2] === v) { const c = num(t[0]); if (isNaN(c)) return null; atoms.push(x => cmp(c, t[1], x)); } else return null; }
    else if (t.length === 5 && t[2] === v) { const a = num(t[0]), b = num(t[4]); if (isNaN(a) || isNaN(b)) return null; atoms.push(x => cmp(a, t[1], x) && cmp(x, t[3], b)); } else return null; }
  return x => mode === 'or' ? atoms.some(f => f(x)) : atoms.every(f => f(x));
}
/** سؤالُ متباينةٍ مركّبة: segs = فتراتُ الحلّ [{l,r,lo,ro}] (الاتّحاد). يقبلُ: ١ ≤ س < ٧ ، س ≥ ١ و س < ٧ ، س ≤ −٣ أو س > ٥ */
export function cmpQ(tag, text, segs, o = {}) {
  const v = o.v || 'س', pts = []; segs.forEach(s => { if (s.l !== undefined) pts.push(s.l); if (s.r !== undefined) pts.push(s.r); });
  const samples = []; for (let x = -80; x <= 80; x += .25) samples.push(x); pts.forEach(p => samples.push(p, p - .001, p + .001, p - .5, p + .5));
  const want = x => segs.some(s => inIv(x, s));
  const judge = raw => { raw = String(raw); if (!segs.length) return { ok: /(لا|∅|فاي)/.test(toW(raw).replace(/\s/g, '')), msg: '' }; if (segs.some(s => s.l === undefined && s.r === undefined)) return { ok: /(جميع|كل|الحقيقي)/.test(raw), msg: '' };
    const P = parseSetPred(raw, v); if (!P) return { empty: true, msg: `اكتبِ الحلَّ هكذا: ١ ≤ ${v} < ٧ ، أو: ${v} ≤ −٣ أو ${v} > ٥ (استعملْ «و» أو «أو»).` };
    const ok = samples.every(x => P(x) === want(x)); return { ok, msg: ok ? '' : 'راجعْ الحالتين وتأكّدْ من «و» (التقاطع) و«أو» (الاتحاد) ومن الدائرةِ المفتوحةِ والمغلقة.' }; };
  return fnq(tag, text, judge, ivShow(segs, v), { kp: 'num', _segs: segs, ph: 'مثل: ١ ≤ س < ٧', hints: ['قسّمِ المسألةَ إلى حالتين، ثم خذِ التقاطعَ (و) أو الاتحادَ (أو).'], ...o });
}
