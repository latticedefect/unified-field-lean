"""scripts/spacedraw.py — drawing helpers shared by the picture sections of turokview.py and hartnollview.py.

CSS: the third series colour, the caption under a figure, the strip of small pictures. JS: `player` (a play button that runs a slider), `box` (space as a
box with three coloured sides), `funnel` (a surface of revolution standing on time, seen from a little above). No library, no network."""

CSS = r'''
<style>
:root{--s3:#00b894}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888}}
:root[data-theme="dark"]{--s3:#00a888}
.fig{margin:0 0 30px} .fig h3{font-size:16.5px;margin:0 0 4px;font-weight:650} .fig .say{max-width:900px;margin:0 0 10px}
.three{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:14px;align-items:start;margin:12px 0}
.wide{display:grid;grid-template-columns:minmax(0,3fr) minmax(0,2fr);gap:14px;align-items:start;margin:12px 0}
.strip{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:6px}
.strip>div{text-align:center;font-size:12px;color:var(--muted)}
.src{font-size:12.5px;color:var(--muted);max-width:900px;margin:8px 0 0}
.sw{display:inline-block;width:12px;height:12px;border-radius:3px;margin-right:6px;vertical-align:-1px}
.btns{display:flex;gap:8px;flex-wrap:wrap;margin:0 0 12px}
.pic text{font-family:var(--sans);font-size:var(--fs,12px);fill:var(--muted)} .pic text.ink{fill:var(--ink)}
@media (max-width:900px){.three,.wide{grid-template-columns:minmax(0,1fr)}.strip{grid-template-columns:repeat(3,minmax(0,1fr))}}
</style>
'''

JS = r'''
// ---- shared by the picture sections (scripts/spacedraw.py)
// a play button that runs a slider from its value to its end in `secs`, back to the start when it is already there
function player(btn, slider, secs){ const b = $(btn), s = $(slider); let on = false, last = 0, v = 0; const name = b.textContent;
  const stop = () => { on = false; b.textContent = name; b.classList.remove('on'); };
  const tick = t => { if (!on) return; const lo = +s.min, hi = +s.max; v += (last ? (t - last) / 1000 : 0) / secs * (hi - lo); last = t; if (v >= hi){ v = hi; stop(); }
    s.value = v; s.dispatchEvent(new Event('input')); if (on) requestAnimationFrame(tick); };
  b.addEventListener('click', () => { if (on) return stop(); on = true; last = 0; b.textContent = 'stop'; b.classList.add('on'); v = +s.value >= +s.max - 1e-9 ? +s.min : +s.value; requestAnimationFrame(tick); });
  s.addEventListener('pointerdown', stop); }
const sup = s => String(s).replace('-', '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]), pw = v => { const e = Math.round(Math.log10(v)); return e === 0 ? '1' : e === 1 ? '10' : '10' + sup(e); }, ten = v => '10' + sup(Math.ceil(Math.log10(Math.max(v, 1e-16)))); // powers of ten in words
const AX = ['var(--s1)', 'var(--s2)', 'var(--s3)'];
// space as a box with sides A (to the right), B (up) and C (going back), each edge in its axis's colour; W, H the frame, k the pixels per unit
function box(A, B, C, W, H, k, o = {}){ const cx = 0.5, cy = 0.42, a = A * k, b = B * k, dx = C * k * cx, dy = C * k * cy, x0 = (W - a - dx) / 2, y0 = (H + b + dy) / 2, P = (x, y) => `${x.toFixed(1)},${y.toFixed(1)}`;
  const e = (x1, y1, x2, y2, c, w = 2.6, d = '') => `<line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}" stroke="${c}" stroke-width="${w}" stroke-linecap="round"${d}/>`, dash = ' stroke-dasharray="3 4" opacity=".55"';
  return `<polygon points="${P(x0, y0)} ${P(x0 + a, y0)} ${P(x0 + a, y0 - b)} ${P(x0, y0 - b)}" fill="var(--ink)" fill-opacity=".05"/><polygon points="${P(x0, y0 - b)} ${P(x0 + a, y0 - b)} ${P(x0 + a + dx, y0 - b - dy)} ${P(x0 + dx, y0 - b - dy)}" fill="var(--ink)" fill-opacity=".09"/>
    <polygon points="${P(x0 + a, y0)} ${P(x0 + a + dx, y0 - dy)} ${P(x0 + a + dx, y0 - dy - b)} ${P(x0 + a, y0 - b)}" fill="var(--ink)" fill-opacity=".13"/>`
    + e(x0, y0, x0 + dx, y0 - dy, AX[2], 1.4, dash) + e(x0 + dx, y0 - dy, x0 + a + dx, y0 - dy, AX[0], 1.4, dash) + e(x0 + dx, y0 - dy, x0 + dx, y0 - dy - b, AX[1], 1.4, dash)
    + e(x0, y0, x0 + a, y0, AX[0]) + e(x0, y0 - b, x0 + a, y0 - b, AX[0]) + e(x0 + dx, y0 - b - dy, x0 + a + dx, y0 - b - dy, AX[0])
    + e(x0, y0, x0, y0 - b, AX[1]) + e(x0 + a, y0, x0 + a, y0 - b, AX[1]) + e(x0 + a + dx, y0 - dy, x0 + a + dx, y0 - dy - b, AX[1])
    + e(x0 + a, y0, x0 + a + dx, y0 - dy, AX[2]) + e(x0, y0 - b, x0 + dx, y0 - b - dy, AX[2]) + e(x0 + a, y0 - b, x0 + a + dx, y0 - b - dy, AX[2]); }
// a surface of revolution: at height t the circle of radius |f(t)|, f given with its sign so that a line of constant angle runs straight on through a zero of f.
// o = {t0, t1, f, W, H, sx (px per unit of f), top, bottom (px), col(t), rings: [t], lines: number}
function funnel(o){ const N = 160, tilt = 0.24, cx = o.W / 2, Y = t => o.H - o.bottom - (t - o.t0) / (o.t1 - o.t0) * (o.H - o.top - o.bottom), T = Array.from({length: N + 1}, (_, i) => o.t0 + (o.t1 - o.t0) * i / N); let s = '';
  for (let i = 0; i < N; i++){ const a = Math.abs(o.f(T[i])) * o.sx, b = Math.abs(o.f(T[i + 1])) * o.sx, y0 = Y(T[i]), y1 = Y(T[i + 1]);
    s += `<polygon points="${(cx - a).toFixed(1)},${y0.toFixed(1)} ${(cx + a).toFixed(1)},${y0.toFixed(1)} ${(cx + b).toFixed(1)},${(y1 - 0.4).toFixed(1)} ${(cx - b).toFixed(1)},${(y1 - 0.4).toFixed(1)}" fill="${o.col((T[i] + T[i + 1]) / 2)}" fill-opacity=".13"/>`; }
  for (const back of [true, false]) for (let j = 0; j < o.lines; j++){ const ph = 2 * Math.PI * (j + 0.5) / o.lines; let d = '', pen = false;
    T.forEach(t => { const r = o.f(t), z = r * Math.sin(ph), show = back ? z > 0 : z <= 0; if (!show){ pen = false; return; } d += (pen ? 'L' : 'M') + (cx + r * Math.cos(ph) * o.sx).toFixed(1) + ',' + (Y(t) - z * o.sx * tilt).toFixed(1); pen = true; });
    s += `<path d="${d}" fill="none" stroke="var(--ink)" stroke-width=".9" opacity="${back ? 0.16 : 0.4}"/>`; }
  if (o.mark !== undefined) for (const back of [true, false]){ const ph = o.mark; let d = '', pen = false; T.forEach(t => { const r = o.f(t), z = r * Math.sin(ph); if (back ? z <= 0 : z > 0){ pen = false; return; } d += (pen ? 'L' : 'M') + (cx + r * Math.cos(ph) * o.sx).toFixed(1) + ',' + (Y(t) - z * o.sx * tilt).toFixed(1); pen = true; });
    s += `<path d="${d}" fill="none" stroke="var(--s3)" stroke-width="3"${back ? ' stroke-dasharray="7 5"' : ''}/>`; }
  for (const sg of [-1, 1]) for (const up of [0, 1]){ const seg = T.filter(t => up ? t >= 0 : t <= 0); s += `<path d="${seg.map((t, i) => (i ? 'L' : 'M') + (cx + sg * Math.abs(o.f(t)) * o.sx).toFixed(1) + ',' + Y(t).toFixed(1)).join('')}" fill="none" stroke="${o.col(up ? 1 : -1)}" stroke-width="2"/>`; }
  (o.rings || []).forEach(q => { const r = Math.abs(o.f(q.t)) * o.sx, y = Y(q.t); s += `<ellipse cx="${cx}" cy="${y.toFixed(1)}" rx="${r.toFixed(1)}" ry="${(r * tilt).toFixed(1)}" fill="${q.fill ? q.c : 'none'}" fill-opacity=".28" stroke="${q.c}" stroke-width="${q.w || 1}" opacity="${q.o || 1}"/>`; });
  return {svg: s, Y, cx, at: (t, ph) => [cx + o.f(t) * Math.cos(ph) * o.sx, Y(t) - o.f(t) * Math.sin(ph) * o.sx * tilt]}; }
// a torus on a canvas. u runs the long way round, v round the tube from its top outward. o = {G: [[rgb]] over (u, v), p: palette, u0: where u = 0 sits (1/4 = front), curves: [{f: t in 0..1 ↦ [u, v], c, w}], dots: [{u, v, r, fill, line}], labels: [{s, u, v, dx, dy}]}
// a part of a curve on the far side of the surface is drawn thin and dashed
function torus3(cv, o){ const W = 940, H = 700, NU = o.G.length, NV = o.G[0].length; cv.width = W; cv.height = H; const g = cv.getContext('2d'), R = 285, r = 118, tl = 0.62, ct = Math.cos(tl), st = Math.sin(tl), ang = u => 2 * Math.PI * (u - o.u0) - Math.PI / 2, css = c => `rgb(${c.join()})`;
  const pt = (u, v) => { const f = ang(u), q = 2 * Math.PI * v, d = R + r * Math.sin(q), y = d * Math.sin(f), z = r * Math.cos(q); return [W / 2 + d * Math.cos(f), H / 2 - (y * st + z * ct) + 4, y * ct - z * st]; }, nrm = (u, v) => { const f = ang(u), q = 2 * Math.PI * v; return [Math.sin(q) * Math.cos(f), Math.sin(q) * Math.sin(f), Math.cos(q)]; }, seen = (u, v) => { const n = nrm(u, v); return n[2] * st - n[1] * ct > 0; };
  const Q = []; for (let i = 0; i < NU; i++) for (let j = 0; j < NV; j++){ const n = nrm((i + .5) / NU, (j + .5) / NV); if (n[2] * st - n[1] * ct < -0.02) continue; const c = [pt(i / NU, j / NV), pt((i + 1) / NU, j / NV), pt((i + 1) / NU, (j + 1) / NV), pt(i / NU, (j + 1) / NV)]; Q.push([c.reduce((s, a) => s + a[2], 0), c, 0.62 + 0.38 * Math.max(0, -0.25 * n[0] - 0.45 * n[1] + 0.86 * n[2]), o.G[i][j]]); }
  Q.sort((a, b) => b[0] - a[0]).forEach(([, c, l, col]) => { g.fillStyle = g.strokeStyle = css(col.map(v => Math.round(v * l))); g.lineWidth = 1; g.beginPath(); c.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); g.closePath(); g.fill(); g.stroke(); });
  for (const far of [true, false]) (o.curves || []).forEach(k => { const N = 160; g.beginPath(); let pen = false; for (let i = 0; i <= N; i++){ const [u, v] = k.f(i / N), on = seen(u, v) !== far; if (!on){ pen = false; continue; } const q = pt(u, v); pen ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); pen = true; } g.setLineDash(far ? [10, 10] : k.dash || []); g.lineWidth = far ? 2.5 : k.w; g.globalAlpha = far ? .75 : 1; g.strokeStyle = k.c; g.stroke(); g.setLineDash([]); g.globalAlpha = 1; });
  (o.dots || []).forEach(d => { const q = pt(d.u, d.v), h = !seen(d.u, d.v); g.globalAlpha = h ? .6 : 1; g.beginPath(); g.arc(q[0], q[1], d.r, 0, 7); g.fillStyle = d.fill; g.fill(); g.lineWidth = 4; g.strokeStyle = d.line; g.stroke(); g.globalAlpha = 1; });
  g.font = `${Math.round(Math.min(40, Math.max(22, 12.5 * W / (cv.clientWidth || 520))))}px system-ui, sans-serif`; g.textAlign = 'center'; g.lineJoin = 'round'; (o.labels || []).forEach(l => { const q = pt(l.u, l.v), x = q[0] + (l.dx || 0), y = q[1] + (l.dy || 0); g.lineWidth = 7; g.strokeStyle = css(o.p.mid); g.strokeText(l.s, x, y); g.fillStyle = css(o.p.ink); g.fillText(l.s, x, y); }); }
const mixc = (c, d, t) => [0, 1, 2].map(i => Math.round(c[i] + (d[i] - c[i]) * t)), toRgb = c => { c = c.trim(); const n = parseInt(c.length === 4 ? c.slice(1).split('').map(d => d + d).join('') : c.slice(1), 16); return [n >> 16 & 255, n >> 8 & 255, n & 255]; };
function pal(){ const s = getComputedStyle(document.documentElement), g = n => toRgb(s.getPropertyValue(n)); return {us: g('--s2'), them: g('--s1'), mid: g('--panel'), ink: g('--ink'), muted: g('--muted'), third: g('--s3'), css: c => `rgb(${c.join()})`}; }
function onTheme(f){ new MutationObserver(f).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']}); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', f); }
'''
