// scripts/unfoldbenchview.js — the script of dag/viewer/unfoldbench.html (inlined by scripts/unfoldbenchview.py; D is the page's data blob).
// Derived only: every panel is computed here from its definition; where a picture needs a choice, the panel says which.
const cssv = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim() || '#888';
const PHI = (1 + Math.sqrt(5)) / 2, R3 = Math.sqrt(3), DEG = Math.PI / 180, GAP = 3 - 2 * Math.SQRT2;
const GAUGE = ['#e0453a', '#2f9e44', '#3b6fe0'];
const HUE10 = ['#e6194b', '#3cb44b', '#ffb000', '#4363d8', '#f58231', '#911eb4', '#42d4f4', '#f032e6', '#9a9a00', '#a0522d'];
const RING8 = ['#2c7bb6', '#00a6ca', '#00ccbc', '#90eb9d', '#f9d057', '#f29e2e', '#e76818', '#d7191c'];
const v3 = {sub: (a, b) => a.map((v, i) => v - b[i]), add: (a, b) => a.map((v, i) => v + b[i]), mul: (a, s) => a.map(v => v * s),
  dot: (a, b) => a.reduce((s, v, i) => s + v * b[i], 0), cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], norm: a => Math.hypot(...a)};
function qmul(p, q){ const [a, b, c, d] = p, [e, f, g, h] = q; return [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e]; }
const qconj = q => [q[0], -q[1], -q[2], -q[3]], qN = q => q.reduce((s, v) => s + v * v, 0), qnorm = q => { const l = Math.hypot(...q); return q.map(v => v / l); };
const dotN = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
const mmul = (A, B) => A.map(row => B[0].map((_, j) => row.reduce((s, v, k) => s + v * B[k][j], 0)));
const mvec = (A, x) => A.map(row => row.reduce((s, v, k) => s + v * x[k], 0));
const eye = n => Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => +(i === j)));
function nullOrtho(A0){ const A = A0.map(r => r.slice()), n = A[0].length, piv = []; let rr = 0;
  for (let col = 0; col < n && rr < A.length; col++){ let p = rr; for (let i = rr + 1; i < A.length; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i; if (Math.abs(A[p][col]) < 1e-9) continue;
    [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d); for (let i = 0; i < A.length; i++) if (i !== rr){ const gg = A[i][col]; if (gg) A[i] = A[i].map((v, j) => v - gg * A[rr][j]); } piv.push(col); rr++; }
  const out = []; [...Array(n).keys()].filter(c => !piv.includes(c)).map(fc => { const v = new Array(n).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; })
    .forEach(b => { let v = b.slice(); out.forEach(o => { const d = dotN(v, o); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); }); return out; }

// a 3D canvas that turns by dragging, zooms by the wheel, resets by double-click
function view3(id, W, H, S, yaw0, pitch0){
  const cv = $(id), dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = W * dpr; cv.height = H * dpr; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0);
  const V = {g, W, H, yaw: yaw0, pitch: pitch0, zoom: 1, draw: () => {}};
  V.pr = p => { const cy = Math.cos(V.yaw), sy = Math.sin(V.yaw), cp = Math.cos(V.pitch), sp = Math.sin(V.pitch), X1 = cy * p[0] + sy * p[2], Z1 = -sy * p[0] + cy * p[2], Y2 = cp * p[1] - sp * Z1;
    return [W / 2 + S * V.zoom * X1, H / 2 - S * V.zoom * Y2, sp * p[1] + cp * Z1]; };
  let drag = null;
  cv.addEventListener('pointerdown', e => { drag = [e.clientX, e.clientY]; cv.setPointerCapture(e.pointerId); });
  cv.addEventListener('pointermove', e => { if (!drag) return; V.yaw += (e.clientX - drag[0]) * 0.01; V.pitch = Math.max(-1.55, Math.min(1.55, V.pitch + (e.clientY - drag[1]) * 0.01)); drag = [e.clientX, e.clientY]; V.draw(); });
  cv.addEventListener('pointerup', () => { drag = null; }); cv.addEventListener('pointercancel', () => { drag = null; });
  cv.addEventListener('wheel', e => { e.preventDefault(); V.zoom = Math.max(0.3, Math.min(5, V.zoom * Math.exp(-e.deltaY * 0.0015))); V.draw(); }, {passive: false});
  cv.addEventListener('dblclick', () => { V.yaw = yaw0; V.pitch = pitch0; V.zoom = 1; V.draw(); });
  V.clear = () => { g.fillStyle = cssv('--panel'); g.fillRect(0, 0, W, H); };
  V.path = (pts, close) => { g.beginPath(); pts.forEach((q, i) => i ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); if (close) g.closePath(); };
  V.dot = (q, r, col) => { g.fillStyle = col; g.beginPath(); g.arc(q[0], q[1], r, 0, 2 * Math.PI); g.fill(); };
  return V; }

// ================================================================ 1. the jitterbug's full turn
const SIGNS8 = []; for (const a of [1, -1]) for (const b of [1, -1]) for (const c of [1, -1]) SIGNS8.push([a, b, c]);
const curvePt = t => [Math.cos(t) + Math.sin(t) / R3, 2 * Math.sin(t) / R3];
const jtris = (x, y) => SIGNS8.map(e => ({e, T: [[0, e[1] * x, e[2] * y], [e[0] * y, 0, e[2] * x], [e[0] * x, e[1] * y, 0]]}));
// with tetrahedral symmetry the whole jitterbug comes from the corner P of triangle (+,+,+): that triangle is (P, CP, C²P) with C the cyclic shift,
// triangle (−,−,−) is (Q, CQ, C²Q) with Q = (P₁, −P₂, −P₃), and the other six are sign flips of these two. Every joint is shut by this symmetry;
// the sides are √2 exactly when P lies on the cylinders of radius √(2/3) around (1,1,1) and (1,−1,−1): P₁ (P₂ + P₃) = 0, two ellipses.
const Cyc = p => [p[2], p[0], p[1]];
function tris8(P){ const Q = [P[0], -P[1], -P[2]], A0 = [P, Cyc(P), Cyc(Cyc(P))], B0 = [Q, Cyc(Q), Cyc(Cyc(Q))];
  return SIGNS8.map(e => { const par = e[0] * e[1] * e[2], S = par > 0 ? e : e.map(v => -v); return {e, T: (par > 0 ? A0 : B0).map(v => v.map((c, i) => c * S[i]))}; }); }
const E2 = u => [Math.cos(u * DEG), Math.sin(u * DEG) / R3, -Math.sin(u * DEG) / R3];
const sideErr = tr => Math.max(...tr.flatMap(o => [[0, 1], [1, 2], [0, 2]].map(([a, b]) => Math.abs(v3.norm(v3.sub(o.T[a], o.T[b])) - Math.SQRT2))));
const jointErr = tr => Math.max(...tr.flatMap(o => [0, 1, 2].map(j => { const f = o.e.slice(); f[j] = -f[j]; const q = tr.find(r => r.e.join() === f.join()); return v3.norm(v3.sub(o.T[j], q.T[j])); })));
const SPECIAL = [];
[[0, 'octahedron (1, 0)'], [60, 'cuboctahedron (1, 1)'], [120, 'octahedron (0, 1)'], [180, 'octahedron (−1, 0)'], [240, 'cuboctahedron (−1, −1)'], [300, 'octahedron (0, −1)']].forEach(([d, n]) => SPECIAL.push({t: d, name: n, kind: 'unit'}));
[30, 210].forEach(d => SPECIAL.push({t: d, name: `the roots meet (${d}°)`, kind: 'branch'}));
[[150, 270], [330, 90]].forEach(([d, u]) => SPECIAL.push({t: d, name: `all through the centre (${d}°): meets the other ellipse at ${u}°`, kind: 'centre', other: u}));
[[PHI, 'icosahedron, y/x = φ'], [1 / PHI, 'icosahedron, y/x = 1/φ'], [-1 / PHI, 'great icosahedron, y/x = −1/φ'], [-PHI, 'great icosahedron, y/x = −φ']].forEach(([r, n]) => {
  let t = Math.atan(R3 * r / (2 - r)) / DEG; t = ((t % 180) + 180) % 180; SPECIAL.push({t, name: n, kind: 'golden'}, {t: t + 180, name: n, kind: 'golden'}); });
SPECIAL.sort((a, b) => a.t - b.t);
const TSPECIAL = [[0, 'four doubled faces of the octahedron (0°)', 'unit'], [60, 'doubled tetrahedron (60°)', 'unit'], [90, 'all through the centre (90°): meets the twist at 330°', 'centre', 330],
  [120, 'doubled tetrahedron (120°)', 'unit'], [180, 'the other four doubled faces (180°)', 'unit'], [240, 'doubled tetrahedron (240°)', 'unit'],
  [270, 'all through the centre (270°): meets the twist at 150°', 'centre', 150], [300, 'doubled tetrahedron (300°)', 'unit']].map(([t, name, kind, other]) => ({t, name, kind, other}));
// do two triangles' interiors cross? (they meet in a segment whose midpoint lies inside both by a margin; touching at an edge does not count)
function triCross(T1, T2){ const n1 = v3.cross(v3.sub(T1[1], T1[0]), v3.sub(T1[2], T1[0])), n2 = v3.cross(v3.sub(T2[1], T2[0]), v3.sub(T2[2], T2[0])), L = v3.cross(n1, n2);
  if (v3.norm(L) < 1e-9) return false;
  const iv = (T, n, p0) => { const d = T.map(v => v3.dot(n, v3.sub(v, p0))); if (d.every(x => x > 1e-12) || d.every(x => x < -1e-12)) return null; const pts = [];
    [[0, 1], [1, 2], [0, 2]].forEach(([a, b]) => { if (Math.abs(d[a]) <= 1e-12) pts.push(T[a]); if (d[a] * d[b] < 0 && Math.abs(d[a]) > 1e-12 && Math.abs(d[b]) > 1e-12) pts.push(v3.add(T[a], v3.mul(v3.sub(T[b], T[a]), d[a] / (d[a] - d[b])))); });
    if (Math.abs(d[2]) <= 1e-12) pts.push(T[2]); if (!pts.length) return null; const s = pts.map(p => v3.dot(L, p)); return [Math.min(...s), Math.max(...s), pts]; };
  const I1 = iv(T1, n2, T2[0]), I2 = iv(T2, n1, T1[0]); if (!I1 || !I2) return false; const lo = Math.max(I1[0], I2[0]), hi = Math.min(I1[1], I2[1]); if (hi - lo < 1e-9) return false;
  const mid = (lo + hi) / 2, all = I1[2].concat(I2[2]), a = all.reduce((best, p) => Math.abs(v3.dot(L, p) - mid) < Math.abs(v3.dot(L, best) - mid) ? p : best, all[0]);
  const m = v3.add(a, v3.mul(L, (mid - v3.dot(L, a)) / v3.dot(L, L)));
  const depth = T => { const v0 = v3.sub(T[1], T[0]), v1 = v3.sub(T[2], T[0]), v2 = v3.sub(m, T[0]), d00 = v3.dot(v0, v0), d01 = v3.dot(v0, v1), d11 = v3.dot(v1, v1), d20 = v3.dot(v2, v0), d21 = v3.dot(v2, v1), den = d00 * d11 - d01 * d01, b = (d11 * d20 - d01 * d21) / den, c = (d00 * d21 - d01 * d20) / den; return Math.min(1 - b - c, b, c); };
  return Math.min(depth(T1), depth(T2)) > 1e-4; }
let JT = 60, JSW = false, JRUN = 0, W8F = false;
const J3 = view3('j3', 560, 420, 120, 0.55, 0.42);
const rootSide = (x, y) => { const d = y - x / 2; return Math.abs(d) < 1e-9 ? 'where the two roots meet' : d > 0 ? 'y₊ = (x + √(4 − 3x²))/2' : 'y₋ = (x − √(4 − 3x²))/2'; };
let JBR = 'twist';
const jitP = (br, t) => br === 'twist' ? [0, ...curvePt(t * DEG)] : E2(t);
const partnerT = (br, t) => br === 'twist' ? ((60 - t) % 360 + 360) % 360 : ((360 - t) % 360 + 360) % 360;
function drawJit(){
  const V = J3, g = V.g, P = jitP(JBR, JT), tris = tris8(P), ink = cssv('--ink'), accent = cssv('--accent'), live = cssv('--live'); V.clear();
  const tp = partnerT(JBR, JT), Pp = jitP(JBR, tp), twist = JBR === 'twist', [x, y] = [P[1], P[2]];
  if (JSW) tris8(Pp).forEach(tr => { g.setLineDash([5, 3]); g.strokeStyle = live; g.lineWidth = 1.2; V.path(tr.T.map(V.pr), true); g.stroke(); g.setLineDash([]); });
  tris.map(tr => ({...tr, Q: tr.T.map(V.pr)})).sort((a, b) => a.Q.reduce((s, q) => s + q[2], 0) - b.Q.reduce((s, q) => s + q[2], 0)).forEach(tr => {
    const odd = tr.e[0] * tr.e[1] * tr.e[2] < 0; g.globalAlpha = 0.16; g.fillStyle = odd ? accent : ink; V.path(tr.Q, true); g.fill(); g.globalAlpha = 1;
    g.strokeStyle = ink; g.lineWidth = 1.3; V.path(tr.Q, true); g.stroke(); tr.Q.forEach((q, c) => V.dot(q, 4, GAUGE[c])); });
  let cross = 0; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (triCross(tris[i].T, tris[j].T)) cross++;
  const SP = twist ? SPECIAL : TSPECIAL, near = SP.reduce((b, s) => { const d = Math.abs(((JT - s.t + 540) % 360) - 180); return d < b.d ? {d, s} : b; }, {d: 1e9});
  const cyl = v => dotN(v, v) - dotN(v, [1, 1, 1]) ** 2 / 3 - 2 / 3, Dp = [P[0], -P[1], -P[2]];
  $('jtv').textContent = `${twist ? 't' : 'u'} = ${JT.toFixed(2)}°`;
  $('jfacts').innerHTML = `<div class="kv"><span>corner P</span><b>(${P.map(v => v.toFixed(5)).join(', ')}); on both cylinders to ${Math.max(Math.abs(cyl(P)), Math.abs(cyl(Dp))).toExponential(1)}</b>
    <span>triangles</span><b>8, sides √2 to ${sideErr(tris).toExponential(1)}, joints shut to ${jointErr(tris).toExponential(1)}; ${cross ? `${cross} pair${cross > 1 ? 's' : ''} pass through each other` : 'none pass through each other'}</b>
    ${twist ? `<span>root</span><b>${rootSide(x, y)}</b><span>swap partner</span><b>t′ = 60° − t = ${tp.toFixed(2)}°: (x, x − y) = (${Pp[1].toFixed(5)}, ${Pp[2].toFixed(5)})${JSW ? ', drawn dashed' : ''}</b>`
      : `<span>ellipse</span><b>P = (cos u, sin u/√3, −sin u/√3): p² + 3s² = 1 with P = (p, s, −s)</b><span>swap partner</span><b>u′ = −u = ${tp.toFixed(2)}°: the two classes of triangles exchange${JSW ? ', drawn dashed' : ''}</b>`}
    <span>nearest named point</span><b>${near.d < 0.06 ? esc(near.s.name) + ' (here)' : `${esc(near.s.name)}`}</b>
    ${near.d < 0.06 && near.s.kind === 'centre' ? `<span>here</span><b>the same configuration lies on the other ellipse: choose it above to go on there</b>` : ''}</div>`;
  if (twist){ const arc = (a, b) => Array.from({length: 181}, (_, i) => curvePt((a + (b - a) * i / 180) * DEG));
    plot($('jcurve'), {w: 420, h: 400, x: {min: -1.4, max: 1.4, label: 'x'}, y: {min: -1.4, max: 1.4, label: 'y'},
      series: [{pts: arc(30, 210), line: true, r: 0, color: 'var(--accent)'}, {pts: arc(210, 390), line: true, r: 0, color: 'var(--open)'},
        {pts: SPECIAL.filter(s => s.kind === 'unit').map(s => [...curvePt(s.t * DEG), `${s.name}, t = ${s.t}°`]), color: 'var(--ink)', r: 4},
        {pts: SPECIAL.filter(s => s.kind === 'golden').map(s => [...curvePt(s.t * DEG), `${s.name}, t = ${s.t.toFixed(2)}°`]), color: 'var(--live)', r: 3.5},
        {pts: SPECIAL.filter(s => s.kind === 'branch').map(s => [...curvePt(s.t * DEG), s.name]), color: 'var(--muted)', r: 5, open: true},
        {pts: SPECIAL.filter(s => s.kind === 'centre').map(s => [...curvePt(s.t * DEG), s.name]), color: '#2f9e44', r: 5},
        ...(JSW ? [{pts: [[Pp[1], Pp[2], `swap partner, t′ = ${tp.toFixed(2)}°`]], color: 'var(--live)', r: 6, open: true}] : []), {pts: [[x, y, `t = ${JT.toFixed(2)}°`]], color: '#e0453a', r: 6}]});
    renderQuads(x, y); }
  else { const ell = Array.from({length: 361}, (_, i) => { const q = E2(i); return [q[0], q[1]]; });
    plot($('jcurve'), {w: 420, h: 400, x: {min: -1.4, max: 1.4, label: 'p'}, y: {min: -1.4, max: 1.4, label: 's'},
      series: [{pts: ell, line: true, r: 0, color: 'var(--accent)'}, {pts: TSPECIAL.filter(s => s.kind === 'unit').map(s => { const q = E2(s.t); return [q[0], q[1], s.name]; }), color: 'var(--ink)', r: 4},
        {pts: TSPECIAL.filter(s => s.kind === 'centre').map(s => { const q = E2(s.t); return [q[0], q[1], s.name]; }), color: '#2f9e44', r: 5},
        ...(JSW ? [{pts: [[Pp[0], Pp[1], `swap partner, u′ = ${tp.toFixed(2)}°`]], color: 'var(--live)', r: 6, open: true}] : []), {pts: [[P[0], P[1], `u = ${JT.toFixed(2)}°`]], color: '#e0453a', r: 6}]}); }
  if (W8F) drawE8(); }
J3.draw = drawJit;
$('jt').addEventListener('input', e => { JT = +e.target.value; drawJit(); });
$('jsw').addEventListener('click', () => { JSW = !JSW; $('jsw').classList.toggle('on', JSW); drawJit(); });
$('jplay').addEventListener('click', () => { if (JRUN){ cancelAnimationFrame(JRUN); JRUN = 0; $('jplay').textContent = 'Turn'; return; } $('jplay').textContent = 'Stop'; let last = performance.now();
  const step = now => { JT = (JT + (now - last) / 1000 * 20) % 360; last = now; $('jt').value = JT; drawJit(); JRUN = requestAnimationFrame(step); }; JRUN = requestAnimationFrame(step); });
function renderStops(){ const SP = JBR === 'twist' ? SPECIAL : TSPECIAL;
  $('jstops').innerHTML = SP.filter((s, i, a) => a.findIndex(o => o.name === s.name) === i).map(s => `<button class="btn" type="button" data-t="${s.t}" title="${s.t.toFixed(2)}°">${esc(s.name)}</button>`).join('');
  document.querySelectorAll('#jstops button').forEach(b => b.addEventListener('click', () => { JT = +b.dataset.t; $('jt').value = JT; drawJit(); })); }
renderStops();
$('jbr').addEventListener('change', e => { const SP = JBR === 'twist' ? SPECIAL : TSPECIAL, here = SP.find(s => s.kind === 'centre' && Math.abs(((JT - s.t + 540) % 360) - 180) < 0.06);
  JBR = e.target.value; JT = here ? here.other : 60; $('jt').value = JT; renderStops(); drawJit(); });

// ================================================================ 2. the swap of the roots, three times
let QD = 8;
function quadCard(title, eq, roots, sum, prod, disc, swap, meet, extra){
  const lo = Math.min(...roots, sum / 2) - 0.6, hi = Math.max(...roots, sum / 2) + 0.6;
  return `<div class="card"><h4 style="margin:0 0 4px">${title}</h4><div class="kv"><span>equation</span><b>${eq}</b><span>roots</span><b>${roots.map(r => r.toFixed(6)).join(' and ')}</b>
    <span>sum, product</span><b>${sum.toFixed(6)}, ${prod.toFixed(6)}</b><span>discriminant</span><b>${disc.toFixed(6)}</b><span>the swap</span><b>${swap}</b><span>the roots meet</span><b>${meet}</b>${extra || ''}</div>
    <div class="qline" data-lo="${lo}" data-hi="${hi}" data-r="${roots.join(',')}" data-c="${sum / 2}"></div></div>`; }
function renderQuads(x, y){
  const s = Math.sqrt(Math.max(0, 4 - 3 * x * x)), yr = [(x + s) / 2, (x - s) / 2], dx = Math.abs(Math.abs(x) - 1 / Math.SQRT2), ico = dx < 3e-3, exact = dx < 1e-12, sg = -Math.sign(x);
  const D = QD, rr = [0.5, (D - 1) / 2];
  $('quads').innerHTML = quadCard('The jitterbug: y at the current x', `y² − (${x.toFixed(4)}) y + (${(x * x - 1).toFixed(4)}) = 0`, yr, x, x * x - 1, 4 - 3 * x * x, 'y ↦ x − y, the swap of panel 1',
      'at x = ±2/√3 (t = 30°, 210°)', ico ? `<span>${exact ? 'at x = ±1/√2' : 'near x = ±1/√2'}</span><b>${sg < 0 ? '−' : ''}√2 · y± = ${yr.map(r => (sg * Math.SQRT2 * r).toFixed(6)).join(', ')}${exact ? `: the golden roots 1/φ and −φ of the card on the right` : `; at x = ±1/√2 exactly (the stop buttons) they are the golden roots 1/φ and −φ`}</b>` : '')
    + quadCard('The E-series rung: the axes of eisL', `r² − ${(D / 2).toFixed(3)} r + ${((D - 1) / 4).toFixed(4)} = 0`, rr, D / 2, (D - 1) / 4, (D - 2) ** 2 / 4, 'r ↦ D/2 − r (rungRefl_axes); as Kerr horizons, r ↦ 2M − r',
      'only at D = 2 (threeAxes_merge_iff)', `<span>Kerr</span><b>M = D/4 = ${(D / 4).toFixed(4)}: r₊ = ${Math.max(...rr).toFixed(4)}, r₋ = ${Math.min(...rr).toFixed(4)}${D < 2 ? '; below D = 2 the axis ½ is the outer one: the roots have passed through each other' : ''}</b>`)
    + quadCard('E₈: the eigenvalues of G on the two sheets', 'λ² + λ − 1 = 0', [1 / PHI, -PHI], -1, -1, 5, 'λ ↦ −1 − λ, the Galois swap √5 ↦ −√5 (sigma), exchanging the sheets', 'never: the discriminant is 5');
  document.querySelectorAll('.qline').forEach(el => { const lo = +el.dataset.lo, hi = +el.dataset.hi, r = el.dataset.r.split(',').map(Number), c = +el.dataset.c;
    plot(el, {w: 320, h: 86, x: {min: lo, max: hi, label: ''}, y: {min: -1, max: 1, label: '', ticks: []}, series: [{pts: [[lo, 0], [hi, 0]], line: true, r: 0, color: 'var(--line)'},
      {pts: [[c, 0, `the centre, fixed by the swap: ${c.toFixed(4)}`]], color: 'var(--muted)', r: 4, open: true}, {pts: r.map(v => [v, 0, v.toFixed(6)]), color: 'var(--live)', r: 5}]}); });
  $('qdv').textContent = QD.toFixed(2); }
$('qd').addEventListener('input', e => { QD = +e.target.value; const [x, y] = curvePt(JT * DEG); renderQuads(x, y); });

// ================================================================ 3. E₈: W, its two sheets, the swap by sevens, the torus
const UNITS = []; for (let k = 0; k < 4; k++) for (const s of [1, -1]){ const v = [0, 0, 0, 0]; v[k] = s; UNITS.push(v); }
for (let m = 0; m < 16; m++) UNITS.push([0, 1, 2, 3].map(b => (m >> b & 1 ? -0.5 : 0.5)));
const HUR2 = []; { const hv = [-2, -1.5, -1, -0.5, 0, 0.5, 1, 1.5, 2];
  for (const a of hv) for (const b of hv) for (const c of hv) for (const d of hv){ const q = [a, b, c, d], par = q.map(x => Math.round(2 * x) & 1); if (par.every(x => x === par[0]) && Math.abs(qN(q) - 2) < 1e-9) HUR2.push(q); } }
const ROOTS = HUR2.map(x => x.concat([0, 0, 0, 0])).concat(HUR2.map(x => [0, 0, 0, 0].concat(x)));
UNITS.forEach(u => UNITS.forEach(v => { if (Math.round(qN(u.map((x, i) => x - v[i]))) % 2 === 0) ROOTS.push(u.concat(v)); }));
const E8 = (() => {
  const f = [1, 0.31, 0.173, 0.0727, 0.0219, 0.00813, 0.00271, 0.00097], key = r => r.map(v => Math.round(v * 4)).join(), all = new Set(ROOTS.map(key)), fv = r => dotN(r, f);
  const pos = ROOTS.filter(r => fv(r) > 0), simple = pos.filter(a => !pos.some(b => b !== a && all.has(key(a.map((v, i) => v - b[i]))) && fv(a.map((v, i) => v - b[i])) > 0));
  let W = eye(8); simple.forEach(a => { const n = dotN(a, a); W = mmul(W, eye(8).map((row, i) => row.map((v, j) => v - 2 * a[i] * a[j] / n))); });
  const Wp = [eye(8)]; for (let k = 1; k <= 30; k++) Wp.push(mmul(Wp[k - 1], W));
  const offI = M => Math.max(...M.flatMap((row, i) => row.map((v, j) => Math.abs(v - (i === j ? 1 : 0)))));
  const ordErr = offI(Wp[30]), firstOrder = [...Array(31).keys()].slice(1).find(k => offI(Wp[k]) < 1e-9);
  const Gm = Wp[6].map((row, i) => row.map((v, j) => v + Wp[24][i][j])), GG = mmul(Gm, Gm), Gres = Math.max(...GG.flatMap((row, i) => row.map((v, j) => Math.abs(v + Gm[i][j] - (i === j ? 1 : 0)))));
  const plane = m => { const c = Math.cos(2 * Math.PI * m / 30), A = Wp[2].map((row, i) => row.map((v, j) => v - 2 * c * W[i][j] + (i === j ? 1 : 0))), piv = []; let rr = 0;
    for (let col = 0; col < 8 && rr < 8; col++){ let p = rr; for (let i = rr + 1; i < 8; i++) if (Math.abs(A[i][col]) > Math.abs(A[p][col])) p = i; if (Math.abs(A[p][col]) < 1e-9) continue;
      [A[rr], A[p]] = [A[p], A[rr]]; const d = A[rr][col]; A[rr] = A[rr].map(v => v / d); for (let i = 0; i < 8; i++) if (i !== rr){ const gg = A[i][col]; if (gg) A[i] = A[i].map((v, j) => v - gg * A[rr][j]); } piv.push(col); rr++; }
    const free = [...Array(8).keys()].filter(c2 => !piv.includes(c2)), out = [];
    free.map(fc => { const v = new Array(8).fill(0); v[fc] = 1; piv.forEach((pc, i) => { v[pc] = -A[i][fc]; }); return v; })
      .forEach(b => { let v = b.slice(); out.forEach(o => { const d = dotN(v, o); v = v.map((x, i) => x - d * o[i]); }); const l = Math.hypot(...v); out.push(v.map(x => x / l)); }); return out; };
  const EXP = [1, 7, 11, 13, 17, 19, 23, 29], planes = {}; [1, 7, 11, 13].forEach(m => { planes[m] = plane(m); planes[30 - m] = planes[m]; });
  const PO = {}; [1, 7, 11, 13].forEach(m => { let [a, b] = planes[m]; if (dotN(mvec(W, a), b) * Math.sin(2 * Math.PI * m / 30) < 0) b = b.map(x => -x); PO[m] = [a, b]; });
  const dims = [1, 7, 11, 13].map(m => planes[m].length), gOn = u => dotN(mvec(Gm, u), u), gval = {}; EXP.forEach(m => { gval[m] = gOn(planes[m][0]); });
  const par = EXP.filter(m => Math.abs(gval[m] - 1 / PHI) < 1e-6), perp = EXP.filter(m => Math.abs(gval[m] + PHI) < 1e-6);
  const seven = par.every(m => perp.includes(7 * m % 30)) && perp.every(m => par.includes(7 * m % 30));
  const P1 = planes[1], P7 = planes[7], pr2 = (P, r) => [dotN(r, P[0]), dotN(r, P[1])];
  const ang = (P, r) => { const a = pr2(P, r), b = pr2(P, mvec(W, r)), d = (Math.atan2(b[1], b[0]) - Math.atan2(a[1], a[0])) / DEG; return ((d % 360) + 540) % 360 - 180; };
  const d1 = ang(P1, ROOTS[0]), d7 = ang(P7, ROOTS[0]);
  const rad = P => [...new Set(ROOTS.map(r => Math.hypot(...pr2(P, r)).toFixed(6)))].map(Number).sort((a, b) => a - b);
  const radU = rad(P1), radW = rad(P7), ring = (P, R) => ROOTS.map(r => R.findIndex(x => Math.abs(Math.hypot(...pr2(P, r)) - x) < 1e-5)), ringU = ring(P1, radU), ringW = ring(P7, radW);
  const perm = radU.map((_, k) => [...new Set(ringW.filter((_, i) => ringU[i] === k))]), ringSize = radU.map((_, k) => ringU.filter(x => x === k).length);
  const idx = new Map(ROOTS.map((r, i) => [key(r), i]));
  const orbits = p => { const seen = new Set(), sizes = new Set(); let count = 0; ROOTS.forEach((r, i) => { if (seen.has(i)) return; let v = r, n = 0;
      do { seen.add(idx.get(key(v))); n++; v = mvec(Wp[p], v); } while (key(v) !== key(r) && n < 40); sizes.add(n); count++; }); return {sizes: [...sizes], count}; };
  const ringIsOrbit = radU.every((_, k) => { const i0 = ringU.indexOf(k); let v = ROOTS[i0], n = 0; do { if (ringU[idx.get(key(v))] !== k) return false; n++; v = mvec(W, v); } while (key(v) !== key(ROOTS[i0])); return n === 30; });
  const P11 = planes[11], shells = [...new Set(ROOTS.map(r => (dotN(r, P1[0]) ** 2 + dotN(r, P1[1]) ** 2 + dotN(r, P11[0]) ** 2 + dotN(r, P11[1]) ** 2).toFixed(6)))].map(Number).sort((a, b) => a - b);
  return {PO, simple: simple.length, W, Wp, ordErr, firstOrder, Gres, dims, gval, par, perp, seven, P1, P7, d1, d7, radU, radW, ringU, ringW, perm, ringSize, ringIsOrbit, orbits, shells, pr2}; })();
const ORB = {5: E8.orbits(5), 6: E8.orbits(6), 10: E8.orbits(10), 15: E8.orbits(15)};
let WK = 0, WRING = 'all';
const TOR = view3('tor', 560, 420, 130, 0.3, 0.9);
const rot2 = (p, deg) => { const c = Math.cos(deg * DEG), s = Math.sin(deg * DEG); return [c * p[0] - s * p[1], s * p[0] + c * p[1]]; };
// the roots after k steps: W^k exactly at integer k; between, the turn by k·d₁ in plane 1 and k·d₇ in plane 7 (what W does on these two planes)
const e8At = k => ROOTS.map(r => [rot2(E8.pr2(E8.P1, r), k * E8.d1), rot2(E8.pr2(E8.P7, r), k * E8.d7)]);
// the torus of the two angles θ (plane 1) and ψ (plane 7): along a W-orbit θ moves by d₁ and ψ by d₇ = 7d₁, so ψ − 7θ (its phase) is fixed.
// Roots with the same two angles land on the same point of the torus (they differ only in their radii in the two planes).
const TORUS = (() => { const s7 = E8.d7 / E8.d1, P = e8At(0), ang = v => Math.atan2(v[1], v[0]) / DEG, wrap = x => ((x % 360) + 360) % 360, key = x => Math.round(wrap(x) * 1000) % 360000;
  const phase = P.map(p => key(ang(p[1]) - s7 * ang(p[0]))), phases = [...new Set(phase)].sort((a, b) => a - b);
  const ringPhase = RING8.map((_, k) => phases.indexOf(phase[E8.ringU.indexOf(k)])), ringOneCurve = RING8.every((_, k) => phase.every((c, i) => E8.ringU[i] !== k || c === phases[ringPhase[k]]));
  const pos = new Map(); P.forEach((p, i) => { const kk = key(ang(p[0])) + ',' + key(ang(p[1])); if (!pos.has(kk)) pos.set(kk, []); pos.get(kk).push(i); });
  const groups = [...pos.values()], share = [...new Set(groups.map(gr => [...new Set(gr.map(i => E8.ringU[i] + 1))].sort((x, y) => x - y).join(' & ')))];
  return {s7, phases: phases.map(v => v / 1000), ringPhase, ringOneCurve, groups, share, perPoint: [...new Set(groups.map(gr => gr.length))]}; })();
function drawE8(){
  if (W8F){ WK = (JT / Math.abs(E8.d1)) % 30; $('wk').value = WK; }
  const P = e8At(WK), mU = E8.radU[7], mW = E8.radW[7], circ = (r0, m) => Array.from({length: 97}, (_, i) => [r0 / m * Math.cos(2 * Math.PI * i / 96), r0 / m * Math.sin(2 * Math.PI * i / 96)]);
  const sel = WRING === 'all' ? null : +WRING, show = i => sel === null || E8.ringU[i] === sel;
  const panel = (el, which, rads, m) => plot($(el), {w: 380, h: 380, x: {min: -1.1, max: 1.1, label: ''}, y: {min: -1.1, max: 1.1, label: ''},
    series: rads.map(r0 => ({pts: circ(r0, m), line: true, r: 0, color: 'var(--line)'})).concat(RING8.map((col, k) => ({pts: P.map((p, i) => [p[which][0] / m, p[which][1] / m,
      `root ${i}: ring ${E8.ringU[i] + 1} in plane 1, ring ${E8.ringW[i] + 1} in plane 7`]).filter((_, i) => E8.ringU[i] === k), color: col, r: sel === null || sel === k ? 2.8 : 1.5})))});
  panel('e8u', 0, E8.radU, mU); panel('e8w', 1, E8.radW, mW);
  // one torus of the two angles: θ (plane 1) around the core, ψ (plane 7) through the tube; its two radii are the picture's choice
  const V = TOR, g = V.g, s7 = TORUS.s7, R0 = 1, r0 = 0.45, line = cssv('--line'), ink = cssv('--ink'); V.clear();
  const tpt = (th, ps) => [(R0 + r0 * Math.cos(ps)) * Math.cos(th), r0 * Math.sin(ps), (R0 + r0 * Math.cos(ps)) * Math.sin(th)];
  g.strokeStyle = cssv('--muted'); g.lineWidth = 0.6; g.globalAlpha = 0.3;
  for (let a = 0; a < 36; a++){ const th = 2 * Math.PI * a / 36; V.path(Array.from({length: 49}, (_, j) => V.pr(tpt(th, 2 * Math.PI * j / 48)))); g.stroke(); }
  for (let b = 0; b < 12; b++){ const ps = 2 * Math.PI * b / 12; V.path(Array.from({length: 97}, (_, j) => V.pr(tpt(2 * Math.PI * j / 96, ps)))); g.stroke(); }
  // the orbits as sets: ψ = s₇θ + c for each phase c (fixed by W, so the curves stand still while the roots move along them)
  TORUS.phases.forEach((c, n) => { const mine = sel !== null && TORUS.ringPhase[sel] === n; g.globalAlpha = sel === null ? 0.55 : mine ? 0.95 : 0.25;
    g.strokeStyle = mine ? RING8[sel] : sel === null ? ink : line; g.lineWidth = mine ? 2 : 1.3;
    V.path(Array.from({length: 1441}, (_, j) => { const a = 2 * Math.PI * j / 1440; return V.pr(tpt(a, s7 * a + c * DEG)); })); g.stroke(); });
  g.globalAlpha = 1;
  // the roots: one dot per point of the torus, split between the roots that land on it
  TORUS.groups.map(gr => { const p = P[gr[0]]; return {gr, q: V.pr(tpt(Math.atan2(p[0][1], p[0][0]), Math.atan2(p[1][1], p[1][0])))}; }).sort((a, b) => a.q[2] - b.q[2]).forEach(({gr, q}) => {
    const n = gr.length, on = gr.some(show); g.globalAlpha = 0.35 + 0.65 * Math.max(0, Math.min(1, (q[2] + R0 + r0) / (2 * (R0 + r0))));
    gr.forEach((i, m) => { g.fillStyle = show(i) ? RING8[E8.ringU[i]] : line; g.beginPath(); g.moveTo(q[0], q[1]); g.arc(q[0], q[1], on ? 4 : 2.6, -Math.PI / 2 + 2 * Math.PI * m / n, -Math.PI / 2 + 2 * Math.PI * (m + 1) / n); g.closePath(); g.fill(); }); });
  g.globalAlpha = 1;
  const kint = Math.abs(WK - Math.round(WK)) < 1e-6, k0 = Math.round(WK) % 30;
  let err = 0; if (kint) ROOTS.forEach((r, i) => { const w = mvec(E8.Wp[k0], r), a = E8.pr2(E8.P1, w), b = E8.pr2(E8.P7, w); err = Math.max(err, Math.hypot(a[0] - P[i][0][0], a[1] - P[i][0][1]), Math.hypot(b[0] - P[i][1][0], b[1] - P[i][1][1])); });
  const okPar = E8.par.join() === '1,11,19,29' && E8.perp.join() === '7,13,17,23';
  $('wkv').textContent = WK.toFixed(2);
  $('e8facts').innerHTML = `<div class="kv"><span>W</span><b>the product of ${E8.simple} simple reflections; first power equal to 1: W^${E8.firstOrder} (to ${E8.ordErr.toExponential(1)})</b>
    <span>G = W⁶ + W²⁴</span><b>G² + G − 1 = 0 to ${E8.Gres.toExponential(1)}</b>
    <span>exponents by sheet</span><b>G = 1/φ on the planes of k = ${E8.par.join(', ')}; G = −φ on k = ${E8.perp.join(', ')}; each plane of dimension ${[...new Set(E8.dims)].join()} (the record's parExp and perpExp: ${okPar ? 'the same' : 'DIFFERENT'})</b>
    <span>the swap by sevens</span><b>k ↦ 7k mod 30: ${E8.par.map(m => `${m}→${7 * m % 30}`).join(', ')}; ${E8.perp.map(m => `${m}→${7 * m % 30}`).join(', ')}: ${E8.seven ? 'each sheet onto the other' : 'NOT a swap'}</b>
    <span>W on the two planes</span><b>turns ${E8.d1.toFixed(4)}° on plane 1 and ${E8.d7.toFixed(4)}° on plane 7, ratio ${(E8.d7 / E8.d1).toFixed(4)}</b>
    <span>rings</span><b>${E8.ringSize.length} rings in each plane, of sizes ${[...new Set(E8.ringSize)].join()}; each ring one W-orbit: ${E8.ringIsOrbit ? 'yes' : 'no'}. Ring k of plane 1 is ring ${E8.perm.map((p, k) => `${k + 1}→${p.map(x => x + 1).join('/')}`).join(', ')} of plane 7, same radii: ${E8.radU.every((r, k) => Math.abs(r / E8.radU[7] - E8.radW[k] / E8.radW[7]) < 1e-6) ? 'yes' : 'no'}</b>
    <span>powers of W</span><b>W⁵: ${ORB[5].count} orbits of ${ORB[5].sizes}; W⁶: ${ORB[6].count} of ${ORB[6].sizes}; W¹⁰: ${ORB[10].count} of ${ORB[10].sizes}; W¹⁵: ${ORB[15].count} of ${ORB[15].sizes} (the record's c5, c6, c10, c15 orbits: 40 of 6, 48 of 5, 80 of 3, 120 of 2)</b>
    <span>two shells</span><b>projected to the 1/φ sheet (planes 1 and 11) the roots have squared lengths ${E8.shells.map(v => v.toFixed(6)).join(' and ')} (1 ± √5/5 = ${(1 - Math.sqrt(5) / 5).toFixed(6)}, ${(1 + Math.sqrt(5) / 5).toFixed(6)}), ratio ${(E8.shells[E8.shells.length - 1] / E8.shells[0]).toFixed(6)}; φ² = ${(PHI * PHI).toFixed(6)} (two_shells)</b>
    <span>this frame</span><b>k = ${WK.toFixed(2)}${kint ? `: W^${k0} exactly (drawn points against W^${k0} applied to the roots: ${err.toExponential(1)})` : ': between steps, the turn of the two planes, not an element of the Weyl group'}${W8F ? `; following the jitterbug, k = t/12° at t = ${JT.toFixed(2)}°` : ''}</b>
    <span>the torus</span><b>on one torus of the two angles (plane 1 around, plane 7 through) each W-orbit winds once around and ${Math.round(Math.abs(s7))} times through: a (1, ${Math.round(Math.abs(s7))}) curve ψ = ${Math.round(s7)}θ + c, each ring on one curve: ${TORUS.ringOneCurve ? 'yes' : 'no'}. The phase c takes ${TORUS.phases.length} values, ${TORUS.phases.length === 2 ? `${wrap360(TORUS.phases[1] - TORUS.phases[0]).toFixed(4)}° apart` : TORUS.phases.map(v => v.toFixed(3) + '°').join(', ')}: ${TORUS.phases.map((_, n) => `rings ${RING8.map((_, k) => k).filter(k => TORUS.ringPhase[k] === n).map(k => k + 1).join(', ')} on one curve`).join('; ')}. The 240 roots land on ${TORUS.groups.length} points, ${TORUS.perPoint.join(' or ')} at each (the dots are split between them): rings ${TORUS.share.join(', ')} share points. The angle in each plane is measured from an axis the page chose, which shifts every c by the same amount; the two radii of the torus are the picture's choice.</b></div>`; }
const wrap360 = x => ((x % 360) + 360) % 360;
TOR.draw = drawE8;
$('wring').innerHTML += RING8.map((_, k) => `<option value="${k}">ring ${k + 1} of plane 1</option>`).join(''); $('wring').value = WRING;
$('wring').addEventListener('change', e => { WRING = e.target.value; drawE8(); });
$('wk').addEventListener('input', e => { WK = +e.target.value; W8F = false; $('wfollow').classList.remove('on'); drawE8(); });
$('wfollow').addEventListener('click', () => { W8F = !W8F; $('wfollow').classList.toggle('on', W8F); drawE8(); });

// ================================================================ 0. the doubling: 0, 1, 2, 4, 8, 16, 32
// L₂ = ℤ² and L₂ₙ = {(u, w) : u, w ∈ Lₙ, u − w ∈ J Lₙ}, J (a, b) = (a + b, a − b) on the first bit, J² = 2. With Sₙ the shortest vectors of Lₙ, those of L₂ₙ are
// (Jx, 0) and (0, Jx) for x ∈ Sₙ, and (u, w) for u, w ∈ Sₙ in one class modulo J Lₙ; a class is a frame, 2n vectors ±, at right angles. So |S₂ₙ| = (2n + 2) |Sₙ|.
const DIMS = [0, 1, 2, 4, 8, 16, 32], KIND = ['#3b6fe0', '#f58231', '#2f9e44'];   // stayed, swung, fanned out
const DBL = (() => {
  const Jv = v => { const r = new Array(v.length); for (let i = 0; i < v.length; i += 2){ r[i] = v[i] + v[i + 1]; r[i + 1] = v[i] - v[i + 1]; } return r; };
  // membership by the definition above: v ∈ J L exactly when Jv/2 ∈ L
  const inL = v => { const h = v.length / 2; if (h <= 1) return true; const a = v.slice(0, h), b = v.slice(h); return inL(a) && inJL(a.map((x, i) => x - b[i])); };
  const inJL = v => { const y = Jv(v); return y.every(x => !(x & 1)) && inL(y.map(x => x / 2)); };
  const S = {1: [[1], [-1]], 2: [[1, 0], [-1, 0], [0, 1], [0, -1]]}, kind = {1: [2, 2], 2: [0, 0, 1, 1]}, frames = {};
  const frame = n => { if (frames[n]) return frames[n]; const V = S[n], mu = dotN(V[0], V[0]), done = new Uint8Array(V.length), out = [];
    for (let i = 0; i < V.length; i++){ if (done[i]) continue; const c = [];
      for (let j = i; j < V.length && c.length < 2 * n; j++){ if (done[j]) continue; const d = dotN(V[i], V[j]); if (d !== 0 && Math.abs(d) !== mu) continue;
        if (inJL(V[i].map((x, k) => x - V[j][k]))){ done[j] = 1; c.push(j); } } out.push(c); } return frames[n] = out; };
  [2, 4, 8].forEach(n => { const z = new Array(n).fill(0), out = [], kd = []; S[n].forEach(x => { const f = Jv(x); out.push(f.concat(z)); kd.push(0); out.push(z.concat(f)); kd.push(1); });
    frame(n).forEach(c => c.forEach(i => c.forEach(j => { out.push(S[n][i].concat(S[n][j])); kd.push(2); }))); S[2 * n] = out; kind[2 * n] = kd; });
  // the view: x + iy = Σ cᵢ vᵢ with c₂ₙ = (cₙ, λcₙ), so the old picture stays where it is when a dimension doubles; the depth z sees only the newer halves
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], pol = (r, d) => [r * Math.cos(d * DEG), r * Math.sin(d * DEG)], RHO = (R3 - 1) / Math.SQRT2;
  const lam = {1: [0, 1], 2: pol(RHO, 45), 4: [0, Math.SQRT2 - 1], 8: [0, 1 / PHI], 16: pol(RHO, 45)}, kap = {1: [0, 0], 2: pol(0.9, 20), 4: pol(0.5, 70), 8: pol(0.4, 10), 16: pol(0.3, 50)};
  const c = {1: [[1, 0]]}, dz = {1: [0]}; [1, 2, 4, 8, 16].forEach(n => { c[2 * n] = c[n].concat(c[n].map(z => cm(z, lam[n]))); dz[2 * n] = dz[n].concat(c[n].map(z => cm(z, kap[n])[0])); });
  const see = (n, v, off) => { let x = 0, y = 0, z = 0; for (let i = 0; i < v.length; i++){ const w = c[n][i + off]; x += w[0] * v[i]; y += w[1] * v[i]; z += dz[n][i + off] * v[i]; } return [x, y, z]; };
  // for the step n → 2n: A = u seen in the first half, B = u seen in the second half, and the same for its flip Ju/√2
  const step = {}, stepOf = n => step[n] || (step[n] = (() => { const N2 = 2 * n, flip = n === 1 ? S[1] : S[n].map(v => Jv(v).map(x => x / Math.SQRT2));
    const A = S[n].map(v => see(N2, v, 0)), Af = flip.map(v => see(N2, v, 0));
    return {A, Af, B: S[n].map(v => see(N2, v, n)), Bf: flip.map(v => see(N2, v, n)), frame: n === 1 ? null : frame(n), mid: Math.SQRT2 * Math.max(...A.concat(Af).map(q => Math.hypot(q[0], q[1])))}; })());
  const P = {1: S[1].map(v => see(1, v, 0))}; [2, 4, 8, 16].forEach(n => { P[n] = S[n].map(v => see(n, v, 0)); });
  const big = {1: 1}; [2, 4, 8, 16].forEach(n => { big[n] = Math.max(...P[n].map(p => Math.hypot(p[0], p[1]))); });
  // the tree's own definitions: a word is affine when it is a row sum of RM(1, m)
  const affine = m => { const out = new Set(); for (let a = 0; a < 2 << m; a++){ let w = 0; for (let x = 0; x < 1 << m; x++){ let s = a >> m & 1; for (let k = 0; k < m; k++) s ^= (a >> k & 1) & (x >> k & 1); if (s) w |= 1 << x; } out.add(w >>> 0); } return out; };
  const odd = v => v.reduce((s, x, i) => (x & 1 ? s | 1 << i : s), 0) >>> 0, half = v => v.reduce((s, x, i) => (((x - (x & 1)) / 2) & 1 ? s | 1 << i : s), 0) >>> 0;
  const parity = w => { w ^= w >>> 16; w ^= w >>> 8; w ^= w >>> 4; w ^= w >>> 2; w ^= w >>> 1; return w & 1; };
  const checks = {}; [2, 4, 8, 16].forEach(n => { const m = Math.log2(n), aff = affine(m), mu = dotN(S[n][0], S[n][0]);
    checks[n] = {count: S[n].length, distinct: new Set(S[n].map(v => v.join())).size, norm: mu, oneNorm: S[n].every(v => dotN(v, v) === mu),
      inside: S[n].every(v => aff.has(odd(v)) && (n < 16 || v.reduce((s, x) => s + x, 0) % 4 === 0)), J2: S[n].every(v => Jv(Jv(v)).every((x, i) => x === 2 * v[i]))}; });
  checks[1] = {count: 2, distinct: 2, norm: 1, oneNorm: true, inside: true};
  // rank 32: kept as pairs (i, j) of S₁₆; every one is tested against bwD = RM(1, 5) + 2 RM(3, 5) + 4ℤ³²
  const top = () => { if (checks[32]) return checks[32]; const T = stepOf(16), aff = affine(5), o = S[16].map(odd), h = S[16].map(half), axes = [0xffffffff, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000];
    const ok = (oi, oj, hi, hj) => { const w = (oi | oj << 16) >>> 0, e = (hi | hj << 16) >>> 0; return aff.has(w) && axes.every(a => !parity(e & a)); };
    let count = 0, inside = true, r2 = 0; S[16].forEach((v, i) => { const f = Jv(v), a = odd(f), b = half(f); count += 2; inside = inside && ok(a, 0, b, 0) && ok(0, a, 0, b); [T.Af[i], T.Bf[i]].forEach(p => { r2 = Math.max(r2, 2 * (p[0] ** 2 + p[1] ** 2)); }); });
    T.frame.forEach(c2 => c2.forEach(i => c2.forEach(j => { count++; if (!ok(o[i], o[j], h[i], h[j])) inside = false; r2 = Math.max(r2, (T.A[i][0] + T.B[j][0]) ** 2 + (T.A[i][1] + T.B[j][1]) ** 2); })));
    big[32] = Math.sqrt(r2); const sizes = new Set(T.frame.map(c2 => c2.length));
    return checks[32] = {count, distinct: count, norm: 16, oneNorm: true, inside, frames: T.frame.length, frameSize: [...sizes].join()}; };
  return {S, P, kind, stepOf, big, checks, top, frame}; })();

let OP = 4, ORUN = 0, OSTILL = true;   // OP: place on the ladder, 0 to 6; whole numbers are the dimensions of DIMS
const O8 = view3('o8', 760, 620, 1, 0, 0), OPIX = document.createElement('canvas');
const ease = f => { f = Math.max(0, Math.min(1, f)); return f * f * (3 - 2 * f); };
const mixc = (a, b, f) => { const p = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)), x = p(a), y = p(b); return `rgb(${x.map((v, i) => Math.round(v + (y[i] - v) * f)).join(',')})`; };
const FLIP_END = 0.42;
// a linear map from the three picture coordinates to the screen, for a view V drawn at scale k
const oScreen = (V, k) => { const cy = Math.cos(V.yaw), sy = Math.sin(V.yaw), cp = Math.cos(V.pitch), sp = Math.sin(V.pitch), s = k * V.zoom;
  return (a, fa, b, fb) => { const x = a[0] * fa + (b ? b[0] * fb : 0), y = a[1] * fa + (b ? b[1] * fb : 0), z = a[2] * fa + (b ? b[2] * fb : 0); return [V.W / 2 + s * (cy * x + sy * z), V.H / 2 - s * (cp * y - sp * (cy * z - sy * x))]; }; };
const dotR = n => n <= 2 ? 8 : n <= 24 ? 6.5 : n <= 240 ? 3.6 : n <= 4320 ? 1.5 : 1;
// many points at once: a small square each, stronger where they pile up
function oCloud(V, parts){ const g = V.g, sc = g.getTransform().a, w = Math.round(V.W * sc), h = Math.round(V.H * sc); if (OPIX.width !== w || OPIX.height !== h){ OPIX.width = w; OPIX.height = h; }
  const pg = OPIX.getContext('2d'), im = pg.createImageData(w, h), px = im.data;
  parts.forEach(({col, each, a, d}) => { const q = Math.max(1, Math.round(d * sc)), q0 = q >> 1; const [r0, g0, b0] = [1, 3, 5].map(i => parseInt(col.slice(i, i + 2), 16));
    each((x, y) => { const X = Math.round(x * sc) - q0, Y = Math.round(y * sc) - q0; if (X < 0 || Y < 0 || X + q > w || Y + q > h) return;
      for (let v = Y; v < Y + q; v++) for (let u = X; u < X + q; u++){ const k = 4 * (v * w + u); px[k] = r0; px[k + 1] = g0; px[k + 2] = b0; px[k + 3] = Math.min(255, px[k + 3] + a); } }); });
  pg.putImageData(im, 0, 0); g.drawImage(OPIX, 0, 0, V.W, V.H); }
function oRest(V, i, R){ const n = DIMS[i], g = V.g;   // the shape of dimension n, standing still
  if (!n){ V.dot([V.W / 2, V.H / 2], Math.max(2.5, R / 45), cssv('--ink')); return; }
  if (n === 32){ DBL.top(); oStep(V, 5, 1, R); return; }
  const to = oScreen(V, R / DBL.big[n]), r = dotR(DBL.S[n].length) * Math.max(0.28, Math.min(1, R / 270));
  if (n === 1){ g.strokeStyle = cssv('--muted'); g.lineWidth = 1; V.path(DBL.P[1].map(p => to(p, 1))); g.stroke(); }
  [2, 1, 0].forEach(k => DBL.P[n].forEach((p, j) => { if (DBL.kind[n][j] === k) V.dot(to(p, 1), r, KIND[k]); })); }
function oStep(V, i, f, R){   // the step from DIMS[i] to DIMS[i + 1], f of the way
  const n = DIMS[i], g = V.g;
  if (!n){ const to = oScreen(V, R); g.strokeStyle = cssv('--muted'); V.path([to([1, 0, 0], ease(f)), to([1, 0, 0], -ease(f))]); g.stroke(); [1, -1].forEach(s => V.dot(to([1, 0, 0], s * ease(f)), 6, KIND[2])); return; }
  if (n === 16) DBL.top();
  const T = DBL.stepOf(n), N = T.A.length, R2 = Math.SQRT2, e = n === 1 ? 0 : ease(f / FLIP_END), th = (n === 1 ? ease(f) : ease((f - FLIP_END) / (1 - FLIP_END))) * Math.PI / 2, q = 2 * th / Math.PI;
  const to = oScreen(V, R / (n === 1 ? 1 : f < FLIP_END ? DBL.big[n] ** (1 - e) * T.mid ** e : T.mid ** (1 - q) * DBL.big[2 * n] ** q));   // the size on screen: always just inside the frame
  if (n === 1){ const r = 7; T.A.forEach((a, j) => { V.dot(to(a, Math.cos(th), T.B[j], Math.sin(th)), r, KIND[1]); V.dot(to(a, 1), r, KIND[0]); }); return; }
  const grow = R2 ** e, phi = Math.PI * e, r = Math.max(dotR((2 * n + 2) * N), 1.2) * Math.max(0.28, Math.min(1, R / 270));
  if (f < FLIP_END){   // the flip: v = a + b with Ja = √2a, Jb = −√2b; b turns half way round through the new directions, (a + b cos φ, b sin φ)
    const r1 = dotR(N) * (1 - e) + r * e, c0 = Math.min(1, f / 0.12), kd = DBL.kind[n];
    T.A.forEach((a, j) => V.dot(to(a, grow), r1, mixc(KIND[kd[j]], KIND[2], c0)));
    g.globalAlpha = c0; T.A.forEach((a, j) => { const af = T.Af[j], b = T.B[j], bf = T.Bf[j], p = [0, 1, 2].map(q => (a[q] + af[q]) / 2 + Math.cos(phi) * (a[q] - af[q]) / 2 + Math.sin(phi) * (b[q] - bf[q]) / 2); V.dot(to(p, grow), r1, KIND[0]); }); g.globalAlpha = 1; return; }
  // the quarter turn: Jx stays, a copy swings through th into the new half, and each (u, w) of a frame goes half as far, to 45°
  const a2 = T.A.map(a => to(a, R2 * Math.cos(th / 2))), b2 = T.B.map(b => to(b, R2 * Math.sin(th / 2))), ox = V.W / 2, oy = V.H / 2;
  const fan = put => T.frame.forEach(c => { for (const i1 of c) for (const j1 of c) put(a2[i1][0] + b2[j1][0] - ox, a2[i1][1] + b2[j1][1] - oy); });
  const stay = put => T.Af.forEach(a => put(...to(a, R2))), swing = put => T.Af.forEach((a, j) => put(...to(a, R2 * Math.cos(th), T.Bf[j], R2 * Math.sin(th))));
  if (n === 16) { const big1 = R > 150; oCloud(V, [{col: KIND[2], each: fan, a: big1 ? 105 : 40, d: big1 ? 1 : 0.5}, {col: KIND[1], each: swing, a: big1 ? 220 : 120, d: big1 ? 2 - q : 0.5}, {col: KIND[0], each: stay, a: big1 ? 220 : 120, d: big1 ? 2 - q : 0.5}]); }
  else { const dots = (each, col) => { if (n === 8){ g.fillStyle = col; each((x, y) => g.fillRect(x - r, y - r, 2 * r, 2 * r)); } else each((x, y) => V.dot([x, y], r, col)); }; dots(fan, KIND[2]); dots(swing, KIND[1]); dots(stay, KIND[0]); } }

const LEANF = 'Vendor/Whole/', src = (f, n) => `<a href="../../${LEANF}${f}.lean">${n}</a>`;
const SHAPE = {0: ['a point', ''], 1: ['two unit steps, ±1', src('Dec14/CodeDescent/CodeDescent', 'units_tower')], 2: ['the square ±1, ±i', src('Dec14/CodeDescent/CodeDescent', 'units_tower')],
  4: ['the 24-cell, D₄', src('Dec14/CodeDescent/CodeDescent', 'units_tower')], 8: ['the 240 roots of E₈', src('Dec14/CodeDescent/CodeDescent', 'units_tower')],
  16: ['the Barnes–Wall lattice BW₁₆', src('Dec24/PlaneJoins/CascadeCounts', 'bw16_min_ncard')], 32: ['the Barnes–Wall lattice BW₃₂', `${src('Dec18/TurokCmHartnollMp/RootlessCount', 'rm_shell_ncard')}, for the tree's L32rm, which is J of this one (${src('Dec27/BW32Clifford/ConstructionD', 'J_bwD')})`]};
const LSTEP = {4: 'dbl_lam_one', 8: 'dbl_lam_two', 16: 'dbl_lam_three', 32: 'dbl_bw16'};
const LATN = {1: 'Λ₀ = ℤ', 2: 'Λ₁ = ℤ²', 4: 'Λ₂', 8: 'Λ₃', 16: 'bw16', 32: 'bwD'};
function oFacts(){ const i = Math.floor(OP + 1e-9), f = OP - i, n = DIMS[i], still = f < 1e-9, num = x => x.toLocaleString('en-US');
  $('oDv').textContent = still ? `${n}` : `${n} → ${DIMS[i + 1]}`;
  document.querySelectorAll('#ostrip button').forEach((b, k) => b.classList.toggle('on', still ? k === i : k === i || k === i + 1));
  const k0 = n ? n === 32 ? 146880 : DBL.S[n].length : 0;
  if (!still){ const m = DIMS[i + 1]; $('ofacts').innerHTML = `<div class="kv"><span>the step</span><b>${!n ? 'the start: a point opens into two unit steps, one each way' : n === 1 ? 'a quarter turn. In one direction there is no flip, since √2 is not a whole number' : f < FLIP_END ? `the flip. The shape grows by √2 (green), and a copy turns over in the mirror of J (blue)` : `the quarter turn. The flipped shape stays in the ${n} old directions (blue) and a copy swings into the ${n} new ones (orange). Each of the ${num(k0)} unflipped arrows opens into ${2 * n} (green)`}</b>
    ${n > 1 ? `<span>count</span><b>${num(k0)} stay, ${num(k0)} swing, ${num(k0)} · ${2 * n} open out: ${num(k0)} · ${2 * n + 2} = ${num(k0 * (2 * n + 2))} in dimension ${m}</b>` : ''}</div>`; return; }
  const c = n ? n === 32 ? DBL.top() : DBL.checks[n] : null, p = n / 2, kp = n > 2 ? n === 32 ? 4320 : DBL.S[p].length : 0;
  $('ofacts').innerHTML = `<div class="kv"><span>dimension ${n}</span><b>${SHAPE[n][0]}</b>
    ${!n ? '<span>shortest arrows</span><b>none: there is nowhere to go</b>' : `<span>shortest arrows</span><b>${num(c.count)}${n > 2 ? ` = ${num(kp)} + ${num(kp)} + ${num(kp)} · ${n}` : n === 2 ? ' = 2 + 2' : ''}</b>
    <span>checked here</span><b>${num(c.distinct)} different vectors, each of squared length ${c.norm}: ${c.oneNorm ? 'yes' : 'NO'}; every one in the tree's ${LATN[n]}: ${c.inside ? 'yes' : 'NO'}${n === 32 ? `; ${c.frames} frames of ${c.frameSize} in dimension 16` : ''}</b>
    <span>in Lean</span><b>the count: ${SHAPE[n][1]}${n > 2 ? `. The step from ${p}: ${src('Dec27/DoublingLadder/Ladder', LSTEP[n])}` : ''}</b>`}
    ${n > 2 ? `<span>the rung</span><b>D = ${n} is also a spinning hole with horizons ½ and (D − 1)/2 = ${(n - 1) / 2}, traded by w ↦ D/2 − w. Doubling w carries that flip to the next rung (${src('Nov08/Doubling', 'rungRefl_double')})</b>` : n === 2 ? `<span>the rung</span><b>D = 2 is also a hole whose two horizons meet, at ½</b>` : ''}</div>`; }
function drawOne(full){ const i = Math.floor(OP + 1e-9), f = OP - i; O8.clear(); if (f < 1e-9) oRest(O8, i, 280); else oStep(O8, i, f, 280); if (full !== false) oFacts(); }
O8.draw = () => drawOne(false);
const oSet = p => { OP = Math.max(0, Math.min(6, Math.abs(p - Math.round(p)) < 2e-3 ? Math.round(p) : p)); $('oD').value = OP; drawOne(); };
const oStop = () => { if (ORUN) cancelAnimationFrame(ORUN); ORUN = 0; $('oplay').textContent = 'Play 0 → 32'; };
const oGo = (to, label) => { oStop(); const from = OP, dir = Math.sign(to - from); if (!dir) return; if (Math.max(from, to) > 5) DBL.top(); if (label) $('oplay').textContent = 'Pause'; let last = performance.now(), rest = 0;
  const tick = now => { let dt = Math.min(0.05, (now - last) / 1000); last = now; if (rest > 0){ rest -= dt; ORUN = requestAnimationFrame(tick); return; }
    let p = OP + dir * dt / 3.2; const next = dir > 0 ? Math.floor(OP + 1e-9) + 1 : Math.ceil(OP - 1e-9) - 1; if (dir > 0 ? p >= next : p <= next){ p = next; rest = 0.9; }
    if (dir > 0 ? p >= to : p <= to){ oStop(); oSet(to); return; } oSet(p); ORUN = requestAnimationFrame(tick); }; ORUN = requestAnimationFrame(tick); };
$('oD').addEventListener('input', e => { oStop(); OSTILL = false; oSet(+e.target.value); });
$('oplay').addEventListener('click', () => { if (ORUN){ oStop(); return; } if (OP >= 6 || OSTILL) oSet(0); OSTILL = false; oGo(6, true); });
$('oprev').addEventListener('click', () => { OSTILL = false; oGo(Math.max(0, Math.ceil(OP - 1e-9) - 1)); });
$('onext').addEventListener('click', () => { OSTILL = false; oGo(Math.min(6, Math.floor(OP + 1e-9) + 1)); });
$('ostrip').innerHTML = DIMS.map((n, i) => `<button class="btn" type="button" data-i="${i}" aria-label="dimension ${n}"><canvas></canvas><b>${n}</b><span>${['a point', '2', '4', '24', '240', '4,320', '146,880'][i]}</span></button>`).join('');
const oThumb = i => { const cv = document.querySelectorAll('#ostrip canvas')[i], s = 2, w = 92; cv.width = cv.height = w * s; const g = cv.getContext('2d'); g.setTransform(s, 0, 0, s, 0, 0);
  const V = {g, W: w, H: w, yaw: 0, pitch: 0, zoom: 1, path: null, dot: null}; V.path = pts => { g.beginPath(); pts.forEach((q, j) => j ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1])); };
  V.dot = (q, r, col) => { g.fillStyle = col; g.beginPath(); g.arc(q[0], q[1], r, 0, 2 * Math.PI); g.fill(); }; oRest(V, i, 42); };
[0, 1, 2, 3, 4, 5].forEach(oThumb);
document.querySelectorAll('#ostrip button').forEach(b => b.addEventListener('click', () => { oStop(); OSTILL = false; oSet(+b.dataset.i); }));
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawOne(); DIMS.forEach((_, i) => oThumb(i)); drawJit(); drawE8(); drawSph(); });   // the canvases take the page's colours
setTimeout(() => { DBL.top(); oThumb(6); }, 400);   // rank 32 has 146,880 arrows; made once the page is up

// ================================================================ 4. the spheres
const EIS = [0, 1, 2, 3, 4, 5].map(k => [Math.cos(k * Math.PI / 3), Math.sin(k * Math.PI / 3), 0]);
const CUBO = []; for (const a of [1, -1]) for (const b of [1, -1]) CUBO.push([a, b, 0], [a, 0, b], [0, a, b]);
const I4 = [0, 1, 0, 0], hopf2 = q => qmul(qmul(q, I4), qconj(q)).slice(1).map(v => Math.round(v * 1e9) / 1e9);
const FIB3 = []; UNITS.forEach(q => { const h = hopf2(q).join(); let f = FIB3.find(x => x.key === h); if (!f) FIB3.push(f = {key: h, qs: []}); f.qs.push(q); });
const circlePts = q => Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return qmul(q, [Math.cos(t), Math.sin(t), 0, 0]); });
function frameOf(p){ const B = [p]; eye(4).forEach(e => { let v = e.slice(); B.forEach(b => { const d = dotN(v, b); v = v.map((x, i) => x - d * b[i]); }); const l = Math.hypot(...v); if (l > 1e-6 && B.length < 4) B.push(v.map(x => x / l)); }); return B; }
const stereo = (B, q) => { const d = 1 - dotN(q, B[0]); return [1, 2, 3].map(k => dotN(q, B[k]) / d); };
const POLE = (() => { let seed = 7, best = null; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  for (let t = 0; t < 300; t++){ const p = qnorm([rnd() - 0.5, rnd() - 0.5, rnd() - 0.5, rnd() - 0.5]), B = frameOf(p), r = Math.max(...FIB3.flatMap(f => circlePts(f.qs[0]).map(q => v3.norm(stereo(B, q))))); if (!best || r < best.r) best = {B, r, p}; }
  return best; })();
const hopf4 = r => { const a = r.slice(0, 4), b = r.slice(4); return [qN(a) - qN(b)].concat(qmul(a, qconj(b)).map(v => 2 * v)).map(v => Math.round(v * 1e9) / 1e9).join(); };
const FIB7 = [], ROOTFIB = ROOTS.map(r => { const k = hopf4(r); let i = FIB7.indexOf(k); if (i < 0){ FIB7.push(k); i = FIB7.length - 1; } return i; });
const kiss = P => { let d0 = Infinity; P.forEach((p, i) => P.forEach((q, j) => { if (i < j) d0 = Math.min(d0, Math.hypot(...p.map((v, k) => v - q[k]))); }));
  return {d0, count: P.filter((q, j) => j > 0 && Math.abs(Math.hypot(...P[0].map((v, k) => v - q[k])) - d0) < 1e-9).length, r: Math.hypot(...P[0])}; };
const kt = (N, n) => `the closest pair is ${n.d0.toFixed(6)} apart, the radius ${n.r.toFixed(6)}, so ${N} balls of that radius touch a central one without overlapping; each touches ${n.count} of the others`;
let SSEL = '3', SFIB = true;
const SV = view3('s3d', 560, 420, 140, 0.5, 0.4);
function drawSph(){
  const V = SV, g = V.g, live = cssv('--live'), muted = cssv('--muted'); V.clear(); let facts = '';
  const wire = r => { g.strokeStyle = muted; g.lineWidth = 0.7; g.globalAlpha = 0.5; for (let k = 0; k < 6; k++){ const ph = k * Math.PI / 6; V.path(Array.from({length: 97}, (_, i) => { const t = 2 * Math.PI * i / 96; return V.pr([r * Math.cos(t) * Math.cos(ph), r * Math.sin(t), r * Math.cos(t) * Math.sin(ph)]); })); g.stroke(); } g.globalAlpha = 1; };
  if (SSEL === '1'){ g.strokeStyle = live; g.lineWidth = 1.5; V.path(Array.from({length: 97}, (_, i) => V.pr([Math.cos(2 * Math.PI * i / 96), Math.sin(2 * Math.PI * i / 96), 0])), true); g.stroke();
    const z2 = p => [p[0] * p[0] - p[1] * p[1], 2 * p[0] * p[1]].map(v => Math.round(v * 1e9) / 1e9).join(), base = [...new Set(EIS.map(z2))];
    EIS.forEach(p => V.dot(V.pr(p), 5, SFIB ? HUE10[base.indexOf(z2(p))] : live)); const n = kiss(EIS.map(p => p.slice(0, 2)));
    facts = `<span>S¹</span><b>the 6 Eisenstein units; ${kt(6, n)}</b><span>Hopf</span><b>z ↦ z²: ${base.length} base points (the cube roots of 1), fibres {z, −z}</b>`; }
  if (SSEL === '2'){ wire(Math.SQRT2); CUBO.forEach(p => V.dot(V.pr(p), 5, live)); const n = kiss(CUBO);
    facts = `<span>S²</span><b>the 12 cuboctahedron vertices, D₃'s minimal vectors (D3_min_eq_cuboct); ${kt(12, n)}</b><span>Hopf</span><b>none here: S² is the base of S¹ → S³ → S², not a total space</b>`; }
  if (SSEL === '3'){ const sc = 1.3 / POLE.r, pt = q => V.pr(stereo(POLE.B, q).map(v => v * sc));
    if (SFIB) FIB3.forEach((f, i) => { g.strokeStyle = HUE10[i]; g.lineWidth = 1.4; V.path(circlePts(f.qs[0]).map(pt), true); g.stroke(); });
    UNITS.forEach(q => V.dot(pt(q), 4, SFIB ? HUE10[FIB3.findIndex(f => f.qs.includes(q))] : live)); const n = kiss(UNITS);
    facts = `<span>S³</span><b>the 24 Hurwitz units, D₄'s minimal vectors; ${kt(24, n)}</b><span>Hopf</span><b>q ↦ q i q̄: ${FIB3.length} base points (the octahedron ±i, ±j, ±k), fibres of ${FIB3[0].qs.length}, each on a great circle (drawn whole)</b>
      <span>the picture</span><b>stereographic projection from p = (${POLE.p.map(v => v.toFixed(3)).join(', ')}), a pole off the 6 circles so the picture stays finite; it sends circles to circles</b>`; }
  if (SSEL === '7'){ const m = E8.radU[7], pts = ROOTS.map(r => { const a = E8.pr2(E8.P1, r), b = E8.pr2(E8.P7, r); return V.pr([a[0] / m * 1.4, b[0] / m * 1.4, a[1] / m * 1.4]); });
    pts.forEach((q, i) => V.dot(q, 2.6, SFIB ? HUE10[ROOTFIB[i]] : live)); const n = kiss(ROOTS);
    facts = `<span>S⁷</span><b>the 240 roots of E₈ as Hurwitz pairs; ${kt(240, n)}</b><span>Hopf</span><b>(a, b) ↦ (N(a) − N(b), 2ab̄): ${FIB7.length} base points, fibres of ${[...new Set(FIB7.map((_, k) => ROOTFIB.filter(x => x === k).length))].join()}</b>
      <span>the picture</span><b>an orthogonal projection of ℝ⁸ to 3D: the two axes of the Coxeter plane and the first axis of the plane of exponent 7 (panel 3)</b>`; }
  $('sfacts').innerHTML = `<div class="kv">${facts}</div>`; }
SV.draw = drawSph;
$('ssel').addEventListener('change', e => { SSEL = e.target.value; drawSph(); });
$('sfib').addEventListener('click', () => { SFIB = !SFIB; $('sfib').classList.toggle('on', SFIB); drawSph(); });

// ================================================================ 5. the units of C, H, O by doubling
function cdMul(x, y){ const n = x.length; if (n === 1) return [x[0] * y[0]]; const h = n / 2, a = x.slice(0, h), b = x.slice(h), c = y.slice(0, h), d = y.slice(h), conj = v => [v[0]].concat(v.slice(1).map(t => -t));
  const sub = (u, v) => u.map((p, i) => p - v[i]), add = (u, v) => u.map((p, i) => p + v[i]); return sub(cdMul(a, c), cdMul(conj(d), b)).concat(add(cdMul(d, a), cdMul(b, conj(c)))); }
function drawCD(m){
  const n = 1 << m, E = eye(n), prod = (a, b) => cdMul(E[a], E[b]), same = (u, v) => u.every((x, i) => x === v[i]);
  let ok = true; const cell = (a, b) => { const nz = prod(a, b).map((v, i) => [v, i]).filter(([v]) => v !== 0); ok = ok && nz.length === 1 && nz[0][1] === (a ^ b) && Math.abs(nz[0][0]) === 1; return nz.length === 1 ? `${nz[0][0] > 0 ? '+' : '−'}e${nz[0][1]}` : '?'; };
  const name = m === 1 ? 'C' : m === 2 ? 'H' : 'O', ks = [...Array(n).keys()];
  $('cdtab').innerHTML = `<h4>e_a · e_b in ${name} (row a, column b; e0 = 1)</h4><table class="cd"><tr><th></th>${ks.map(b => `<th>e${b}</th>`).join('')}</tr>${ks.map(a => `<tr><th>e${a}</th>${ks.map(b => `<td>${cell(a, b)}</td>`).join('')}</tr>`).join('')}</table>`;
  const lines = []; for (let a = 1; a < n; a++) for (let b = a + 1; b < n; b++){ const c = a ^ b; if (c > b) lines.push([a, b, c]); }
  const assoc = (x, y, z) => same(cdMul(prod(x, y), E[z]), cdMul(E[x], prod(y, z))), assocLine = l => { const T = [0, ...l]; return T.every(x => T.every(y => T.every(z => assoc(x, y, z)))); };
  let nonassoc = 0; for (let x = 1; x < n; x++) for (let y = 1; y < n; y++) for (let z = 1; z < n; z++) if (!assoc(x, y, z)) nonassoc++;
  // the drawing: a standard layout (corners e4, e2, e1; midpoints e6, e3, e5; centre e7); only the incidences are computed
  const PP = m === 3 ? {4: [150, 30], 2: [20, 255], 1: [280, 255], 6: [85, 142.5], 3: [150, 255], 5: [215, 142.5], 7: [150, 180]} : m === 2 ? {1: [40, 140], 2: [260, 140], 3: [150, 140]} : {1: [150, 140]};
  let svg = `<svg viewBox="0 0 320 290" style="max-width:380px">`;
  lines.forEach(l => { const pts = l.map(i => PP[i]);
    const collinear = Math.abs((pts[1][0] - pts[0][0]) * (pts[2][1] - pts[0][1]) - (pts[1][1] - pts[0][1]) * (pts[2][0] - pts[0][0])) < 1;
    if (collinear){ const o = pts.slice().sort((p, q) => p[0] - q[0] || p[1] - q[1]); svg += `<line x1="${o[0][0]}" y1="${o[0][1]}" x2="${o[2][0]}" y2="${o[2][1]}" stroke="var(--accent)" stroke-width="1.4"/>`; }
    else { const c = PP[7], r = pts.reduce((s, p) => s + Math.hypot(p[0] - c[0], p[1] - c[1]), 0) / 3; svg += `<circle cx="${c[0]}" cy="${c[1]}" r="${r.toFixed(1)}" fill="none" stroke="var(--accent)" stroke-width="1.4"/>`; } });
  Object.entries(PP).forEach(([k, p]) => { svg += `<circle cx="${p[0]}" cy="${p[1]}" r="6" fill="var(--live)"/><text x="${p[0] + 9}" y="${p[1] - 8}" font-size="12" fill="var(--ink)" font-family="ui-monospace,monospace">e${k} (${(+k).toString(2).padStart(m, '0')})</text>`; });
  $('fano').innerHTML = svg + '</svg>';
  $('cdfacts').innerHTML = `<div class="kv"><span>products</span><b>e_a e_b = ±e_(a⊕b) for every a, b: ${ok ? 'yes' : 'NO'}</b><span>imaginary units</span><b>${n - 1}, labelled by the nonzero vectors of F₂${m === 1 ? '' : m === 2 ? '²' : '³'}</b>
    <span>lines</span><b>${lines.length} triple${lines.length === 1 ? '' : 's'} {a, b, a ⊕ b}${lines.length ? `; each, with 1, spans an associative copy of H: ${lines.every(assocLine) ? 'yes' : 'NO'}` : ''}</b>
    <span>associative</span><b>${nonassoc === 0 ? 'yes' : `no: ${nonassoc} of ${(n - 1) ** 3} triples of imaginary units fail (xy)z = x(yz)`}</b>
    <span>the drawing</span><b>a standard layout; which units lie on which line is computed</b></div>`; }
$('cdm').addEventListener('change', e => drawCD(+e.target.value));

// ================================================================ 6. the Ricci flow on a Brandt level
function jacobiEig(A0){ const n = A0.length, A = A0.map(r => r.slice());
  for (let sweep = 0; sweep < 100; sweep++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] ** 2; if (off < 1e-24) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-16) continue;
      const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (th >= 0 ? 1 : -1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
      for (let k = 0; k < n; k++){ const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
      for (let k = 0; k < n; k++){ const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; } } }
  return A.map((r, i) => r[i]).sort((a, b) => a - b); }
function drawFlow(q){
  const L = D.levels.find(l => l.q === q), n = L.n, w = L.m.map(m => 6 / m), H = L.B.map((row, i) => row.map((b, j) => ((i === j ? 3 : 0) - b) * w[j]));
  const sym = Math.max(...H.flatMap((row, i) => row.map((v, j) => Math.abs(v - H[j][i])))), ph = w.map(x => 1 / x), kern = Math.max(...mvec(H, ph).map(Math.abs));
  const ev = jacobiEig(H.map((r, i) => r.map((v, j) => (v + H[j][i]) / 2))), pos = ev.filter(x => x > 1e-9), lam1 = pos[0], lmax = ev[ev.length - 1];
  plot($('fspec'), {w: 420, h: 300, x: {min: 0, max: n + 1, label: 'eigenvalue number'}, y: {min: -0.5, max: Math.max(14, lmax + 0.5), label: 'eigenvalue of H'},
    hlines: [{y: GAP, label: '3 − 2√2', color: 'var(--live)'}], series: [{pts: ev.map((v, i) => [i + 1, v, v.toFixed(6)]), color: 'var(--accent)', r: 4}]});
  let seed = q; const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647, x0 = Array.from({length: n}, () => rnd() * 2 - 1), x0n = Math.hypot(...x0), dt = 1 / 18, c = dotN(x0, ph) / dotN(ph, ph), pts = [], bnd = [];
  let x = x0.slice(); for (let N = 0; N <= 300; N++){ const d = Math.hypot(...x.map((v, i) => v - c * ph[i])); pts.push([N, Math.max(d, 1e-18)]); bnd.push([N, Math.pow(1 - dt * GAP, N) * x0n]); const Hx = mvec(H, x); x = x.map((v, i) => v - dt * Hx[i]); }
  plot($('fdist'), {w: 420, h: 300, x: {min: 0, max: 300, label: 'steps N (dt = 1/18)'}, y: {min: Math.pow(10, Math.floor(Math.log10(Math.min(...pts.map(p => p[1]))))), max: 10, log: true, label: 'distance'}, series: [{pts: bnd, line: true, r: 0, color: 'var(--live)', dash: true}, {pts, line: true, r: 0, color: 'var(--accent)'}]});
  $('ffacts').innerHTML = `<div class="kv"><span>level</span><b>q = ${q}, ${n} class${n === 1 ? '' : 'es'}, weights w = (${w.map(v => +v.toFixed(3)).join(', ')})</b><span>H = (3I − B)D</span><b>symmetric to ${sym.toExponential(1)}; H·(1/w) = 0 to ${kern.toExponential(1)}; ${ev.length - pos.length} zero eigenvalue${ev.length - pos.length === 1 ? '' : 's'}</b>
    <span>rate</span><b>${pos.length ? `smallest positive eigenvalue ${lam1.toFixed(6)} ${lam1 >= GAP ? '≥' : '<'} 3 − 2√2 = ${GAP.toFixed(6)}; largest ${lmax.toFixed(4)} ${lmax <= 18 ? '≤' : '>'} 18${L.lam1 !== null ? ` (the quick test ricci_levels.py: ${L.lam1})` : ''}` : 'one class: H = 0, no direction but the photon'}</b>
    <span>after 300 steps</span><b>distance ${pts[300][1].toExponential(2)} against the bound ${bnd[300][1].toExponential(2)}: ${pts[300][1] <= bnd[300][1] ? 'inside' : 'OUTSIDE'} (start drawn from a seed, not the quick test's)</b>
    <span>Lean</span><b>${q === 167 ? 'the rate is proved at this level (ricci_flow_gap_167)' : 'proved at 167 only; at this level it is computed, not a Lean statement'}</b></div>`; }
const flev = $('flev'); flev.innerHTML = D.levels.map(l => `<option value="${l.q}">${l.q} (${l.n} class${l.n === 1 ? '' : 'es'})${l.q === 167 ? ', Lean' : ''}</option>`).join(''); flev.value = 167;
flev.addEventListener('change', () => drawFlow(+flev.value));

// ================================================================ start
oSet(4); drawJit(); drawE8(); drawSph(); drawCD(3); drawFlow(167);
