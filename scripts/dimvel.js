// "E₈ seen from some of its dimensions" on unfold.html (RH.DimensionVelocity, Vendor/Whole/Dec29/DimensionVelocity/).
// Everything is computed here from the definitions: the vectors, the views (orthonormal frames of the dimensions kept), the length each vector keeps
// and hides, the mean and the variance. The golden view is the projector ½ + √5/10 + (√5/5)(W⁶ + W²⁴) of RH.Connect.E8Fold.proj for a Coxeter
// element W; the triality view is spanned by the two times and the two whites of RH.ColourTime, the colour view is what is at right angles to the times.
(() => {
  if (!$('dvarc')) return;
  const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0), S5 = Math.sqrt(5), PH = (1 + S5) / 2;
  const ax = (n, i) => Array.from({length: n}, (_, j) => +(i === j));
  // ---------------------------------------------------------------- the vectors
  const E8R = [];
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const a of [1, -1]) for (const b of [1, -1]) { const v = Array(8).fill(0); v[i] = a; v[j] = b; E8R.push(v); }
  for (let m = 0; m < 256; m++) { const v = Array.from({length: 8}, (_, i) => m >> i & 1 ? -.5 : .5); if (v.filter(x => x < 0).length % 2 === 0) E8R.push(v); }
  const CUB = []; for (let i = 0; i < 4; i++) for (const s of [1, -1]) CUB.push(ax(4, i).map(x => x * s));
  const HUR = CUB.concat(Array.from({length: 16}, (_, m) => Array.from({length: 4}, (_, i) => m >> i & 1 ? -.5 : .5)));
  const HEX = Array.from({length: 6}, (_, k) => [Math.cos(k * Math.PI / 3), Math.sin(k * Math.PI / 3)]);
  const SETS = {
    e8: {n: 8, V: E8R, name: 'the 240 roots of E₈', one: 'root', many: 'roots', round: true},
    hur: {n: 4, V: HUR, name: 'the 24 Hurwitz units', one: 'unit', many: 'units', round: true},
    hex: {n: 2, V: HEX, name: 'the 6 vectors of the hexagon', one: 'vector', many: 'vectors', round: true},
    cub: {n: 4, V: CUB, name: 'the 8 vectors ±eᵢ of ℤ⁴', one: 'vector', many: 'vectors', round: false}};
  // ---------------------------------------------------------------- frames
  const gs = (V, from = []) => { const o = from.slice(), k0 = o.length;
    for (const v0 of V) { let v = v0.slice(); for (let q = 0; q < 2; q++) for (const u of o) { const d = dot(u, v); v = v.map((x, i) => x - d * u[i]); } const l = Math.sqrt(dot(v, v)); if (l > 1e-7) o.push(v.map(x => x / l)); }
    return o.slice(k0); };
  let seed = 7; const rnd = () => { seed = (seed * 48271) % 2147483647; return seed / 2147483647; };
  const gauss = () => Math.sqrt(-2 * Math.log(rnd())) * Math.cos(2 * Math.PI * rnd());
  const randomFrame = (n, k) => gs(Array.from({length: k}, () => Array.from({length: n}, gauss)));
  const GOLD = (() => { const f = [1, 0.31, 0.173, 0.0727, 0.0219, 0.00813, 0.00271, 0.00097], key = r => r.map(v => Math.round(2 * v)).join(), all = new Set(E8R.map(key)), pos = E8R.filter(r => dot(r, f) > 0);
    const less = (a, b) => a.map((v, i) => v - b[i]), simple = pos.filter(a => !pos.some(b => b !== a && all.has(key(less(a, b))) && dot(less(a, b), f) > 0));
    const mul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, v, k) => s + v * B[k][j], 0))), I = Array.from({length: 8}, (_, i) => ax(8, i));
    let W = I; simple.forEach(s => { W = mul(W, I.map((r, i) => r.map((v, j) => v - s[i] * s[j]))); });
    const P = [I]; for (let k = 1; k <= 24; k++) P.push(mul(P[k - 1], W));
    return gs(I.map((r, i) => r.map((v, j) => (.5 + S5 / 10) * v + S5 / 5 * (P[6][i][j] + P[24][i][j])))).slice(0, 4); })();
  const TIME = [[-2, 0, 0, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0]], WHITE = [[2, 0, 4, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 2, -4]];
  const TRI = gs(TIME.concat(WHITE)), COL = gs(Array.from({length: 8}, (_, i) => ax(8, i)), gs(TIME));
  // the turn between two views of one size, along their principal angles: a rotation, so every moment of it is an honest projection
  const eig = M0 => { const n = M0.length, M = M0.map(r => r.slice()), U = Array.from({length: n}, (_, i) => ax(n, i));
    for (let sw = 0; sw < 40; sw++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) { if (Math.abs(M[p][q]) < 1e-14) continue;
      const th = .5 * Math.atan2(2 * M[p][q], M[q][q] - M[p][p]), c = Math.cos(th), s = Math.sin(th);
      for (let k = 0; k < n; k++) { const a = M[k][p], b = M[k][q]; M[k][p] = c * a - s * b; M[k][q] = s * a + c * b; }
      for (let k = 0; k < n; k++) { const a = M[p][k], b = M[q][k]; M[p][k] = c * a - s * b; M[q][k] = s * a + c * b; }
      for (let k = 0; k < n; k++) { const a = U[k][p], b = U[k][q]; U[k][p] = c * a - s * b; U[k][q] = s * a + c * b; } }
    return {val: M.map((r, i) => r[i]), U}; };
  const turn = (A, B) => { const k = A.length, n = A[0].length, C = A.map(a => B.map(b => dot(a, b))), {val, U} = eig(C.map(r => C.map(s => dot(r, s)))), ord = val.map((v, i) => i).sort((i, j) => val[j] - val[i]);
    const A1 = ord.map(j => Array.from({length: n}, (_, x) => A.reduce((s, a, i) => s + U[i][j] * a[x], 0))), B1 = [];
    A1.forEach(a => { const b = Array.from({length: n}, (_, x) => B.reduce((s, v) => s + dot(a, v) * v[x], 0)), l = Math.sqrt(dot(b, b)); if (l > 1e-6) B1.push(gs([b], B1)[0] || null); else B1.push(null); });
    const have = B1.filter(Boolean), rest = gs(B, have); for (let i = 0, r = 0; i < k; i++) if (!B1[i]) B1[i] = rest[r++];
    const T = A1.map((a, i) => { const c = Math.max(-1, Math.min(1, dot(a, B1[i]))), w = B1[i].map((x, j) => x - c * a[j]), l = Math.sqrt(dot(w, w)); return {a, th: Math.acos(c), w: l > 1e-9 ? w.map(x => x / l) : w.map(() => 0)}; });
    return t => gs(T.map(({a, th, w}) => a.map((x, j) => Math.cos(t * th) * x + Math.sin(t * th) * w[j]))); };
  // ---------------------------------------------------------------- the state
  const ST = {set: 'e8', view: 'golden', F: GOLD, k: 4, raf: 0, wait: 0, playing: false};
  const NAME = {golden: 'the golden fold', tri: 'the triality projection', col: 'the six signed colours', axes: 'coordinate axes', rnd: 'a view at random'};
  const frameOf = (v, n, k) => v === 'golden' ? GOLD : v === 'tri' ? TRI : v === 'col' ? COL : v === 'axes' ? Array.from({length: k}, (_, i) => ax(n, i)) : randomFrame(n, k);
  const measure = F => { const S = SETS[ST.set], N = S.V.length, L2 = dot(S.V[0], S.V[0]), vel = S.V.map(x => 2 * F.reduce((s, u) => s + dot(u, x) ** 2, 0) / L2 - 1).map(v => Math.max(-1, Math.min(1, v)));
    const mean = vel.reduce((a, b) => a + b, 0) / N, vr = vel.reduce((a, b) => a + (b - mean) ** 2, 0) / N, n = S.n, A = F.length, v = (2 * A - n) / n;
    return {S, N, L: Math.sqrt(L2), vel, mean, vr, n, A, B: n - A, v, tv: (1 - v * v) * 2 / (n + 2)}; };
  const col = v => Math.abs(v) < 1e-9 ? 'var(--muted)' : v > 0 ? 'var(--dvk)' : 'var(--dvh)', sg = (v, d = 3) => (Math.abs(v) < 5e-10 ? '0' : (v > 0 ? '+' : '−') + Math.abs(v).toFixed(d));
  const NB = 25, bins = vel => { const c = Array(NB).fill(0); vel.forEach(v => { c[Math.max(0, Math.min(NB - 1, Math.round(v * NB / 2) + (NB - 1) / 2))]++; }); return c; };
  const groups = vel => { const g = new Map(); vel.forEach(v => { const k = Math.round(v * 1e6); g.set(k, (g.get(k) || 0) + 1); }); return [...g].map(([k, c]) => [k / 1e6, c]).sort((a, b) => a[0] - b[0]); };
  const NICE = v => { const t = [[1, '1'], [0, '0'], [1 / 3, '⅓'], [1 / 2, '½'], [1 / 4, '¼'], [3 / 4, '¾'], [1 / S5, '1/√5']].find(([x]) => Math.abs(Math.abs(v) - x) < 2e-6); return t ? (v < -1e-9 ? '−' : v > 1e-9 ? '+' : '') + t[1] : sg(v); };
  // ---------------------------------------------------------------- picture 1: every vector on one arc, length kept across, length hidden up
  function drawArc(M, still){
    const W = 440, H = 400, x0 = 52, y0 = H - 46, R = 318, pt = (v, r = 1) => [x0 + R * r * Math.sqrt((1 + v) / 2), y0 - R * r * Math.sqrt((1 - v) / 2)], f = x => x.toFixed(1);
    const sd = Math.sqrt(M.vr), lo = Math.max(-1, M.mean - sd), hi = Math.min(1, M.mean + sd), [ax1, ay1] = pt(lo), [ax2, ay2] = pt(hi), [mx, my] = pt(M.mean, 1.06), G = groups(M.vel), many = new Map(G.map(([v, c]) => [Math.round(v * 1e6), c]));
    let s = `<path d="M${x0},${y0}L${f(ax1)},${f(ay1)}A${R},${R} 0 0 1 ${f(ax2)},${f(ay2)}Z" fill="var(--soft)"/>`;
    s += `<g class="ax"><line class="frame" x1="${x0}" y1="${y0}" x2="${x0 + R + 34}" y2="${y0}"/><line class="frame" x1="${x0}" y1="${y0}" x2="${x0}" y2="${y0 - R - 34}"/><path d="M${x0 + R},${y0}A${R},${R} 0 0 0 ${x0},${y0 - R}" fill="none" stroke="var(--line)"/>`;
    s += `<text class="lab" x="${x0 + R / 2}" y="${H - 12}" text-anchor="middle">length kept, in the ${M.A} dimension${M.A > 1 ? 's' : ''} seen</text><text class="lab" transform="translate(20,${y0 - R / 2}) rotate(-90)" text-anchor="middle">length hidden, in the other ${M.B}</text></g>`;
    s += `<line x1="${x0}" y1="${y0}" x2="${f(mx)}" y2="${f(my)}" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="6 4"/>`;
    const op = still && G.length < 9 ? 1 : .45;
    const dots = still && G.length < 9 ? G.map(([v, c]) => [v, c]) : M.vel.map(v => [v, 0]);
    dots.forEach(([v, c]) => { const [x, y] = pt(v), n = c || many.get(Math.round(v * 1e6)) || 1, r = c ? 5 + 1.1 * Math.sqrt(c) : 5;
      s += `<circle cx="${f(x)}" cy="${f(y)}" r="${f(r)}" fill="${col(v)}" fill-opacity="${op}" stroke="var(--panel)" stroke-width="${c ? 2 : 1}" data-tip="velocity ${NICE(v)}: keeps ${(50 * (1 + v)).toFixed(1)} % of its length², hides ${(50 * (1 - v)).toFixed(1)} %<br>${n} ${n > 1 ? M.S.many : M.S.one} there"/>`;
      if (c) { const a = Math.atan2(Math.sqrt((1 - v) / 2), Math.sqrt((1 + v) / 2)), q = R + r + 9; s += `<text x="${f(x0 + q * Math.cos(a))}" y="${f(y0 - q * Math.sin(a) + 4)}" text-anchor="${a > 1.4 ? 'middle' : 'start'}" font-size="12.5" fill="var(--ink)">${c}</text>`; } });
    const am = Math.atan2(Math.sqrt((1 - M.mean) / 2), Math.sqrt((1 + M.mean) / 2)), q = R * .55;
    s += `<text transform="translate(${f(x0 + q * Math.cos(am) - 7 * Math.sin(am))},${f(y0 - q * Math.sin(am) - 7 * Math.cos(am))}) rotate(${f(-am * 180 / Math.PI)})" text-anchor="middle" font-size="12.5" fill="var(--ink)">mean ${sg(M.mean)}</text>`;
    $('dvarc').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="each of ${M.S.name} as a point: the length kept across, the length hidden up; mean velocity ${sg(M.mean)}">${s}</svg>`;
  }
  // ---------------------------------------------------------------- picture 2: how many vectors at each velocity
  function drawHist(M, top, still){
    const W = 460, H = 400, m = {l: 46, r: 14, t: 40, b: 46}, G = groups(M.vel), exact = still && G.length < 9, c = bins(M.vel), ym = Math.max(top, 1.12 * Math.max(...(exact ? G.map(g => g[1]) : c))), iw = W - m.l - m.r, fx = v => m.l + (v + 1 + 1 / NB) / (2 + 2 / NB) * iw, fy = y => H - m.b - y / ym * (H - m.t - m.b), f = x => x.toFixed(1);
    const sd = Math.sqrt(M.vr), lo = fx(Math.max(-1, M.mean - sd)), hi = fx(Math.min(1, M.mean + sd)), bw = Math.min(24, iw / (NB + 1)) - 2;
    let s = `<rect x="${f(lo)}" y="${m.t}" width="${f(hi - lo)}" height="${H - m.t - m.b}" fill="var(--soft)"/><g class="ax">`;
    ticks(0, ym, 4).filter(y => y === Math.round(y)).forEach(y => { s += `<line x1="${m.l}" y1="${f(fy(y))}" x2="${W - m.r}" y2="${f(fy(y))}"/><text x="${m.l - 7}" y="${f(fy(y) + 4)}" text-anchor="end">${y}</text>`; });
    [[-1, '−1'], [-.5, '−½'], [0, '0'], [.5, '½'], [1, '1']].forEach(([v, t]) => { s += `<text x="${f(fx(v))}" y="${H - m.b + 16}" text-anchor="middle">${t}</text>`; });
    s += `<text class="lab" x="${m.l + iw / 2}" y="${H - 8}" text-anchor="middle">velocity: (kept − hidden) / whole, in length²</text><text class="lab" transform="translate(12,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">${M.S.many}</text></g>`;
    (exact ? G : c.map((k, i) => [(i - (NB - 1) / 2) * 2 / NB, k])).forEach(([v, k]) => { if (!k) return; const x = fx(v) - bw / 2, y = fy(k), h = fy(0) - y, r = Math.min(4, h, bw / 2);
      s += `<path d="M${f(x)},${f(fy(0))}V${f(y + r)}Q${f(x)},${f(y)} ${f(x + r)},${f(y)}H${f(x + bw - r)}Q${f(x + bw)},${f(y)} ${f(x + bw)},${f(y + r)}V${f(fy(0))}Z" fill="${col(v)}" data-tip="${k} ${k > 1 ? M.S.many : M.S.one} ${exact ? `at velocity ${NICE(v)}` : `with velocity from ${sg(v - 1 / NB, 2)} to ${sg(v + 1 / NB, 2)}`}"/>`; });
    s += `<line x1="${f(fx(M.mean))}" y1="${m.t - 4}" x2="${f(fx(M.mean))}" y2="${f(fy(0))}" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="6 4"/>`;
    const lx = Math.max(m.l + 92, Math.min(W - m.r - 92, fx(M.mean)));
    s += `<text x="${f(lx)}" y="${m.t - 24}" text-anchor="middle" font-size="12.5" fill="var(--ink)">mean ${sg(M.mean)}</text><text x="${f(lx)}" y="${m.t - 9}" text-anchor="middle" font-size="12.5" fill="var(--muted)">grey band: ± spread ${sd.toFixed(3)}</text>`;
    $('dvhist').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="how many of ${M.S.name} have each velocity; mean ${sg(M.mean)}, spread ${sd.toFixed(3)}">${s}</svg>`;
  }
  const FRAC = (a, b) => { const g = (x, y) => y ? g(y, x % y) : Math.abs(x), d = g(a, b) || 1; const p = a / d, q = b / d; return q === 1 ? String(p).replace('-', '−') : `${String(p).replace('-', '−')}/${q}`; };
  function facts(M, still){
    const G = groups(M.vel), okm = Math.abs(M.mean - M.v) < 1e-9, okv = Math.abs(M.vr - M.tv) < 1e-9, half = M.A === M.B, typ = Math.sqrt(M.vr), D = (1 + typ) / (1 - typ);
    const n = M.n, A = M.A, B = M.B, tvn = 2 * (n * n - (A - B) ** 2), tvd = n * n * (n + 2);
    let h = `<div class="kv"><span>looking at</span><b>${M.S.name}, from ${NAME[ST.view]}</b><span>dimensions</span><b>${A} kept, ${B} hidden</b>`;
    h += `<span>mean velocity</span><b>${sg(M.mean, 6)}; ${M.S.round ? 'the theorem says ' : ''}(${A} − ${B})/${n} = ${FRAC(A - B, n)}${okm ? '' : ' ✗'}${M.S.round ? '' : ', which needs only the second powers'}</b>`;
    h += `<span>variance</span><b>${M.vr.toFixed(6)}; ${M.S.round ? `the theorem says (1 − v²)·2/${n + 2} = ${FRAC(tvn, tvd)}${okv ? '' : ' ✗'}` : `not (1 − v²)·2/${n + 2} = ${FRAC(tvn, tvd)}${okv ? ', though here they agree' : ''}: these eight are not spread like a sphere to fourth powers`}</b>`;
    if (half && M.S.round) h += `<span>typical speed</span><b>√(2/${n + 2}) = ${typ.toFixed(6)}; Doppler factor ${D.toFixed(6)}${n === 8 ? ' = φ²' : n === 4 ? ' = 2 + √3' : ' = (1 + √2)²'}; rapidity ${(Math.log(D) / 2).toFixed(6)}${n === 8 ? ' = log φ' : ''}</b>`;
    h += `<span>the velocities</span><b>${!still ? 'moving' : G.length < 9 ? G.map(([v, c]) => `${c} at ${NICE(v)}`).join(', ') : `${G.length} different ones`}</b></div>`;
    $('dvfacts').innerHTML = h;
    if (still && G.length < 9) $('dvtab').innerHTML = `<tr><th>velocity</th><th>${M.S.many}</th></tr>` + G.map(([v, c]) => `<tr><td class="n">${NICE(v)}</td><td class="n">${c}</td></tr>`).join('');
    else if (still) { const c = bins(M.vel); $('dvtab').innerHTML = `<tr><th>velocity from</th><th>to</th><th>${M.S.many}</th></tr>` + c.map((k, i) => { const v = (i - (NB - 1) / 2) * 2 / NB; return k ? `<tr><td class="n">${sg(v - 1 / NB, 2)}</td><td class="n">${sg(v + 1 / NB, 2)}</td><td class="n">${k}</td></tr>` : ''; }).join(''); }
  }
  const topOf = F => 1.12 * Math.max(...bins(measure(F).vel));
  // ---------------------------------------------------------------- picture 4: the shells of norm 4 and 6, and Ramanujan's τ (RH.DimensionVelocity.mean_departure)
  const SHELL = {1: E8R};
  const shellOf = n => { if (SHELL[n]) return SHELL[n]; const out = [], N = 8 * n, B = Math.floor(Math.sqrt(N));
    for (const par of [0, 1]) { const vals = []; for (let a = -B; a <= B; a++) if (((a % 2) + 2) % 2 === par) vals.push(a);
      const rec = (y, left, sum) => { if (y.length === 8) { if (left === 0 && ((sum % 4) + 4) % 4 === 0) out.push(y.map(v => v / 2)); return; }
        for (const a of vals) if (a * a <= left) rec(y.concat(a), left - a * a, sum + a); };
      rec([], N, 0); }
    return (SHELL[n] = out); };
  const TAU = {1: 1, 2: -24, 3: 252}, SIG = {1: 1, 2: 9, 3: 28}, RAT = n => TAU[n] / (n ** 4 * SIG[n]);
  const round4 = k => { const t = 2 * k - 8; return (t ** 4 + 128 * t * t + 1152) / 13440; };
  const A16 = {1: 1, 2: 216, 3: -3348};   // the coefficients of ΔE₄ = Δ·θ_E8 (RH.DimensionVelocity.aQ_values)
  const roundP = (k, p) => { const a = k / 2, b = (8 - k) / 2; let m = [1]; for (let j = 0; j < p; j++) m.push(m[j] * (a + j) / (a + b + j));
    let c = 1, t = 0; for (let j = 0; j <= p; j++) { t += c * 2 ** j * m[j] * (-1) ** (p - j); c = c * (p - j) / (j + 1); } return t; };
  const meanVp = (F, V, p) => V.reduce((s, x) => { const L = dot(x, x), v = 2 * F.reduce((a, u) => a + dot(u, x) ** 2, 0) / L - 1; return s + v ** p; }, 0) / V.length;
  const meanV4 = (F, V) => V.reduce((s, x) => { const L = dot(x, x), v = 2 * F.reduce((a, u) => a + dot(u, x) ** 2, 0) / L - 1; return s + v ** 4; }, 0) / V.length;
  function drawShells(F){
    const el = $('dvshell'); if (!el) return; const box = $('dvshellbox');
    if (ST.set !== 'e8') { box.hidden = true; return; } box.hidden = false;
    const R = round4(F.length), d = [1, 2, 3].map(n => meanV4(F, shellOf(n)) - R), pr = [1, 2, 3].map(n => RAT(n) * d[0]);
    const W = 560, H = 270, m = {l: 64, r: 16, t: 26, b: 42}, ym = Math.max(1e-6, ...d.map(Math.abs), ...pr.map(Math.abs)) * 1.18, cw = (W - m.l - m.r) / 3;
    const fy = v => m.t + (H - m.t - m.b) / 2 - v / ym * (H - m.t - m.b) / 2, f = x => x.toFixed(1), bw = 24;
    let s = `<g class="ax"><line x1="${m.l}" y1="${f(fy(0))}" x2="${W - m.r}" y2="${f(fy(0))}" stroke="var(--line)"/>`;
    [-1, -.5, .5, 1].forEach(t => { const v = t * ym / 1.18; s += `<line x1="${m.l}" y1="${f(fy(v))}" x2="${W - m.r}" y2="${f(fy(v))}"/><text x="${m.l - 7}" y="${f(fy(v) + 4)}" text-anchor="end">${v.toFixed(4)}</text>`; });
    s += `<text x="${m.l - 7}" y="${f(fy(0) + 4)}" text-anchor="end">0</text><text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">mean v⁴ − round value</text></g>`;
    const name = ['roots, |x|² = 2: 240', 'shell |x|² = 4: 2160', 'shell |x|² = 6: 6720'];
    d.forEach((v, i) => { const x0 = m.l + i * cw + cw / 2 - bw / 2, y = fy(Math.max(v, 0)), h = Math.abs(fy(v) - fy(0)), up = v >= 0;
      s += `<rect x="${f(x0)}" y="${f(up ? y : fy(0))}" width="${bw}" height="${f(Math.max(1, h))}" rx="3" fill="${up ? 'var(--dvk)' : 'var(--dvh)'}" data-tip="${name[i]} vectors<br>mean v⁴ − round = ${v.toExponential(4)}${i ? `<br>τ(${i + 1})/(${i + 1}⁴σ₃(${i + 1})) × roots' = ${pr[i].toExponential(4)}` : ''}"/>`;
      if (i) s += `<line x1="${f(x0 - 10)}" y1="${f(fy(pr[i]))}" x2="${f(x0 + bw + 10)}" y2="${f(fy(pr[i]))}" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>`;
      s += `<text x="${f(x0 + bw / 2)}" y="${H - m.b + 16}" text-anchor="middle" font-size="12" fill="var(--muted)">${name[i]}</text>`;
      s += `<text x="${f(x0 + bw / 2)}" y="${f(up ? fy(v) - 7 : fy(v) + 15)}" text-anchor="middle" font-size="12" fill="var(--ink)">${i ? `× ${(v / d[0]).toFixed(4)}` : 'roots'}</text>`; });
    el.innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="departure from round on the first three shells of E8 for this view">${s}</svg>`;
    const R6 = roundP(F.length, 6), e = [1, 2, 3].map(n => meanVp(F, shellOf(n), 6) - R6);
    const c = n => [TAU[n] / (n ** 4 * SIG[n]), A16[n] / (n ** 6 * SIG[n])], [a1, b1] = c(1), [a2, b2] = c(2), det = a1 * b2 - a2 * b1;
    const X = (e[0] * b2 - e[1] * b1) / det, Y = (a1 * e[1] - a2 * e[0]) / det, [a3, b3] = c(3), pred = a3 * X + b3 * Y;
    $('dvshellnote').textContent = (Math.abs(d[0]) < 1e-9 ? 'Fourth power: this view is round on the roots, so on every shell. ' :
      `Fourth power: ratios to the roots ${(d[1] / d[0]).toFixed(6)} and ${(d[2] / d[0]).toFixed(6)}; τ gives −1/6 and 1/9. `) +
      `Sixth power: from shells 1 and 2 the part Δ carries is ${X.toExponential(4)} and the part ΔE₄ carries ${Y.toExponential(4)}; they predict shell 3 at ${pred.toExponential(6)}, counted ${e[2].toExponential(6)}.`;
  }
  function draw(still = true, top = 0){ const M = measure(ST.F); drawArc(M, still); drawHist(M, top, still); facts(M, still); drawShells(ST.F); if (still) buttons(); }
  function buttons(){ const S = SETS[ST.set], e = ST.set === 'e8';
    $('dvk').max = S.n - 1; $('dvk').value = ST.k; $('dvkv').textContent = `${ST.k} of ${S.n}`; $('dvk').disabled = S.n === 2;
    document.querySelectorAll('[data-dv]').forEach(b => { const v = b.dataset.dv; b.hidden = !e && (v === 'golden' || v === 'tri' || v === 'col'); b.classList.toggle('on', v === ST.view); b.setAttribute('aria-pressed', v === ST.view); }); }
  function stop(){ cancelAnimationFrame(ST.raf); clearTimeout(ST.wait); ST.playing = false; $('dvplay').textContent = 'Keep turning'; $('dvplay').classList.remove('on'); }
  const ease = t => t * t * (3 - 2 * t);
  function go(view, F, done, ms = 2600){ cancelAnimationFrame(ST.raf); ST.view = view; const A = ST.F, same = A.length === F.length && A[0].length === F[0].length; ST.k = F.length;
    if (!same || matchMedia('(prefers-reduced-motion: reduce)').matches) { ST.F = F; draw(); if (done) ST.raf = requestAnimationFrame(done); return; }
    buttons(); const at = turn(A, F), y0 = topOf(A), y1 = topOf(F), t0 = performance.now();
    const step = now => { const t = Math.min(1, (now - t0) / ms); if (t >= 1) { ST.F = F; draw(); if (done) done(); return; } ST.F = at(ease(t)); draw(false, y0 + (y1 - y0) * ease(t)); ST.raf = requestAnimationFrame(step); };
    ST.raf = requestAnimationFrame(step); }
  document.querySelectorAll('[data-dv]').forEach(b => b.addEventListener('click', () => { stop(); const v = b.dataset.dv, S = SETS[ST.set]; go(v, frameOf(v, S.n, ST.k)); }));
  $('dvset').addEventListener('change', e => { stop(); ST.set = e.target.value; const S = SETS[ST.set]; ST.k = S.n / 2; ST.view = ST.set === 'e8' ? 'golden' : ST.set === 'cub' ? 'axes' : 'rnd'; ST.F = frameOf(ST.view, S.n, ST.k); draw(); });
  $('dvk').addEventListener('input', e => { stop(); ST.k = +e.target.value; ST.view = ST.view === 'axes' ? 'axes' : 'rnd'; ST.F = frameOf(ST.view, SETS[ST.set].n, ST.k); draw(); });
  $('dvplay').addEventListener('click', () => { if (ST.playing) { stop(); draw(); return; } ST.playing = true; $('dvplay').textContent = 'Stop'; $('dvplay').classList.add('on');
    const S = SETS[ST.set]; let i = 0; const seq = ST.set === 'e8' && ST.k === 4 ? ['tri', 'rnd', 'golden', 'rnd'] : ['rnd'];
    const next = () => { if (!ST.playing) return; const v = seq[i++ % seq.length], F = frameOf(v, S.n, ST.k); go(v, F, () => { if (ST.playing) ST.wait = setTimeout(next, 1300); }, 3600); };
    next(); });
  draw();
  // ---------------------------------------------------------------- picture 3: half kept, in every even dimension
  (() => { const W = 560, H = 300, m = {l: 50, r: 20, t: 18, b: 44}, X0 = 0, X1 = 25, Y0 = 2, Y1 = 6.4, fx = v => m.l + (v - X0) / (X1 - X0) * (W - m.l - m.r), fy = v => H - m.b - (v - Y0) / (Y1 - Y0) * (H - m.t - m.b);
    let s = '<g class="ax">';
    [2, 3, 4, 5, 6].forEach(y => { s += `<line x1="${m.l}" y1="${fy(y)}" x2="${W - m.r}" y2="${fy(y)}"/><text x="${m.l - 8}" y="${fy(y) + 4}" text-anchor="end">${y}</text>`; });
    for (let n = 2; n <= 24; n += 2) s += `<text x="${fx(n)}" y="${H - m.b + 16}" text-anchor="middle">${n}</text>`;
    s += `<text class="lab" x="${(m.l + W - m.r) / 2}" y="${H - 6}" text-anchor="middle">number of dimensions n, half of them kept</text><text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">Doppler factor + its inverse</text></g>`;
    const U = {2: '(1 + √2)², in ℚ(√2)', 4: '2 + √3, in ℚ(√3)', 8: 'φ², in ℚ(√5)'};
    for (let n = 2; n <= 24; n += 2) { const v = Math.sqrt(2 / (n + 2)), d = (1 + v) / (1 - v), y = d + 1 / d, u = 8 % n === 0;
      s += `<circle cx="${fx(n)}" cy="${fy(y).toFixed(1)}" r="${u ? 7 : 5}" fill="${u ? 'var(--dvk)' : 'var(--muted)'}" fill-opacity="${u ? 1 : .55}" stroke="var(--panel)" stroke-width="2" data-tip="n = ${n}: typical speed ${v.toFixed(4)}, Doppler factor ${d.toFixed(4)}<br>factor + inverse = ${y.toFixed(4)} = 2 + 8/${n}${u ? ', a whole number' : ''}"/>`;
      if (u) s += `<text x="${fx(n) + 13}" y="${(fy(y) + (n === 8 ? -8 : 4)).toFixed(1)}" font-size="12.5" fill="var(--ink)">n = ${n}: ${U[n]}</text>`; }
    $('dvunit').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the Doppler factor plus its inverse, 2 + 8/n, for even n from 2 to 24: a whole number only at 2, 4 and 8">${s}</svg>`; })();
})();
