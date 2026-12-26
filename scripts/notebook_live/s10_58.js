(() => {
  // ---- complex arithmetic for the sky
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], ca = (a, b) => [a[0] + b[0], a[1] + b[1]];
  const cd = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const toSphere = w => { const n = w[0] * w[0] + w[1] * w[1]; return [2 * w[0] / (n + 1), 2 * w[1] / (n + 1), (n - 1) / (n + 1)]; };   // the direction of the light at w
  const fromSphere = p => [p[0] / (1 - p[2]), p[1] / (1 - p[2])];

  LIVE.add('10.58', {
    title: 'A moving ball still looks round: the sky moves by a Möbius map',
    formula: 'event X = [[t + z, x − iy], [x + iy, t − z]], det X = t² − x² − y² − z²;  X ↦ A X Aᴴ (det A = 1) moves the light at w to (aw + b)/(cw + d);  A = boost along an axis tilted by α, rapidity η, turn φ',
    controls: [{k: 'eta', label: 'rapidity η', min: 0, max: 2.5, step: 0.01, value: 0.9}, {k: 'phi', label: 'turn φ', min: 0, max: 6.28, step: 0.01, value: 0},
               {k: 'tilt', label: 'boost axis tilt α', min: 0, max: 1.5, step: 0.01, value: 0.7}],
    lean: ['RH.PenroseSky.sky_moebius', 'RH.PenroseSky.ball_stays_round', 'RH.PenroseSky.boost_sky', 'RH.PenroseSky.boost_trace', 'RH.PenroseSky.rp_iff_sky_turns'],
    draw(v) {
      // A = R · diag(e^{z/2}, e^{−z/2}) · R⁻¹, R a rotation of the sky by α about the x-axis (an SU(2) matrix), z = η + iφ
      const z = [v.eta, v.phi], e = [Math.exp(z[0] / 2) * Math.cos(z[1] / 2), Math.exp(z[0] / 2) * Math.sin(z[1] / 2)], ei = cd([1, 0], e);
      const c = Math.cos(v.tilt / 2), s = Math.sin(v.tilt / 2), R = [[c, 0], [0, s], [0, s], [c, 0]], Ri = [[c, 0], [0, -s], [0, -s], [c, 0]];   // [[c, i s], [i s, c]]
      const mul = (P, Q) => [ca(cm(P[0], Q[0]), cm(P[1], Q[2])), ca(cm(P[0], Q[1]), cm(P[1], Q[3])), ca(cm(P[2], Q[0]), cm(P[3], Q[2])), ca(cm(P[2], Q[1]), cm(P[3], Q[3]))];
      const A = mul(mul(R, [e, [0, 0], [0, 0], ei]), Ri), mob = w => cd(ca(cm(A[0], w), A[1]), ca(cm(A[2], w), A[3]));
      const det = ca(cm(A[0], A[3]), cm(A[1], A[2]).map(x => -x));
      // a ball: the circle of directions at angle 0.35 about the axis m
      const m = [Math.sin(1.0), 0.3, Math.cos(1.0)], mn = Math.hypot(...m), mu = m.map(x => x / mn), ex = [-mu[2], 0, mu[0]].map((x, _, a) => x / Math.hypot(...a)), ey = [mu[1] * ex[2] - mu[2] * ex[1], mu[2] * ex[0] - mu[0] * ex[2], mu[0] * ex[1] - mu[1] * ex[0]];
      const circ = range(0, 2 * Math.PI, 72).map(t => [0, 1, 2].map(i => Math.cos(0.35) * mu[i] + Math.sin(0.35) * (Math.cos(t) * ex[i] + Math.sin(t) * ey[i])));
      const img = circ.map(p => toSphere(mob(fromSphere(p))));
      // the image lies on a plane section of the sphere: fit the plane through three points, test all
      const [p, q, r] = [img[0], img[24], img[48]], u1 = p.map((x, i) => q[i] - x), u2 = p.map((x, i) => r[i] - x);
      const nrm = [u1[1] * u2[2] - u1[2] * u2[1], u1[2] * u2[0] - u1[0] * u2[2], u1[0] * u2[1] - u1[1] * u2[0]], nn = Math.hypot(...nrm), off = img.map(x => Math.abs(x.reduce((s_, xi, i) => s_ + (xi - p[i]) * nrm[i] / nn, 0)));
      // stars: a grid of directions, drawn on the sky seen from inside (orthographic, front hemisphere z > 0 towards the viewer)
      const stars = []; for (let th = 0.2; th < Math.PI; th += 0.35) for (let ph = 0; ph < 2 * Math.PI; ph += 0.35) stars.push([Math.sin(th) * Math.cos(ph), Math.sin(th) * Math.sin(ph), Math.cos(th)]);
      const W = 640, H = 330, C = [[170, 165], [470, 165]], RR = 140; let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The sky before and after">`;
      ['the sky at rest', 'the sky of the moving observer'].forEach((t, k) => { svg += `<circle cx="${C[k][0]}" cy="${C[k][1]}" r="${RR}" fill="none" stroke="var(--grid)"/><text class="k" x="${C[k][0]}" y="18" text-anchor="middle">${t}</text>`; });
      const P2 = (k, pt) => [C[k][0] + RR * pt[0], C[k][1] - RR * pt[1]];
      stars.forEach(st => { const a0 = P2(0, st), b = toSphere(mob(fromSphere(st))), b0 = P2(1, b);
        if (st[2] > 0) svg += `<circle cx="${a0[0].toFixed(1)}" cy="${a0[1].toFixed(1)}" r="1.8" fill="var(--muted)"/>`;
        if (b[2] > 0) svg += `<circle cx="${b0[0].toFixed(1)}" cy="${b0[1].toFixed(1)}" r="1.8" fill="var(--muted)"/>`; });
      const path = (k, pts) => { let d = '', pen = false; pts.forEach(pt => { if (pt[2] <= 0) { pen = false; return; } const [x, y] = P2(k, pt); d += (pen ? 'L' : 'M') + x.toFixed(1) + ' ' + y.toFixed(1); pen = true; }); return d; };
      svg += `<path d="${path(0, circ)}" fill="none" stroke="var(--matter)" stroke-width="2.5"/><path d="${path(1, img)}" fill="none" stroke="var(--hi)" stroke-width="2.5"/></svg>`;
      const tr = ca(A[0], A[3]), ok = Math.max(...off) < 1e-9 && Math.abs(det[0] - 1) < 1e-12 && Math.abs(det[1]) < 1e-12;
      return {svg, rows: [['det A', `${fmt(det[0], 9)} + ${fmt(det[1], 9)} i`], ['trace A = 2 cosh(z/2)', `${fmt(tr[0], 5)} + ${fmt(tr[1], 5)} i`],
        ['the outline after the move', `on one plane section of the sphere to ${Math.max(...off).toExponential(1)}: a circle`],
        ['this step', v.eta === 0 ? 'a pure turn: the sky only turns' : `it zooms the sky by e^η = ${fmt(Math.exp(v.eta), 4)} along its axis and turns it by φ`]],
        check: [ok, 'det A = 1 and the image of the ball\'s outline lies on a plane section of the sphere, a circle (sky_moebius, ball_stays_round)']};
    },
    note: 'Penrose (1959, and Terrell): the Lorentz contraction of a ball cannot be seen. A change of observer moves the points of the sky by a Möbius map, which takes circles to circles, so the outline of a ball stays a circle; the stars crowd toward the direction of motion. One complex speed z = η + iφ zooms the sky by e^η and turns it by φ, with trace 2cosh(z/2). The vacuum\'s Hecke value q + 1 is √q times the trace of the boost of rapidity log q, and Ramanujan–Petersson says the waves only turn the sky and never zoom it (rp_iff_sky_turns, the band in other words). The maps are computed here on 72 points of the outline.'
  });

  LIVE.add('10.58', {
    title: 'A closed universe\'s Ricci flow is one of Penrose\'s nonlinear gravitons',
    formula: 'sides x_i = e^{2c_i}, x_i′ = x_i((x_j − x_k)² − x_i²);  B_i = (x_j² + x_k² − x_i²)/(x_j x_k) − 1;  curvature strengths B_j B_k − B_i, the other half zero',
    controls: [{k: 'x1', label: 'side 2 at the start', min: 0.4, max: 1.6, step: 0.01, value: 0.7}, {k: 'x2', label: 'side 3 at the start', min: 0.4, max: 1.6, step: 0.01, value: 1.35}],
    lean: ['RH.HalphenFlow.strength', 'RH.HalphenFlow.bend', 'RH.HalphenFlow.self_dual', 'RH.HalphenFlow.strength_sum', 'RH.HalphenFlow.flat_iff_round', 'RH.HalphenFlow.modular_graviton'],
    draw(v) {
      const rate = (u, a, b) => (a - b) ** 2 - u * u, F = (t, x) => [x[0] * rate(x[0], x[1], x[2]), x[1] * rate(x[1], x[2], x[0]), x[2] * rate(x[2], x[0], x[1])];
      const bend = (u, a, b) => (a * a + b * b - u * u) / (a * b) - 1, str = (u, a, b) => bend(a, b, u) * bend(b, u, a) - bend(u, a, b);
      let x = [1, v.x1, v.x2], t = 0; const h = 0.0005, S = [[], [], []], A = [], sums = [];
      for (let i = 0; i < 200000 && Math.min(...x) > 0.02; i++) { x = rk4(F, t, x, h); t += h;
        if (i % 20 === 0) { const s = [str(x[0], x[1], x[2]), str(x[1], x[2], x[0]), str(x[2], x[0], x[1])];
          s.forEach((y, j) => S[j].push([t, y])); A.push([t, (Math.max(...x) - Math.min(...x)) / Math.max(...x)]);
          sums.push(Math.abs(s[0] / (x[1] * x[2]) + s[1] / (x[2] * x[0]) + s[2] / (x[0] * x[1]))); } }
      const all = S.flat().map(p => p[1]).filter(isFinite), lo = Math.max(-3, Math.min(...all)), hi = Math.min(3, Math.max(...all)), P = plot(0, t, Math.min(-0.2, lo), Math.max(0.2, hi), 'flow time', 'curvature strengths B_jB_k − B_i');
      [C1, C2, C3].forEach((col, j) => P.line(S[j], col, 2)); P.line(A.map(p => [p[0], p[1] * Math.max(0.2, hi)]), CM, 1.2, '4 4');
      const round = Math.abs(v.x1 - 1) < 1e-9 && Math.abs(v.x2 - 1) < 1e-9, end = S.map(s => s.length ? s[s.length - 1][1] : 0);
      const ok = Math.max(...sums) < 1e-6 && (round ? end.every(y => Math.abs(y) < 1e-9) : S.some(s => s.some(p => Math.abs(p[1]) > 1e-6)));
      return {svg: P.svg('Curvature of the graviton'), rows: [['life of the universe', `${fmt(t, 4)} in the flow time (it shrinks to a point)`],
        ['strengths over the areas, summed', `at most ${Math.max(...sums).toExponential(1)} along the flow: Ricci-flat`],
        ['unevenness (dashed, scaled)', `${fmt(A[0][1], 3)} at the start, ${fmt(A[A.length - 1][1], 3)} at the end`]],
        check: [ok, 'the three strengths over the areas add to zero all along the flow (strength_sum), and they vanish only for a round universe (flat_iff_round)']};
    },
    note: 'Take a closed universe with three sides and run its Ricci flow; with the flow time as a fourth direction the space is a four-dimensional vacuum (10.54 of the day before, flow_ricci_flat). Penrose\'s nonlinear graviton is a vacuum whose curvature has one hand only, and that is what this one is: one half of its connection is the constant −1 along the flow, so half the curvature vanishes (self_dual). The other half has the three strengths drawn here, which vanish exactly when the three sides are equal: the curvature measures how uneven the universe is, and the flow makes it rounder as it shrinks. Known (Atiyah–Hitchin; arXiv:0906.4558), new in the tree; no twistor space, and the flow has no direction of time of its own. Computed here by Runge–Kutta.'
  });

  LIVE.add('10.58', {
    title: 'The layers of a close-packed crystal are the three colours',
    formula: 'Fcc: x ∈ ℤ³ with x₀ + x₁ + x₂ even;  height = (x₀ + x₁ + x₂)/2;  plane = (x₀ − x₁, x₁ − x₂);  colour = plane₁ − plane₂ mod 3',
    controls: [{k: 'layers', label: 'layers shown', min: 1, max: 6, step: 1, value: 3}, {k: 'r', label: 'box half-width', min: 2, max: 6, step: 1, value: 4}],
    lean: ['RH.ColourStack.Fcc', 'RH.ColourStack.colour', 'RH.ColourStack.colour_eq_height', 'RH.ColourStack.over_iff', 'RH.ColourStack.twelve_neighbours', 'RH.ColourStack.baryon_steps', 'RH.ColourStack.confinement'],
    draw(v) {
      const R = v.r, md3 = n => ((n % 3) + 3) % 3; let bad = 0, n = 0; const pts = [];
      for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) for (let c = -R; c <= R; c++) { if ((a + b + c) % 2) continue; n++;
        const h = (a + b + c) / 2, pl = [a - b, b - c], col = md3(pl[0] - pl[1]); if (col !== md3(-h)) bad++; if (h >= 0 && h < v.layers) pts.push({h, pl, col}); }
      const steps = []; for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) for (const c of [-1, 0, 1]) if (a * a + b * b + c * c === 2) steps.push([a, b, c]);
      const up = steps.filter(s => s[0] + s[1] + s[2] === 2), down = steps.filter(s => s[0] + s[1] + s[2] === -2), flat = steps.filter(s => s[0] + s[1] + s[2] === 0);
      const sum = up.reduce((s, x) => s.map((y, i) => y + x[i]), [0, 0, 0]);
      const cols = ['var(--matter)', 'var(--hi)', 'var(--photon)'], W = 640, H = 320; let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Layers of the crystal along (111)">`;
      const X = pl => 320 + 22 * (pl[0] + 0.5 * pl[1]), Y = pl => 165 - 22 * 0.866 * pl[1];
      pts.filter(p => Math.abs(p.pl[0]) <= 8 && Math.abs(p.pl[1]) <= 6).forEach(p => { svg += `<circle cx="${X(p.pl).toFixed(1)}" cy="${Y(p.pl).toFixed(1)}" r="${5.5 - p.h * 0.6}" fill="${cols[p.col]}" fill-opacity="${0.85 - 0.1 * p.h}"/>`; });
      svg += `<text class="k" x="12" y="20">looking down the time axis (1, 1, 1): each layer has one colour, and the stack repeats A B C</text></svg>`;
      const ok = bad === 0 && steps.length === 12 && up.length === 3 && down.length === 3 && flat.length === 6 && sum[0] === 2 && sum[1] === 2 && sum[2] === 2;
      return {svg, rows: [['crystal points in the box', String(n)], ['colour = −height mod 3', bad ? bad + ' failures' : 'at every point'],
        ['the twelve nearest steps', `${flat.length} in the layer (colourless), ${up.length} up (one colour triplet), ${down.length} down (the other)`],
        ['the three different steps up, added', `(${sum.join(', ')}): a pure step in time, the baryon`]],
        check: [ok, 'colour is minus the layer number mod 3 at every point of the box (colour_eq_height), the twelve steps split 6 + 3 + 3 (twelve_neighbours), and the three different steps up add to a step along time (baryon_steps)']};
    },
    note: 'In a close-packed crystal the layers along (1, 1, 1) come in three positions, A, B, C; taking (1, 1, 1) as time, the position of a layer is its triality, the centre of SU(3): the three colours. The six steps inside a layer are colourless, the three up are one colour triplet and the three down the other; three different steps up make a pure step in time. A line of stacking fault has a cost that stays bounded exactly when the colours add to zero (confinement, with the cost per length put in). The tetracode\'s words, read as steps in four crystals, are the roots of E₈ with those charges. What is not here: quarks, electrons or photons of physics; the electron has no colour.'
  });

  LIVE.add('10.58', {
    title: 'What a step removes is at least a square: the one-link floor rises to 1/73',
    formula: 'Σₐ E[E[Xₐ | m]²] ≤ 6β · E[Var(X | m)];  one link of the full 4D lattice: drop ≥ m²/(18 + 6/β), against m³/(36 + 27m + 6m/β);  m ≥ 1 − 8/√β',
    controls: [{k: 'lb', label: 'log₁₀ β', min: 1.9, max: 4, step: 0.01, value: 2.41}],
    lean: ['RH.SharedLink.drop_ge_square', 'RH.SharedLink.linkDrop_fraction', 'RH.SharedLink.linkDrop_ge_sq', 'RH.SharedLink.linkDrop_uniform', 'RH.SharedLink.linkDrop_ge', 'RH.SharedLink.meanPlaquette_ge'],
    draw(v) {
      const beta = 10 ** v.lb, mm = b => Math.max(0, 1 - 8 / Math.sqrt(b)), newF = b => mm(b) ** 2 / (18 + 6 / b), oldF = b => mm(b) ** 3 / (36 + 27 * mm(b) + 6 * mm(b) / b);
      const xs = range(1.9, 4, 200), P = plot(1.9, 4, 0, 0.06, 'log₁₀ β', 'the floor of the drop at one link');
      P.line(xs.map(x => [x, newF(10 ** x)]), C1, 2.5).line(xs.map(x => [x, oldF(10 ** x)]), C2, 2).line([[1.9, 1 / 73], [4, 1 / 73]], CM, 1, '4 4').line([[1.9, 1 / 400], [4, 1 / 400]], CM, 1, '4 4')
       .line([[Math.log10(256), 0], [Math.log10(256), 0.06]], CM, 1).text(Math.log10(256), 0.058, 'β = 256', 'start', 4, 0).text(4, 1 / 73, '1/73', 'end', -4, -5).text(4, 1 / 400, '1/400', 'end', -4, -5)
       .text(4, 1 / 18, '→ 1/18', 'end', -4, 14).line([[v.lb, 0], [v.lb, 0.06]], CM, 1);
      const ok = (beta < 256 || (newF(beta) >= 1 / 73 && oldF(beta) >= 1 / 400)) && newF(beta) >= oldF(beta);
      return {svg: P.svg('Floor of the one-link drop'), rows: [['β, m at least', `${fmt(beta, 2)}, ${fmt(mm(beta), 5)}`],
        ['new floor m²/(18 + 6/β)', fmt(newF(beta), 6)], ['earlier floor m³/(36 + 27m + 6m/β)', fmt(oldF(beta), 6)]],
        check: [ok, 'with m replaced by its bound, the new floor is above the earlier one, and from β = 256 the floors are at least 1/73 and 1/400 (linkDrop_uniform, linkDrop_pos_uniform)']};
    },
    note: 'For any current and any coupling, what one step removes from the cost of a twist is at least the square of the turned current that is still seen, over 6β: Bogoliubov\'s inequality, conditional on what is seen. If nothing is removed, the turned current averages to zero at every unseen link: the drop is made of what does not commute. At one link of the full lattice the inequality closes on itself, so the drop is at least m²/(18 + 6/β), 1/73 from β = 256 on every lattice size. At larger spacings a move of many links together needs the colour frames of its sites to agree, which in a gauge field they do not: no drop of a fixed size at every scale follows yet. The curves use m ≥ 1 − 8/√β.'
  });

  // Ξ from Pólya's kernel, as in 10.57
  const Phi = u => { let s = 0; for (let n = 1; n <= 8; n++) { const e = Math.PI * n * n * Math.exp(2 * u); if (e > 800) break; s += (2 * Math.PI ** 2 * n ** 4 * Math.exp(4.5 * u) - 3 * Math.PI * n * n * Math.exp(2.5 * u)) * Math.exp(-e); } return s; };
  const NB = 4000, TB = 2.5, hB = TB / NB, grid = Array.from({length: NB + 1}, (_, i) => Phi(i * hB));
  const Xi = z => { let s = grid[0] + grid[NB] * Math.cos(z * TB); for (let i = 1; i < NB; i++) s += (i % 2 ? 4 : 2) * grid[i] * Math.cos(z * i * hB); return 4 * s * hB / 3; };
  const dXi = z => { let s = -grid[NB] * TB * Math.sin(z * TB); for (let i = 1; i < NB; i++) { const t = i * hB; s -= (i % 2 ? 4 : 2) * grid[i] * t * Math.sin(z * t); } return 4 * s * hB / 3; };
  const zeros = []; { let pv = Xi(0.05); for (let z = 0.1; z <= 50; z += 0.05) { const vv = Xi(z); if (pv * vv < 0) { let a = z - 0.05, b = z; for (let k = 0; k < 50; k++) { const mz = (a + b) / 2; if (Xi(a) * Xi(mz) <= 0) b = mz; else a = mz; } zeros.push((a + b) / 2); } pv = vv; } }

  LIVE.add('10.58', {
    title: 'The Krein signs alternate along the zeros: Bender\'s C is the parity of the zero count',
    formula: 'Krein norm of the eigenfunction at a zero γ: [Y_γ, Y_γ]_J = −Ξ′(γ);  [Y_λ, Y_μ]_J = 0 for λ ≠ μ;  C Y_{γ_n} = (−1)^{n+1} Y_{γ_n}',
    controls: [{k: 'N', label: 'zeros shown', min: 2, max: 8, step: 1, value: 6}],
    lean: ['RH.ZetaDirac.krein', 'RH.ZetaDirac.krein_re', 'RH.ZetaDirac.kreinPair_eq_zero', 'RH.ZetaDirac.krein_signs_alternate', 'RH.ZetaDirac.krein_first_pos'],
    draw(v) {
      const zs = zeros.slice(0, v.N), k = zs.map(g => -dXi(g)), sc = k.map((x, i) => x * Math.exp(Math.PI * zs[i] / 4)), mx = Math.max(...sc.map(Math.abs));
      const P = plot(0, Math.max(...zs) + 3, -1.15, 1.15, 'γ', '−Ξ′(γ) e^{πγ/4}, scaled');
      P.line([[0, 0], [Math.max(...zs) + 3, 0]], 'var(--edge)', 1); zs.forEach((g, i) => P.line([[g, 0], [g, sc[i] / mx]], sc[i] > 0 ? C1 : C2, 6).text(g, sc[i] / mx, sc[i] > 0 ? '+' : '−', 'middle', 0, sc[i] > 0 ? -6 : 14));
      const alt = k.every((x, i) => i === 0 || Math.sign(x) === -Math.sign(k[i - 1])), first = k[0] > 0, simple = k.every(x => x !== 0);
      return {svg: P.svg('Krein signs along the zeros'), rows: [['zeros γ', zs.map(g => fmt(g, 4)).join(', ')], ['signs of −Ξ′(γ)', k.map(x => x > 0 ? '+' : '−').join(' ')], ['Ξ(0) = ξ(½)', fmt(Xi(0), 9)]],
        check: [alt && first && simple, 'the Krein norm −Ξ′(γ) is positive at the first zero (krein_first_pos) and changes sign from each simple zero to the next (krein_signs_alternate); Ξ from Pólya\'s kernel by quadrature']};
    },
    note: 'On Laugesen\'s eigenfunctions his indefinite form is diagonal (kreinPair_eq_zero), with the Krein norm −Ξ′(γ) at each zero: positive at the first, then alternating, because Ξ keeps one sign between consecutive simple zeros. Flipping the sign on the negative ones gives a positive form in which the operator is symmetric; the flip is the parity of the zero count, Bender\'s C operator of PT-symmetric quantum mechanics. So the Hilbert–Pólya metric for this operator is his own form times (−1)^{N+1}, and it exists exactly as far as the zeros are simple. Computed here from Pólya\'s kernel; the signs\' rule is Lean\'s.'
  });

  LIVE.add('10.58', {
    title: 'The row of lenses has determinant −1, and (−1)^m taken m times around',
    formula: 'det of the tridiagonal matrix with a on the diagonal and −1 beside it = y_{k+1}, y_{j+2} = a_j y_{j+1} − y_j, y₀ = 0, y₁ = 1;  the row of a triangulation: −1;  m laps: (−1)^m, with m negative squares',
    controls: [{k: 'n', label: 'n-gon', min: 4, max: 14, step: 1, value: 7}, {k: 'm', label: 'laps m', min: 1, max: 5, step: 1, value: 3}, {k: 'seed', label: 'triangulation', min: 1, max: 40, step: 1, value: 5}],
    lean: ['RH.LensDet.det_triMat', 'RH.LensDet.row_det', 'RH.LensDet.sol_antiperiodic', 'RH.LensDet.lap_det'],
    draw(v) {
      const n = v.n; let seed = v.seed * 7919 + n; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647, tris = [];
      (function split(vv) { if (vv.length < 3) return; if (vv.length === 3) { tris.push(vv); return; } const k = 1 + Math.floor(rnd() * (vv.length - 2)); tris.push([vv[0], vv[k], vv[vv.length - 1]]); split(vv.slice(0, k + 1)); split(vv.slice(k)); })([...Array(n).keys()]);
      const cc = Array(n).fill(0); tris.forEach(t => t.forEach(j => cc[j]++));
      const res = []; for (let m = 1; m <= v.m; m++) { const a = []; for (let r = 0; r < m; r++) a.push(...cc);
        let y0 = 0n, y1 = 1n; for (let j = 0; j < a.length; j++) { const y2 = BigInt(a[j]) * y1 - y0; y0 = y1; y1 = y2; }
        let neg = 0, q = 0; for (let j = 0; j < a.length; j++) { q = j === 0 ? a[0] : a[j] - 1 / q; if (q === 0) q = 1e-300; if (q < 0) neg++; }
        res.push({m, det: y1, neg}); }
      const P = plot(0.5, v.m + 0.5, -1.6, 1.6, 'laps m', 'determinant, and (−1)^(negative squares)');
      P.line([[0.5, 0], [v.m + 0.5, 0]], 'var(--edge)', 1); res.forEach(r => P.line([[r.m, 0], [r.m, Number(r.det)]], C1, 10).dot(r.m + 0.15, (-1) ** r.neg, C2, 5).text(r.m, Number(r.det), String(r.det), 'middle', 0, Number(r.det) > 0 ? -8 : 16));
      const ok = res.every(r => r.det === (r.m % 2 ? -1n : 1n) && r.neg === r.m);
      return {svg: P.svg('Determinant of the row of lenses'), rows: [['triangles at the vertices', cc.join(', ')], ['determinants for m = 1, 2, …', res.map(r => String(r.det)).join(', ')], ['negative squares', res.map(r => r.neg).join(', ')]],
        check: [ok, 'the continuant gives det = −1 for one lap and (−1)^m for m laps (row_det, lap_det), and the row has m negative squares (lap_index), so the determinant\'s sign is (−1)^(the index)']};
    },
    note: 'The row of lenses has the tridiagonal matrix with the triangles on the diagonal and −1 beside it; its determinant is the continuant, the solution of the recursion the bench carries, and for a triangulation it is −1, the sign of the bench, which turns every ray upside down. Taken m times around it is (−1)^m, and the row then has exactly m negative squares: one per focus. Computed here in exact integers.'
  });
})();
