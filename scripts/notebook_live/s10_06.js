(() => {
  // ---- Δ as a harmonic theta series of E8 ----
  const NMAX = 12, mod4 = x => ((x % 4) + 4) % 4;
  function tupleCounts(par, k, Rmax) {
    const B = Math.floor(Math.sqrt(Rmax)), vals = [];
    for (let y = -B; y <= B; y++) if (((y % 2) + 2) % 2 === par) vals.push(y);
    let T = Array.from({length: Rmax + 1}, () => [0, 0, 0, 0]); T[0][0] = 1;
    for (let s = 0; s < k; s++) {
      const U = Array.from({length: Rmax + 1}, () => [0, 0, 0, 0]);
      for (let R = 0; R <= Rmax; R++) for (let c = 0; c < 4; c++) { const t = T[R][c]; if (!t) continue;
        for (const y of vals) { const R2 = R + y * y; if (R2 <= Rmax) U[R2][mod4(c + y)] += t; } }
      T = U;
    }
    return T;
  }
  let T6 = null, taus = null;
  const tauList = () => {
    if (taus) return taus;
    let c = Array(NMAX + 1).fill(0n); c[0] = 1n;
    for (let k = 1; k <= NMAX; k++) for (let r = 0; r < 24; r++) for (let m = NMAX; m >= k; m--) c[m] -= c[m - k];
    return (taus = [0n].concat(c.slice(0, NMAX)));
  };
  const cpow8 = (a, b) => { let re = 1n, im = 0n; const A = BigInt(a), B = BigInt(b);
    for (let i = 0; i < 8; i++) { const r = re * A - im * B, s = re * B + im * A; re = r; im = s; } return [re, im]; };
  const bs = x => String(x).replace('-', '−');

  LIVE.add('10.6', {
    title: 'Δ inside E8: the sum of (y₀ + iy₁)⁸ over a shell is 30720·τ(n)',
    formula: 'Σ_{y ∈ Sₙ} (y₀ + i·y₁)⁸ over the doubled E8 shell Sₙ (Σyᵢ² = 8n), counted by the last six coordinates;  ' +
      'against 30720·τ(n) = 256·120·τ(n), τ from q∏(1 − qᵏ)²⁴',
    controls: [{k: 'n', label: 'shell n', min: 1, max: NMAX, step: 1, value: 3}],
    lean: ['RH.E8Harmonic.dotU', 'RH.E8Harmonic.harmCoeff', 'RH.E8Harmonic.harmCoeff_eq', 'RH.E8Harmonic.thetaU_eq_discriminant', 'RH.LeechLock.tau'],
    draw(v) {
      const n = v.n, N = 8 * n, B = Math.floor(Math.sqrt(N));
      T6 = T6 || [tupleCounts(0, 6, 8 * NMAX), tupleCounts(1, 6, 8 * NMAX)];
      let re = 0n, im = 0n; const pts = [];
      for (let a = -B; a <= B; a++) for (let b = -B; b <= B; b++) {
        if (((a - b) % 2 + 2) % 2 !== 0 || a * a + b * b > N) continue;
        const par = ((a % 2) + 2) % 2, cnt = T6[par][N - a * a - b * b][mod4(-a - b)];
        if (!cnt) continue;
        const [r, s] = cpow8(a, b); re += BigInt(cnt) * r; im += BigInt(cnt) * s;
        pts.push([a / 2, b / 2, cnt, Math.cos(8 * Math.atan2(b, a))]);
      }
      const tau = tauList()[n], ok = re === 30720n * tau && im === 0n;
      const R = Math.sqrt(2 * n) * 1.12, P = plot(-R * 2, R * 2, -R, R, 'x₀', 'x₁: the (x₀, x₁) that occur on the shell, area ∝ count, colour the sign of cos 8·arg');
      const cmax = Math.max(...pts.map(p => p[2]));
      let g = '';
      for (const [x, y, c, w] of pts) g += `<circle cx="${P.X(x)}" cy="${P.Y(y)}" r="${1.5 + 9 * Math.sqrt(c / cmax)}" fill="${w > 1e-9 ? C1 : w < -1e-9 ? C2 : CM}" opacity="0.6"/>`;
      P.raw(g).line(range(0, 2 * Math.PI, 120).map(t => [Math.sqrt(2 * n) * Math.cos(t), Math.sqrt(2 * n) * Math.sin(t)]), CM, 1, '4 4');
      return {svg: P.svg('harmonic theta of E8'), rows: [['Σ Re (y₀ + iy₁)⁸', bs(re)], ['Σ Im (y₀ + iy₁)⁸', bs(im)], ['τ(n)', bs(tau)],
        ['30720·τ(n)', bs(30720n * tau)], ['harmCoeff n = Σ ((y₀ + iy₁)/2)⁸', bs(re / 256n) + (re % 256n ? ' + …' : '') + ' = 120·τ(n)']],
        check: [ok, `harmCoeff_eq at n = ${n}: Σ (y₀ + iy₁)⁸ over the shell is ${bs(re)} + ${bs(im)}i, and 30720·τ(${n}) = ${bs(30720n * tau)}`]};
    },
    note: 'Each disc is a pair (x₀, x₁) of first coordinates that occurs on the shell of norm 2n, with area by how many vectors have it; blue ' +
      'where (x₀ + ix₁)⁸ points right, red where it points left. The eighth powers almost cancel, and what is left is 120·τ(n): the theta ' +
      'series of E8 along the isotropic direction (1, i, 0, …, 0) is 120·Δ. Counted exactly in the browser. Lean proves it at every n ' +
      'from the modular transformation of the Jacobi form of E8 and a kernel computation of the first coefficient ' +
      '(RH.E8Harmonic.thetaU_eq_discriminant, harmCoeff_eq).'
  });

  // ---- wave, universe and hole on one quadratic ----
  const C = {add: (a, b) => [a[0] + b[0], a[1] + b[1]], sub: (a, b) => [a[0] - b[0], a[1] - b[1]],
    mul: (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]],
    div: (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; },
    abs: a => Math.hypot(a[0], a[1])};
  const csqrt = x => (x >= 0 ? [Math.sqrt(x), 0] : [0, Math.sqrt(-x)]);
  const cay = s => C.div(s, C.sub([1, 0], s));                                   // RH.HartnollTurok.cay
  const turokX = m => C.div(C.mul(C.add([1, 0], m), C.add([1, 0], m)), m);      // RH.CMCorners.turokX
  const cs = z => fmt(z[0], 4) + (Math.abs(z[1]) < 5e-13 ? '' : (z[1] < 0 ? ' − ' : ' + ') + fmt(Math.abs(z[1]), 4) + 'i');

  LIVE.add('10.6', {
    title: "One quadratic for Hartnoll–Yang's wave and Boyle–Turok's universe: the critical line goes to Turok's circle",
    formula: 's(1 − s) = λr/(3κ)²;  m = s/(1 − s);  (1 + m)²/m against (3κ)²/(λr);  turning points λA² − 3κA + r = 0, ratio A₁/A₂',
    controls: [{k: 'l', label: 'λ (dark energy)', min: 0.2, max: 3, step: 0.1, value: 1},
      {k: 'k', label: 'κ (curvature)', min: 0.1, max: 1.5, step: 0.05, value: 0.5},
      {k: 'r', label: 'r (radiation)', min: 0.2, max: 3, step: 0.1, value: 1}],
    lean: ['RH.SelbergHalf.lap', 'RH.HartnollTurok.cay', 'RH.CMCorners.turokX', 'RH.HartnollTurok.turok_eq6_wdw', 'RH.HartnollTurok.cay_norm_iff',
      'RH.HartnollTurok.cay_swap', 'RH.SheetSwap.turning', 'RH.SheetSwap.turok_eq6'],
    draw(v) {
      const lam = v.l, ka = v.k, r = v.r, q0 = lam * r / (3 * ka) ** 2, K = (3 * ka) ** 2 / (lam * r);
      const d = csqrt(0.25 - q0), s = [0.5 + d[0], d[1]], s2 = [0.5 - d[0], -d[1]];
      const m = cay(s), mi = cay(s2), X = turokX(m);
      const D = 9 * ka * ka - 4 * lam * r, sq = csqrt(D), A1 = [(3 * ka + sq[0]) / (2 * lam), sq[1] / (2 * lam)], A2 = [(3 * ka - sq[0]) / (2 * lam), -sq[1] / (2 * lam)];
      const ratio = C.div(A1, A2);
      const flat = (3 * ka) ** 2 < 4 * lam * r, onLine = Math.abs(s[0] - 0.5) < 1e-12 && Math.abs(s[1]) > 1e-12, realOff = Math.abs(s[1]) < 1e-12 && Math.abs(s[0] - 0.5) > 1e-12;
      const okX = Math.abs(X[0] - K) < 1e-9 * Math.max(1, K) && Math.abs(X[1]) < 1e-9 * Math.max(1, K);
      const okTri = (flat === onLine) && ((4 * lam * r < (3 * ka) ** 2) === realOff);
      const okCirc = (Math.abs(C.abs(m) - 1) < 1e-9) === (Math.abs(s[0] - 0.5) < 1e-12);
      const sw = C.sub(mi, C.div([1, 0], m)), okSwap = C.abs(sw) < 1e-9 * Math.max(1, C.abs(mi));
      const okRatio = Math.min(C.abs(C.sub(ratio, m)), C.abs(C.sub(ratio, mi))) < 1e-9 * Math.max(1, C.abs(ratio));
      const P = plot(-1.6, 3.2, -1.2, 1.2, 'Re', 'Im: the weights s, 1 − s (blue), the moduli m, 1/m (red), the turning-point ratio (ring)');
      P.line(range(0, 2 * Math.PI, 160).map(t => [Math.cos(t), Math.sin(t)]), CM, 1.2).line([[0.5, -1.2], [0.5, 1.2]], C3, 1.2, '5 4')
        .line([[-1.6, 0], [3.2, 0]], CM, 0.8);
      P.dot(s[0], s[1], C1, 5).dot(s2[0], s2[1], C1, 5).dot(m[0], m[1], C2, 5).dot(mi[0], mi[1], C2, 5);
      P.raw(`<circle cx="${P.X(ratio[0])}" cy="${P.Y(ratio[1])}" r="9" fill="none" stroke="${CA}" stroke-width="2"/>`);
      P.text(0.5, 1.2, 'Re s = ½', 'start', 4, 12).text(Math.SQRT1_2, Math.SQRT1_2, '|m| = 1', 'start', 4, -4);
      return {svg: P.svg('wave universe hole quadratic'), rows: [
        ['λr/(3κ)², against ¼', fmt(q0, 5)], ['universe', flat ? 'close to flat: (3κ)² &lt; 4λr' : (3 * ka) ** 2 > 4 * lam * r ? 'far from flat' : 'Einstein static'],
        ['s, 1 − s', cs(s) + ',  ' + cs(s2)], ['m = s/(1 − s), |m|', cs(m) + ',  ' + fmt(C.abs(m), 6)],
        ['(1 + m)²/m, (3κ)²/(λr)', cs(X) + ',  ' + fmt(K, 6)], ['A₁/A₂ (turning points)', cs(ratio)]],
        check: [okX && okTri && okCirc && okSwap && okRatio, 'turok_eq6_wdw: (1 + m)²/m = (3κ)²/(λr), and the universe is close to flat exactly when s = ½ + iε, far from flat exactly when s is real off ½; ' +
          'cay_norm_iff: |m| = 1 exactly when Re s = ½; cay_swap: cay(1 − s) = 1/cay(s); turok_eq6: the turning points\' ratio is m or 1/m']};
    },
    note: 'One quadratic, three readings. The universe (λ, κ, r) of Boyle–Turok gives the eigenvalue λr/(3κ)² of a Wheeler–DeWitt wave; its ' +
      'two weights s, 1 − s are on the dashed critical line exactly when the universe is close to flat, and the modulus m = s/(1 − s) is then ' +
      'on the unit circle; the ring is the ratio of the two turning points of the Friedmann equation, which is m or 1/m. All computed here; ' +
      'Lean proves each of these statements (RH.HartnollTurok.turok_eq6_wdw, cay_norm_iff, cay_swap; RH.SheetSwap.turok_eq6).'
  });
})();
