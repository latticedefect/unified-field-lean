(() => {
  // 10.42 (1) The pause: under a steady push the loss 1 − tanh²(κt) contracts at every step s by 4q/(q + 1)², q = e^{2κs}
  // (RH.RapidityPause.steady_contracts), and 4q/(q + 1)² = sech²(rapidity q), rapidity q = (log q)/2 (RH.BoostRotation.kappa_eq_sech_sq).
  const th = Math.tanh, ch = Math.cosh;
  LIVE.add('10.42', {
    title: 'The pause: a steady push contracts the loss 1 − β² by 4q/(q + 1)² at every step',
    formula: 'loss(t) = 1 − tanh²(κt);  loss(t + s) ≤ 4q/(q + 1)² · loss(t) with q = e^{2κs}, and 4q/(q + 1)² = 1/cosh²((log q)/2); drawn for 0 ≤ t ≤ 6',
    controls: [{k: 'kappa', label: 'push κ', min: 0.1, max: 2, step: 0.05, value: 0.9}, {k: 's', label: 'step s', min: 0.05, max: 2, step: 0.05, value: 0.5}],
    lean: ['RH.RapidityPause.steady_contracts', 'RH.BoostRotation.kappa_eq_sech_sq', 'RH.BoostRotation.rapidity'],
    draw(v) {
      const k = v.kappa, s = v.s, q = Math.exp(2 * k * s), fac = 4 * q / (q + 1) ** 2, sech2 = 1 / ch(Math.log(q) / 2) ** 2;
      const loss = t => 1 - th(k * t) ** 2, ts = range(0, 6, 600);
      let ok = Math.abs(fac - sech2) < 1e-12, worst = 0;
      ts.forEach(t => { const l = loss(t + s), r = fac * loss(t); if (l > r * (1 + 1e-12) + 1e-300) ok = false; if (r > 1e-300) worst = Math.max(worst, l / r); });
      const P = plot(0, 6, 0, 1.05, 't', 'loss 1 − tanh²(κt)');
      P.line(ts.map(t => [t, loss(t)]), C1, 2.5).line(ts.map(t => [t, loss(t + s)]), C2, 2).line(ts.map(t => [t, fac * loss(t)]), C3, 2, '6 4');
      // the steps of the walk t = 0, s, 2s, …
      for (let j = 0; j * s <= 6; j++) P.dot(j * s, loss(j * s), C1, 3.5);
      P.text(0.1, 1, 'loss(t)', 'start', 6, 14).text(s, loss(s), 'one step', 'start', 8, -4);
      return {
        svg: P.svg('The loss and its contraction by one step'),
        rows: [['q = e^{2κs}', fmt(q, 4)], ['4q/(q + 1)²', fmt(fac, 6)], ['sech²(κs)', fmt(sech2, 6)], ['largest loss(t + s)/(factor · loss(t)) on the grid', fmt(worst, 6)],
          ['loss after 10 steps from t = 0', fmt(loss(10 * s), 6) + ' ≤ ' + fmt(fac ** 10, 6)]],
        check: [ok, `steady_contracts at κ = ${fmt(k, 2)}, s = ${fmt(s, 2)}: 1 − tanh²(κ(t + s)) ≤ ${fmt(fac, 6)} · (1 − tanh²(κt)) at all 601 grid points of [0, 6] (largest ratio ${fmt(worst, 6)}, equality at t = 0); ` +
          `kappa_eq_sech_sq: 4q/(q + 1)² = sech²(rapidity q) to 1e−12`]
      };
    },
    note: 'Blue: the loss 1 − β² of the pause, β = tanh(κt) the velocity under a steady push. Red: the loss one step s later. Orange, dashed: the bound of <code>steady_contracts</code>, ' +
      'the loss now times ym_gap\'s model factor 4q/(q + 1)², which is sech² of the rapidity (log q)/2 (<code>kappa_eq_sech_sq</code>). The red curve stays under the orange one and touches it at t = 0. ' +
      'Proved in Lean: both statements. Computed here: the curves and the grid test. The file says what is not there: a bound for the Yang–Mills theory; this factor is the same for every step only because the push is steady.'
  });

  // 10.42 (2) The Niemeier theta functions: Θ_L = Θ_Λ + r_L(1) Δ for every even unimodular lattice of rank 24
  // (RH.PlaneJoins.lattice_theta, RH.PackingJoins.thetaForm_eq), Θ_Λ = E₁₂ − (65520/691) Δ, so r_Λ(m) = 65520 (σ₁₁(m) − τ(m))/691
  // (RH.LeechLock.ThetaLeech, RH.LeechLock.leech_coeff); r(2) + 24 r(1) = 196560 (RH.PackingJoins.thetaForm_coeff_kissing).
  // The lattices' theta series are counted from their coordinates and glue: D_n⁺ = D_n ∪ (D_n + ½·1), and A1²⁴ glued by the Golay code.
  const MMAX = 30, DEG = 8 * MMAX;                  // degree d = 8 · (q-exponent) = 4 · norm
  const Z = () => new Array(DEG + 1).fill(0n);
  const mulB = (a, b) => { const c = Z(); for (let i = 0; i <= DEG; i++) if (a[i]) for (let j = 0; i + j <= DEG; j++) if (b[j]) c[i + j] += a[i] * b[j]; return c; };
  const powB = (a, k) => { let r = Z(), b = a; r[0] = 1n; while (k) { if (k & 1) r = mulB(r, b); k >>= 1; if (k) b = mulB(b, b); } return r; };
  const ser = f => { const s = Z(); for (let x = -40; x <= 40; x++) { const [d, w] = f(x); if (d >= 0 && d <= DEG) s[d] += w; } return s; };
  const A = ser(x => [4 * x * x, 1n]), As = ser(x => [4 * x * x, x % 2 ? -1n : 1n]), B = ser(x => [(2 * x + 1) ** 2, 1n]);   // ℤ, signed ℤ, ℤ + ½
  const E = ser(x => [8 * x * x, 1n]), O = ser(x => [2 * (2 * x + 1) ** 2, 1n]);                                          // A1 cosets: 0 and ½·√2
  const half = a => a.map(x => x / 2n);
  const Dplus = n => { const a = powB(A, n), b = powB(As, n), c = powB(B, n); return half(a.map((x, i) => x + b[i] + c[i])); };
  const memo = {};
  const LATS = {
    'D24': [1104, () => Dplus(24)],
    'A1^24 (Golay glue)': [48, () => {
      const pw = S => { const p = {1: S}; p[2] = mulB(S, S); p[4] = mulB(p[2], p[2]); p[8] = mulB(p[4], p[4]); p[12] = mulB(p[8], p[4]); p[16] = mulB(p[8], p[8]); p[24] = mulB(p[16], p[8]);
        p[0] = Z(); p[0][0] = 1n; return p; };
      const e = pw(E), o = pw(O), r = Z();          // Golay weight enumerator 1, 759, 2576, 759, 1 at weights 0, 8, 12, 16, 24
      [[0, 1n], [8, 759n], [12, 2576n], [16, 759n], [24, 1n]].forEach(([w, c]) => { mulB(e[24 - w], o[w]).forEach((x, i) => { r[i] += c * x; }); });
      return r; }],
    'D16⁺ ⊕ E8': [720, () => mulB(Dplus(16), Dplus(8))],
    'E8 ⊕ E8 ⊕ E8': [720, () => powB(Dplus(8), 3)]
  };
  const lat = nm => memo[nm] || (memo[nm] = LATS[nm][1]());
  // τ from q ∏ (1 − qⁿ)²⁴ (Mathlib's discriminant is η²⁴), σ₁₁ exactly
  const tau = (() => { let s = new Array(MMAX + 1).fill(0n); s[0] = 1n;
    for (let n = 1; n <= MMAX; n++) for (let r = 0; r < 24; r++) for (let i = MMAX; i >= n; i--) s[i] -= s[i - n];
    return [0n, ...s.slice(0, MMAX)]; })();
  const sig = (k, m) => { let s = 0n; for (let d = 1; d <= m; d++) if (m % d === 0) s += BigInt(d) ** BigInt(k); return s; };
  const leech = m => m === 0 ? [1n, true] : [65520n * (sig(11, m) - tau[m]) / 691n, (65520n * (sig(11, m) - tau[m])) % 691n === 0n];
  LIVE.add('10.42', {
    title: 'Every Niemeier theta series is the Leech series plus its root count times Δ',
    formula: 'Θ_L(m) = #{v ∈ L : v·v = 2m}, counted from coordinates and glue;  Θ_Λ(m) = 65520(σ₁₁(m) − τ(m))/691 with Σ τ(m) qᵐ = q∏(1 − qⁿ)²⁴;  ' +
      'test Θ_L(m) = Θ_Λ(m) + Θ_L(1) τ(m) for 0 ≤ m ≤ M, and Θ_L(2) + 24 Θ_L(1) = 196560',
    controls: [{k: 'L', label: 'lattice', options: Object.keys(LATS), value: 'D24'}, {k: 'M', label: 'shells tested M', min: 3, max: MMAX, step: 1, value: 12}],
    lean: ['RH.PackingJoins.thetaForm_eq', 'RH.PlaneJoins.lattice_theta', 'RH.PackingJoins.thetaForm_coeff_kissing', 'RH.LeechLock.ThetaLeech', 'RH.LeechLock.leech_coeff'],
    draw(v) {
      const th = lat(v.L), roots = LATS[v.L][0], M = v.M, r = m => th[8 * m];
      let ok = r(0) === 1n && r(1) === BigInt(roots), bad = '';
      const pts = [];
      for (let m = 0; m <= M; m++) {
        const [lm, div] = leech(m), rhs = lm + r(1) * tau[m];
        if (!div || r(m) !== rhs) { ok = false; bad = bad || ` (fails at m = ${m})`; }
        if (m >= 2) { const rel = Number(r(m) - lm) / Number(lm); pts.push([m, Math.log10(Math.abs(rel)), rel > 0]); }
      }
      const kiss = r(2) + 24n * r(1);
      ok = ok && kiss === 196560n;
      const P = plot(1.5, M + 0.5, -12, 0, 'm', 'log₁₀ |Θ_L(m) − Θ_Λ(m)| / Θ_Λ(m)');
      P.line(pts.map(([m, y]) => [m, y]), CM, 1);
      pts.forEach(([m, y, pos]) => P.dot(m, y, pos ? C2 : C1, 4));
      P.text(M + 0.5, -1, 'red: Θ_L above Θ_Λ, blue: below', 'end', -4, 0);
      return {
        svg: P.svg('Relative distance of a Niemeier theta series from the Leech theta series'),
        rows: [['roots Θ_L(1)', String(r(1))], ['Θ_L(2)', String(r(2))], ['Θ_L(2) + 24 Θ_L(1)', String(kiss)], ['Θ_Λ(2), Θ_Λ(3)', `${leech(2)[0]}, ${leech(3)[0]}`],
          [`Θ_L(${M})`, String(r(M))], [`Θ_Λ(${M}) + ${roots}·τ(${M})`, String(leech(M)[0] + r(1) * tau[M])]],
        check: [ok, `thetaForm_eq for ${v.L}: the counted shells Θ_L(m), m = 0…${M}, equal 65520(σ₁₁(m) − τ(m))/691 + ${roots} τ(m) exactly (691 divides each), with ${roots} the counted roots${bad}; ` +
          `thetaForm_coeff_kissing: Θ_L(2) + 24 Θ_L(1) = ${kiss}`]
      };
    },
    note: 'The theta series of four Niemeier lattices, counted shell by shell from their coordinates (D₂₄⁺, D₁₆⁺ ⊕ E₈ and E₈³ as D_n ∪ (D_n + ½), A₁²⁴ from the weight enumerator of the Golay code), ' +
      'against the Leech series E₁₂ − (65520/691)Δ of the tree. The picture is how far each shell is from Leech, relative to Leech: it falls like m^{−11/2}, because the difference is a multiple of the cusp form Δ. ' +
      'Proved in Lean: <code>lattice_theta</code> for every even unimodular lattice of ℝ²⁴ and <code>thetaForm_eq</code> for the 24 classes; <code>thetaForm_coeff_kissing</code>, so 196560 is read from every class. ' +
      'Computed here only: the lattices\' coordinates and glue (these are four of the 24 classes, not matched by name to the tree\'s <code>classLat</code>) and every count.'
  });
})();
