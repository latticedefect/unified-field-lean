(() => {
  // ---- the rung D as the Kerr hole M = D/4, a = √(D − 1)/2 (RH.HawkingRungs, RH.KerrComplexTime) ----
  const hole = D => {
    const M = D / 4, a = Math.sqrt(D - 1) / 2, Dk = Math.sqrt(Math.max(0, M * M - a * a));
    const rp = M + Dk, rm = M - Dk;                                   // RH.KerrComplexTime.rp, rm
    return {M, a, rp, rm, kp: (rp - rm) / (2 * (rp * rp + a * a)),    // RH.KerrComplexTime.kp
      om: a / (rp * rp + a * a), A: 4 * Math.PI * (rp * rp + a * a), J: M * a};
  };
  const kap = D => (D - 2) / (D * (D - 1));                           // RH.HawkingRungs.kap
  const omg = D => 2 / (D * Math.sqrt(D - 1));                        // RH.HawkingRungs.omg
  const tAdS = r => (2 * r * r + 1) / (2 * Math.PI * r);              // RH.HawkingRungs.tAdS
  const touch = D => { const h = hole(D); return Math.log(h.rp / h.rm) / 2; };   // RH.TouchStep.touch
  const rel = (x, y) => Math.abs(x - y) / Math.max(1, Math.abs(x), Math.abs(y));

  LIVE.add('10.14', {
    title: 'The rung D as a Kerr hole: its temperature, its mirror, and Hawking’s first law along the ladder',
    formula: 'M = D/4, a = √(D − 1)/2, r± = M ± √(M² − a²), κ = (r₊ − r₋)/(2(r₊² + a²)), Ω = a/(r₊² + a²), A = 4π(r₊² + a²), J = Ma;  ' +
      'κ(D) = (D − 2)/(D(D − 1)), Ω(D) = 2/(D√(D − 1));  first law 1/4 = (κ/8π)·dA/dD + Ω·dJ/dD',
    controls: [{k: 'D', label: 'rung D', min: 1.05, max: 10, step: 0.05, value: 3}],
    lean: ['RH.HawkingRungs.kap', 'RH.HawkingRungs.omg', 'RH.HawkingRungs.kap_eq_kp', 'RH.HawkingRungs.omg_eq_kerr',
      'RH.HawkingRungs.first_law_high', 'RH.HawkingRungs.first_law_low', 'RH.HawkingRungs.kap_dual', 'RH.HawkingRungs.kap_le',
      'RH.HawkingRungs.kap_eq_ads', 'RH.HawkingRungs.tAdS', 'RH.KerrComplexTime.kp', 'RH.TouchStep.touch'],
    draw(v) {
      const D = v.D, h = hole(D), high = D > 2 + 1e-12, low = D < 2 - 1e-12;
      // first law with the derivatives Lean states, and the same derivatives by central differences of the Kerr formulas
      const dA = high ? Math.PI * (2 * D - 1) : Math.PI, dJ = (3 * D - 2) / (16 * Math.sqrt(D - 1));
      const kUsed = high ? kap(D) : (2 - D) / D, oUsed = high ? omg(D) : 2 * Math.sqrt(D - 1) / D;
      const law = kUsed / (8 * Math.PI) * dA + oUsed * dJ;
      const checks = [], say = [];
      checks.push(Math.abs(law - 0.25) < 1e-12);
      say.push(`first law: (κ/8π)·A′ + Ω·J′ = ${law.toFixed(12)} against ¼`);
      if (Math.abs(D - 2) > 1e-3) {
        const e = 1e-5, fdA = (hole(D + e).A - hole(D - e).A) / (2 * e), fdJ = (hole(D + e).J - hole(D - e).J) / (2 * e);
        checks.push(rel(fdA, dA) < 1e-6 && rel(fdJ, dJ) < 1e-6);
        say.push(`A′, J′ by differences of 4π(r₊² + a²) and Ma: ${fdA.toFixed(7)}, ${fdJ.toFixed(7)} against ${dA.toFixed(7)}, ${dJ.toFixed(7)}`);
      } else say.push('at the rest rung D = 2 the area has a corner (A′ = π below, 3π above); the law holds on both sides');
      checks.push(rel(h.kp, kUsed) < 1e-12 && rel(h.om, oUsed) < 1e-12);
      say.push(`κ, Ω from the horizons equal the rung formulas (${f3(h.kp)}, ${f3(h.om)})`);
      let Dm = NaN;
      if (high) {
        Dm = 2 + 2 / (D - 2);
        checks.push(rel(kap(Dm), kap(D)) < 1e-12 && kap(D) <= 3 - 2 * Math.SQRT2 + 1e-15 &&
          rel(kap(D), 1 / (3 + 2 * Math.PI * tAdS((D - 2) / 2))) < 1e-12 && rel(kap(D), Math.tanh(touch(D)) / (D - 1)) < 1e-12);
        say.push(`mirror κ(${f3(Dm)}) = κ(D); κ ≤ 3 − 2√2; 1/κ = 3 + 2πT_AdS((D − 2)/2); κ = tanh(touch D)/(D − 1)`);
      }
      // the picture: the outer surface gravity of the hole (solid) and Lean's κ(D) (dashed, negative on 1 < D < 2)
      const P = plot(1, 10, -0.4, 1, 'rung D', 'surface gravity'), xs = range(1.02, 10, 500);
      P.line([[1, 0], [10, 0]], CM, 1).line(xs.map(x => [x, hole(x).kp]), C1, 2.2).line(xs.map(x => [x, kap(x)]), C2, 1.6, '5 4');
      P.line([[2 + Math.SQRT2, -0.4], [2 + Math.SQRT2, 1]], C3, 1, '3 4').text(2 + Math.SQRT2, 0.95, 'hottest rung 2 + √2', 'start', 4, 0);
      P.dot(3, 1 / 6, CM, 3.5).dot(4, 1 / 6, CM, 3.5).text(4, 1 / 6, 'D = 3, 4: κ = 1/6', 'start', 6, -6);
      P.dot(D, h.kp, CA, 5.5);
      if (high && Dm <= 10) P.dot(Dm, kap(Dm), C3, 5).text(Dm, kap(Dm), 'mirror', 'start', 6, 14);
      const rows = [['M, a', f3(h.M) + ', ' + f3(h.a)], ['horizons r₊, r₋', fmt(h.rp, 4) + ', ' + fmt(h.rm, 4)],
        ['κ (outer surface gravity)', fmt(h.kp, 6)], ['Hawking temperature κ/2π', fmt(h.kp / (2 * Math.PI), 6)],
        ['Ω (angular velocity)', fmt(h.om, 6)], ['A = 4π(r₊² + a²)', fmt(h.A, 4)], ['J = Ma', fmt(h.J, 4)],
        ['dM/dD', '0.250000'], ['(κ/8π)A′ + ΩJ′', law.toFixed(6)]];
      if (high) rows.push(['mirror rung 2 + 2/(D − 2)', fmt(Dm, 4)], ['AdS₅ hole radius r = (D − 2)/2, its pair 1/(2r)', fmt((D - 2) / 2, 4) + ', ' + fmt(1 / (D - 2), 4)]);
      if (low) rows.push(['band 1 < D < 2', 'horizons swapped: r₊ = ½; Lean’s κ(D) < 0 here']);
      return {svg: P.svg('Surface gravity of the rung D'), rows, check: [checks.every(Boolean), say.join('; ')]};
    },
    note: 'The solid curve is the outer surface gravity κ₊ = (r₊ − r₋)/(2(r₊² + a²)) of the Kerr hole M = D/4, a = √(D − 1)/2, computed here ' +
      'from its two horizons; the dashed curve is the rung formula κ(D) = (D − 2)/(D(D − 1)), which agrees with it above the rest rung D = 2 and is ' +
      'negative on 1 < D < 2, where the horizons swap. Lean proves the agreement (<code>kap_eq_kp</code>, <code>omg_eq_kerr</code>), the mirror ' +
      '<code>kap_dual</code> (D − 2 ↦ 2/(D − 2), the red dot), the bound <code>kap_le</code> with the hottest rung at 2 + √2, the AdS₅ form ' +
      '<code>kap_eq_ads</code>, and Hawking’s first law dM = (κ/8π)dA + ΩdJ along the ladder on both sides of D = 2 (<code>first_law_high</code>, ' +
      '<code>first_law_low</code>). The browser computes the hole’s numbers and takes the derivatives of A and J by central differences; ' +
      'the check compares them with the derivatives in Lean’s statements.'
  });

  // ---- Hawking's number on the rung, and |Γ(iy)|² = π/(y sinh πy) by Lanczos ----
  const LZ = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
    12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const cexp = a => { const r = Math.exp(a[0]); return [r * Math.cos(a[1]), r * Math.sin(a[1])]; };
  const clog = a => [Math.log(Math.hypot(a[0], a[1])), Math.atan2(a[1], a[0])];
  function cgamma(z) {                                  // Lanczos, g = 7, valid for Re z ≥ ½
    const w = [z[0] - 1, z[1]];
    let x = [LZ[0], 0];
    for (let i = 1; i < 9; i++) { const q = cdiv([LZ[i], 0], [w[0] + i, w[1]]); x = [x[0] + q[0], x[1] + q[1]]; }
    const t = [w[0] + 7.5, w[1]], lt = clog(t), e = cexp([(w[0] + 0.5) * lt[0] - (w[1]) * lt[1] - t[0], (w[0] + 0.5) * lt[1] + w[1] * lt[0] - t[1]]);
    return cmul([Math.sqrt(2 * Math.PI) * e[0], Math.sqrt(2 * Math.PI) * e[1]], x);
  }
  const abs2GammaI = y => { const g = cgamma([1, y]); return (g[0] * g[0] + g[1] * g[1]) / (y * y); };   // Γ(iy) = Γ(1 + iy)/(iy)

  LIVE.add('10.14', {
    title: 'Hawking’s number on the rung D: it goes cold towards the rest rung, and the superradiant band survives',
    formula: 'n(ω) = 1/(e^{2π(ω − mΩ(D))/κ(D)} − 1), κ(D) = (D − 2)/(D(D − 1)), Ω(D) = 2/(D√(D − 1));  ' +
      'Planck’s factor 1/(e^{2πy} − 1) = e^{−πy}·y·|Γ(iy)|²/(2π) with |Γ(iy)|² = π/(y sinh πy), y = ω/κ',
    controls: [{k: 'D', label: 'rung D', min: 2.05, max: 12, step: 0.05, value: 4}, {k: 'm', label: 'azimuthal number m', options: [0, 1, 2], value: 0}],
    lean: ['RH.HawkingRungs.gamma_planck', 'RH.HawkingRungs.planck_of_bogoliubov', 'RH.HawkingRungs.planck_cold',
      'RH.HawkingRungs.superradiance_survives', 'RH.HawkingRungs.kap', 'RH.HawkingRungs.omg'],
    draw(v) {
      const D = v.D, m = v.m, k = kap(D), O = omg(D), n = w => 1 / (Math.exp(2 * Math.PI * (w - m * O) / k) - 1);
      const x1 = Math.max(8 * k, 1.35 * m * O + 6 * k), P = plot(0, x1, -1.5, 3, 'energy ω', 'Hawking’s number n(ω)');
      const cut = m * O, xs = range(x1 * 1e-3, x1, 600);
      P.line([[0, 0], [x1, 0]], CM, 1).line([[0, -1], [x1, -1]], CM, 1, '2 4');
      const left = xs.filter(w => w < cut - 1e-9), right = xs.filter(w => w > cut + 1e-9);
      P.line(left.map(w => [w, n(w)]), C2, 2.2).line(right.map(w => [w, n(w)]), C1, 2.2);
      if (m > 0) P.line([[cut, -1.5], [cut, 3]], C3, 1, '4 4').text(cut, -1.35, 'ω = mΩ', 'start', 4, 0);
      P.line([[k / (2 * Math.PI), -1.5], [k / (2 * Math.PI), 3]], CA, 1, '2 3').text(k / (2 * Math.PI), 2.8, 'T = κ/2π', 'start', 4, 0);
      // the check: Lanczos |Γ(iy)|² against π/(y sinh πy), and Planck's factor through it, at y = 0.1, 0.5, 1, 3, 8
      const ys = [0.1, 0.5, 1, 3, 8], errs = ys.map(y => {
        const g2 = abs2GammaI(y), rhs = Math.PI / (y * Math.sinh(Math.PI * y)), B = 1 / (Math.exp(2 * Math.PI * y) - 1);
        const viaGamma = Math.exp(-Math.PI * y) * y * g2 / (2 * Math.PI), A = Math.exp(2 * Math.PI * y) * B;
        return Math.max(rel(g2, rhs), Math.abs(viaGamma - B) / B, Math.abs(A - B - 1));
      });
      const worst = Math.max(...errs), ok1 = worst < 1e-9;
      // superradiant band: for m > 0, n(ω) < −1 below ω = mΩ (it tends to −1 as D → 2), positive above
      const band = m > 0 ? left.every(w => n(w) <= -1) && right.every(w => n(w) > 0) : xs.every(w => n(w) > 0);
      const rows = [['κ(D), T = κ/2π', fmt(k, 5) + ', ' + fmt(k / (2 * Math.PI), 5)], ['Ω(D)', fmt(O, 5)],
        ['n(ω) at ω = T', fmt(n(k / (2 * Math.PI)), 5)], ['n(ω) at ω = 5T', fmt(n(5 * k / (2 * Math.PI)), 6)],
        ['|Γ(i·1)|² by Lanczos, π/sinh π', abs2GammaI(1).toFixed(12) + ', ' + (Math.PI / Math.sinh(Math.PI)).toFixed(12)]];
      if (m > 0) rows.push(['superradiant band', `0 < ω < mΩ = ${fmt(m * O, 4)}: n(ω) < −1`]);
      return {svg: P.svg('Hawking number on the rung'), rows,
        check: [ok1 && band, `|Γ(iy)|² (Lanczos, from Γ(1 + iy)/(iy)) = π/(y sinh πy), Planck’s factor = e^{−πy}y|Γ(iy)|²/2π and |α|² − |β|² = 1 at y = ${ys.join(', ')}: worst relative error ${worst.toExponential(1)}; ` +
          (m > 0 ? 'n ≤ −1 on the band ω < mΩ (equal to −1 only by rounding) and n > 0 above it, at every ω drawn' : 'n(ω) > 0 at every ω > 0 drawn')]};
    },
    note: 'The curve is Hawking’s number 1/(e^{2π(ω − mΩ)/κ} − 1) of the rung D, with κ(D) and Ω(D) the rung’s surface gravity and angular ' +
      'velocity. Move D down towards 2: κ → 0 and the curve collapses onto the axis (Lean: <code>planck_cold</code>); with m > 0 the band ' +
      'ω < mΩ stays, where the number is below −1 and tends to −1 (<code>superradiance_survives</code>). Lean also proves Planck’s factor from the Bogoliubov ' +
      'normalisation (<code>planck_of_bogoliubov</code>) and that it is a Gamma value, |Γ(iy)|² = π/(y sinh πy) (<code>gamma_planck</code>). ' +
      'The browser evaluates Γ(1 + iy) by Lanczos’ series and checks that identity at five points; it does not check the limits.'
  });
})();
