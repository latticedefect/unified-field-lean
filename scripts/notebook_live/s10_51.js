(() => {
  // 10.51 item 1: the ledger of the rotating hole read from its Gowdy metric (RH.GravityLaw.RootIILimit.hole_ledger with the tree's reading
  // isHoleReading_tree): κ = kp M a, Ω = omp M a, E = 2√(M² − a²), A = area M a, J = M a, μ = M; T = κ/2π, β = 2π/κ, S = A/4,
  // I = β(μ − ΩJ) − A/4 (holeAction). Kerr: r± = M ± √(M² − a²), kp = (r₊ − r₋)/(2(r₊² + a²)), omp = a/(r₊² + a²), area = 4π(r₊² + a²).
  const PI = Math.PI;
  const hole = (M, a) => { const D = Math.sqrt(M * M - a * a), rp = M + D, rm = M - D, k = (rp - rm) / (2 * (rp * rp + a * a)), Om = a / (rp * rp + a * a),
    A = 4 * PI * (rp * rp + a * a), J = M * a, T = k / (2 * PI), beta = 2 * PI / k, E = 2 * D, I = beta * (M - Om * J) - A / 4;
    return {D, rp, rm, k, Om, A, J, T, beta, E, I, S: A / 4}; };
  LIVE.add('10.51', {
    title: 'The ledger of the rotating hole: M = 2TS + 2ΩJ, and the energy of the metric is 4TS, not the mass',
    formula: 'r± = M ± √(M² − a²), κ = (r₊ − r₋)/(2(r₊² + a²)), Ω = a/(r₊² + a²), A = 4π(r₊² + a²), J = Ma, T = κ/2π, S = A/4, E = 2√(M² − a²), I = (2π/κ)(M − ΩJ) − A/4;  ' +
      'test M = 2TS + 2ΩJ, I/β = TS + ΩJ = M/2, E = 4TS = 2(M − 2ΩJ) = 4(M − ΩJ − I/β)',
    controls: [{k: 'M', label: 'mass M', min: 0.25, max: 3, step: 0.05, value: 1}, {k: 'chi', label: 'spin a/M', min: 0, max: 0.995, step: 0.005, value: 0.6}],
    lean: ['RH.GravityLaw.RootIILimit.hole_ledger', 'RH.GravityLaw.RootIILimit.isHoleReading_tree', 'RH.GravityLaw.RootIILimit.holeAction', 'RH.KerrComplexTime.kp', 'RH.KerrComplexTime.omp',
      'RH.KerrComplexTime.D', 'RH.FabricEntropy.area', 'RH.FabricEntropy.angMom', 'RH.FlipTemperature.temp', 'RH.FlipTemperature.beta', 'RH.GravityLaw.RootIILimit.extremal_limit'],
    draw(v) {
      const M = v.M, a = v.chi * M, h = hole(M, a), TS = h.T * h.S, OJ = h.Om * h.J, G = h.I / h.beta;
      const tests = [M - (2 * TS + 2 * OJ), G - (TS + OJ), G - M / 2, h.E - 4 * TS, h.E - 2 * (M - 2 * OJ), h.E - 4 * (M - OJ - G)];
      const worst = Math.max(...tests.map(Math.abs)), ok = worst < 1e-9 * Math.max(1, M);
      const xs = range(0, 0.999, 300), sh = x => { const q = hole(1, x); return [2 * q.T * q.S, 2 * q.Om * q.J, q.E]; };
      const P = plot(0, 1, 0, 2.05, 'spin a/M', 'in units of M');
      P.raw(`<path d="M${P.X(0)} ${P.Y(0)}${xs.map(x => `L${P.X(x).toFixed(1)} ${P.Y(sh(x)[0]).toFixed(1)}`).join('')}L${P.X(0.999)} ${P.Y(0)}Z" fill="${C2}" fill-opacity="0.25"/>` +
        `<path d="${xs.map((x, i) => `${i ? 'L' : 'M'}${P.X(x).toFixed(1)} ${P.Y(sh(x)[0]).toFixed(1)}`).join('')}${xs.slice().reverse().map(x => `L${P.X(x).toFixed(1)} ${P.Y(1).toFixed(1)}`).join('')}Z" fill="${C1}" fill-opacity="0.25"/>`);
      P.line(xs.map(x => [x, sh(x)[0]]), C2, 2).line([[0, 1], [1, 1]], CM, 1.5).line(xs.map(x => [x, sh(x)[2]]), C3, 2.5, '6 4')
        .line([[v.chi, 0], [v.chi, 2.05]], CM, 1, '2 3').dot(v.chi, 2 * TS / M, C2, 5).dot(v.chi, h.E / M, C3, 5)
        .text(0.03, 0.45, '2TS', 'start').text(0.97, 0.85, '2ΩJ', 'end').text(0.03, 1.9, 'E = 4TS', 'start', 0, 0);
      return {
        svg: P.svg('Mass ledger of the Kerr hole against spin'),
        rows: [['r₊, r₋', `${fmt(h.rp, 5)}, ${fmt(h.rm, 5)}`], ['T = κ/2π, S = A/4', `${fmt(h.T, 6)}, ${fmt(h.S, 5)}`], ['Ω, J', `${fmt(h.Om, 5)}, ${fmt(h.J, 5)}`],
          ['2TS + 2ΩJ (= M)', `${fmt(2 * TS, 6)} + ${fmt(2 * OJ, 6)} = ${fmt(2 * TS + 2 * OJ, 6)}`], ['free energy I/β (= M/2)', fmt(G, 6)], ['E = 2√(M² − a²) (= 4TS)', fmt(h.E, 6)],
          ['largest residual of the six', worst.toExponential(1)]],
        check: [ok, `hole_ledger at M = ${fmt(M, 2)}, a = ${fmt(a, 4)}: the six equations of the ledger hold with the tree's readings κ, Ω, A, J, E, to ${worst.toExponential(1)}`]
      };
    },
    note: 'The mass of the Kerr hole of mass 1 split as the ledger reads it, against the spin: red, 2TS, the heat part; blue, 2ΩJ, the rotation part; they always sum to M. ' +
      'Dashed: the energy of the metric in the Gowdy sense, E = ∫λ_τ = 2√(M² − a²) = 4TS, the difference of the two horizons; it equals 2M only at zero spin and goes to 0 at the extremal end (<code>extremal_limit</code>), where T → 0 while the area stays. ' +
      'Proved in Lean: <code>hole_ledger</code> for every reading of the hole’s Gowdy metric, with the tree’s Kerr quantities as one reading (<code>isHoleReading_tree</code>); <code>energy_is_not_the_mass</code>. ' +
      'Computed here: the Kerr formulas and the six residuals.'
  });
})();
