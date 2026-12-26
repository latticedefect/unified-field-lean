(() => {
  // 10.45 The proved range of the gap for Wilson's SU(2) theory, from the influence of one plaquette.
  // Floor of the weight (every SU(N)): Infl ω ((1 − c)/(1 + c)), c = e^{−2β} for Wilson's weight, so τ = tanh β   (RH.SpectralWeight.infl_floor,
  //   RH.HurwitzGauge.wilson), and 14 τ < 1 for β ≤ 1/14 (RH.SpectralWeight.floor_fourteenth).
  // Second and fourth moments (SU(2)): τ(β) = β cosh(2β) √(1/4 + (9/4) β² cosh 6β)   (RH.SpectralWeight.wilson_infl, RH.SpectralWeight.vB),
  //   14 τ(β) < 1 for β ≤ 1/8 (RH.SpectralWeight.wilson_infl_eighth), the ratio at every side L ≥ 2 at most 1/(2 − 14τ)   (wilson_two_hasRatio).
  const vB = b => 1 / 4 + 9 / 4 * b * b * Math.cosh(6 * b);
  const tauM = b => b * Math.cosh(2 * b) * Math.sqrt(vB(b));
  const tauF = b => { const c = Math.exp(-2 * b); return (1 - c) / (1 + c); };
  const cross = f => { let lo = 0, hi = 0.5; for (let i = 0; i < 80; i++) { const m = (lo + hi) / 2; if (14 * f(m) < 1) lo = m; else hi = m; } return lo; };
  const bF = cross(tauF), bM = cross(tauM);
  LIVE.add('10.45', {
    title: 'The influence of one plaquette, and the range of the gap: 1/14 from the floor, 1/8 from the moments',
    formula: 'τ_floor(β) = (1 − e^{−2β})/(1 + e^{−2β}) = tanh β;  τ(β) = β cosh(2β) √(1/4 + (9/4)β² cosh 6β);  a gap where 14τ < 1, with ratio ≤ 1/(2 − 14τ); drawn for 0 ≤ β ≤ 0.2',
    controls: [{k: 'beta', label: 'β', min: 0, max: 0.125, step: 0.0025, value: 0.1}],
    lean: ['RH.SpectralWeight.wilson_infl', 'RH.SpectralWeight.vB', 'RH.SpectralWeight.wilson_infl_eighth', 'RH.SpectralWeight.uniformGap_two_eighth', 'RH.SpectralWeight.infl_floor',
      'RH.SpectralWeight.floor_fourteenth', 'RH.SpectralWeight.uniformGap_fourteenth', 'RH.SpectralWeight.wilson_two_hasRatio', 'RH.HurwitzGauge.wilson'],
    draw(v) {
      const b = v.beta, tm = tauM(b), tf = tauF(b), bs = range(0, 0.2, 200);
      const okM = 14 * tm < 1, okF = b > 1 / 14 || 14 * tf < 1;
      const P = plot(0, 0.2, 0, 0.13, 'β', 'influence τ');
      P.line([[0, 1 / 14], [0.2, 1 / 14]], CM, 1.5, '5 4').line(bs.map(x => [x, x / 2]), CM, 1, '2 3')
        .line(bs.map(x => [x, tauF(x)]), C3, 2).line(bs.map(x => [x, tauM(x)]), C1, 2.5)
        .line([[1 / 14, 0], [1 / 14, 0.13]], C3, 1, '3 3').line([[1 / 8, 0], [1 / 8, 0.13]], C1, 1, '3 3')
        .dot(b, tm, C1, 5).dot(b, tf, C3, 4)
        .text(0.2, 1 / 14, '14τ = 1', 'end', -4, -5).text(1 / 14, 0.13, 'β = 1/14', 'start', 4, 12).text(1 / 8, 0.13, 'β = 1/8', 'start', 4, 12)
        .text(0.045, tauF(0.045), 'floor: tanh β', 'end', -8, 0).text(0.17, tauM(0.17), 'moments', 'end', -6, -4).text(0.19, 0.095, 'β/2', 'end', 0, 14);
      return {
        svg: P.svg('Influence of a plaquette against the coupling'),
        rows: [['β', fmt(b, 4)], ['τ_floor = tanh β, 14τ_floor', `${fmt(tf, 5)}, ${fmt(14 * tf, 4)}`], ['τ from the moments, 14τ', `${fmt(tm, 5)}, ${fmt(14 * tm, 4)}`],
          ['ratio bound 1/(2 − 14τ) at every side L ≥ 2', fmt(1 / (2 - 14 * tm), 5)], ['where 14τ = 1: floor, moments', `β = ${fmt(bF, 5)}, β = ${fmt(bM, 5)}`]],
        check: [okM && okF, `wilson_infl_eighth at β = ${fmt(b, 4)} ≤ 1/8: 14 · ${fmt(tm, 5)} = ${fmt(14 * tm, 4)} < 1` +
          (b <= 1 / 14 ? `; floor_fourteenth at β ≤ 1/14: 14 tanh β = ${fmt(14 * tf, 4)} < 1` : `; above 1/14 the floor gives 14 tanh β = ${fmt(14 * tf, 4)} ≥ 1, the moments still give the gap`)]
      };
    },
    note: 'Orange: the influence bound from the floor of the weight alone, tanh β, which gives the gap for every SU(N) up to β = 1/14 (<code>uniformGap_fourteenth</code>). ' +
      'Blue: the SU(2) bound from the second and fourth moments of ½ tr U under a tilt by at most six plaquettes, about β/2 (dotted), which reaches 1/8 (<code>uniformGap_two_eighth</code>). ' +
      'Proved in Lean: <code>wilson_infl</code>, <code>wilson_infl_eighth</code>, <code>infl_floor</code>, <code>floor_fourteenth</code>, <code>wilson_two_hasRatio</code>. ' +
      'Computed here: the two curves and where they cross 1/14 (β ≈ ' + fmt(bF, 4) + ' and ' + fmt(bM, 4) + '); the Lean statements are at the rounder couplings 1/14 and 1/8. ' +
      'The later reach to β = 2/5 (10.52) is a different bookkeeping, losses charged per patch, and is not this curve.'
  });
})();
