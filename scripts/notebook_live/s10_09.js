(() => {
  // RH.KerrComplexTime: horizons and surface gravities of the hole (M, a)
  const Dq = (M, a) => Math.sqrt(Math.max(0, M * M - a * a));
  const rp = (M, a) => M + Dq(M, a), rm = (M, a) => M - Dq(M, a);
  const kp = (M, a) => (rp(M, a) - rm(M, a)) / (2 * (rp(M, a) ** 2 + a * a));
  const km = (M, a) => (rp(M, a) - rm(M, a)) / (2 * (rm(M, a) ** 2 + a * a));
  const spinAxis = D => (D - 1) / 2;                                  // RH.FoldOrbits.spinAxis
  const near = (x, y) => Math.abs(x - y) <= 1e-12 * Math.max(1, Math.abs(x), Math.abs(y));
  const LAT = {4: 'ℤ⁴ (D₄ rung)', 8: 'E₈', 16: 'E₈², D₁₆⁺', 24: 'Leech, Niemeier', 32: 'rank 32'};

  LIVE.add('10.9', {
    title: 'One motion of the rung D: the fold hole M = D/4, a = √(D − 1)/2 has its horizons on the lines ½ and (D − 1)/2',
    formula: 'Δ(r) = r² − 2Mr + a², M = D/4, a = √(D − 1)/2;  r± = M ± √(M² − a²);  κ± = (r₊ − r₋)/(2(r±² + a²));  ' +
      'the three lines ½, D/4, (D − 1)/2;  touch y = ½ log(r₊/r₋), a·cosh y against M',
    controls: [{k: 'D', label: 'rung D', min: 2.2, max: 32, step: 0.1, value: 8}],
    lean: ['RH.KerrComplexTime.rp', 'RH.KerrComplexTime.rm', 'RH.KerrComplexTime.kp', 'RH.KerrComplexTime.km', 'RH.KerrComplexTime.foldKerr_horizons',
      'RH.KerrComplexTime.foldKerr_kappa', 'RH.KerrComplexTime.ergo_touch', 'RH.KerrComplexTime.foldKerr_touch', 'RH.FoldOrbits.spinAxis',
      'RH.FoldOrbits.threeAxes_equidistant', 'RH.FoldOrbits.threeAxes_merge_iff'],
    draw(v) {
      const D = v.D, M = D / 4, a = Math.sqrt(D - 1) / 2, rP = rp(M, a), rM = rm(M, a);
      const okH = near(rP, spinAxis(D)) && near(rM, 0.5);
      const okK = near(km(M, a), (D - 2) / D) && near(kp(M, a), (D - 2) / (D * (D - 1)));
      const okE = near(spinAxis(D) - D / 4, D / 4 - 0.5);
      const y = Math.log(rP / rM) / 2, okT = near(a * Math.cosh(y), M) && near(y, Math.log(D - 1) / 2);
      const merge = Math.abs(D - 2) < 1e-12;
      const okM = (Math.abs(0.5 - D / 4) < 1e-12) === merge && (Math.abs(spinAxis(D) - 0.5) < 1e-12) === merge;
      const x1 = Math.max(4, spinAxis(D) + 1.5), ymin = a * a - M * M;
      const P = plot(-0.5, x1, ymin * 1.25 - 0.3, Math.max(2, -ymin * 0.6), 'r  (read as Re w on the rung)', 'Δ(r) = r² − 2Mr + a², and the three lines ½, D/4, (D − 1)/2');
      P.line([[-0.5, 0], [x1, 0]], CM, 1);
      [[0.5, C1, '½: ζ'], [D / 4, C3, 'D/4: cusp forms'], [spinAxis(D), C2, '(D − 1)/2: ζ(w − D/2 + 1)']].forEach(([x, c, t], i) => {
        P.line([[x, ymin * 1.25 - 0.3], [x, Math.max(2, -ymin * 0.6)]], c, 1.5, '5 4').text(x, Math.max(2, -ymin * 0.6), t, i === 2 ? 'end' : 'start', i === 2 ? -4 : 4, 12 + 13 * i);
      });
      P.line(range(-0.5, x1, 300).map(r => [r, r * r - 2 * M * r + a * a]), CA, 2.5);
      P.dot(rM, 0, C1, 6).dot(rP, 0, C2, 6).dot(M, ymin, C3, 5);
      const lat = LAT[Math.round(D * 10) / 10] || '';
      return {svg: P.svg('fold rung hole'), rows: [
        ['rung D', fmt(D, 1) + (lat ? ' (' + lat + ')' : '')], ['M, a', fmt(M, 4) + ', ' + fmt(a, 4)],
        ['r₋, r₊', fmt(rM, 6) + ', ' + fmt(rP, 6)], ['κ₋ = (D − 2)/D, κ₊ = (D − 2)/(D(D − 1))', fmt(km(M, a), 6) + ', ' + fmt(kp(M, a), 6)],
        ['κ₋/κ₊ = r₊/r₋', fmt(km(M, a) / kp(M, a), 6)], ['spacing of the three lines', fmt(D / 4 - 0.5, 4)],
        ['touch ½ log(r₊/r₋) = ½ log(D − 1)', fmt(y, 6)]],
        check: [okH && okK && okE && okT && okM, `foldKerr_horizons: r₋ = ½ and r₊ = (D − 1)/2 at D = ${fmt(D, 1)}; foldKerr_kappa: κ₋ = (D − 2)/D, κ₊ = (D − 2)/(D(D − 1)); ` +
          `threeAxes_equidistant; ergo_touch and foldKerr_touch: a·cosh(½ log(r₊/r₋)) = M with ½ log(r₊/r₋) = ½ log(D − 1); threeAxes_merge_iff: the lines meet only at D = 2`]};
    },
    note: 'The rung D is a dimension (ℤ⁴, E₈, E₈², Leech at D = 4, 8, 16, 24), twice a weight, a code length and a Kerr hole. The curve is the ' +
      'hole\'s horizon function; its zeros are on the line ½, where ζ\'s zeros sit, and on the copy line (D − 1)/2, and its vertex is on the ' +
      'middle line D/4 of the cusp forms. Slide D down to 2 and the three lines and the two horizons merge. Computed in the browser from the ' +
      'definitions; Lean proves each identity for every D > 2 (RH.KerrComplexTime.foldKerr_horizons, foldKerr_kappa, foldKerr_touch; ' +
      'RH.FoldOrbits.threeAxes_equidistant, threeAxes_merge_iff).'
  });
})();
