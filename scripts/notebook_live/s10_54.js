(() => {
  // Legendre's λ = θ₂⁴/θ₃⁴ at iy, the tree's `shape`
  const lam = y => { const q = Math.exp(-Math.PI * y); let t2 = 0, t3 = 1; for (let n = 0; n < 80; n++) { t2 += 2 * q ** ((n + 0.5) ** 2); if (n) t3 += 2 * q ** (n * n); } return (t2 / t3) ** 4; };
  const th3 = y => { const q = Math.exp(-Math.PI * y); let s = 1; for (let n = 1; n < 80; n++) s += 2 * q ** (n * n); return s; };
  const PRIMES = [2, 3, 5, 7, 11, 13];

  LIVE.add('10.54', {
    title: 'The hole as a point of the half-plane',
    formula: 'horizons z = −i r/a for the roots r of r² − 2Mr + a², i.e. z² − i(2M/a) z − 1 = 0 (M = 1); d = hyperbolic distance from z to i',
    controls: [{k: 'r', label: 'a/M', min: 0.3, max: 1.8, step: 0.005, value: 0.745}, {k: 'q', label: 'hole of q', options: ['none', ...PRIMES], value: 'none'}],
    lean: ['RH.HoleComplexTime.HorizonPt', 'RH.HoleComplexTime.flip_swaps_horizons', 'RH.HoleComplexTime.mass_is_distance',
           'RH.HoleComplexTime.wave_distance', 'RH.HoleComplexTime.rung_fricke', 'RH.HoleComplexTime.rp_iff_circle'],
    draw(v) {
      const r = v.q === 'none' ? v.r : 2 * Math.sqrt(v.q) / (v.q + 1), M = 1, a = r;
      const P = plot(-3.6, 3.6, 0, 4.4, 'Re z', 'Im z', {h: 400}), dist = (x, y) => Math.acosh(1 + (x * x + (y - 1) ** 2) / (2 * y));
      P.line([[0, 0], [0, 4.4]], C2, 2).line(range(0, Math.PI, 200).map(t => [Math.cos(t), Math.sin(t)]), C3, 2).dot(0, 1, 'var(--ink)', 3).text(0, 1, 'i', 'start', 7, 4);
      P.text(0, 4.3, 'Re z = 0: two horizons', 'start', 6, 0).text(1, 0.05, '|z| = 1: past full spin', 'start', 4, -6);
      let rows, ok, pts;
      if (a < M) {
        const D = Math.sqrt(M * M - a * a), yp = (M + D) / a, ym = (M - D) / a, d = Math.log(yp);
        pts = [[0, yp], [0, ym]];
        P.dot(0, yp, C1, 6).dot(0, ym, C1, 6).text(0, yp, 'i r₊/a', 'end', -9, 4).text(0, ym, 'i r₋/a', 'end', -9, 4)
         .line(range(0, 1, 60).map(s => [0.9 * Math.sin(Math.PI * s), ym + (yp - ym) * s]), CM, 1.2, '4 4').text(0.9, (yp + ym) / 2, 'S: τ ↦ −1/τ', 'start', 6, 4);
        const res = pts.map(([x, y]) => { const zr = 0, zi = y; return Math.abs(-(zi * zi) + (2 * M / a) * zi - 1); });  // z² − i(2M/a)z − 1 at z = iy
        ok = Math.abs(yp * ym - 1) < 1e-12 && Math.abs(Math.cosh(dist(0, yp)) - M / a) < 1e-9 && Math.abs(Math.sinh(dist(0, yp)) - D / a) < 1e-9 && Math.max(...res) < 1e-9;
        rows = [['horizon points', `${fmt(yp, 5)} i and ${fmt(ym, 5)} i, product ${fmt(yp * ym, 9)}`],
                ['distance d from i', `${fmt(d, 5)}: cosh d = ${fmt(Math.cosh(d), 5)} = M/a, sinh d = ${fmt(Math.sinh(d), 5)} = 2πT_R`],
                ['boost (M/a)² − 1', `${fmt((M / a) ** 2 - 1, 5)} = sinh² d`], ['ratio of areas A₊/A₋', `${fmt(yp * yp, 5)}: Fricke's level whose fixed point is the inner horizon`]];
        if (v.q !== 'none') rows.push([`the hole of q = ${v.q}`, `d = ½ log q = ${fmt(Math.log(v.q) / 2, 5)}; spin over mass 2√q/(q + 1) = sech(½ log q) = ${fmt(1 / Math.cosh(Math.log(v.q) / 2), 5)}`]);
      } else {
        const c = M / a, s = Math.sqrt(Math.max(0, 1 - c * c)), d = dist(s, c);
        pts = [[s, c], [-s, c]];
        P.dot(s, c, C1, 6).dot(-s, c, C1, 6).text(s, c, 'z', 'start', 9, -6);
        const mod = Math.hypot(s, c);
        ok = Math.abs(mod - 1) < 1e-12 && Math.abs(Math.cosh(d) - a / M) < 1e-9;
        rows = [['the two points', `±${fmt(s, 5)} + ${fmt(c, 5)} i, |z| = ${fmt(mod, 9)}`],
                ['as a wave of value λ_p: λ_p/(2√p) = M/a', `${fmt(c, 5)} = cos θ, θ = ${fmt(Math.acos(Math.min(1, c)) * 180 / Math.PI, 3)}°`],
                ['distance d from i', `${fmt(d, 5)}: cosh d = ${fmt(Math.cosh(d), 5)} = a/M = sec θ, so d = gd⁻¹(θ)`], ['boost (M/a)² − 1', `${fmt(c * c - 1, 5)} = −sin² θ`]];
      }
      return {svg: P.svg('The hole in the half-plane'), rows,
              check: [ok, a < M ? 'the horizon points solve z² − i(2M/a)z − 1 = 0, their product is 1 (flip_swaps_horizons), cosh d = M/a and sinh d = 2πT_R (mass_is_distance)'
                                 : 'both points are on |z| = 1 (horizon_wall) and cosh d = a/M (wave_distance)']};
    },
    note: 'Move a/M through 1. Below full spin the two horizons sit on the imaginary axis, mirror images under the flip S, at hyperbolic distance d on either side of the corner i, and cosh d is the mass over the spin. At full spin they meet at i. Past it they move onto the unit circle, the other wall of the modular table, where the waves under Ramanujan\'s bound live (rp_iff_circle, an equivalent form of the bound). The menu puts the hole of a prime q, mass (q + 1)/4 and spin √q/2, at d = ½ log q. Proved in Lean: the flip, the distance formulas, the walls; computed here: the points and distances at the slider\'s value.'
  });

  LIVE.add('10.54', {
    title: 'The time of a hole is an elliptic period',
    formula: 'k = a/M, k′ = √(1 − k²);  y = agm(k′, 1)/agm(k, 1) = K(k′)/K(k);  ∫₀^π dθ/√(M² − a² cos²θ) = π/agm(√(M² − a²), M);  λ(y) = θ₂⁴/θ₃⁴(iy) = k²',
    controls: [{k: 'k', label: 'a/M', min: 0.05, max: 0.98, step: 0.005, value: 0.6}],
    lean: ['RH.HoleComplexTime.time_formula', 'RH.HoleComplexTime.hasTime_iff', 'RH.HoleComplexTime.time_doubles', 'RH.HoleComplexTime.ergo_mean', 'RH.HoleComplexTime.scale_is_agm'],
    draw(v) {
      const M = 1, a = v.k, D = Math.sqrt(1 - a * a), y = agmOf(D, M) / agmOf(a, M);
      const ergo = simpson(t => 1 / Math.sqrt(M * M - a * a * Math.cos(t) ** 2), 0, Math.PI, 4000), gauss = Math.PI / agmOf(D, M);
      const rp = M + D, rm = M - D, l2 = lam(2 * y), land = (rm / rp) ** 2, size = M / th3(y) ** 2;
      const ks = range(0.02, 0.99, 240), P = plot(0, 1, 0, 3, 'k = a/M', 'the time y');
      P.line(ks.map(k => [k, agmOf(Math.sqrt(1 - k * k), 1) / agmOf(k, 1)]), CA, 2).line([[Math.SQRT1_2, 0], [Math.SQRT1_2, 3]], CM, 1, '4 4').line([[0, 1], [1, 1]], CM, 1, '4 4')
       .text(Math.SQRT1_2, 2.9, 'k = 1/√2: y = 1, j = 1728', 'start', 5, 0).dot(a, y, C1, 5);
      const ok = Math.abs(ergo - gauss) < 1e-8 && Math.abs(lam(y) - a * a) < 1e-9 && Math.abs(l2 - land) < 1e-9 && Math.abs(size - agmOf(D, M)) < 1e-9;
      return {svg: P.svg('The time of a hole against its modulus'), rows: [
        ['modulus k, complement k′', `${fmt(a, 4)}, ${fmt(D, 4)}`], ['time y = agm(D, M)/agm(a, M)', fmt(y, 8)],
        ['λ(y) against (a/M)²', `${fmt(lam(y), 9)} against ${fmt(a * a, 9)}`],
        ['the ergosurface integral, by quadrature', `${fmt(ergo, 9)} = π/agm(D, M) = ${fmt(gauss, 9)}`],
        ['the doubled hole (r₊, r₋): λ(2y) against (r₋/r₊)²', `${fmt(l2, 9)} against ${fmt(land, 9)}`],
        ['the size M/θ₃(iy)² against agm(D, M)', `${fmt(size, 9)} against ${fmt(agmOf(D, M), 9)}`]],
        check: [ok, 'quadrature of the ergosurface integral equals π/agm (ergo_mean), λ(y) = (a/M)² (hasTime_iff), the hole of mass r₊ and spin r₋ has the time 2y (time_doubles), the size is the mean (scale_is_agm)']};
    },
    note: 'In the classical notation the spin over mass is the elliptic modulus k of Jacobi\'s triple θ₂⁴ + θ₄⁴ = θ₃⁴, and the hole\'s time is the period ratio K(k′)/K(k): Lean proves it as a ratio of two arithmetic–geometric means, each π over an integral over the latitudes of the ergosurface. Doubling the time is Landen\'s step, which turns mass and spin into the two horizons. At k = 1/√2 the time is 1: the corner i, where heat and spin turn at one rate and j = 1728. Computed here by quadrature and by the theta series; the identities are Lean\'s.'
  });

  LIVE.add('10.54', {
    title: 'An aeon lasts as long as a hole\'s ergosurface',
    formula: '∫₀^∞ da/√(a⁴ − K a² + 1) = π/agm(2, √(2 − K)) = ∫₀^π dθ/√(4 − (2 + K) cos²θ)',
    controls: [{k: 'K', label: 'curvature K', min: -1.95, max: 1.95, step: 0.01, value: 0}],
    lean: ['RH.GaussMean.aeon_life', 'RH.HoleComplexTime.aeon_is_hole', 'RH.HoleComplexTime.flat_aeon', 'RH.AeonCurve.clock'],
    draw(v) {
      const K = v.K, life = 2 * simpson(x => 1 / Math.sqrt(x ** 4 - K * x * x + 1), 0, 1, 4000);
      const mean = Math.PI / agmOf(2, Math.sqrt(2 - K)), ergo = simpson(t => 1 / Math.sqrt(4 - (2 + K) * Math.cos(t) ** 2), 0, Math.PI, 4000);
      const Ks = range(-1.98, 1.98, 200), P = plot(-2, 2, 0, 4.5, 'curvature K', 'conformal lifetime');
      P.line(Ks.map(k => [k, Math.PI / agmOf(2, Math.sqrt(2 - k))]), CA, 2).dot(K, life, C1, 5).line([[0, 0], [0, 4.5]], CM, 1, '4 4').text(0, 4.3, 'flat aeon: the hole at the time 1', 'start', 5, 0);
      const ok = Math.abs(life - mean) < 1e-7 && Math.abs(ergo - mean) < 1e-7;
      return {svg: P.svg('Lifetime of an aeon'), rows: [['from the big bang to infinity, by quadrature', fmt(life, 8)], ['π/agm(2, √(2 − K))', fmt(mean, 8)],
        ['the ergosurface integral of the hole (2, √(2 + K))', fmt(ergo, 8)], ['that hole\'s spin over mass', fmt(Math.sqrt(2 + K) / 2, 5)]],
        check: [ok, 'the aeon\'s conformal lifetime, Gauss\'s mean and the hole\'s ergosurface integral agree to 1e-7 (aeon_life, aeon_is_hole)']};
    },
    note: 'Penrose\'s aeon a′² = a⁴ − Ka² + 1 lasts a finite conformal time, and Lean proves it is π over Gauss\'s mean of 2 and √(2 − K): the real period of the aeon\'s elliptic curve. The same number is the ergosurface integral of the hole of mass 2 and spin √(2 + K); the flat aeon, K = 0, is the lemniscatic hole at the corner. Equal numbers, not a map between the space-times.'
  });

  LIVE.add('10.54', {
    title: 'Heat and spin add to one, and ζ is a product of the prime holes\' heats',
    formula: '4Mκ₊ + (2MΩ₊)² = 1, κ₊ = (r₊ − r₋)/(2(r₊² + a²)), Ω₊ = a/(r₊² + a²);  for the hole of p: heat = 1 − 1/p;  ∏_{p ≤ P} 1/(1 − p^{−s})',
    controls: [{k: 's', label: 's', min: 1.5, max: 4, step: 0.01, value: 2}, {k: 'P', label: 'primes up to', min: 10, max: 5000, step: 10, value: 500}],
    lean: ['RH.HoleComplexTime.heat_add_spin', 'RH.HoleComplexTime.rung_heat', 'RH.HoleComplexTime.zeta_is_heat', 'RH.KerrComplexTime.kp', 'RH.KerrComplexTime.omp'],
    draw(v) {
      const ps = primesTo(v.P); let prod = 1; const pts = []; ps.forEach(p => { prod /= 1 - p ** -v.s; pts.push([p, prod]); });
      let z = 0; const N = 20000; for (let n = 1; n <= N; n++) z += n ** -v.s; z += N ** (1 - v.s) / (v.s - 1) - 0.5 * N ** -v.s;   // Euler–Maclaurin tail
      let worst = 0;
      for (const p of [2, 3, 5, 7, 11, 13]) { const M = (p + 1) / 4, a = Math.sqrt(p) / 2, D = Math.sqrt(M * M - a * a), rp = M + D, rm = M - D;
        const kap = (rp - rm) / (2 * (rp * rp + a * a)), om = a / (rp * rp + a * a); worst = Math.max(worst, Math.abs(4 * M * kap + (2 * M * om) ** 2 - 1), Math.abs(4 * M * kap - (1 - 1 / p))); }
      const P = plot(0, v.P, 1, Math.max(z, prod) * 1.08, 'primes up to P', 'product of 1/heat');
      P.line(pts, C1, 2).line([[0, z], [v.P, z]], CM, 1.2, '4 4').text(v.P, z, 'ζ(s)', 'end', -4, -6);
      return {svg: P.svg('Euler product of the prime holes'), rows: [['∏ 1/(1 − p^{−s}) over the primes up to P', fmt(prod, 7)], ['ζ(s), by Euler–Maclaurin', fmt(z, 7)],
        ['heat and spin at the holes of 2, …, 13', `4Mκ₊ + (2MΩ₊)² − 1 at most ${worst.toExponential(1)}; 4Mκ₊ = 1 − 1/p`]],
        check: [worst < 1e-12 && prod < z + 1e-9 && z - prod < 2 * v.P ** (1 - v.s) / (v.s - 1) + 1e-6, 'heat plus spin is 1 and the heat is 1 − 1/p at the prime holes (heat_add_spin, rung_heat); the partial products rise to ζ(s) from below, within the tail of the primes beyond P (zeta_is_heat)']};
    },
    note: 'For every hole the heat 4Mκ₊ and the spin (2MΩ₊)² add to one, the parts read on the areas of the two horizons. The hole of a prime p has heat 1 − 1/p, and at the complex ratio pˢ that heat is Euler\'s factor, so ζ(s) is the product of the inverse heats of the prime holes for Re s > 1. That is Euler\'s product read as a surface gravity: nothing about ζ follows from it, and the line Re s = ½ is outside this picture.'
  });
})();
