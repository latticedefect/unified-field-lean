(() => {
  // 10.33 Flat connections, and the orders.
  // Cell 1: the law of the curvature of an SU(2) connection on a surface of genus g has the density
  //   density g W = Σ_k coeff g k · χ_k(W), coeff g k = (k + 1)/(k + 1)^{2g}, χ_k = U_k(½ Re tr W) (RH.FlatConnections.density);
  //   at W = 1 it is ζ(2g − 2) (density_one), at W = −1 (1 − 2^{3−2g}) ζ(2g − 2) (density_negOne).
  // Cell 2: Milnor's pair E8 ⊕ E8, D16⁺ told apart in degree 4 (RH.E8Anisotropy.milnor_pair_degree_four):
  //   defect4 r2 X u = Σ_{x∈X} (x·u)⁴ − sphereMoment 16 4 · |X| · r2² · (u·u)², sphereMoment 16 4 = 1/96.
  const KMAX = 500;
  function densityAt(g, th) {                       // truncated series, Chebyshev U_k by its recursion
    const c = Math.cos(th); let u0 = 1, u1 = 2 * c, s = u0;
    for (let k = 1; k < KMAX; k++) { s += u1 / (k + 1) ** (2 * g - 1); const u2 = 2 * c * u1 - u0; u0 = u1; u1 = u2; }
    return s;
  }
  const B2 = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6];
  const fact = n => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
  const zetaBern = n => (-1) ** (n + 1) * B2[n - 1] * (2 * Math.PI) ** (2 * n) / (2 * fact(2 * n));   // ζ(2n)
  function zetaEM(s) {                              // Σ n^{−s} by Euler–Maclaurin at N = 20
    const N = 20; let t = 0; for (let n = 1; n < N; n++) t += n ** -s;
    t += N ** (1 - s) / (s - 1) + N ** -s / 2;
    let rise = s; for (let k = 1; k <= 5; k++) { t += B2[k - 1] / fact(2 * k) * rise * N ** (-s - 2 * k + 1); rise *= (s + 2 * k - 1) * (s + 2 * k); }
    return t;
  }
  function etaCVZ(s) {                              // Σ (−1)^k (k+1)^{−s}, Cohen–Villegas–Zagier acceleration
    const n = 40, d0 = (3 + Math.sqrt(8)) ** n, d = (d0 + 1 / d0) / 2;
    let b = -1, c = -d, sum = 0;
    for (let k = 0; k < n; k++) { c = b - c; sum += c / (k + 1) ** s; b = (k + n) * (k - n) * b / ((k + 0.5) * (k + 1)); }
    return sum / d;
  }

  LIVE.add('10.33', {
    title: 'The density of the curvature of SU(2) connections on a surface of genus g, and ζ(2g − 2) at the flat ones',
    formula: 'density(g, θ) = Σ_{k≥0} (k + 1)^{1−2g} · sin((k + 1)θ)/sin θ, θ the class angle of the curvature (500 terms);  ' +
      'at θ = 0: ζ(2g − 2) = (−1)^g B_{2g−2} (2π)^{2g−2} / (2(2g − 2)!);  at θ = π: (1 − 2^{3−2g})·ζ(2g − 2);  Haar on classes: (2/π) sin²θ dθ',
    controls: [{k: 'g', label: 'genus g', min: 2, max: 6, step: 1, value: 2}, {k: 't', label: 'class angle θ/π', min: 0, max: 1, step: 0.01, value: 0.3}],
    lean: ['RH.FlatConnections.density', 'RH.FlatConnections.coeff', 'RH.FlatConnections.density_one', 'RH.FlatConnections.density_negOne',
      'RH.FlatConnections.flat_density', 'RH.FlatConnections.twisted_density', 'RH.FlatConnections.map_hol', 'RH.FlatConnections.density_nonneg'],
    draw(v) {
      const g = v.g, th = v.t * Math.PI, s = 2 * g - 2;
      const ths = range(0.002, Math.PI - 0.002, 300), ds = ths.map(t => densityAt(g, t));
      const z = zetaBern(g - 1), zEM = zetaEM(s), eta = etaCVZ(s), tw = (1 - 2 ** (3 - 2 * g)) * z;
      // Haar mean of the truncated density, trapezoid on a periodic integrand
      const NQ = 1024; let haar = 0; for (let i = 0; i < NQ; i++) { const t = Math.PI * (i + 0.5) / NQ; haar += densityAt(g, t) * Math.sin(t) ** 2; } haar *= 2 / NQ;
      const ok = Math.abs(zEM - z) < 1e-9 && Math.abs(eta - tw) < 1e-9 && ds.every(d => d >= 0) && Math.abs(haar - 1) < 1e-9;
      const top = Math.max(...ds, z) * 1.1;
      const P = plot(0, Math.PI, 0, top, 'class angle θ of the curvature', 'density of the curvature against Haar measure');
      P.line(ths.map((t, i) => [t, ds[i]]), CA, 2).line([[0, 1], [Math.PI, 1]], CM, 1, '4 4').text(Math.PI, 1, 'Haar', 'end', -4, -6)
        .dot(0, z, C2, 6).text(0, z, 'ζ(' + s + ')', 'start', 8, 4).dot(Math.PI, tw, C1, 6).text(Math.PI, tw, '(1 − 2^' + (3 - 2 * g) + ')ζ(' + s + ')', 'end', -8, -8)
        .dot(th, densityAt(g, Math.max(th, 1e-6)), C3, 5);
      const rows = [['ζ(' + s + ') by Bernoulli', fmt(z, 10)], ['Σ n^−' + s + ' (the series at θ = 0)', fmt(zEM, 10)],
        ['Σ (−1)^k (k+1)^−' + s + ' (θ = π)', fmt(eta, 10)], ['(1 − 2^{3−2g}) ζ(2g − 2)', fmt(tw, 10)],
        ['density at θ = ' + fmt(v.t, 2) + 'π', fmt(densityAt(g, Math.max(th, 1e-6)), 6)], ['∫ density · (2/π) sin²θ dθ', fmt(haar, 10)]];
      return {svg: P.svg('Density of the curvature of SU(2) connections'), rows,
        check: [ok, `density_one / flat_density at g = ${g}: the series at the identity, Σ n^{2−2g} = ${fmt(zEM, 10)}, is ζ(${s}) = ${fmt(z, 10)} from Bernoulli's formula; ` +
          `density_negOne / twisted_density: the alternating series is (1 − 2^{${String(3 - 2 * g).replace('-', '−')}})ζ(${s}) to 10⁻⁹; density_nonneg on 300 angles; map_hol: the density has Haar mass 1`]};
    },
    note: 'The curve is the density of the curvature of an SU(2) connection on the closed surface of genus g, the connection drawn from Haar measure on its 2g holonomies, as a function of the class angle of the curvature (the holonomy of the one face). ' +
      'At θ = 0, the flat connections, its value is ζ(2g − 2); at θ = π, one unit of \'t Hooft flux, it is (1 − 2^{3−2g})ζ(2g − 2). The browser sums 500 characters for the curve and checks the two values against independent closed forms. ' +
      'Lean proves the density (RH.FlatConnections.map_hol) and both values, and reads ζ(2g − 2) as the volume ratio of near-flat connections (flat_density).'
  });

  // ---- Milnor's pair in degree 4 ----
  const e8 = [];
  (function () { const y = new Array(8); const rec = (i, vals) => { if (i === 8) { const n = y.reduce((s, x) => s + x * x, 0), sm = y.reduce((s, x) => s + x, 0); if (n === 8 && ((sm % 4) + 4) % 4 === 0) e8.push(y.slice()); return; } for (const a of vals) { y[i] = a; rec(i + 1, vals); } };
    rec(0, [-2, 0, 2]); rec(0, [-1, 1]); })();
  const E8E8 = e8.map(y => y.concat(new Array(8).fill(0))).concat(e8.map(y => new Array(8).fill(0).concat(y))).map(y => y.map(x => x / 2));
  const D16 = [];
  for (let i = 0; i < 16; i++) for (let j = i + 1; j < 16; j++) for (const a of [1, -1]) for (const b of [1, -1]) { const y = new Array(16).fill(0); y[i] = a; y[j] = b; D16.push(y); }
  const defect4 = (X, u) => { const uu = u.reduce((s, x) => s + x * x, 0); let s = 0; X.forEach(x => { let d = 0; for (let i = 0; i < 16; i++) d += x[i] * u[i]; s += d ** 4; }); return s - (1 / 96) * X.length * 4 * uu * uu; };
  const uOf = (a, j) => { const u = new Array(16).fill(0); u[0] = Math.cos(Math.PI * a); u[j] += Math.sin(Math.PI * a); return u; };

  LIVE.add('10.33', {
    title: 'Milnor\'s pair, the same theta function, told apart in degree 4 by the roots',
    formula: 'defect₄(X, u) = Σ_{x∈X} (x·u)⁴ − (1/96)·|X|·2²·|u|⁴ over the 480 roots X of E8 ⊕ E8 and of D16⁺ (norm 2 in ℝ¹⁶);  ' +
      'u = cos(πα)·e₀ + sin(πα)·e_j;  at u = e₀: 36 − 20 = 16 and 60 − 20 = 40',
    controls: [{k: 'j', label: 'second axis', options: ['e₁ (same E8 block)', 'e₈ (the other block)'], value: 'e₈ (the other block)'},
      {k: 'a', label: 'turn α', min: 0, max: 1, step: 0.01, value: 0.25}],
    lean: ['RH.E8Anisotropy.e8e8RootsDbl', 'RH.E8Anisotropy.d16PlusRootsDbl', 'RH.E8Anisotropy.defect4', 'RH.E8Anisotropy.sphereMoment_sixteen_four',
      'RH.E8Anisotropy.e8e8_defect', 'RH.E8Anisotropy.d16Plus_defect', 'RH.E8Anisotropy.milnor_pair_degree_four'],
    draw(v) {
      const j = v.j.startsWith('e₁') ? 1 : 8, al = range(0, 1, 100);
      const dE = al.map(a => defect4(E8E8, uOf(a, j))), dD = al.map(a => defect4(D16, uOf(a, j)));
      const d0E = defect4(E8E8, uOf(0, j)), d0D = defect4(D16, uOf(0, j)), aE = defect4(E8E8, uOf(v.a, j)), aD = defect4(D16, uOf(v.a, j));
      const ok = E8E8.length === 480 && D16.length === 480 && Math.abs(d0E - 16) < 1e-9 && Math.abs(d0D - 40) < 1e-9;
      const lo = Math.min(...dE, ...dD, 0) - 4, hi = Math.max(...dE, ...dD) + 6;
      const P = plot(0, 1, lo, hi, 'turn α of the direction u (units of π)', 'degree-4 defect along u');
      P.line([[0, 0], [1, 0]], CM, 1).line(al.map((a, i) => [a, dE[i]]), C1, 2).line(al.map((a, i) => [a, dD[i]]), C2, 2)
        .dot(v.a, aE, C1, 5).dot(v.a, aD, C2, 5).text(0, d0E, 'E8 ⊕ E8: 16', 'start', 6, 14).text(0, d0D, 'D16⁺: 40', 'start', 6, -6);
      const rows = [['roots', `${E8E8.length} and ${D16.length}`], ['defect along e₀', `${fmt(d0E, 6)} and ${fmt(d0D, 6)}`],
        ['defect along u(α)', `${fmt(aE, 4)} and ${fmt(aD, 4)}`], ['round value (1/96)·480·4·|u|⁴', fmt(20, 4)]];
      return {svg: P.svg('Degree-4 defects of the two root systems'), rows,
        check: [ok, `milnor_pair_degree_four, e8e8_defect, d16Plus_defect: both root sets have 480 vectors, counted; along e₀ their fourth moments are 36 and 60 against the round 20, defects 16 and 40, so neither is a 4-design and the two differ`]};
    },
    note: 'E8 ⊕ E8 and D16⁺ have the same theta function, so no count of vectors by length tells them apart. Their 480 roots do, in degree 4: the fourth moment along a direction u differs from the round sphere\'s by a different amount. ' +
      'The curves are that defect for both root systems as u turns from e₀ towards a second axis, computed in the browser from the enumerated roots. ' +
      'Lean proves the values 16 and 40 at u = e₀ (RH.E8Anisotropy.milnor_pair_degree_four), and that they are 16τ(1) and 40τ(1); the other directions are only computed.'
  });
})();
