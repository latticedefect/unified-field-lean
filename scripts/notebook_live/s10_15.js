(() => {
  // ---- the one-link SU(2) class law and its spin-k/2 ratios (RH.ClassGaugeBridge, RH.WilsonLoops, RH.WilsonBessel) ----
  const su2Char = (k, t) => { let s = 0; for (let j = 0; j <= k; j++) s += Math.cos((k - 2 * j) * t); return s; };   // Σ_j cos((k − 2j)θ)
  const classWeight = (b, t) => Math.exp(2 * b * Math.cos(t)) * Math.sin(t) ** 2;
  const N = 96, TH = range(0, Math.PI, N), TW = TH.map((_, i) => (i === 0 || i === N ? 0.5 : 1) * Math.PI / N);   // trapezoid on [0, π]
  const integ = f => { let s = 0; for (let i = 0; i <= N; i++) s += TW[i] * f(TH[i]); return s; };
  const decayRatio = (k, b) => integ(t => su2Char(k, t) * classWeight(b, t)) / ((k + 1) * integ(t => classWeight(b, t)));
  const besselI = (n, x) => { let term = (x / 2) ** n, s = 0; for (let j = 1; j <= n; j++) term /= j;
    for (let m = 0; m < 200; m++) { s += term; term *= (x / 2) ** 2 / ((m + 1) * (m + 1 + n)); if (term < 1e-18 * s) break; } return s; };
  const cu = (k, z) => { let a = 1, b = 2 * z; if (k === 0) return 1; for (let j = 1; j < k; j++) [a, b] = [b, 2 * z * b - a]; return b; };   // U_k
  const GL = [[-0.9602898564975363, 0.1012285362903763], [-0.7966664774136267, 0.2223810344533745], [-0.5255324099163290, 0.3137066458778873],
    [-0.1834346424956498, 0.3626837833783620], [0.1834346424956498, 0.3626837833783620], [0.5255324099163290, 0.3137066458778873],
    [0.7966664774136267, 0.2223810344533745], [0.9602898564975363, 0.1012285362903763]];
  // the ratio of the composite law (two plaquettes): E over α, β of ½∫₋₁¹ U_k(cos α cos β − t sin α sin β) dt, over (k + 1)
  function twoPlaquette(k, b) {
    const Z = integ(t => classWeight(b, t)), w = TH.map((t, i) => TW[i] * classWeight(b, t)), c = TH.map(Math.cos), s = TH.map(Math.sin);
    let tot = 0;
    for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) {
      let avg = 0;
      for (const [x, g] of GL) avg += g * cu(k, c[i] * c[j] - x * s[i] * s[j]);
      tot += w[i] * w[j] * avg / 2;
    }
    return tot / (Z * Z) / (k + 1);
  }
  const plancherel = (q, t) => 2 / Math.PI * Math.sin(t) ** 2 * (1 + 1 / q) / (1 - 2 / q * Math.cos(2 * t) + 1 / q ** 2);
  const heckeRatio = (q, k) => integ(t => su2Char(k, t) * plancherel(q, t)) / (k + 1);

  LIVE.add('10.15', {
    title: 'Planar Wilson loops of a class law obey an area law: W_k(β)^A, against the Hecke angle law',
    formula: 'W_k(β) = ∫₀^π χ_k(θ) e^{2β cos θ} sin²θ dθ / ((k + 1) ∫₀^π e^{2β cos θ} sin²θ dθ), χ_k(θ) = Σ_{j≤k} cos((k − 2j)θ);  ' +
      'a loop through A plaquettes has ratio W_k(β)^A, tension σ_k = −log W_k;  Hecke law μ_q(θ) = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²): ratio (1/(3q))^A at k = 2',
    controls: [{k: 'b', label: 'coupling β', min: 0.05, max: 4, step: 0.05, value: 1}, {k: 'k', label: 'spin k/2: k', options: [1, 2, 3, 4], value: 1},
      {k: 'q', label: 'Hecke law at q', options: [2, 3, 5, 7], value: 2}],
    lean: ['RH.ClassGaugeBridge.decayRatio', 'RH.ClassGaugeBridge.classWeight', 'RH.BoostRotation.su2Char', 'RH.WilsonLoops.wilson_area_law',
      'RH.WilsonLoops.ClassLaw.ratio_conv', 'RH.WilsonLoops.conjAvg', 'RH.WilsonLoops.tension', 'RH.WilsonBessel.decayRatio_eq',
      'RH.HeckeAngleLaw.plancherel', 'RH.WilsonLoops.hecke_adjoint_area_law', 'RH.WilsonLoops.hecke_fundamental_loop'],
    draw(v) {
      const b = v.b, K = v.k, q = v.q, W = [1, 2, 3, 4].map(k => decayRatio(k, b)), Wk = W[K - 1];
      const bes = besselI(K + 1, 2 * b) / besselI(1, 2 * b), two = twoPlaquette(K, b);
      const h1 = heckeRatio(q, 1), h2 = heckeRatio(q, 2);
      const P = plot(0, 10, -12, 0.5, 'area A (plaquettes)', 'log₁₀ of the loop’s ratio');
      const As = range(0, 10, 10), cols = [C1, C2, C3, CA];
      W.forEach((w, i) => P.line(As.map(A => [A, A * Math.log10(w)]), cols[i], i === K - 1 ? 3 : 1.2, i === K - 1 ? '' : '4 3'));
      W.forEach((w, i) => P.text(10, Math.max(-11.5, 10 * Math.log10(w)), 'k = ' + (i + 1), 'end', -4, -5));
      P.line(As.map(A => [A, -A * Math.log10(3 * q)]), CM, 2, '1 4').text(4, -4 * Math.log10(3 * q), 'Hecke adjoint (1/(3q))^A', 'start', 6, 14);
      As.forEach(A => P.dot(A, A * Math.log10(Wk), cols[K - 1], 3.5));
      P.dot(2, Math.log10(Math.abs(two)), 'var(--hi)', 6);
      const e1 = Math.abs(Wk - bes), e2 = Math.abs(two - Wk * Wk), e3 = Math.abs(h2 - 1 / (3 * q)), e4 = Math.abs(h1);
      const ok = e1 < 1e-9 && e2 < 1e-9 && e3 < 1e-9 && e4 < 1e-9 && Wk > 0 && Wk < 1;
      return {svg: P.svg('Area law of planar Wilson loops'), rows: [
        ['W_k(β) by quadrature', Wk.toFixed(12)], ['I_{k+1}(2β)/I₁(2β) by its series', bes.toFixed(12)],
        ['string tension σ_k = −log W_k', fmt(-Math.log(Wk), 6)],
        ['two plaquettes, composed by the conjugation average', two.toFixed(12)], ['W_k(β)²', (Wk * Wk).toFixed(12)],
        ['Hecke law at q: fundamental ratio, adjoint ratio', fmt(h1, 12) + ', ' + h2.toFixed(12)], ['1/(3q)', (1 / (3 * q)).toFixed(12)]],
        check: [ok, `W_k(β) = I_{k+1}(2β)/I₁(2β) (error ${e1.toExponential(1)}); the composed law of two plaquettes has ratio W_k² (error ${e2.toExponential(1)}); ` +
          `the Hecke law’s adjoint ratio is 1/(3q) (error ${e3.toExponential(1)}) and its fundamental ratio is 0 (${e4.toExponential(1)}); 0 < W_k < 1`]};
    },
    note: 'Each line is a planar Wilson loop of spin k/2 in the one-link SU(2) law e^{2β cos θ} sin²θ: its ratio after A plaquettes is ' +
      'W_k(β)^A, a straight line on this scale whose slope is the string tension. The large red dot is computed from scratch: the class ' +
      'law of the product of two independent links, by the conjugation average cos γ = cos α cos β − t sin α sin β, integrated over α, β and t. ' +
      'Lean proves that its ratio is W_k² and in general W_k^{n+1} (<code>ratio_conv</code>, <code>wilson_area_law</code>), that W_k is the Bessel ' +
      'ratio I_{k+1}(2β)/I₁(2β) (<code>decayRatio_eq</code>), and that the Hecke angle law of the (q + 1)-regular tree has no fundamental loops and ' +
      'adjoint loops (1/(3q))^A (<code>hecke_fundamental_loop</code>, <code>hecke_adjoint_area_law</code>). The integrals here are the trapezoid ' +
      'rule on 97 nodes and Gauss–Legendre in t; the four-dimensional area law is not what is drawn.'
  });
})();
