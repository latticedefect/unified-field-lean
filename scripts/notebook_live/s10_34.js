(() => {
  // 10.34 The Dedekind line: ‖ζ_K(1 + x)³ ζ_K(1 + x + iy)⁴ ζ_K(1 + x + 2iy)‖ ≥ 1 for x > 0 (RH.DedekindLine.norm_dedekindZeta_product_ge_one).
  // ζ_ℚ = ζ (RH.OpenAIERH.dedekindZeta_rat), ζ_{ℚ(i)} = ζ·L(χ₄) (RH.ShtukaRH.dedekindZeta_eq_gaussLFun),
  // ζ_{ℚ(√5)} = ζ·L(χ₅) (RH.GoldenResidue.dedekindZeta_eq). Here ζ and L(χ, s) = q^{−s} Σ_a χ(a) ζ(s, a/q) are computed from the
  // Hurwitz zeta function by Euler–Maclaurin summation, not from an Euler product.
  const B2 = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510];
  const F2 = [2, 24, 720, 40320, 3628800, 479001600, 87178291200, 20922789888000];
  const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const cpow = (x, s) => { const L = Math.log(x), m = Math.exp(-s[0] * L); return [m * Math.cos(s[1] * L), -m * Math.sin(s[1] * L)]; };   // x^{−s}
  function hurwitz(s, a) {
    const N = 40; let z = [0, 0];
    for (let n = 0; n < N; n++) { const t = cpow(n + a, s); z[0] += t[0]; z[1] += t[1]; }
    const X = N + a, tN = cpow(X, s);
    const t1 = cdiv(cmul(tN, [X, 0]), [s[0] - 1, s[1]]); z[0] += t1[0] + tN[0] / 2; z[1] += t1[1] + tN[1] / 2;
    let rise = s.slice(), pw = [tN[0] / X, tN[1] / X];                 // (s)_{2k−1} and X^{−s−2k+1}
    for (let k = 1; k <= 8; k++) {
      const term = cmul(rise, pw); z[0] += B2[k - 1] / F2[k - 1] * term[0]; z[1] += B2[k - 1] / F2[k - 1] * term[1];
      rise = cmul(cmul(rise, [s[0] + 2 * k - 1, s[1]]), [s[0] + 2 * k, s[1]]); pw = [pw[0] / (X * X), pw[1] / (X * X)];
    }
    return z;
  }
  const chi4 = n => n % 2 === 0 ? 0 : n % 4 === 1 ? 1 : -1;
  const chi5 = n => [0, 1, -1, -1, 1][n % 5];
  const Lfun = (chi, q, s) => { let z = [0, 0]; for (let a = 1; a <= q; a++) { const c = chi(a); if (c) { const h = hurwitz(s, a / q); z[0] += c * h[0]; z[1] += c * h[1]; } } return cmul(z, cpow(q, s)); };
  const FIELDS = {
    'ℚ': s => hurwitz(s, 1),
    'ℚ(i)': s => cmul(hurwitz(s, 1), Lfun(chi4, 4, s)),
    'ℚ(√5)': s => cmul(hurwitz(s, 1), Lfun(chi5, 5, s))};
  const cabs = z => Math.hypot(z[0], z[1]);
  const prod341 = (Z, x, y) => cabs(Z([1 + x, 0])) ** 3 * cabs(Z([1 + x, y])) ** 4 * cabs(Z([1 + x, 2 * y]));

  LIVE.add('10.34', {
    title: 'The 3-4-1 product of the Dedekind zeta function stays at least 1 to the right of Re s = 1',
    formula: 'F(x, y) = |ζ_K(1 + x)|³ · |ζ_K(1 + x + iy)|⁴ · |ζ_K(1 + x + 2iy)|, x > 0;  ζ_ℚ = ζ, ζ_{ℚ(i)} = ζ·L(χ₄), ζ_{ℚ(√5)} = ζ·L(χ₅);  ' +
      'ζ(s, a) = Σ_{n<40} (n + a)^{−s} + Euler–Maclaurin tail (8 Bernoulli terms), L(χ, s) = q^{−s} Σ_{a≤q} χ(a) ζ(s, a/q)',
    controls: [{k: 'K', label: 'field K', options: Object.keys(FIELDS), value: 'ℚ(i)'},
      {k: 'x', label: 'x = Re s − 1', min: 0.01, max: 1, step: 0.01, value: 0.05}, {k: 'y', label: 'y', min: 0, max: 30, step: 0.1, value: 6}],
    lean: ['RH.DedekindLine.norm_dedekindZeta_product_ge_one', 'RH.DedekindLine.ne_zero_of_one_le_re', 'RH.OpenAIERH.dedekindZeta_rat',
      'RH.ShtukaRH.dedekindZeta_eq_gaussLFun', 'RH.GoldenResidue.dedekindZeta_eq'],
    draw(v) {
      const Z = FIELDS[v.K], x = v.x, ys = range(0, 30, 300), F = ys.map(y => prod341(Z, x, y)), Fy = prod341(Z, x, v.y);
      const mn = Math.min(...F, Fy);
      let ok = mn >= 1 - 1e-9;
      // ℚ(i): the ideals of norm n are the Gaussian integers of norm n up to the four units, Σ_{d | n} χ₄(d)
      let coeffNote = '';
      if (v.K === 'ℚ(i)') {
        const r2 = new Array(201).fill(0); for (let a = -15; a <= 15; a++) for (let b = -15; b <= 15; b++) { const n = a * a + b * b; if (n >= 1 && n <= 200) r2[n]++; }
        for (let n = 1; n <= 200; n++) { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += chi4(d); if (r2[n] !== 4 * s) ok = false; }
        coeffNote = '; and the coefficients of ζ·L(χ₄), Σ_{d|n} χ₄(d), are the Gaussian integers of norm n over the four units for n ≤ 200';
      }
      const lg = F.map(f => Math.log10(f)), top = Math.max(...lg) * 1.05 + 0.1;
      const P = plot(0, 30, -0.3, top, 'y', 'log₁₀ F(x, y)');
      P.line([[0, 0], [30, 0]], C3, 1.5).text(30, 0, 'F = 1', 'end', -4, -6).line(ys.map((y, i) => [y, lg[i]]), CA, 2).dot(v.y, Math.log10(Fy), C2, 6);
      const z1 = Z([1 + x, v.y]);
      const rows = [['|ζ_K(1 + x)|', fmt(cabs(Z([1 + x, 0])), 6)], ['ζ_K(1 + x + iy)', fmt(z1[0], 6) + (z1[1] < 0 ? ' − ' : ' + ') + fmt(Math.abs(z1[1]), 6) + 'i'],
        ['F(x, y)', fmt(Fy, 6)], ['least F on 0 ≤ y ≤ 30', fmt(mn, 6)]];
      return {svg: P.svg('The 3-4-1 product along a vertical line'), rows,
        check: [ok, `norm_dedekindZeta_product_ge_one for K = ${v.K} at x = ${fmt(x, 2)}: F(x, y) ≥ 1 at all 301 points 0 ≤ y ≤ 30 and at y = ${fmt(v.y, 1)}, the least value being ${fmt(mn, 6)}${coeffNote}`]};
    },
    note: 'The curve is the logarithm of the 3-4-1 product along the vertical line Re s = 1 + x, for the Dedekind zeta function of ℚ, of the Gaussian field or of the golden field. The browser computes ζ and the L-functions by Euler–Maclaurin summation of Hurwitz zeta functions, so the inequality is tested, not built in. ' +
      'The product dips towards 1 where ζ_K(1 + x + iy) is small but never goes below it. Lean proves the inequality for every number field (RH.DedekindLine.norm_dedekindZeta_product_ge_one); letting x → 0 gives ζ_K(1 + iy) ≠ 0 (ne_zero_of_one_le_re), the line Re s = 1 of the prime number theorem for K.'
  });
})();
