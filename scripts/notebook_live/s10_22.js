(() => {
  // ---- E₈ counted by the colours of A₂: Θ₀⁴ + 8Θ₀Θ₁³ (RH.TwinObjects, HexColour.lean) ----
  const NMAX = 60;
  const quad = ([a, b]) => a * a + a * b + b * b;                                    // RH.ColourGlue.quad
  const colour = ([a, b]) => (((a - b) % 3) + 3) % 3;                                // RH.TwinObjects.colour
  let T = null;
  function tables() {
    if (T) return T;
    const Th = [Array(NMAX + 1).fill(0), Array(NMAX + 1).fill(0), Array(NMAX + 1).fill(0)];
    for (let a = -10; a <= 10; a++) for (let b = -10; b <= 10; b++) { const n = quad([a, b]); if (n <= NMAX) Th[colour([a, b])][n]++; }
    const mul = (x, y) => { const z = Array(NMAX + 1).fill(0); for (let i = 0; i <= NMAX; i++) if (x[i]) for (let j = 0; i + j <= NMAX; j++) z[i + j] += x[i] * y[j]; return z; };
    const t0 = Th[0], t1 = Th[1], A = mul(mul(t0, t0), mul(t0, t0)), Bp = mul(t0, mul(t1, mul(t1, t1)));
    const S = A.map((x, i) => x + 8 * Bp[i]);
    T = {Th, A, Bp, S};
    return T;
  }
  const sigma3 = n => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += d ** 3; return s; };
  const chi3 = d => d % 3 === 0 ? 0 : (d % 3 === 1 ? 1 : -1);
  const chiSum = n => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += chi3(d); return s; };

  LIVE.add('10.22', {
    title: 'E₈ counted by colour: the theta series of E₈ is Θ₀⁴ + 8Θ₀Θ₁³ in the colour shells of the hexagonal lattice',
    formula: 'quad(a, b) = a² + ab + b², colour = a − b (mod 3);  Θ_c = Σ_n #{quad = n, colour = c} qⁿ;  ' +
      'Θ₀⁴ + 8Θ₀Θ₁³ = Σ_m 240σ₃(m) q^{3m} (no other terms);  coeff_n Θ₀ = 6Σ_{d∣n}χ₋₃(d) for 3 ∣ n, coeff_n Θ₁ = 3Σ_{d∣n}χ₋₃(d) for n ≡ 1 (mod 3)',
    controls: [{k: 'n', label: 'hexagonal norm n', min: 1, max: 30, step: 1, value: 7}],
    lean: ['RH.TwinObjects.e8_colour_series', 'RH.TwinObjects.sigma_three_colour', 'RH.TwinObjects.Th_coeff', 'RH.TwinObjects.Th',
      'RH.TwinObjects.colour', 'RH.TwinObjects.shell', 'RH.TwinObjects.quad_mod_three', 'RH.TwinObjects.shell_quark', 'RH.ColourGlue.quad'],
    draw(v) {
      const {Th, A, Bp, S} = tables(), n = v.n;
      let ok = S[0] === 1, okTh = true;
      for (let k = 1; k <= NMAX; k++) {
        if (S[k] !== (k % 3 === 0 ? 240 * sigma3(k / 3) : 0)) ok = false;
        if (Th[0][k] !== (k % 3 === 0 ? 6 * chiSum(k) : 0) || Th[1][k] !== (k % 3 === 1 ? 3 * chiSum(k) : 0) || Th[2][k] !== Th[1][k]) okTh = false;
      }
      // the picture: the hexagonal lattice, coloured, with the shell quad = n
      const R = Math.sqrt(n) + 0.7, P = plot(-1.634 * R, 1.634 * R, -R, R, '', '', {h: 400}), col = ['var(--muted)', 'var(--hi)', 'var(--photon)'];
      let pts = '';
      for (let a = -12; a <= 12; a++) for (let b = -12; b <= 12; b++) {
        const z = [a, b], X = a + b / 2, Y = b * Math.sqrt(3) / 2, on = quad(z) === n;
        if (Math.abs(X) > 1.634 * R || Math.abs(Y) > R) continue;
        pts += `<circle cx="${P.X(X)}" cy="${P.Y(Y)}" r="${on ? 6 : 2.4}" fill="${col[colour(z)]}" opacity="${on ? 1 : 0.35}"/>`;
      }
      P.raw(pts).line(range(0, 2 * Math.PI, 200).map(t => [Math.sqrt(n) * Math.cos(t), Math.sqrt(n) * Math.sin(t)]), CM, 1, '3 4');
      const kind = n % 3 === 0 ? 'no colour (every point colour 0)' : n % 3 === 1 ? 'half quark (colour 1), half antiquark (colour 2)' : 'empty: quad ≡ colour² (mod 3) is never 2';
      return {svg: P.svg('Colour shells of the hexagonal lattice'), rows: [
        ['shell quad = n: colours 0, 1, 2', `${Th[0][n]}, ${Th[1][n]}, ${Th[2][n]}`], ['which shell', kind],
        ['coefficient of qⁿ in Θ₀⁴ + 8Θ₀Θ₁³', `${A[n]} + 8·${Bp[n]} = ${S[n]}`],
        ['E₈ vectors of norm 2n/3 (240σ₃(n/3))', n % 3 === 0 ? String(240 * sigma3(n / 3)) : '— (3 ∤ n)'],
        ['first E₈ shells from the colour series, q³, q⁶, q⁹, q¹²', [3, 6, 9, 12].map(k => S[k]).join(', ')]],
        check: [ok && okTh, `for every n ≤ ${NMAX}: the coefficient of qⁿ in Θ₀⁴ + 8Θ₀Θ₁³ is 240σ₃(n/3) when 3 ∣ n and 0 otherwise; ` +
          `#colour 0 = 6Σχ₋₃(d) at 3 ∣ n, #colour 1 = #colour 2 = 3Σχ₋₃(d) at n ≡ 1 (mod 3), zero otherwise (counted points against divisor sums)`]};
    },
    note: 'The hexagonal lattice a² + ab + b² is coloured by a − b mod 3, the colour of an SU(3) weight; the big dots are the shell of norm n. ' +
      'Norm and colour are tied, quad ≡ colour² (mod 3) (<code>quad_mod_three</code>): a shell with 3 ∣ n has no colour, one with n ≡ 1 is half quark and half ' +
      'antiquark (<code>shell_quark</code>), one with n ≡ 2 is empty. Gluing four copies of A₂ by the nine words of the tetracode gives E₈, and Lean ' +
      'proves the count on every shell: Θ₀⁴ + 8Θ₀Θ₁³ is E₈’s theta series in q³ (<code>e8_colour_series</code>, <code>sigma_three_colour</code>). ' +
      'The browser counts the colour shells by enumeration, multiplies the series and compares with 240σ₃ through n = 60.'
  });
})();
