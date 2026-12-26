(() => {
  // 𝔽_{2ⁿ} as bit vectors modulo a primitive polynomial; any field of order 2ⁿ gives the same values of K
  const POLY = {3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0b100011101};
  const FIELDS = {};
  function field(n) {
    if (FIELDS[n]) return FIELDS[n];
    const q = 1 << n, exp = new Int32Array(2 * q), log = new Int32Array(q);
    let x = 1;
    for (let i = 0; i < q - 1; i++) { exp[i] = x; log[x] = i; x <<= 1; if (x & q) x ^= POLY[n]; }
    for (let i = q - 1; i < 2 * q; i++) exp[i] = exp[i - (q - 1)];
    const mul = (a, b) => (a && b ? exp[log[a] + log[b]] : 0), inv = a => (a ? exp[(q - 1 - log[a]) % (q - 1)] : 0);
    const tr = c => { let s = 0, y = c; for (let i = 0; i < n; i++) { s ^= y; y = mul(y, y); } return s; };   // x + x² + ⋯ + x^{2^{n−1}}, in {0, 1}
    const chi = c => (tr(c) === 0 ? 1 : -1);
    const K = new Int32Array(q);
    for (let a = 0; a < q; a++) { let s = 0; for (let y = 0; y < q; y++) s += chi(inv(y) ^ mul(a, y)); K[a] = s; }
    return (FIELDS[n] = {q, mul, inv, tr, chi, K});
  }

  LIVE.add('10.10', {
    title: 'The twist that makes Golay counts points: #E_a(𝔽_q) = q + K(a), and K obeys Hasse',
    formula: 'K(a) = Σ_{x ∈ 𝔽_q} χ(x⁻¹ + a·x), χ(c) = (−1)^{Tr c}, Tr c = c + c² + ⋯ + c^{2ⁿ⁻¹}, 0⁻¹ = 0;  ' +
      '#E_a = #{(x, y) : y² + xy = x³ + a} + 1;  W(u, v) = Σ_x χ(u·x⁻¹ + v·x);  trace 1 − K(a) against ±2√q',
    controls: [{k: 'n', label: 'field 𝔽_{2ⁿ}, n', options: [3, 4, 5, 6, 7, 8], value: 5},
      {k: 'i', label: 'a (index)', min: 1, max: 255, step: 1, value: 7}],
    lean: ['RH.TwistLadder.chi', 'RH.TwistLadder.kloosterman', 'RH.TwistLadder.walsh', 'RH.TwistLadder.curveAffine', 'RH.TwistLadder.curve_count',
      'RH.TwistLadder.walsh_eq_kloosterman', 'RH.TwistLadder.kloosterman_sq', 'RH.TwistLadder.weil_3_to_8',
      'RH.TwistHasse.traceOfFrobenius_eq', 'RH.TwistHasse.kloosterman_hasse_all'],
    draw(v) {
      const n = +v.n, F = field(n), q = F.q, a = 1 + ((v.i - 1) % (q - 1));
      // the curve, counted point by point
      let aff = 0;
      for (let x = 0; x < q; x++) { const rhs = F.mul(F.mul(x, x), x) ^ a; for (let y = 0; y < q; y++) if ((F.mul(y, y) ^ F.mul(x, y)) === rhs) aff++; }
      const okCount = aff + 1 === q + F.K[a];
      // Walsh at every u ≠ 0 with uv = a
      let okWalsh = true;
      for (let u = 1; u < q; u++) { const vv = F.mul(a, F.inv(u)); let s = 0; for (let x = 0; x < q; x++) s += F.chi(F.mul(u, F.inv(x)) ^ F.mul(vv, x)); if (s !== F.K[a]) { okWalsh = false; break; } }
      let okHasse = true, okSq = true;
      for (let b = 0; b < q; b++) { if ((F.K[b] - 1) ** 2 > 4 * q) okHasse = false; if (F.K[F.mul(b, b)] !== F.K[b]) okSq = false; }
      const h = 2 * Math.sqrt(q), P = plot(-1, q, -h * 1.25, h * 1.25, 'a ∈ 𝔽_q (as a bit vector)', 'Frobenius trace 1 − K(a) of y² + xy = x³ + a, and the Hasse band ±2√q');
      P.raw(`<rect x="${P.X(-1)}" y="${P.Y(h)}" width="${P.X(q) - P.X(-1)}" height="${P.Y(-h) - P.Y(h)}" fill="${C1}" opacity="0.08"/>`);
      P.line([[-1, h], [q, h]], C1, 1, '5 4').line([[-1, -h], [q, -h]], C1, 1, '5 4').line([[-1, 0], [q, 0]], CM, 0.8);
      let g = ''; for (let b = 1; b < q; b++) g += `<circle cx="${P.X(b)}" cy="${P.Y(1 - F.K[b])}" r="${q > 64 ? 1.8 : 3}" fill="${CA}" opacity="0.7"/>`;
      P.raw(g).dot(a, 1 - F.K[a], C2, 6);
      const bits = a.toString(2).padStart(n, '0');
      return {svg: P.svg('Kloosterman sums and point counts'), rows: [
        ['q', q], ['a (bits, x⁰ last)', bits], ['K(a)', String(F.K[a]).replace('-', '−')], ['affine points + ∞', aff + ' + 1 = ' + (aff + 1)],
        ['q + K(a)', q + F.K[a]], ['trace 1 − K(a), bound 2√q', String(1 - F.K[a]).replace('-', '−') + ', ' + fmt(h, 3)]],
        check: [okCount && okWalsh && okHasse && okSq, `curve_count: y² + xy = x³ + a has ${aff + 1} points over 𝔽_${q}, = q + K(a) = ${q + F.K[a]}; ` +
          `walsh_eq_kloosterman: W(u, a/u) = K(a) for all ${q - 1} u ≠ 0; kloosterman_hasse_all (and weil_3_to_8 for n ≤ 8): (K(b) − 1)² ≤ 4q for every b; kloosterman_sq: K(b²) = K(b) for every b`]};
    },
    note: 'Golay\'s code is three copies of the rung-3 code glued by field inversion x ↦ x⁻¹ of 𝔽₈; the Walsh coefficients of inversion are the ' +
      'Kloosterman sums K, in every field of characteristic 2. Each dot is the Frobenius trace 1 − K(a) of the curve y² + xy = x³ + a; every ' +
      'one lies inside Hasse\'s band. The sums, the point counts and the Walsh coefficients are computed here independently. Lean proves ' +
      '#E_a = q + K(a) in every such field (RH.TwistLadder.curve_count) and W(u, v) = K(uv); the band at n = 3, …, 8 by kernel computation ' +
      '(weil_3_to_8), and at every n from the tree\'s Hasse theorem for elliptic curves, with 1 − K(a) the trace of Frobenius ' +
      '(RH.TwistHasse.traceOfFrobenius_eq, kloosterman_hasse_all).'
  });
})();
