(() => {
  // ---- ζ of ℚ(ζ_p) is ζ times the L(χ, s), χ ≠ 1 mod p, prime by prime (RH.CyclotomicStitch) ----
  const LP = primesTo(100), NC = 300;
  const md = (a, m) => ((a % m) + m) % m;
  const ord = (l, p) => { let x = l % p, k = 1; while (x !== 1) { x = x * l % p; k++; } return k; };
  const primRoot = p => { for (let g = 2; g < p; g++) if (ord(g, p) === p - 1) return g; return 1; };
  function chars(p) {                                // χ_j(gᵏ) = e^{2πi jk/(p − 1)}, j = 0..p − 2, and χ_j(n) = 0 for p ∣ n
    const g = primRoot(p), log = Array(p).fill(-1); let x = 1; for (let k = 0; k < p - 1; k++) { log[x] = k; x = x * g % p; }
    return Array.from({length: p - 1}, (_, j) => n => { const r = md(n, p); if (r === 0) return [0, 0]; const t = 2 * Math.PI * j * log[r] / (p - 1); return [Math.cos(t), Math.sin(t)]; });
  }
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const binom = (n, k) => { let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); };
  function idealCount(p, n) {                        // ideals of ℚ(ζ_p) of norm n, from the splitting of each prime
    let r = 1;
    for (const l of primesTo(n)) { let e = 0; while (n % l === 0) { n /= l; e++; } if (!e) continue;
      if (l === p) continue;                         // one prime over p, of norm p: one ideal of norm p^e
      const f = ord(l, p), g = (p - 1) / f; r *= e % f ? 0 : binom(e / f + g - 1, g - 1); }
    return r;
  }

  LIVE.add('10.24', {
    title: 'The Dedekind zeta of ℚ(ζ_p) is ζ times the L(χ, s), χ ≠ 1 mod p: at each prime ℓ the characters are the f-th roots of unity, g times',
    formula: 'ℓ ≠ p prime, f = order of ℓ mod p, g = (p − 1)/f:  (1 − ℓ^{−fs})^{−g} = ∏_{χ mod p} (1 − χ(ℓ)ℓ^{−s})^{−1};  at ℓ = p: (1 − p^{−s})^{−1};  ' +
      'so ζ_{ℚ(ζ_p)}(s) = ζ(s) ∏_{χ ≠ 1} L(χ, s), and #{ideals of norm n} = (1 ∗ χ₁ ∗ ⋯ ∗ χ_{p−2})(n)',
    controls: [{k: 'i', label: 'the i-th prime ℓ', min: 1, max: LP.length, step: 1, value: 3}, {k: 's', label: 's', min: 1.2, max: 4, step: 0.05, value: 2},
      {k: 'p', label: 'p', options: [3, 5, 7, 11, 13], value: 7}],
    lean: ['RH.CyclotomicStitch.FE.dedekindZeta_eq', 'RH.CyclotomicStitch.FE.prod_LFunction_eq', 'RH.CyclotomicStitch.FE.card_pPlaces',
      'RH.CyclotomicStitch.Artin.artinEulerFactor_galRep', 'RH.CyclotomicStitch.Artin.galRep', 'RH.CyclotomicStitch.FE.completedDedekind_one_sub'],
    draw(v) {
      const p = v.p, s = v.s, l = LP[v.i - 1], X = chars(p);
      // every prime ℓ ≤ 100: the product of 1 − χ(ℓ)T over the characters, coefficient by coefficient, against (1 − T^f)^g (or 1 − T at ℓ = p)
      let polyErr = 0;
      for (const q of LP) {
        let c = [[1, 0]];
        for (const x of X) { const a = x(q), nc = c.map(z => z.slice()).concat([[0, 0]]); for (let k = 0; k < c.length; k++) { const t = cm(a, c[k]); nc[k + 1][0] -= t[0]; nc[k + 1][1] -= t[1]; } c = nc; }
        const want = Array(p).fill(0);
        if (q === p) { want[0] = 1; } else { const f = ord(q, p), g = (p - 1) / f; for (let j = 0; j <= g; j++) want[j * f] = (j % 2 ? -1 : 1) * binom(g, j); }
        c.forEach((z, k) => { polyErr = Math.max(polyErr, Math.abs(z[0] - (want[k] || 0)), Math.abs(z[1])); });
      }
      // ideal counts against the Dirichlet convolution of the characters
      let conv = Array.from({length: NC + 1}, (_, n) => [n === 1 ? 1 : 0, 0]);
      X.forEach((x0, j) => { const x = j === 0 ? (() => [1, 0]) : x0, nx = Array.from({length: NC + 1}, () => [0, 0]);   // ζ's coefficients are 1, also at p
        for (let a = 1; a <= NC; a++) if (conv[a][0] || conv[a][1]) for (let b = 1; a * b <= NC; b++) { const t = cm(conv[a], x(b)); nx[a * b][0] += t[0]; nx[a * b][1] += t[1]; }
        conv = nx; });
      let convErr = 0; const ideals = [];
      for (let n = 1; n <= NC; n++) { const c = idealCount(p, n); ideals.push(c); convErr = Math.max(convErr, Math.abs(conv[n][0] - c), Math.abs(conv[n][1])); }
      const f = l === p ? 1 : ord(l, p), g = l === p ? 1 : (p - 1) / f, T = l ** -s;
      const lhs = l === p ? 1 / (1 - T) : (1 - T ** f) ** -g;
      let cre = [1, 0]; X.forEach((x, j) => { const a = l === p ? (j === 0 ? [1, 0] : [0, 0]) : x(l), d = [1 - a[0] * T, -a[1] * T], nn = d[0] * d[0] + d[1] * d[1]; cre = cm(cre, [d[0] / nn, -d[1] / nn]); });
      const eLoc = Math.abs(cre[0] - lhs) / lhs + Math.abs(cre[1]);
      // the picture: the values χ(ℓ) on the unit circle
      const P = plot(-2, 2, -1.25, 1.25, '', '', {h: 410});
      P.line(range(0, 2 * Math.PI, 300).map(t => [Math.cos(t), Math.sin(t)]), 'var(--grid)', 1.2);
      for (let k = 0; k < f; k++) P.line([[0, 0], [Math.cos(2 * Math.PI * k / f), Math.sin(2 * Math.PI * k / f)]], CM, 1, '3 3');
      const seen = {};
      X.forEach((x, j) => { const a = l === p ? [0, 0] : x(l), key = Math.round(Math.atan2(a[1], a[0]) * 1e6); seen[key] = (seen[key] || 0) + 1;
        const r = 1 + 0.07 * (seen[key] - 1); P.dot(a[0] * r, a[1] * r, j === 0 ? 'var(--hi)' : C1, 5); });
      if (l === p) P.dot(0, 0, C1, 6).text(0, 0, 'every χ(p) = 0: ramified', 'start', 8, -6);
      return {svg: P.svg('Character values at a prime'), rows: [
        ['ℓ, p', l + ', ' + p], [l === p ? 'ℓ = p' : 'order f of ℓ mod p, number g of primes over ℓ', l === p ? 'totally ramified, one prime of norm p' : f + ', ' + g],
        ['local factor of ζ_K: (1 − ℓ^{−fs})^{−g}', fmt(lhs, 12)], ['∏_χ (1 − χ(ℓ)ℓ^{−s})^{−1} (χ₀(p) read as 1 for ζ)', fmt(cre[0], 12)],
        ['ideals of norm n = 1..20', ideals.slice(0, 20).join(' ')]],
        check: [polyErr < 1e-9 && convErr < 1e-6 && eLoc < 1e-12, `for every prime ℓ ≤ 100, ∏_χ (1 − χ(ℓ)T) = (1 − T^f)^g coefficientwise (error ${polyErr.toExponential(1)}); ` +
          `ideal counts from the splitting = (1 ∗ χ₁ ∗ ⋯ ∗ χ_{p−2})(n) for n ≤ ${NC} (error ${convErr.toExponential(1)}); the local factor at ℓ, s agrees (${eLoc.toExponential(1)})`]};
    },
    note: 'The dots are the values χ(ℓ) of the p − 1 Dirichlet characters mod p at a prime ℓ (red: the trivial one); they are the f-th roots of ' +
      'unity, each g times, f the order of ℓ mod p: ℓ splits in ℚ(ζ_p) into g primes of norm ℓ^f. That is the identity (1 − ℓ^{−fs})^{−g} = ' +
      '∏_χ (1 − χ(ℓ)ℓ^{−s})^{−1} at every prime, and Lean’s <code>dedekindZeta_eq</code>: ζ_{ℚ(ζ_p)} = ζ · ∏_{χ≠1} L(χ, s) for Re s > 1, with the one ' +
      'place over p (<code>card_pPlaces</code>). On it rests Hecke’s functional equation for ℚ(ζ_p) (<code>completedDedekind_one_sub</code>), and ' +
      'OpenAI’s Artin factors at ℚ(ζ_N)/ℚ are 1 − χ(p)p^{−s} (<code>artinEulerFactor_galRep</code>). The browser counts ideals from the splitting ' +
      'law (cited, not taken from Lean) and checks it against the characters.'
  });
})();
