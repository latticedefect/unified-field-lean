(() => {
  // ---- the ζ ladder: ζ(1 − k) = −B_k/k is 1/n exactly when there is no cusp form of weight k (RH.ZetaLadder) ----
  const KMAX = 100;
  const bg = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  const fr = (n, d) => { if (d < 0n) { n = -n; d = -d; } const g = bg(n, d) || 1n; return [n / g, d / g]; };
  let BER = null;
  function bern() {                                  // Mathlib's bernoulli: Σ_{j ≤ m} C(m + 1, j) B_j = 0, B₁ = −1/2
    if (BER) return BER;
    BER = [[1n, 1n]];
    const C = [[1n]];
    for (let n = 1; n <= KMAX + 1; n++) { const r = [1n]; for (let j = 1; j < n; j++) r.push(C[n - 1][j - 1] + C[n - 1][j]); r.push(1n); C.push(r); }
    for (let m = 1; m <= KMAX; m++) {
      let s = [0n, 1n];
      for (let j = 0; j < m; j++) s = fr(s[0] * BER[j][1] + C[m + 1][j] * BER[j][0] * s[1], s[1] * BER[j][1]);
      BER.push(fr(-s[0], s[1] * BigInt(m + 1)));
    }
    return BER;
  }
  const zetaNeg = k => { const b = bern()[k]; return fr(-b[0], b[1] * BigInt(k)); };          // RH.ZetaLadder.zetaNeg
  const dimS = k => k === 2 ? 0 : (k % 12 === 2 ? Math.floor(k / 12) - 1 : Math.floor(k / 12));   // dim S_k(SL₂(ℤ)), k even
  function factor(n) {
    n = n < 0n ? -n : n; const out = [];
    for (let p = 2n; p < 100000n && p * p <= n; p += p === 2n ? 1n : 2n) { let e = 0; while (n % p === 0n) { n /= p; e++; } if (e) out.push(e > 1 ? p + '^' + e : String(p)); }
    if (n > 1n) out.push(n < 10000000000n ? String(n) : String(n).slice(0, 12) + '…(' + String(n).length + ' digits)');
    return out.length ? out.join('·') : '1';
  }

  LIVE.add('10.25', {
    title: 'The breaks of the ζ ladder: ζ(1 − k) = −B_k/k is the reciprocal of an integer exactly when there is no cusp form of weight k',
    formula: 'ζ(1 − k) = −B_k/k, Σ_{j≤m} C(m + 1, j)B_j = 0;  |numerator of ζ(1 − k)| = 1 ⟺ dim S_k(SL₂(ℤ)) = 0 ⟺ k ∈ {2, 4, 6, 8, 10, 14};  ' +
      'dim S_k = ⌊k/12⌋ − [k ≡ 2 (mod 12)];  240 = 2/ζ(−3),  196560 = (2/ζ(−11))(1 + 2¹¹ − τ(2))',
    controls: [{k: 'k', label: 'weight k', min: 2, max: KMAX, step: 2, value: 12}],
    lean: ['RH.ZetaLadder.zetaNeg', 'RH.ZetaLadder.riemannZeta_one_sub_nat', 'RH.ZetaLadder.regular_iff_no_cuspForm',
      'RH.ZetaLadder.riemannZeta_inv_int_iff_no_cuspForm', 'RH.ZetaLadder.rank_cuspForm', 'RH.ZetaLadder.bernoulli_eq_bT', 'RH.ZetaLadder.breaks_primes'],
    draw(v) {
      const k = v.k, z = zetaNeg(k), d = dimS(k);
      let ok = true; const regular = [];
      for (let j = 2; j <= KMAX; j += 2) { const zj = zetaNeg(j), unit = zj[0] === 1n || zj[0] === -1n; if (unit !== (dimS(j) === 0)) ok = false; if (unit) regular.push(j); }
      ok = ok && regular.join(',') === '2,4,6,8,10,14';
      const z4 = zetaNeg(4), z12 = zetaNeg(12), e4 = fr(2n * z4[1], z4[0]), e12 = fr(2n * z12[1], z12[0]);
      const leech = e12[0] * (1n + 2048n + 24n) / e12[1];                         // τ(2) = −24
      ok = ok && e4[0] === 240n && e4[1] === 1n && leech === 196560n && (e12[0] * 2073n) % e12[1] === 0n;
      const P = plot(0, KMAX + 2, -0.5, 80, 'weight k', 'log₁₀ |numerator of ζ(1 − k)|');
      let bars = '';
      for (let j = 2; j <= KMAX; j += 2) { const zj = zetaNeg(j), y = String(zj[0] < 0n ? -zj[0] : zj[0]).length - 1 + Math.log10(+('0.' + String(zj[0] < 0n ? -zj[0] : zj[0]).slice(0, 15)) * 10);
        const x0 = P.X(j - 0.8), x1 = P.X(j + 0.8), reg = dimS(j) === 0;
        bars += `<rect x="${x0}" y="${P.Y(Math.max(y, 0.4))}" width="${x1 - x0}" height="${P.Y(0) - P.Y(Math.max(y, 0.4))}" fill="${j === k ? CA : reg ? 'var(--hi)' : C1}" opacity="${j === k ? 0.95 : 0.55}"/>`; }
      P.raw(bars).text(16, 6, 'red: k = 2, 4, 6, 8, 10, 14, numerator ±1, no cusp form', 'start', 0, -4);
      return {svg: P.svg('Numerators of zeta at negative odd integers'), rows: [
        ['ζ(1 − k) = −B_k/k', (z[0] + '/' + z[1]).length > 90 ? String(z[0]).slice(0, 40) + '…/' + z[1] : z[0] + '/' + z[1]],
        ['numerator, factored (trial division to 10⁵)', factor(z[0])], ['dim S_k(SL₂(ℤ))', String(d)],
        ['2/ζ(1 − k) (the Eisenstein constant)', (e => e.length > 70 ? e.slice(0, 66) + '…' : e)((fr(2n * z[1], z[0])[0] + '/' + fr(2n * z[1], z[0])[1]).replace(/\/1$/, ''))],
        ['the regular weights ≤ ' + KMAX, regular.join(', ')],
        ['(2/ζ(−11))(1 + 2¹¹ − τ(2)), the Leech kissing number', String(leech)]],
        check: [ok, `for every even k ≤ ${KMAX}: |numerator of −B_k/k| = 1 exactly when ⌊k/12⌋ − [k ≡ 2 mod 12] = 0, i.e. k ∈ {2, 4, 6, 8, 10, 14}; 2/ζ(−3) = 240; (2/ζ(−11))·2073 = 196560 (B_k exact, BigInt)`]};
    },
    note: 'The bars are the sizes of the numerators of ζ(1 − k) = −B_k/k, computed exactly from the Bernoulli recursion. They are ±1 (red) at ' +
      'k = 2, 4, 6, 8, 10, 14 and nowhere else: exactly the weights with no cusp form for SL₂(ℤ). Lean proves the equivalence for every even k ≥ 2 ' +
      '(<code>regular_iff_no_cuspForm</code>, <code>riemannZeta_inv_int_iff_no_cuspForm</code>, with Mathlib’s riemannZeta), from a kernel check of ' +
      'the Bernoulli numbers to 100 and a growth bound past it. The first break is 691 at k = 12, the numerator that also divides the rank-16 gap ' +
      '(§10.17); 2/ζ(−11) times 1 + 2¹¹ − τ(2) is the 196560 minimal vectors of the Leech lattice. The dimension ⌊k/12⌋ − [k ≡ 2 (mod 12)] is ' +
      'Lean’s <code>rank_cuspForm</code>; the browser compares it with the exact Bernoulli numbers.'
  });
})();
