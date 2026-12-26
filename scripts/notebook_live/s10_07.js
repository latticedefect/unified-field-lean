(() => {
  const N = 120, bs = x => String(x).replace('-', '−');
  let D = null;
  function data() {
    if (D) return D;
    const sig = k => { const s = Array(N + 1).fill(0n); for (let d = 1; d <= N; d++) { const p = BigInt(d) ** BigInt(k); for (let m = d; m <= N; m += d) s[m] += p; } return s; };
    const s3 = sig(3), s5 = sig(5), s11 = sig(11);
    const E4 = s3.map((x, n) => (n === 0 ? 1n : 240n * x)), E6 = s5.map((x, n) => (n === 0 ? 1n : -504n * x));
    const mulS = (a, b) => { const c = Array(N + 1).fill(0n); for (let i = 0; i <= N; i++) if (a[i]) for (let j = 0; i + j <= N; j++) c[i + j] += a[i] * b[j]; return c; };
    const E43 = mulS(mulS(E4, E4), E4), E62 = mulS(E6, E6), diff = E43.map((x, n) => x - E62[n]);
    // q ∏ (1 − qᵏ)²⁴, a separate computation of τ
    let c = Array(N + 1).fill(0n); c[0] = 1n;
    for (let k = 1; k <= N; k++) for (let r = 0; r < 24; r++) for (let m = N; m >= k; m--) c[m] -= c[m - k];
    const tauP = [0n].concat(c.slice(0, N));
    return (D = {s11, diff, tauP});
  }
  const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };

  LIVE.add('10.7', {
    title: "Ramanujan's congruence at every n: τ(n) ≡ σ₁₁(n) (mod 691)",
    formula: 'τ(n) = [qⁿ](E₄³ − E₆²)/1728 with E₄ = 1 + 240Σσ₃(n)qⁿ, E₆ = 1 − 504Σσ₅(n)qⁿ;  σ₁₁(n) = Σ_{d | n} d¹¹;  ' +
      'σ₁₁(m) − τ(m) mod 691 for every m ≤ n',
    controls: [{k: 'n', label: 'n', min: 1, max: N, step: 1, value: 24}],
    lean: ['RH.RamanujanBlock.e4Z', 'RH.RamanujanBlock.e6Z', 'RH.RamanujanBlock.tauZ', 'RH.RamanujanBlock.tau_eq_tauZ', 'RH.RamanujanBlock.ramanujan_691'],
    draw(v) {
      const {s11, diff, tauP} = data(), n = v.n;
      let ok1728 = true, okProd = true, ok691 = true;
      const pts = [];
      for (let m = 1; m <= n; m++) {
        if (diff[m] % 1728n !== 0n) ok1728 = false;
        const t = diff[m] / 1728n;
        if (t !== tauP[m]) okProd = false;
        if ((s11[m] - t) % 691n !== 0n) ok691 = false;
        const rt = Number(((t % 691n) + 691n) % 691n), rs = Number(s11[m] % 691n);
        pts.push([m, rt, rs]);
      }
      const t = diff[n] / 1728n;
      const P = plot(0, N + 1, -20, 711, 'm', 'τ(m) mod 691 (rings) and σ₁₁(m) mod 691 (dots), m ≤ n');
      let g = '';
      for (const [m, rt, rs] of pts) g += `<circle cx="${P.X(m)}" cy="${P.Y(rt)}" r="5" fill="none" stroke="${C1}" stroke-width="1.5"/><circle cx="${P.X(m)}" cy="${P.Y(rs)}" r="2" fill="${m === n ? C2 : CA}"/>`;
      P.raw(g).line([[n, -20], [n, 711]], C2, 1, '4 4');
      const rows = [['τ(n)', bs(t)], ['σ₁₁(n)', bs(s11[n])], ['(σ₁₁(n) − τ(n))/691', bs((s11[n] - t) / 691n)], ['τ(n) mod 691 = σ₁₁(n) mod 691', String(((t % 691n) + 691n) % 691n)]];
      if (isPrime(n)) rows.push(['n prime: (1 + n¹¹ − τ(n))/691', bs((1n + BigInt(n) ** 11n - t) / 691n)]);
      return {svg: P.svg('691 congruence'), rows,
        check: [ok1728 && okProd && ok691, `for every m ≤ ${n}: 1728 divides the coefficient of E₄³ − E₆² (tauZ is an integer), the quotient equals the coefficient of q∏(1 − qᵏ)²⁴, ` +
          `and 691 divides σ₁₁(m) − τ(m) (ramanujan_691)`]};
    },
    note: 'Each ring is τ(m) reduced mod 691, each dot σ₁₁(m) reduced mod 691; they coincide at every m. Computed in the browser with exact ' +
      'integers, τ two ways (from E₄³ − E₆² over 1728, the definition RH.RamanujanBlock.tauZ, and from the product q∏(1 − qᵏ)²⁴, a ' +
      'computed cross-check only). Lean proves the congruence at every n ≠ 0 from E₁₂ − E₆² = (762048/691)Δ (RH.RamanujanBlock.ramanujan_691); ' +
      'section 10.7 lists it among the results §1 left out.'
  });
})();
