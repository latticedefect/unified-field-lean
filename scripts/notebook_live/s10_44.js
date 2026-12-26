(() => {
  // 10.44 LadderRing: Δ = (E₄³ − E₆²)/1728 on q-expansions, with E₄ = 1 + 240 Σ σ₃(n) qⁿ, E₆ = 1 − 504 Σ σ₅(n) qⁿ
  // (RH.LadderRing.e4c, e6c, cube4, sq6, tauc; RH.LadderRing.qExpansion_discriminant_coeff), against Mathlib's Δ = η²⁴ = q ∏ (1 − qⁿ)²⁴,
  // and the Leech shells E₄³ − 720Δ (RH.LadderRing.leechc).
  const NMAX = 80;
  const sig = (k, n) => { let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d) ** BigInt(k); return s; };
  const e4c = Array.from({length: NMAX + 1}, (_, n) => n === 0 ? 1n : 240n * sig(3, n));
  const e6c = Array.from({length: NMAX + 1}, (_, n) => n === 0 ? 1n : -504n * sig(5, n));
  const cauchy = (a, b) => Array.from({length: NMAX + 1}, (_, n) => { let s = 0n; for (let i = 0; i <= n; i++) s += a[i] * b[n - i]; return s; });
  const cube4 = cauchy(cauchy(e4c, e4c), e4c), sq6 = cauchy(e6c, e6c);
  const eta24 = (() => { const s = new Array(NMAX + 1).fill(0n); s[0] = 1n;
    for (let n = 1; n <= NMAX; n++) for (let r = 0; r < 24; r++) for (let i = NMAX; i >= n; i--) s[i] -= s[i - n];
    return [0n, ...s.slice(0, NMAX)]; })();                       // coefficients of q ∏ (1 − qⁿ)²⁴
  const tauc = n => (cube4[n] - sq6[n]) / 1728n, leechc = n => cube4[n] - 720n * tauc(n);
  const dcount = n => { let c = 0; for (let d = 1; d <= n; d++) if (n % d === 0) c++; return c; };
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  LIVE.add('10.44', {
    title: 'Ramanujan’s Δ from E₄ and E₆ alone, against the product q∏(1 − qⁿ)²⁴',
    formula: 'τ(n) = ((E₄³)ₙ − (E₆²)ₙ)/1728 with (E₄)ₙ = 240σ₃(n), (E₆)ₙ = −504σ₅(n), Cauchy products in ℤ;  test 1728 ∣ (E₄³ − E₆²)ₙ and τ(n) = [qⁿ] q∏(1 − qᵏ)²⁴ for n ≤ N;  drawn: τ(n)/n^{11/2}',
    controls: [{k: 'N', label: 'N', min: 2, max: NMAX, step: 1, value: 30}],
    lean: ['RH.LadderRing.qExpansion_discriminant_coeff', 'RH.LadderRing.tauc', 'RH.LadderRing.cube4', 'RH.LadderRing.sq6', 'RH.LadderRing.e4c', 'RH.LadderRing.e6c', 'RH.LadderRing.leechc', 'RH.LadderRing.tau_values'],
    draw(v) {
      const N = v.N;
      let ok = true, first = '';
      for (let n = 0; n <= N; n++) {
        const d = cube4[n] - sq6[n];
        if (d % 1728n !== 0n || tauc(n) !== eta24[n] || leechc(n) < 0n) { ok = false; first = first || ` (n = ${n})`; }
      }
      ok = ok && leechc(0) === 1n && leechc(1) === 0n && leechc(2) === 196560n && leechc(3) === 16773120n;
      const P = plot(0, N + 1, -2.6, 2.6, 'n', 'τ(n) / n^(11/2)');
      P.line([[0, 2], [N + 1, 2]], CM, 1, '4 4').line([[0, -2], [N + 1, -2]], CM, 1, '4 4').line([[0, 0], [N + 1, 0]], CM, 1);
      for (let n = 1; n <= N; n++) {
        const y = Number(tauc(n)) / n ** 5.5, c = isP(n) ? C2 : C1;
        P.line([[n, 0], [n, y]], c, 2).dot(n, y, c, isP(n) ? 4 : 3);
      }
      P.text(N + 1, 2, '±2', 'end', -4, -5);
      return {
        svg: P.svg('Normalised tau from E4 and E6'),
        rows: [[`(E₄³)_${N}`, String(cube4[N])], [`(E₆²)_${N}`, String(sq6[N])], [`τ(${N}) = difference / 1728`, String(tauc(N))], [`[q^${N}] q∏(1 − qᵏ)²⁴`, String(eta24[N])],
          [`Leech shell (E₄³ − 720Δ)_${N}`, String(leechc(N))], [`d(${N}), |τ(${N})|/${N}^{11/2}`, `${dcount(N)}, ${fmt(Math.abs(Number(tauc(N))) / N ** 5.5, 4)}`]],
        check: [ok, `qExpansion_discriminant_coeff for n ≤ ${N}: 1728 divides (E₄³)ₙ − (E₆²)ₙ, the quotient is the coefficient of Mathlib's Δ = η²⁴ = q∏(1 − qᵏ)²⁴ at every n${first}, ` +
          `and E₄³ − 720Δ = 1 + 0q + 196560q² + 16773120q³ + … with every coefficient ≥ 0 (leech_values)`]
      };
    },
    note: 'Two independent computations of Δ: from the divisor sums σ₃, σ₅ through E₄³ − E₆², as <code>tauc</code> defines it, and from Jacobi’s product, which is Mathlib’s definition η²⁴. ' +
      'They agree at every n tested, and 1728 divides each difference. The bars are τ(n)/n^{11/2}, red at the primes; the dashed lines ±2 are Deligne’s bound at a prime, drawn and not tested. ' +
      'Proved in Lean: <code>qExpansion_discriminant_coeff</code>, the analytic coefficients of Δ are (E₄³ − E₆²)ₙ/1728 for every n; <code>tau_values</code> and <code>tau_exact</code> by kernel evaluation for n < 12. ' +
      'Computed here: the exact integers up to n = 80, beyond the range the kernel evaluated.'
  });
})();
