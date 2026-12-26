(() => {
  // 10.53 item 4: the Frobenius of y² = x³ − x (RH.CongruentNumber.shortCurve (−1) 0) at q ≡ 1 mod 4 is a Gaussian integer:
  // trace = q + 1 − #E(𝔽_q) (RH.CongruentNumber.trace) = 2 Re π with N π = q (RH.GaussianFrobenius.exists_gaussian_frobenius);
  // 8 ∣ #E (eight_dvd_card) pins it: A² + B² = q, trace = 2A, A odd, 8 ∣ q + 1 − 2A (frobenius_pinned); the decomposition is unique up to order and signs (two_sq_unique).
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  const PS = []; for (let p = 5; PS.length < 160; p += 4) if (isP(p)) PS.push(p);
  const count = p => { const sq = new Uint8Array(p); for (let y = 0; y < p; y++) sq[(y * y) % p] = 1; let n = 1;
    for (let x = 0; x < p; x++) { const r = ((x * x % p) * x - x + p) % p; n += r === 0 ? 1 : (sq[r] ? 2 : 0); } return n; };
  const data = PS.map(p => {
    const reps = []; for (let a = -Math.floor(Math.sqrt(p)); a * a <= p; a++) { const b2 = p - a * a, b = Math.round(Math.sqrt(b2)); if (b * b === b2) { reps.push([a, b]); if (b) reps.push([a, -b]); } }
    // the rule: the odd A with 8 ∣ p + 1 − 2A
    const cand = reps.filter(([a]) => Math.abs(a) % 2 === 1 && ((p + 1 - 2 * a) % 8 + 8) % 8 === 0);
    const N = count(p);
    return {p, reps, A: cand.length ? cand[0][0] : NaN, B: cand.length ? Math.abs(cand[0][1]) : NaN, nA: new Set(cand.map(c => c[0])).size, N, tr: p + 1 - N};
  });
  LIVE.add('10.53', {
    title: 'The Frobenius of the congruent-number curve y² = x³ − x is a Gaussian integer, pinned by 8 ∣ #E',
    formula: 'q ≡ 1 mod 4 prime: #E(𝔽_q) = 1 + Σ_x (1 + χ(x³ − x)), trace = q + 1 − #E;  A² + B² = q with A odd and 8 ∣ q + 1 − 2A;  test trace = 2A, 8 ∣ #E, eight solutions (±A, ±B), (±B, ±A)',
    controls: [{k: 'k', label: 'the k-th prime q ≡ 1 mod 4', min: 1, max: PS.length, step: 1, value: 40}],
    lean: ['RH.GaussianFrobenius.exists_gaussian_frobenius', 'RH.GaussianFrobenius.frobenius_pinned', 'RH.GaussianFrobenius.eight_dvd_card', 'RH.GaussianFrobenius.two_sq_unique',
      'RH.GaussianFrobenius.frobenius_in_rung_one', 'RH.CongruentNumber.shortCurve', 'RH.CongruentNumber.trace'],
    draw(v) {
      const d = data[v.k - 1], {p, A, B, N, tr} = d;
      let ok = true, agree = 0;
      for (let i = 0; i < v.k; i++) { const e = data[i]; const good = e.nA === 1 && e.tr === 2 * e.A && e.N % 8 === 0 && e.reps.length === 8; if (good) agree++; else ok = false; }
      const P = plot(-2.65, 2.65, -1.25, 1.25, 'Re π/√q', 'Im π/√q', {h: 320});
      P.line(range(0, 2 * Math.PI, 200).map(t => [Math.cos(t), Math.sin(t)]), CM, 1).line([[-1.2, 0], [1.2, 0]], CM, 0.6).line([[0, -1.1], [0, 1.1]], CM, 0.6);
      for (let i = 0; i < v.k; i++) { const e = data[i], s = Math.sqrt(e.p); P.dot(e.A / s, e.B / s, C1, 2.5).dot(e.A / s, -e.B / s, C1, 2.5); }
      const s = Math.sqrt(p);
      P.dot(A / s, B / s, C2, 6).dot(A / s, -B / s, C2, 6).text(A / s, B / s, `π = ${A} + ${B}i`, A > 0 ? 'end' : 'start', A > 0 ? -9 : 9, -6);
      return {
        svg: P.svg('Gaussian Frobenius of y^2 = x^3 - x'),
        rows: [['q', p], ['#E(𝔽_q), counted', N], ['#E mod 8', N % 8], ['trace q + 1 − #E', tr], ['A, B by the rule', `${A}, ${B}`], ['2A', 2 * A],
          ['primes q ≡ 1 mod 4 up to here where trace = 2A', `${agree} of ${v.k}`]],
        check: [ok, `frobenius_pinned and eight_dvd_card at the first ${v.k} primes q ≡ 1 mod 4 (up to ${p}): exactly one odd A with A² + B² = q and 8 ∣ q + 1 − 2A, and the counted trace is 2A; ` +
          `8 divides every #E(𝔽_q); each q has the eight representations of two_sq_unique`]
      };
    },
    note: 'For each prime q ≡ 1 mod 4 the points of y² = x³ − x over 𝔽_q are counted here, and separately q is written as A² + B² with A odd and the sign fixed by 8 ∣ q + 1 − 2A. ' +
      'The trace of Frobenius from the count is 2A every time: the Frobenius is the Gaussian integer π = A ± Bi, of norm q, drawn as π/√q on the unit circle. ' +
      'Proved in Lean: <code>exists_gaussian_frobenius</code> (a = 2 Re π, N π = q, so the Hecke quadratic on a CM curve is a vector of ℤ², the first rung of the code tower, <code>frobenius_in_rung_one</code>), ' +
      '<code>eight_dvd_card</code> and <code>frobenius_pinned</code>, <code>two_sq_unique</code>. Computed here: the counts and the representations.'
  });
})();
