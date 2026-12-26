(() => {
  // 10.48 (1) The rung D is the hole of mass D/4 and spin √(D − 1)/2 (RH.OpenAIERH.Tensor.rungMass, rungSpin):
  // r± = M ± √(M² − a²) (kerrRp, kerrRm) are (D − 1)/2 and 1/2 (rung_horizons); doubled, the Frobenius pair {1, p}, p = D − 1 (rung_frobenius).
  const isP = n => { if (n < 2 || n !== Math.floor(n)) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  LIVE.add('10.48', {
    title: 'The rung D as a hole: mass D/4, spin √(D − 1)/2, horizons ½ and (D − 1)/2',
    formula: 'M = D/4, a = √(D − 1)/2, r± = M ± √(M² − a²);  test r₋ = 1/2, r₊ = (D − 1)/2, 2r₋ · 2r₊ = D − 1, 2r₋ + 2r₊ = D;  drawn: Δ(r) = r² − 2Mr + a²',
    controls: [{k: 'D', label: 'rung D', min: 2, max: 34, step: 0.25, value: 8}],
    lean: ['RH.OpenAIERH.Tensor.rung_horizons', 'RH.OpenAIERH.Tensor.rung_frobenius', 'RH.OpenAIERH.Tensor.rungMass', 'RH.OpenAIERH.Tensor.rungSpin', 'RH.OpenAIERH.Tensor.kerrRp', 'RH.OpenAIERH.Tensor.kerrRm'],
    draw(v) {
      const D = v.D, M = D / 4, a = Math.sqrt(D - 1) / 2, disc = Math.sqrt(Math.max(0, M * M - a * a)), rp = M + disc, rm = M - disc;
      const e = 1e-9, ok = Math.abs(rm - 0.5) < e && Math.abs(rp - (D - 1) / 2) < e && Math.abs(4 * rm * rp - (D - 1)) < e && Math.abs(2 * rm + 2 * rp - D) < e;
      const R = Math.max(4, (D - 1) / 2 + 2), del = r => r * r - 2 * M * r + a * a, rs = range(0, R, 400);
      const ymin = Math.min(-0.5, del(M)) * 1.1, ymax = Math.max(4, del(0) * 1.2);
      const P = plot(0, R, ymin, ymax, 'r', 'Δ(r) = r² − 2Mr + a²');
      P.line([[0, 0], [R, 0]], CM, 1).line(rs.map(r => [r, del(r)]), C1, 2.5).line([[M, ymin], [M, ymax]], CM, 1, '4 4')
        .dot(rm, 0, C3, 5).dot(rp, 0, C2, 5).text(rm, 0, 'r₋ = ½', 'start', 6, 16).text(rp, 0, 'r₊ = (D − 1)/2', 'start', 6, 16).text(M, ymax, 'M = D/4', 'start', 4, 14);
      const p = D - 1, prime = isP(p);
      return {
        svg: P.svg('The horizon function of the rung D'),
        rows: [['M, a', `${fmt(M, 4)}, ${fmt(a, 4)}`], ['√(M² − a²) = (D − 2)/4', `${fmt(disc, 6)} = ${fmt((D - 2) / 4, 6)}`], ['r₋, r₊', `${fmt(rm, 6)}, ${fmt(rp, 6)}`],
          ['doubled: {2r₋, 2r₊}', `{${fmt(2 * rm, 4)}, ${fmt(2 * rp, 4)}}`], ['product, sum', `${fmt(4 * rm * rp, 6)}, ${fmt(2 * rm + 2 * rp, 6)}`],
          ['D − 1', prime ? `${p}, a prime: the pair {1, p} of 1 − (1 + p)X + pX²` : fmt(p, 2)]],
        check: [ok, `rung_horizons at D = ${fmt(D, 2)}: from the square root, r₋ = ${fmt(rm, 9)} = ½ and r₊ = ${fmt(rp, 9)} = (D − 1)/2; rung_frobenius: 2r₋·2r₊ = D − 1 and 2r₋ + 2r₊ = D, to 1e−9`]
      };
    },
    note: 'The horizon function of the hole of mass D/4 and spin √(D − 1)/2. Moving D moves the outer horizon and leaves the inner one at ½: M² − a² = ((D − 2)/4)² is a perfect square at every D. ' +
      'At D = p + 1 the doubled horizons are 1 and p, the roots of the Euler factor of the photon, sum 1 + p and product p. At D = 2 the two horizons meet at ½. ' +
      'Proved in Lean: <code>rung_horizons</code>, <code>rung_frobenius</code> (OpenAI ERH port, <code>DoublingChain.lean</code>). Computed here: the curve and the square root. ' +
      'That the rung is a hole is the file’s dictionary: the identity is algebra in M and a.'
  });

  // 10.48 (2) Δ's Satake angles θ_p = arccos(τ(p)/(2√(p¹¹))) at the eight primes below 20 (RH.PhaseIndependence.deltaAngle) are linearly independent
  // with π over ℚ (deltaAngles_lt_twenty_linearIndependent), given τ(p)² ≤ 4p¹¹ and p¹¹ ∤ τ(p)² (the two hypotheses of deltaAngles_linearIndependent_of).
  const PR = [2, 3, 5, 7, 11, 13, 17, 19], LEANTAU = [-24n, 252n, 4830n, -16744n, 534612n, -577738n, -6905934n, 10661420n];
  const tau = (() => { const N = 20, s = new Array(N + 1).fill(0n); s[0] = 1n;
    for (let n = 1; n <= N; n++) for (let r = 0; r < 24; r++) for (let i = N; i >= n; i--) s[i] -= s[i - n];
    return [0n, ...s.slice(0, N)]; })();
  const th = PR.map(p => Math.acos(Number(tau[p]) / (2 * Math.sqrt(p ** 11))));
  const hyp = PR.every((p, j) => tau[p] === LEANTAU[j] && tau[p] * tau[p] <= 4n * BigInt(p) ** 11n && (tau[p] * tau[p]) % (BigInt(p) ** 11n) !== 0n);
  LIVE.add('10.48', {
    title: 'Δ’s Satake angles at the primes below 20 have no common period',
    formula: 'θ_p = arccos(τ(p)/(2p^{11/2})), τ from q∏(1 − qⁿ)²⁴;  test τ(p)² ≤ 4p¹¹, p¹¹ ∤ τ(p)², and sin(nθ_p) ≠ 0 for 1 ≤ n ≤ N;  drawn: e^{inθ_p} on the unit circle',
    controls: [{k: 'n', label: 'power n', min: 1, max: 400, step: 1, value: 5}],
    lean: ['RH.PhaseIndependence.deltaAngles_lt_twenty_linearIndependent', 'RH.PhaseIndependence.deltaAngles_linearIndependent_of', 'RH.PhaseIndependence.deltaAngle', 'RH.PhaseIndependence.tau_primesLtTwenty'],
    draw(v) {
      const n = v.n;
      let minSin = Infinity; for (let k = 1; k <= n; k++) th.forEach(t => { minSin = Math.min(minSin, Math.abs(Math.sin(k * t))); });
      const ok = hyp && minSin > 1e-9;
      const P = plot(-2.65, 2.65, -1.25, 1.25, '', '', {h: 320});
      P.line(range(0, 2 * Math.PI, 200).map(t => [Math.cos(t), Math.sin(t)]), CM, 1).line([[-1.5, 0], [1.5, 0]], CM, 0.6).line([[0, -1.2], [0, 1.2]], CM, 0.6);
      const cols = [C1, C2, C3, CM, C1, C2, C3, CM];
      th.forEach((t, j) => {
        const pts = []; for (let k = Math.max(1, n - 12); k <= n; k++) pts.push([Math.cos(k * t), Math.sin(k * t)]);
        pts.forEach(q => P.dot(q[0], q[1], cols[j], 1.8)); P.dot(Math.cos(n * t), Math.sin(n * t), cols[j], 5).text(Math.cos(n * t) * 1.12, Math.sin(n * t) * 1.12, String(PR[j]), 'middle', 0, 4);
      });
      P.dot(Math.cos(n * Math.PI), 0, CM, 4);
      return {
        svg: P.svg('Powers of the Satake roots of Delta'),
        rows: [['θ_p / π at p = 2, 3, 5, 7', th.slice(0, 4).map(t => fmt(t / Math.PI, 5)).join(', ')], ['θ_p / π at p = 11, 13, 17, 19', th.slice(4).map(t => fmt(t / Math.PI, 5)).join(', ')],
          ['least |sin(kθ_p)|, 1 ≤ k ≤ n, all eight', minSin.toExponential(3)], ['τ(p), p < 20', PR.map(p => String(tau[p])).join(', ')]],
        check: [ok, `the hypotheses of deltaAngles_linearIndependent_of at p < 20: τ(p) as tau_primesLtTwenty lists them, τ(p)² ≤ 4p¹¹ and p¹¹ ∤ τ(p)² (exact integers); ` +
          `the consequence tested at the numbers: no θ_p is a rational multiple of π, sin(kθ_p) ≠ 0 for k ≤ ${n} (least ${minSin.toExponential(2)})`]
      };
    },
    note: 'The eight points are e^{inθ_p}, the n-th powers of the unit Satake roots of Δ at p = 2, …, 19, with the dozen powers before it as small dots; the grey dot is e^{inπ}. Played, the points never line up again: ' +
      'over ℚ, π and the eight angles are linearly independent (<code>deltaAngles_lt_twenty_linearIndependent</code>, by embedding the Satake roots in the algebraic closure of ℚ_p and comparing norms). ' +
      'Its two hypotheses are integer facts and are tested exactly here; the independence itself cannot be tested by numbers, only its consequence that no angle is a rational multiple of π, up to the n shown. ' +
      'With <code>no_finite_frobenius</code> this is the section’s point: over ℚ there is a clock for every prime and no common period.'
  });
})();
