(() => {
  // 10.43 The Dedekind row of the input joins: the von Mangoldt function of ℚ(i), from its prime ideals,
  // Λ_K(n) = Σ log N(P) over the nonzero prime ideals P of ℤ[i] with N(P)^k = n for some k ≥ 1   (RH.NFIdeals.vonMangoldtK),
  // is Λ(n) + Λ(n) χ₋₄(n)   (RH.InputJoins.DedekindFE.vonMangoldtK_gaussian, from ζ_{ℚ(i)} = ζ · L(χ₋₄)).
  const XMAX = 1000;
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  // every nonzero ideal of ℤ[i] has one generator a + bi with a > 0, b ≥ 0; it is prime when its norm is prime,
  // or when it is a rational prime q ≡ 3 mod 4 (norm q²)
  const primes = [];
  for (let a = 1; a * a <= XMAX; a++) for (let b = 0; a * a + b * b <= XMAX; b++) {
    const N = a * a + b * b;
    if (isP(N)) primes.push({a, b, N, kind: N === 2 ? 'ramified' : 'split'});
    else if (b === 0 && isP(a) && a % 4 === 3) primes.push({a, b, N, kind: 'inert'});
  }
  const LK = new Array(XMAX + 1).fill(0);
  primes.forEach(P => { for (let m = P.N; m <= XMAX; m *= P.N) LK[m] += Math.log(P.N); });
  const Lam = n => { for (let p = 2; p <= n; p++) if (n % p === 0) { let m = n; while (m % p === 0) m /= p; return m === 1 ? Math.log(p) : 0; } return 0; };
  const chi = n => n % 2 === 0 ? 0 : (n % 4 === 1 ? 1 : -1);
  LIVE.add('10.43', {
    title: 'The von Mangoldt function of ℚ(i), from the prime ideals of ℤ[i]',
    formula: 'Λ_K(n) = Σ log N(P) over the prime ideals P of ℤ[i] with N(P)ᵏ = n;  test Λ_K(n) = Λ(n)(1 + χ₋₄(n)) for 1 ≤ n ≤ X;  drawn: ψ_K(x) = Σ_{n ≤ x} Λ_K(n), ψ(x) and x',
    controls: [{k: 'X', label: 'X', min: 10, max: XMAX, step: 1, value: 120}],
    lean: ['RH.InputJoins.DedekindFE.vonMangoldtK_gaussian', 'RH.NFIdeals.vonMangoldtK', 'RH.NFIdeals.psiK'],
    draw(v) {
      const X = v.X;
      let ok = true, worst = 0, psiK = 0, psi = 0, first = '';
      const sK = [[0, 0]], sQ = [[0, 0]];
      for (let n = 1; n <= X; n++) {
        const rhs = Lam(n) * (1 + chi(n)), d = Math.abs(LK[n] - rhs);
        worst = Math.max(worst, d); if (d > 1e-9) { ok = false; first = first || ` (n = ${n})`; }
        if (LK[n]) { sK.push([n, psiK]); psiK += LK[n]; sK.push([n, psiK]); }
        const l = Lam(n); if (l) { sQ.push([n, psi]); psi += l; sQ.push([n, psi]); }
      }
      sK.push([X, psiK]); sQ.push([X, psi]);
      const P = plot(0, X, 0, Math.max(X, psiK) * 1.05, 'x', 'ψ(x)');
      P.line([[0, 0], [X, X]], CM, 1.5, '5 4').line(sQ, C3, 1.5).line(sK, C1, 2.5);
      const pr = primes.filter(q => q.N <= X), cnt = k => pr.filter(q => q.kind === k).length;
      const top = Math.max(X, psiK) * 1.05; P.text(0, top, 'blue: ψ_ℚ(i)(x)    orange: ψ_ℚ(x)    dashed: x', 'start', 8, 16);
      return {
        svg: P.svg('Chebyshev functions of Q(i) and of Q'),
        rows: [['prime ideals of norm ≤ X', `${pr.length}: ${cnt('ramified')} ramified (1 + i), ${cnt('split')} split, ${cnt('inert')} inert`],
          ['ψ_K(X)', fmt(psiK, 3)], ['ψ(X) + ψ(X, χ₋₄)', fmt(psi + (() => { let s = 0; for (let n = 1; n <= X; n++) s += Lam(n) * chi(n); return s; })(), 3)],
          ['ψ_K(X) / X', fmt(psiK / X, 4)], ['largest |Λ_K(n) − Λ(n)(1 + χ₋₄(n))|', worst.toExponential(1)]],
        check: [ok, `vonMangoldtK_gaussian for 1 ≤ n ≤ ${X}: Λ_K(n), summed over the ${pr.length} prime ideals of ℤ[i] of norm ≤ ${X} found here, equals Λ(n)(1 + χ₋₄(n)) to ${worst.toExponential(1)}${first}`]
      };
    },
    note: 'The prime ideals of ℤ[i] are found here by their generators a + bi (a > 0, b ≥ 0): (1 + i) over 2, two of norm p for each p ≡ 1 mod 4, one of norm q² for each q ≡ 3 mod 4. ' +
      'Their von Mangoldt function, by the definition <code>vonMangoldtK</code>, is compared with Λ(n)(1 + χ₋₄(n)) at every n; the blue staircase is ψ_ℚ(i)(x) = Σ Λ_K(n), orange is ψ_ℚ, dashed is x. ' +
      'Proved in Lean: <code>vonMangoldtK_gaussian</code>, by the uniqueness of Dirichlet coefficients from ζ_ℚ(i) = ζ · L(χ₋₄) (the Dedekind functional equation row of the input joins). ' +
      'Computed here: the ideals, both sides, and the staircases. That ψ_K(x)/x tends to 1 is the prime ideal theorem; it is drawn, not tested.'
  });
})();
