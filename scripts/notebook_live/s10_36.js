(() => {
  // 10.36 Eichler's link, and the congruent numbers.
  // Cell 1: heckeTr n m = Σ_{x ∈ S m} symTrace n (htr x) m over the Hurwitz quaternions of norm m (RH.EichlerHurwitz.heckeTr),
  //   symTrace: h₀ = 1, h₁ = t, h_{k+2} = t·h_{k+1} − m·h_k (RH.LefschetzTau.symTrace), htr x = 2 Re x.
  //   invDim n (closed form), heckeTr n 1 = 24·invDim n, heckeTr n m = 0 when invDim n = 0, and heckeTr n m = 24·Σ a_{g_i}(m) (eichler_link).
  // Cell 2: points of y² = x³ − n²x over F_p and the quadratic twist a_p(E_n) = χ_p(n)·a_p(E_1) (RH.CongruentNumber.trace_twist).
  const MM = 40;
  const S = (() => {                                   // traces by norm: S[m] = Map(trace → count), doubled coordinates
    const out = Array.from({length: MM + 1}, () => new Map()), B = Math.floor(Math.sqrt(4 * MM));
    for (let a = -B; a <= B; a++) for (let b = -B; b <= B; b++) for (let c = -B; c <= B; c++) {
      const r = a * a + b * b + c * c; if (r > 4 * MM) continue;
      for (let d = -B; d <= B; d++) {
        const N = r + d * d; if (N > 4 * MM || N % 4) continue;
        const par = ((a % 2) + 2) % 2; if ([b, c, d].some(x => ((x % 2) + 2) % 2 !== par)) continue;
        const m = N / 4, mp = out[m]; mp.set(a, (mp.get(a) || 0) + 1);
      }
    }
    return out;
  })();
  const symTrace = (n, t, m) => { let h0 = 1n, h1 = BigInt(t); if (n === 0) return 1n; for (let k = 1; k < n; k++) { const h2 = BigInt(t) * h1 - BigInt(m) * h0; h0 = h1; h1 = h2; } return h1; };
  const heckeTr = (n, m) => { let s = 0n; S[m].forEach((cnt, t) => { s += BigInt(cnt) * symTrace(n, t, m); }); return s; };
  const invDim = n => n % 2 === 1 ? 0 : Math.floor(n / 12) + ((n % 12 === 0 || n % 12 === 6 || n % 12 === 8) ? 1 : 0);
  // the cusp forms of weight 8 and 10 on Γ₀(2), the only ones of their weight: η(τ)⁸η(2τ)⁸ and that times 2E₂(2τ) − E₂(τ)
  const etaForm = (() => { let c = new Array(MM + 1).fill(0n); c[1] = 1n;
    for (let k = 1; k <= MM; k++) for (let r = 0; r < 8; r++) { for (let m = MM; m >= k; m--) c[m] -= c[m - k]; if (2 * k <= MM) for (let m = MM; m >= 2 * k; m--) c[m] -= c[m - 2 * k]; }
    return c; })();
  const sig1 = m => { let s = 0n; for (let d = 1; d <= m; d++) if (m % d === 0) s += BigInt(d); return s; };
  const e2 = Array.from({length: MM + 1}, (_, m) => m === 0 ? 1n : 24n * sig1(m) - (m % 2 === 0 ? 48n * sig1(m / 2) : 0n));
  const form10 = Array.from({length: MM + 1}, (_, m) => { let s = 0n; for (let i = 0; i <= m; i++) s += etaForm[i] * e2[m - i]; return s; });
  const KNOWN = {6: etaForm, 8: form10};
  const bs = x => String(x).replace('-', '−');
  const ODDP = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

  LIVE.add('10.36', {
    title: 'Eichler\'s link: the Hurwitz sums of Symⁿ are 24 times the Hecke eigenvalues of weight n + 2 on Γ₀(2)',
    formula: 'heckeTr(n, m) = Σ_{x Hurwitz, N(x) = m} h_n(tr x, m), h₀ = 1, h₁ = t, h_{k+2} = t·h_{k+1} − m·h_k;  invDim n = 0 (n odd), ⌊n/12⌋ + [n ≡ 0, 6, 8 mod 12] (n even);  ' +
      'when invDim n = 1: a(m) = heckeTr(n, m)/24 is multiplicative, a(p)a(p^k) = a(p^{k+1}) + p^{n+1}a(p^{k−1}) (p odd), a(2)a(2^k) = a(2^{k+1});  n = 6, 8: a(m) against η(τ)⁸η(2τ)⁸ and η(τ)⁸η(2τ)⁸·(2E₂(2τ) − E₂(τ))',
    controls: [{k: 'n', label: 'Symⁿ, weight n + 2', min: 1, max: 14, step: 1, value: 6}, {k: 'm', label: 'norm m', min: 1, max: MM, step: 1, value: 3}],
    lean: ['RH.EichlerHurwitz.heckeTr', 'RH.EichlerHurwitz.htr', 'RH.LefschetzTau.symTrace', 'RH.EichlerHurwitz.invDim', 'RH.EichlerHurwitz.heckeTr_one',
      'RH.EichlerHurwitz.heckeTr_eq_zero', 'RH.EichlerHurwitz.T_mul_coprime', 'RH.EichlerHurwitz.T_prime_pow', 'RH.EichlerHurwitz.T_two_pow', 'RH.EichlerLink.eichler_link'],
    draw(v) {
      const n = v.n, m = v.m, d = invDim(n), H = Array.from({length: MM + 1}, (_, j) => j ? heckeTr(n, j) : 0n);
      let ok = H[1] === 24n * BigInt(d), what = `heckeTr_one: heckeTr(${n}, 1) = ${bs(H[1])} = 24·invDim(${n})`;
      if (d === 0) {
        ok = ok && H.slice(1).every(x => x === 0n);
        what += `; heckeTr_eq_zero: invDim(${n}) = 0 and the sum vanishes at every m ≤ ${MM}`;
      } else if (d === 1) {
        const a = H.map(x => x / 24n), pw = p => BigInt(p) ** BigInt(n + 1);
        ok = ok && H.slice(1).every(x => x % 24n === 0n);
        for (let i = 2; i <= MM; i++) for (let j = 2; i * j <= MM; j++) { let g = i, h = j; while (h) [g, h] = [h, g % h]; if (g === 1 && a[i] * a[j] !== a[i * j]) ok = false; }
        for (const p of [3, 5]) { for (let k = 1; p ** (k + 1) <= MM; k++) if (a[p] * a[p ** k] !== a[p ** (k + 1)] + pw(p) * a[p ** (k - 1)]) ok = false; }
        for (let k = 1; 2 ** (k + 1) <= MM; k++) if (a[2] * a[2 ** k] !== a[2 ** (k + 1)]) ok = false;
        what += `; with one invariant (eichler_link, T_mul_coprime, T_prime_pow, T_two_pow): a(m) = heckeTr/24 is multiplicative on coprime m·m' ≤ ${MM}, and satisfies the Hecke recursions at 2, 3, 5`;
        if (KNOWN[n]) { ok = ok && a.slice(1).every((x, j) => x === KNOWN[n][j + 1]); what += `; and a(m) is the m-th coefficient of the only normalised cusp form of weight ${n + 2} on Γ₀(2) for every m ≤ ${MM}`; }
      } else what += `; invDim(${n}) = ${d}: the sum is 24 times a sum of ${d} eigenvalues`;
      const yv = j => Number(H[j]) / (24 * Math.max(1, d) * 2 * j ** ((n + 1) / 2));
      const P = plot(0, MM + 1, -1.3, 1.3, 'norm m (primes marked)', 'heckeTr(n, m) / (24·invDim·2·m^{(n+1)/2})');
      P.line([[0, 1], [MM + 1, 1]], CM, 1, '4 4').line([[0, -1], [MM + 1, -1]], CM, 1, '4 4').line([[0, 0], [MM + 1, 0]], CM, 1);
      for (let j = 1; j <= MM; j++) { const pr = isPrime(j); P.dot(j, yv(j), j === m ? C2 : pr ? C1 : CM, j === m ? 6 : pr ? 4 : 2.5); }
      const rows = [['invDim n', String(d)], [`heckeTr(${n}, ${m})`, bs(H[m])], ['Hurwitz quaternions of norm m', String([...S[m].values()].reduce((s, x) => s + x, 0))]];
      if (d === 1) rows.push([`a(${m}) = heckeTr/24`, bs(H[m] / 24n)]);
      if (KNOWN[n]) rows.push([`coefficient of the weight-${n + 2} form`, bs(KNOWN[n][m])]);
      return {svg: P.svg('Hurwitz sums of symmetric powers by norm'), rows, check: [ok, what]};
    },
    note: 'Each dot is a sum over the Hurwitz quaternions of norm m of the character of the n-th symmetric power, counted in the browser, divided by 24·invDim and by 2m^{(n+1)/2}; primes are blue. ' +
      'For n odd and n = 2, 4, 10 the sum is 0 at every norm: the 24 units fix no form. For n = 6, 8 it is 24 times the coefficients of the one cusp form of weight 8 and 10 on Γ₀(2), computed here from η-products. ' +
      'Lean proves the link for every n and m (RH.EichlerLink.eichler_link) by multiplying quaternions; the dashed band |·| ≤ 1 at the primes is Deligne\'s bound, named in the tree as the hypothesis RamanujanAtTwo, and only drawn here.'
  });

  // ---- congruent numbers: the twist ----
  const sqfree = n => { for (let d = 2; d * d <= n; d++) if (n % (d * d) === 0) return false; return true; };
  const factor = n => { const f = []; for (let d = 2; d <= n; d++) while (n % d === 0) { f.push(d); n /= d; } return f; };
  function status(n) {
    if (n === 1) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_one'];
    if (n === 2) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_two'];
    if (n === 3) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_three'];
    if (n === 10) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_ten'];
    if (!sqfree(n)) return ['not squarefree: the same as its squarefree part', 'scaling, not stated here'];
    if ([5, 6, 7].includes(n % 8)) return ['congruent', 'RH.CongruentNumber.isCongruent_of_mod_eight'];
    const f = factor(n);
    if (f.length === 1 && n % 8 === 3) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_prime'];
    if (f.length === 2 && f[0] === 2 && f[1] % 8 === 5) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_two_mul_prime'];
    if (f.length === 2 && f[0] !== f[1] && f[0] % 8 === 3 && f[1] % 8 === 3) return ['not congruent', 'RH.CongruentNumber.not_isCongruent_mul_primes'];
    return ['not decided by the tree\'s theorems', '—'];
  }
  const leg = (a, p) => { a = ((a % p) + p) % p; if (!a) return 0; let r = 1, b = a, e = (p - 1) / 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r === 1 ? 1 : -1; };
  function points(p, A) {                  // #{(x, y) : y² = x³ + A x} + 1, counted with a table of squares
    const sq = new Array(p).fill(0); for (let y = 0; y < p; y++) sq[y * y % p]++;
    let c = 1; for (let x = 0; x < p; x++) c += sq[(((x * x % p) * x + A * x) % p + p) % p]; return c;
  }
  const PR = primesTo(150).filter(p => p > 2);

  LIVE.add('10.36', {
    title: 'Congruent numbers: the curve y² = x³ − n²x is the twist of y² = x³ − x by n, prime by prime',
    formula: '#E_n(F_p) = #{(x, y) : y² = x³ − n²x} + 1, counted;  a_p(E_n) = p + 1 − #E_n(F_p) = −Σ_x χ_p(x³ − n²x);  twist: a_p(E_n) = χ_p(n)·a_p(E_1) for p ∤ 2n;  ' +
      'n squarefree, n ≡ 5, 6, 7 (mod 8): n is the area of a rational right triangle',
    controls: [{k: 'n', label: 'n', min: 1, max: 120, step: 1, value: 5}],
    lean: ['RH.CongruentNumber.IsCongruent', 'RH.CongruentNumber.card_shortCurve', 'RH.CongruentNumber.trace_twist', 'RH.CongruentNumber.isCongruent_of_mod_eight',
      'RH.CongruentNumber.not_isCongruent_one', 'RH.CongruentNumber.not_isCongruent_two', 'RH.CongruentNumber.not_isCongruent_three', 'RH.CongruentNumber.not_isCongruent_ten',
      'RH.CongruentNumber.not_isCongruent_prime', 'RH.CongruentNumber.not_isCongruent_two_mul_prime', 'RH.CongruentNumber.not_isCongruent_mul_primes'],
    draw(v) {
      const n = v.n, used = PR.filter(p => n % p !== 0);
      let ok = true;
      const data = used.map(p => {
        const N1 = points(p, p - 1), Nn = points(p, ((-n * n) % p + p) % p);
        let s1 = 0, sn = 0; for (let x = 0; x < p; x++) { s1 += leg(x * x * x - x, p); sn += leg(x * x * x - n * n * x, p); }
        const a1 = p + 1 - N1, an = p + 1 - Nn;
        if (Nn !== p + 1 + sn || N1 !== p + 1 + s1 || an !== leg(n, p) * a1) ok = false;
        return {p, a1, an, chi: leg(n, p)};
      });
      const P = plot(0, 152, -1.15, 1.15, 'prime p (p ∤ 2n)', 'a_p / (2√p): open circles y² = x³ − x, filled y² = x³ − n²x');
      P.line([[0, 0], [152, 0]], CM, 1);
      let g = '';
      data.forEach(({p, a1, an, chi}) => { const y1 = a1 / (2 * Math.sqrt(p)), yn = an / (2 * Math.sqrt(p));
        g += `<circle cx="${P.X(p)}" cy="${P.Y(y1)}" r="5" fill="none" stroke="${CM}" stroke-width="1.2"/>`;
        if (a1 !== 0) g += `<line x1="${P.X(p)}" y1="${P.Y(y1)}" x2="${P.X(p)}" y2="${P.Y(yn)}" stroke="${chi < 0 ? C2 : C1}" stroke-width="1" opacity="0.6"/>`; });
      P.raw(g); data.forEach(({p, an, chi}) => P.dot(p, an / (2 * Math.sqrt(p)), chi < 0 ? C2 : C1, 3.2));
      const [st, nm] = status(n), flips = data.filter(d => d.chi < 0 && d.a1 !== 0).length;
      const rows = [['n mod 8', String(n % 8)], ['squarefree', sqfree(n) ? 'yes' : 'no'], ['the tree says', st], ['by', nm],
        ['primes tested', String(used.length)], ['primes where the twist flips the sign (χ_p(n) = −1, a_p ≠ 0)', String(flips)]];
      return {svg: P.svg('Traces of the congruent number curve against y² = x³ − x'), rows,
        check: [ok, `card_shortCurve and trace_twist at n = ${n}: at all ${used.length} odd primes p ≤ 150 with p ∤ n the counted #E(F_p) is p + 1 + Σχ(x³ + Ax) for both curves, and a_p(y² = x³ − n²x) = χ_p(n)·a_p(y² = x³ − x)`]};
    },
    note: 'For each odd prime p ≤ 150 not dividing n the browser counts the points of y² = x³ − x (open circles) and of y² = x³ − n²x (filled), scaled by 2√p; a red dot is a prime where n is not a square mod p and the twist flips the sign. ' +
      'Half the traces are 0, at the primes p ≡ 3 (mod 4) where y² = x³ − x is supersingular. The whole dependence on n is the character χ_p(n), which is how the tree computes the sign of the functional equation of E_n by a twist. ' +
      'Lean proves the point count and the twist over every finite field of odd characteristic (RH.CongruentNumber.card_shortCurve, trace_twist), and that every squarefree n ≡ 5, 6, 7 (mod 8) is congruent, using the rank statement; the row "the tree says" names the theorem that decides the n chosen.'
  });
})();
