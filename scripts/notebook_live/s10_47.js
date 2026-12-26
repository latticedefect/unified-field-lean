(() => {
  // 10.47 (1) Ramanujan's congruences at every n, as the Lean states them: m ∣ P(n) · (τ(n) − E(n)), τ = tauZ = [qⁿ](E₄³ − E₆²)/1728
  // (RH.RamanujanBlock.tauZ), E(n) a combination of nʲσ_k(n), P(n) a prefactor (1 for most moduli).
  const NMAX = 300;
  const sig = Array.from({length: 12}, () => new Array(NMAX + 1).fill(0n));
  for (let d = 1; d <= NMAX; d++) { const D = BigInt(d), pk = {1: D, 3: D ** 3n, 5: D ** 5n, 7: D ** 7n, 9: D ** 9n, 11: D ** 11n};
    for (let n = d; n <= NMAX; n += d) for (const k of [1, 3, 5, 7, 9, 11]) sig[k][n] += pk[k]; }
  const e4 = sig[3].map((x, n) => n === 0 ? 1n : 240n * x), e6 = sig[5].map((x, n) => n === 0 ? 1n : -504n * x);
  const cauchy = (a, b) => a.map((_, n) => { let s = 0n; for (let i = 0; i <= n; i++) s += a[i] * b[n - i]; return s; });
  const c4 = cauchy(cauchy(e4, e4), e4), s6 = cauchy(e6, e6), tau = c4.map((x, n) => (x - s6[n]) / 1728n);
  const S = (k, n) => sig[k][n], N_ = n => BigInt(n);
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  const MODS = {
    '7: τ ≡ nσ₃': [7n, n => 1n, n => N_(n) * S(3, n), 'tauZ_mod7'],
    '25: τ ≡ nσ₉': [25n, n => 1n, n => N_(n) * S(9, n), 'tauZ_mod25'],
    '27: τ ≡ n²σ₇': [27n, n => 1n, n => N_(n) ** 2n * S(7, n), 'tauZ_mod27'],
    '49: n(n³ − 1)(τ − nσ₉)': [49n, n => N_(n) * (N_(n) ** 3n - 1n), n => N_(n) * S(9, n), 'tauZ_mod49'],
    '81: τ ≡ n²σ₇ + 9n⁴σ₃ − 9n⁵σ₁': [81n, n => 1n, n => N_(n) ** 2n * S(7, n) + 9n * N_(n) ** 4n * S(3, n) - 9n * N_(n) ** 5n * S(1, n), 'tauZ_mod81'],
    '125: τ ≡ 16nσ₉ − 15n⁵σ₁': [125n, n => 1n, n => 16n * N_(n) * S(9, n) - 15n * N_(n) ** 5n * S(1, n), 'tauZ_mod125'],
    '128: n⁷(τ − σ₁₁)': [128n, n => N_(n) ** 7n, n => S(11, n), 'tauZ_mod128'],
    '691: τ(p) ≡ 1 + p¹¹, p prime': [691n, n => 1n, n => S(11, n), 'tau_zmod691'],
    '2048 = 2¹¹, with prefactor n⁴': [2048n, n => N_(n) ** 4n,
      n => -(504n * S(11, n) + 266n * N_(n) * S(9, n) + 199n * N_(n) ** 2n * S(7, n) + 636n * N_(n) ** 3n * S(5, n) + 967n * N_(n) ** 4n * S(3, n) - 525n * N_(n) ** 5n * S(1, n)), 'tauZ_mod2048'],
    '2187 = 3⁷, with prefactor n⁴ − n³': [2187n, n => N_(n) ** 4n - N_(n) ** 3n,
      n => -(621n * S(11, n) - 711n * N_(n) * S(9, n) - 193n * N_(n) ** 2n * S(7, n) + 3n * N_(n) ** 3n * S(5, n) - 288n * N_(n) ** 4n * S(3, n) + 567n * N_(n) ** 5n * S(1, n)), 'tauZ_mod2187']
  };
  const md = (a, m) => ((a % m) + m) % m;
  const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
  LIVE.add('10.47', {
    title: 'Ramanujan’s congruences for τ at every n, modulo 7, 25, 27, 49, 81, 125, 2⁷, 691, 2¹¹, 3⁷',
    formula: 'τ(n) = [qⁿ](E₄³ − E₆²)/1728 exactly;  test m ∣ P(n)(τ(n) − E(n)) for 1 ≤ n ≤ N (primes only for 691), E(n) the divisor-sum combination of the modulus;  drawn: (E(n) mod m, τ(n) mod m)',
    controls: [{k: 'mod', label: 'modulus', options: Object.keys(MODS), value: '2048 = 2¹¹, with prefactor n⁴'}, {k: 'N', label: 'N', min: 10, max: NMAX, step: 1, value: 200}],
    lean: ['RH.LehmerClasses.tauZ_mod7', 'RH.LehmerClasses.tauZ_mod25', 'RH.LehmerClasses.tauZ_mod27', 'RH.LehmerClasses.tauZ_mod49', 'RH.LehmerClasses.tauZ_mod81',
      'RH.LehmerClasses.tauZ_mod125', 'RH.LehmerClasses.tauZ_mod128', 'RH.SpectralShtuka.tau_zmod691', 'RH.LehmerClasses.tauZ_mod2048', 'RH.LehmerClasses.tauZ_mod2187', 'RH.RamanujanBlock.tauZ'],
    draw(v) {
      const [m, Pf, E, thm] = MODS[v.mod], N = v.N, only = m === 691n;
      let ok = true, tested = 0, on = 0, off = 0, first = '';
      const mm = Number(m), P = plot(-0.02 * mm, 1.02 * mm, -0.02 * mm, 1.02 * mm, 'E(n) mod m', 'τ(n) mod m', {h: 360});
      P.line([[0, 0], [mm, mm]], CM, 1, '4 4');
      for (let n = 1; n <= N; n++) {
        if (only && !isP(n)) continue;
        tested++;
        const pf = Pf(n), d = pf * (tau[n] - E(n));
        if (d % m !== 0n) { ok = false; first = first || ` (fails at n = ${n})`; }
        const x = Number(md(E(n), m)), y = Number(md(tau[n], m)), unit = gcd(pf, m) === 1n;
        if (x === y) on++; else off++;
        if (unit && x !== y) { ok = false; first = first || ` (a unit prefactor and τ ≢ E at n = ${n})`; }
        P.dot(x, y, unit ? C1 : CM, unit ? 3 : 2.2);
      }
      return {
        svg: P.svg('tau against its Eisenstein side, modulo m'),
        rows: [['modulus m', String(m)], ['n tested', tested], ['points on the diagonal τ ≡ E', on], ['off it (prefactor not a unit mod m)', off],
          [`τ(${N})`, String(tau[N])], [`τ(${N}) mod m, E(${N}) mod m`, `${md(tau[N], m)}, ${md(E(N), m)}`]],
        check: [ok, `${thm}: ${m} divides ${only ? 'τ(p) − (1 + p¹¹) at every prime p' : 'P(n)·(τ(n) − E(n)) at every n'} ≤ ${N} (${tested} values)${first}; every point whose prefactor is a unit mod ${m} lies on the diagonal`]
      };
    },
    note: 'Each dot is one n: across, the Eisenstein side E(n) mod m; up, τ(n) mod m, with τ computed exactly from E₄³ − E₆² as <code>tauZ</code> defines it. Where the prefactor is a unit the dot lies on the diagonal (blue); ' +
      'the grey dots are n where the prefactor (n⁴ for 2¹¹, n⁴ − n³ for 3⁷, n(n³ − 1) for 7², n⁷ for 2⁷) is not invertible and the statement says nothing about τ itself. ' +
      'Proved in Lean, at every n: each congruence, as one polynomial identity in ℤ[[q]] (<code>linear_combination</code>) and Fermat’s little theorem divisor by divisor; 691 at every prime from the record’s τ. ' +
      'Computed here: τ(n) and the divisor sums up to n = 300, and the test.'
  });

  // 10.47 (2) The three classes modulo 18956706048000 = 2¹¹·3⁷·5³·7²·691 that hold every prime with τ(p) = 0
  // (RH.LehmerClasses.InResidualClasses2187, tau_zero_residual2187); their members below 113740236287999 are composite
  // (not_prime_of_inResidualClasses2187_lt), and 113740236287999 is prime by a Lucas certificate (prime_113740236287999).
  const MOD = 18956706048000, RES = [15861733631999, 17022348287999, 18956706047999], BOUND = 113740236287999;
  const members = []; for (let k = 0; k < 10 && members.length < 18; k++) RES.forEach(r => { const x = k * MOD + r; if (x <= BOUND && members.length < 18) members.push(x); });
  members.sort((a, b) => a - b);
  const smallest = x => { if (x % 2 === 0) return 2; if (x % 3 === 0) return 3; for (let d = 5; d * d <= x; d += 6) { if (x % d === 0) return d; if (x % (d + 2) === 0) return d + 2; } return x; };
  const pw = (b, e, m) => { let r = 1n; b %= m; while (e > 0n) { if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n; } return r; };
  // Lucas: a^(n−1) ≡ 1 and a^((n−1)/q) ≢ 1 for every prime q ∣ n − 1
  const lucas = (n, a, qs) => { const N = BigInt(n), A = BigInt(a); let m = N - 1n; qs.forEach(q => { while (m % BigInt(q) === 0n) { m /= BigInt(q); } });
    return m === 1n && pw(A, N - 1n, N) === 1n && qs.every(q => pw(A, (N - 1n) / BigInt(q), N) !== 1n); };
  const BOUNDS = [[6529949, 'lehmer_lt_6529949'], [74627999, 'lehmer_lt_74627999'], [5970239999, 'lehmer_lt_5970239999'], [40299119999, 'lehmer_lt_40299119999'],
    [1117628927999, 'lehmer_lt_1117628927999'], [113740236287999, 'lehmer_lt_113740236287999']];
  LIVE.add('10.47', {
    title: 'The classes of a zero of τ(p), and the first prime in them: Lehmer below 113740236287999',
    formula: 'p ≡ 15861733631999, 17022348287999 or 18956706047999 (mod 18956706048000);  the j-th member x_j ≤ 113740236287999;  ' +
      'test: x_j + 1 divisible by 2¹¹·3⁷·5³·691, x_j mod 49 ∈ {19, 31, 48}, a factor of x_j for j ≤ 17, the Lucas certificate of x₁₈',
    controls: [{k: 'j', label: 'member j', min: 1, max: 18, step: 1, value: 18}],
    lean: ['RH.LehmerClasses.InResidualClasses2187', 'RH.LehmerClasses.tau_zero_residual2187', 'RH.LehmerClasses.not_prime_of_inResidualClasses2187_lt', 'RH.LehmerClasses.prime_113740236287999',
      'RH.LehmerClasses.prime_4357529549', 'RH.LehmerClasses.lehmer_lt_113740236287999', 'RH.LehmerClasses.lehmer_lt_6529949', 'RH.LehmerClasses.lehmer_lt_74627999',
      'RH.LehmerClasses.lehmer_lt_5970239999', 'RH.LehmerClasses.lehmer_lt_40299119999', 'RH.LehmerClasses.lehmer_lt_1117628927999'],
    draw(v) {
      const x = members[v.j - 1], inCls = RES.includes(x % MOD) && (x + 1) % 386871552000 === 0 && [19, 31, 48].includes(x % 49);
      let ok = inCls, what;
      if (v.j < 18) { const f = smallest(x); ok = ok && f > 1 && f < x && (x / f) * f === x && Number.isInteger(x / f); what = `${x} = ${f} · ${x / f}`; }
      else {
        const c1 = smallest(13125089) === 13125089, c2 = lucas(4357529549, 2, [2, 83, 13125089]), c3 = lucas(113740236287999, 17, [2, 31, 421, 4357529549]);
        ok = ok && x === BOUND && c1 && c2 && c3; what = `${x} prime: Lucas with 17, x − 1 = 2·31·421·4357529549; 4357529549 with 2, 4357529549 − 1 = 2²·83·13125089; 13125089 by trial division`;
      }
      const lg = Math.log10, P = plot(6, 14.6, 0, 1, 'log₁₀ x', '', {h: 220});
      BOUNDS.forEach(([b], i) => { P.line([[lg(b), 0.05], [lg(b), 0.35 + 0.06 * i]], C3, 1.5); if (i < 5) P.text(lg(b), 0.35 + 0.06 * i, String(b), 'middle', 0, -4); });
      members.forEach((m, i) => P.dot(lg(m), 0.75, i === 17 ? C2 : CM, i === v.j - 1 ? 7 : 3.5));
      P.text(lg(x), 0.75, 'x_' + v.j, 'middle', 0, 22).text(14.08, 0.92, 'the 18 members; the last, 113740236287999, is the bound', 'end', 0, 0);
      return {
        svg: P.svg('Members of the three classes, and the Lehmer bounds of the tree'),
        rows: [['x_j', String(x)], ['x_j mod 18956706048000', String(x % MOD)], ['(x_j + 1) / 386871552000', String((x + 1) / 386871552000)], ['x_j mod 49', x % 49], ['', what]],
        check: [ok, `member ${v.j} of InResidualClasses2187: ${what}; in the classes by its residues` + (v.j < 18 ? ' (not_prime_of_inResidualClasses2187_lt)' : ' (prime_113740236287999, prime_4357529549)')]
      };
    },
    note: 'A zero of τ(p) forces p ≡ −1 modulo 2¹¹, 3⁷, 5³ and 691 and p ≡ 19, 31, 48 modulo 49, so p lies in three classes modulo 18956706048000 (<code>tau_zero_residual2187</code>). ' +
      'The grey dots are their 17 members below the red one; each is composite, and the factor shown is found here by trial division (Lean uses one factor each, not always the least). ' +
      'The red dot, 113740236287999, is prime by the Lucas certificate of the file, recomputed here with exact modular powers. The orange ticks are the earlier bounds of the folder, one per new congruence. ' +
      'So <code>lehmer_lt_113740236287999</code>: τ(p) ≠ 0 below it, with no τ(p) computed. The folder’s file says it plainly: this is far below what computation of τ has reached, and the content is the mechanism.'
  });
})();
