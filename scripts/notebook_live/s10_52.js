(() => {
  // 10.52 item 4: a curve's zeta function. count p W n = #E(𝔽_{pⁿ}) (RH.CurveZeta.count), trace p W = p + 1 − #E(𝔽_p) (RH.CurveZeta.trace),
  // powerSum a q: 2, a, a·s₁ − q·s₀, … = αⁿ + βⁿ (RH.CurveZeta.powerSum); count_eq: #E(𝔽_{pⁿ}) = pⁿ + 1 − powerSum(a, p, n) (RH.CurveZeta.count_eq),
  // so the local zeta exp(Σ #E(𝔽_{pⁿ}) Xⁿ/n), X = p^{−s}, is (1 − X)⁻¹(1 − pX)⁻¹(1 − aX + pX²) (RH.CurveZeta.localZeta_eq).
  const CURVES = {
    '11a1: y² + y = x³ − x² − 10x − 20 (rank 0)': [[0, -1, 1, -10, -20], 11],
    '37a1: y² + y = x³ − x (rank 1)': [[0, 0, 1, -1, 0], 37],
    '389a1: y² + y = x³ + x² − 2x (rank 2)': [[0, 1, 1, -2, 0], 389],
    '5077a1: y² + y = x³ − 7x + 6 (rank 3)': [[0, 0, 1, -7, 6], 5077],
    '32a2: y² = x³ − x (congruent number 1)': [[0, 0, 0, -1, 0], 32]
  };
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
  const md = (a, p) => ((a % p) + p) % p;
  // 𝔽_{pⁿ} = 𝔽_p[t]/(f), n = 1, 2, 3; elements as coefficient arrays, encoded as integers in base p
  const field = (p, n) => {
    let red;                                            // t^n = Σ red[i] tⁱ
    if (n === 1) red = [];
    else if (n === 2) { let c = 2; const sq = new Set(); for (let y = 0; y < p; y++) sq.add(y * y % p); while (sq.has(c % p)) c++; red = [c % p, 0]; }
    else { outer: for (let A = 1; A < p; A++) for (let B = 1; B < p; B++) { let root = false; for (let x = 0; x < p; x++) if (md(x * x * x + A * x + B, p) === 0) { root = true; break; } if (!root) { red = [md(-B, p), md(-A, p), 0]; break outer; } } }
    const mul = (u, v) => { const c = new Array(2 * n - 1).fill(0); for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) c[i + j] += u[i] * v[j];
      for (let k = 2 * n - 2; k >= n; k--) { const h = c[k] % p; c[k] = 0; for (let i = 0; i < n; i++) c[k - n + i] += h * red[i]; }
      return c.slice(0, n).map(x => x % p); };
    const add = (u, v) => u.map((x, i) => (x + v[i]) % p), cst = a => [md(a, p), ...new Array(n - 1).fill(0)];
    const enc = u => u.reduce((s, x, i) => s + x * p ** i, 0), dec = k => Array.from({length: n}, (_, i) => Math.floor(k / p ** i) % p);
    return {q: p ** n, red: n === 1 ? [] : red, mul, add, cst, enc, dec};
  };
  const countPts = (co, p, n) => {
    // elements as base-p integers u0 + p·u1 + p²·u2; multiplication through the reduction t^n = Σ red[i] tⁱ, no allocation in the loops
    const F = field(p, n), q = F.q, red = F.red, A = new Int32Array(3), B = new Int32Array(3), C = new Float64Array(5);
    const put = (X, k) => { for (let i = 0; i < n; i++) { X[i] = k % p; k = (k - X[i]) / p; } };
    const mulk = (j, k) => { put(A, j); put(B, k); C.fill(0);
      for (let i = 0; i < n; i++) for (let l = 0; l < n; l++) C[i + l] += A[i] * B[l];
      for (let d = 2 * n - 2; d >= n; d--) { const h = C[d] % p; C[d] = 0; for (let i = 0; i < n; i++) C[d - n + i] += h * red[i]; }
      let r = 0; for (let i = n - 1; i >= 0; i--) r = r * p + (C[i] % p); return r; };
    const addk = (j, k) => { put(A, j); put(B, k); let r = 0; for (let i = n - 1; i >= 0; i--) r = r * p + ((A[i] + B[i]) % p); return r; };
    const cst = c => md(c, p);
    const [a1, a2, a3, a4, a6] = co.map(cst), sq = new Uint8Array(q);
    for (let k = 0; k < q; k++) sq[mulk(k, k)] = 1;
    let N = 1;
    for (let x = 0; x < q; x++) {
      const x2 = mulk(x, x), rhs = addk(addk(addk(mulk(x2, x), mulk(a2, x2)), mulk(a4, x)), a6), lin = addk(mulk(a1, x), a3);
      const R = addk(mulk(4 % p, rhs), mulk(lin, lin));                 // (2y + a₁x + a₃)² = 4(x³ + a₂x² + a₄x + a₆) + (a₁x + a₃)²
      N += R === 0 ? 1 : (sq[R] ? 2 : 0);
    }
    return N;
  };
  const powerSum = (a, q, n) => { let s0 = 2, s1 = a; if (n === 0) return 2; for (let m = 2; m <= n; m++) [s0, s1] = [s1, a * s1 - q * s0]; return s1; };
  const goodPrimes = N => { const r = []; for (let p = 3; p <= 47; p++) if (isP(p) && N % p !== 0) r.push(p); return r.slice(0, 12); };
  const angles = {};
  LIVE.add('10.52', {
    title: 'A curve’s zeta function from its point counts: #E(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ',
    formula: 'a = p + 1 − #E(𝔽_p), α + β = a, αβ = p;  #E(𝔽_{pⁿ}) counted over 𝔽_p[t]/(f) for n = 2, 3, as Σ_x (1 + χ(4(x³ + a₂x² + a₄x + a₆) + (a₁x + a₃)²)) + 1;  test against pⁿ + 1 − (αⁿ + βⁿ)',
    controls: [{k: 'E', label: 'curve', options: Object.keys(CURVES), value: '37a1: y² + y = x³ − x (rank 1)'}, {k: 'k', label: 'p, the k-th good odd prime', min: 1, max: 12, step: 1, value: 6}],
    lean: ['RH.CurveZeta.count_eq', 'RH.CurveZeta.count', 'RH.CurveZeta.trace', 'RH.CurveZeta.powerSum', 'RH.CurveZeta.localZeta_eq', 'RH.CurveZeta.norm_sq_root_le'],
    draw(v) {
      const [co, cond] = CURVES[v.E], ps = goodPrimes(cond), p = ps[v.k - 1];
      const c1 = countPts(co, p, 1), a = p + 1 - c1, c2 = countPts(co, p, 2), c3 = countPts(co, p, 3);
      const f2 = p ** 2 + 1 - powerSum(a, p, 2), f3 = p ** 3 + 1 - powerSum(a, p, 3);
      const disc = a * a - 4 * p, ar = a / 2, ai = Math.sqrt(Math.max(0, -disc)) / 2, normSq = disc <= 0 ? ar * ar + ai * ai : Math.max(((a + Math.sqrt(disc)) / 2) ** 2, ((a - Math.sqrt(disc)) / 2) ** 2);
      const ok = c2 === f2 && c3 === f3 && normSq <= p * p + p + 1;
      const key = v.E; if (!angles[key]) angles[key] = ps.map(q => { const t = q + 1 - countPts(co, q, 1); return [q, t / (2 * Math.sqrt(q))]; });
      const P = plot(-2.65, 2.65, -1.25, 1.25, 'Re α/√p', 'Im α/√p', {h: 320});
      P.line(range(0, 2 * Math.PI, 200).map(t => [Math.cos(t), Math.sin(t)]), CM, 1).line([[-1.4, 0], [1.4, 0]], CM, 0.6).line([[0, -1.15], [0, 1.15]], CM, 0.6);
      angles[key].forEach(([q, c]) => { const s = Math.sqrt(Math.max(0, 1 - c * c)); P.dot(c, s, CM, 2.5).dot(c, -s, CM, 2.5); });
      const nr = ar / Math.sqrt(p), ni = ai / Math.sqrt(p);
      P.dot(nr, ni, C1, 6).dot(nr, -ni, C2, 6).text(nr, ni, 'α', 'start', 8, -4).text(nr, -ni, 'β', 'start', 8, 12);
      return {
        svg: P.svg('Frobenius roots of the curve on the circle of radius sqrt p'),
        rows: [['p', p], ['#E(𝔽_p), a_p', `${c1}, ${a}`], ['α, β', `${fmt(ar, 4)} ± ${fmt(ai, 4)}i`], ['#E(𝔽_{p²}) counted, p² + 1 − (α² + β²)', `${c2}, ${f2}`],
          ['#E(𝔽_{p³}) counted, p³ + 1 − (α³ + β³)', `${c3}, ${f3}`], ['|α|², p² + p + 1', `${fmt(normSq, 4)}, ${p * p + p + 1}`]],
        check: [ok, `count_eq at p = ${p}: the points counted over 𝔽_{p²} (${c2}) and 𝔽_{p³} (${c3}) are p² + 1 − powerSum(a, p, 2) and p³ + 1 − powerSum(a, p, 3) with a = ${a} from 𝔽_p; ` +
          `norm_sq_root_le: |α|² = ${fmt(normSq, 4)} ≤ p² + p + 1`]
      };
    },
    note: 'The counts over 𝔽_p, 𝔽_{p²} and 𝔽_{p³} are made here by running x over the field and testing squares, the fields built as 𝔽_p[t] modulo an irreducible polynomial. ' +
      'The prime field fixes a and so α, β; the two larger counts are then predicted by count_eq and agree. The dots are α/√p at every good prime up to 47 (grey) and at p (blue, red); ' +
      'they sit on the unit circle, which is Hasse’s bound |α| = √p, drawn and not tested (Lean has the weaker |α|² ≤ p² + p + 1 from the count over 𝔽_{p²}, <code>norm_sq_root_le</code>). ' +
      'Proved in Lean: <code>count_eq</code> from the Tate module of the Fermat tree, so the local zeta has the shape of <code>localZeta_eq</code>; globally, the zeros on Re s = ½ and 3/2 and the poles on Re s = 1 come from three bodies of proof (<code>zeros_on_lines</code>, <code>poles_on_line</code>).'
  });

  // 10.52 item 5: Tunnell's genus. a_t(m) = [qᵐ] q∏(1 − q^{8j})(1 − q^{16j}) · Σ_y q^{t y²} (RH.CongruentNumber.tunnellSeries, etaSeries, thetaSeries);
  // for m odd, 2a_t(m) = R(t, 32; m) − R'(t; m), R(t, u; m) = #{x² + ty² + uz² = m} (RH.CongruentNumber.repCount),
  // R'(t; m) = #{tu² + (2v − w)² + 8w² = m}: the two classes of one genus (RH.CongruentNumber.two_mul_coeff_tunnellSeries_genus).
  const MMAX = 400;
  const series = t => { const e = new Array(MMAX + 1).fill(0); e[1] = 1;               // q ∏ (1 − q^{8j})(1 − q^{16j})
    for (let j = 1; 8 * j <= MMAX; j++) for (const k of [8 * j, 16 * j]) if (k <= MMAX) for (let i = MMAX; i >= k; i--) e[i] -= e[i - k];
    const th = new Array(MMAX + 1).fill(0); for (let y = -30; y <= 30; y++) if (t * y * y <= MMAX) th[t * y * y]++;
    const c = new Array(MMAX + 1).fill(0); for (let i = 0; i <= MMAX; i++) if (e[i]) for (let j = 0; i + j <= MMAX; j++) if (th[j]) c[i + j] += e[i] * th[j];
    return c; };
  const SER = {2: series(2), 4: series(4)};
  const R = (t, u, m) => { let k = 0; for (let x = -Math.floor(Math.sqrt(m)); x * x <= m; x++) { const Y = Math.floor(Math.sqrt((m - x * x) / t)); for (let y = -Y; y <= Y; y++) {
    const r = m - x * x - t * y * y; if (r < 0 || r % u) continue; const z = Math.round(Math.sqrt(r / u)); if (z * z * u === r) k += z ? 2 : 1; } } return k; };
  const Rp = (t, m) => { let k = 0; for (let w = -Math.floor(Math.sqrt(m / 8)); 8 * w * w <= m; w++) { const U = Math.floor(Math.sqrt((m - 8 * w * w) / t)); for (let u = -U; u <= U; u++) {
    const r = m - t * u * u - 8 * w * w; if (r < 0) continue; const s = Math.round(Math.sqrt(r)); if (s * s !== r) continue;
    for (const S of s ? [s, -s] : [0]) if ((S + w) % 2 === 0) k++; } } return k; };          // (2v − w) = S needs S ≡ w (mod 2)
  const sqfree = n => { for (let d = 2; d * d <= n; d++) if (n % (d * d) === 0) return false; return true; };
  LIVE.add('10.52', {
    title: 'Tunnell’s coefficient is half the difference of the two classes of one ternary genus',
    formula: 'a_t(m) = [qᵐ] q∏_{j≥1}(1 − q^{8j})(1 − q^{16j}) Σ_y q^{ty²};  R = #{x² + ty² + 32z² = m}, R′ = #{tu² + (2v − w)² + 8w² = m};  test 2a_t(m) = R − R′ for odd m ≤ M',
    controls: [{k: 't', label: 't', options: [2, 4], value: 2}, {k: 'M', label: 'M', min: 15, max: MMAX - 1, step: 2, value: 121}],
    lean: ['RH.CongruentNumber.two_mul_coeff_tunnellSeries_genus', 'RH.CongruentNumber.tunnellSeries', 'RH.CongruentNumber.etaSeries', 'RH.CongruentNumber.thetaSeries', 'RH.CongruentNumber.repCount'],
    draw(v) {
      const t = v.t, M = v.M, A = SER[t];
      let ok = true, first = '', zeros = [], amax = 1;
      const pts = [];
      for (let m = 1; m <= M; m += 2) {
        const r = R(t, 32, m), rp = Rp(t, m);
        if (2 * A[m] !== r - rp) { ok = false; first = first || ` (fails at m = ${m})`; }
        pts.push([m, A[m], r, rp]); amax = Math.max(amax, Math.abs(A[m]));
        if (A[m] === 0 && sqfree(m)) zeros.push(m);
      }
      const P = plot(0, M + 1, -amax * 1.15, amax * 1.15, 'm (odd)', 'a_t(m) = (R − R′)/2');
      P.line([[0, 0], [M + 1, 0]], CM, 1);
      pts.forEach(([m, a]) => { P.line([[m, 0], [m, a]], a ? C1 : C2, 2); if (!a && sqfree(m)) P.dot(m, 0, C2, 3); });
      const n = t === 2 ? 'n = m' : 'n = 2m';
      return {
        svg: P.svg('Tunnell coefficients as genus differences'),
        rows: [['t', t], [`a_t(${M}), R, R′`, `${A[M]}, ${R(t, 32, M)}, ${Rp(t, M)}`], ['odd m ≤ M tested', pts.length],
          [`squarefree odd m with a_t(m) = 0 (Tunnell: ${n} congruent)`, zeros.slice(0, 18).join(', ') + (zeros.length > 18 ? ', …' : '')]],
        check: [ok, `two_mul_coeff_tunnellSeries_genus for t = ${t}: 2a_t(m), read off the η–θ product, equals R(t, 32; m) − R′(t; m) at all ${pts.length} odd m ≤ ${M}${first}`]
      };
    },
    note: 'The bars are Tunnell’s coefficients a_t(m), computed from the product q∏(1 − q^{8j})(1 − q^{16j})·θ(q^t); each is also counted as half the difference of two ternary forms of one genus, the lattices {z even} and {x ≡ z mod 2} of x² + ty² + 8z², and the two agree at every odd m. ' +
      'Red dots: squarefree m with a_t(m) = 0, the n Tunnell’s criterion calls congruent (n = m for t = 2, n = 2m for t = 4). ' +
      'Proved in Lean, with no hypothesis: <code>two_mul_coeff_tunnellSeries_genus</code>; Tunnell’s criterion is a theorem for n ≡ 5, 6, 7 mod 8 and for primes ≡ 3 mod 8, and for all n it is equivalent to its vanishing half. ' +
      'Open in the tree: <code>GenusRatioFormula</code>, the special-value formula that would give Tunnell’s criterion for every squarefree n. Computed here: both sides.'
  });
})();
