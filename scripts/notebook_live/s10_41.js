(() => {
  // 10.41 The ladder of number systems: one Hecke eigenvalue at ranks 2, 4, 8.
  // Counts, all by enumeration of lattice vectors:
  //   Gaussian integers of norm n: #{(a, b) in Z^2 : a^2 + b^2 = n}                       (RH.PictureJoins.gaussCount)
  //   Hurwitz quaternions of norm n: r4(4n) = #{v in Z^4 : |v|^2 = 4n}                      (RH.DLadder.Four.card_S)
  //   E8 vectors of norm 2n: #{v in Z^8 : v^T E8 v = 2n} (RH.DLadder.rE8), counted in the coordinates D8 ∪ (D8 + ½·1),
  //   which the Bourbaki simple roots identify with (Z^8, Cartan form E8): their Gram matrix is checked below.
  const ODD = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
  const NMAX = 100;
  const theta = N => { const t = new Array(N + 1).fill(0); for (let x = -Math.floor(Math.sqrt(N)); x * x <= N; x++) t[x * x]++; return t; };
  const mul = (a, b, N) => { const c = new Array(N + 1).fill(0); for (let i = 0; i <= N; i++) if (a[i]) for (let j = 0; i + j <= N; j++) if (b[j]) c[i + j] += a[i] * b[j]; return c; };
  const pow = (a, k, N) => { let r = new Array(N + 1).fill(0); r[0] = 1; for (let i = 0; i < k; i++) r = mul(r, a, N); return r; };
  // the tables, computed once
  const gauss = new Array(NMAX + 1).fill(0);
  for (let a = -10; a <= 10; a++) for (let b = -10; b <= 10; b++) { const n = a * a + b * b; if (n <= NMAX) gauss[n]++; }
  const th4 = pow(theta(4 * NMAX), 4, 4 * NMAX), hur = n => th4[4 * n];
  const th8 = pow(theta(2 * NMAX), 8, 2 * NMAX);
  // odd coordinates y = ±(2k+1): weight t = (y^2 − 1)/8 and the residue of y mod 4; eight of them, Σy ≡ 0 mod 4
  const T = NMAX;
  let odd = Array.from({length: T + 1}, () => [0, 0, 0, 0]); odd[0][0] = 1;
  const one = Array.from({length: T + 1}, () => [0, 0, 0, 0]);
  for (let y = -41; y <= 41; y += 2) { const t = (y * y - 1) / 8; if (t <= T) one[t][((y % 4) + 4) % 4]++; }
  for (let c = 0; c < 8; c++) {
    const nx = Array.from({length: T + 1}, () => [0, 0, 0, 0]);
    for (let i = 0; i <= T; i++) for (let r = 0; r < 4; r++) if (odd[i][r]) for (let j = 0; i + j <= T; j++) for (let s = 0; s < 4; s++) if (one[j][s]) nx[i + j][(r + s) % 4] += odd[i][r] * one[j][s];
    odd = nx;
  }
  const e8 = n => th8[2 * n] + (n >= 1 ? odd[n - 1][0] : 0);
  // Bourbaki's simple roots of E8, doubled, and Mathlib's Cartan matrix CartanMatrix.E₈
  const R2 = [[1, -1, -1, -1, -1, -1, -1, 1], [2, 2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0],
    [0, 0, -2, 2, 0, 0, 0, 0], [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0]];
  const CART = [[2, 0, -1, 0, 0, 0, 0, 0], [0, 2, 0, -1, 0, 0, 0, 0], [-1, 0, 2, -1, 0, 0, 0, 0], [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0], [0, 0, 0, 0, 0, -1, 2, -1], [0, 0, 0, 0, 0, 0, -1, 2]];
  let gramOk = true;
  for (let i = 0; i < 8; i++) for (let j = 0; j < 8; j++) { let s = 0; for (let k = 0; k < 8; k++) s += R2[i][k] * R2[j][k]; if (s !== 4 * CART[i][j]) gramOk = false; }
  // det of the Cartan matrix by Bareiss (exact in integers): 1 means the roots are a basis of D8 ∪ (D8 + ½·1)
  const det = (() => { const A = CART.map(r => r.slice()); let prev = 1;
    for (let k = 0; k < 7; k++) for (let i = k + 1; i < 8; i++) { for (let j = k + 1; j < 8; j++) A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev; A[i][k] = 0; if (i === 7) prev = A[k][k]; }
    return A[7][7]; })();
  const chi4 = n => n % 2 === 0 ? 0 : (n % 4 === 1 ? 1 : -1);
  LIVE.add('10.41', {
    title: 'One Hecke eigenvalue up the ladder: ℤ[i], the Hurwitz quaternions, E8',
    formula: 'r₂(p) = #{a² + b² = p} = 4(1 + χ₄(p)),  r_H(p) = #{v ∈ ℤ⁴ : |v|² = 4p} = 24(1 + p),  r_E8(p) = #{v : vᵀE₈v = 2p} = 240(1 + p³); ' +
      'drawn: log₁₀ r_D(n)/r_D(1) for 1 ≤ n ≤ 100, each count by enumerating lattice vectors',
    controls: [{k: 'k', label: 'p, the k-th odd prime', min: 1, max: ODD.length, step: 1, value: 4}],
    lean: ['RH.PictureJoins.ladder_hecke', 'RH.PictureJoins.ladder_units', 'RH.PictureJoins.gaussCount', 'RH.DLadder.Four.card_S', 'RH.DLadder.rE8', 'RH.DLadder.rE8_eq'],
    draw(v) {
      const p = ODD[v.k - 1];
      const g1 = gauss[1], h1 = hur(1), e1 = e8(1), gp = gauss[p], hp = hur(p), ep = e8(p);
      const ok = g1 === 4 && h1 === 24 && e1 === 240 && gp === g1 * (1 + chi4(p)) && hp === h1 * (1 + p) && ep === e1 * (1 + p ** 3) && gramOk && det === 1;
      const top = Math.log10(1 + NMAX ** 3) + 0.4;
      const P = plot(0, NMAX, -0.2, top, 'n', 'log₁₀ (count at norm n) / (count at norm 1)');
      const ser = [[n => gauss[n] / 4, C3, 'ℤ[i]'], [n => hur(n) / 24, C1, 'Hurwitz'], [n => e8(n) / 240, C2, 'E8']];
      P.line(range(1, NMAX, 200).map(x => [x, Math.log10(1 + x)]), C1, 1, '4 4').line(range(1, NMAX, 200).map(x => [x, Math.log10(1 + x ** 3)]), C2, 1, '4 4');
      ser.forEach(([f, c]) => { for (let n = 1; n <= NMAX; n++) { const r = f(n); if (r > 0) P.dot(n, Math.log10(r), c, 2.2); } });
      P.line([[p, -0.2], [p, top]], CM, 1, '2 3');
      ser.forEach(([f, c, nm]) => { const r = f(p); if (r > 0) P.dot(p, Math.log10(r), c, 5).text(p, Math.log10(r), nm, 'start', 7, 4); });
      P.text(NMAX, Math.log10(1 + NMAX ** 3), '1 + n³', 'end', -4, -6).text(NMAX, Math.log10(1 + NMAX), '1 + n', 'end', -4, -6);
      return {
        svg: P.svg('Counts of the three rungs divided by their units'),
        rows: [['p', p], ['χ₄(p)', chi4(p)], ['Gaussian integers of norm p', `${gp} = 4 · ${1 + chi4(p)}`], ['Hurwitz quaternions of norm p', `${hp} = 24 · ${1 + p}`],
          ['E8 vectors of norm 2p', `${ep} = 240 · ${1 + p ** 3}`], ['units (norm 1)', `${g1}, ${h1}, ${e1}`], ['Gram of the simple roots = Cartan E₈, det', `${gramOk ? 'yes' : 'no'}, ${det}`]],
        check: [ok, `ladder_hecke at p = ${p}: the enumerated counts are ${gp}, ${hp}, ${ep}, equal to the counts at norm 1 (${g1}, ${h1}, ${e1}, ladder_units) times 1 + χ₄(p), 1 + p, 1 + p³; ` +
          `the doubled Bourbaki roots have Gram matrix 4·E₈ and det E₈ = ${det}, so the D₈ ∪ (D₈ + ½) count is rE8`]
      };
    },
    note: 'Each dot is a count of lattice vectors done here, divided by the units of its rung: Gaussian integers (orange), Hurwitz quaternions (blue), vectors of E8 (red). ' +
      'At a prime the dots sit on the dashed curves 1 + n and 1 + n³ (and at 0 or 2 for ℤ[i]); between primes they sit above, where the count is a divisor sum. ' +
      'Proved in Lean: <code>ladder_hecke</code>, the three counts at an odd prime as units times 1 + χ(p)p^{D/2−1}, from <code>two_squares_count</code>, <code>card_S_prime\'</code> and <code>rE8_eq</code>; the file calls it the three counts read side by side. ' +
      'Computed only here: the enumeration, and the change of coordinates from the Cartan form to D₈ ∪ (D₈ + ½), tested by the Gram matrix.'
  });
})();
