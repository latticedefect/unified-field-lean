(() => {
  // 10.35 The rest of PlaneJoins.
  // Cell 1: every nondegenerate quadric of even rank 2k over F_p, p odd (RH.PlaneJoins.quadric_count):
  //   p·#{x : Σ wᵢ xᵢ² = c} = p^{2k} + ν(c)·p^k·χ((−1)^k Π wᵢ), ν(0) = p − 1, ν(c) = −1 otherwise, χ the quadratic character;
  //   split (χ = 1): (p^k − 1)(p^{k−1} + 1) = (p − 1)·photonCount(2k, p) nonzero zeros; nonsplit: (p^k + 1)(p^{k−1} − 1).
  // Cell 2: the three walls of the billiard AE₃ (AE3Star.lean): reflAE3 i = 1 − (row i of the Cartan matrix), coxAE3 = s₀s₁s₂.
  const photonCount = (n, p) => { let s = 0; for (let j = 0; j < n - 1; j++) s += p ** j; return s + p ** (n / 2 - 1); };
  const legendre = (a, p) => { a = ((a % p) + p) % p; if (!a) return 0; let r = 1, b = a, e = (p - 1) / 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r === 1 ? 1 : -1; };
  const nonres = p => { for (let a = 2; a < p; a++) if (legendre(a, p) === -1) return a; };
  function counts(p, w) {                   // N(c) for c in F_p, coordinate by coordinate
    let d = new Array(p).fill(0); d[0] = 1;
    w.forEach(wi => { const nd = new Array(p).fill(0); for (let t = 0; t < p; t++) if (d[t]) for (let y = 0; y < p; y++) nd[(t + wi * y * y) % p] += d[t]; d = nd; });
    return d;
  }

  LIVE.add('10.35', {
    title: 'Points on a quadric of even rank over F_p, split and non-split, and the lines on it',
    formula: 'N(c) = #{x ∈ F_pⁿ : Σ wᵢ xᵢ² = c}, counted one coordinate at a time;  n = 2k:  p·N(c) = p^{2k} + ν(c)·p^k·χ((−1)^k·Π wᵢ), ν(0) = p − 1, ν(c ≠ 0) = −1;  ' +
      'split: N(0) − 1 = (p − 1)·photonCount(2k, p) = (p − 1)·p^{k−1}·Σ_{j<k} 2cosh(j log p);  non-split: N(0) − 1 = (p^k + 1)(p^{k−1} − 1)',
    controls: [{k: 'p', label: 'prime p', options: [3, 5, 7, 11, 13], value: 5}, {k: 'n', label: 'rank n', min: 2, max: 12, step: 2, value: 6},
      {k: 'f', label: 'form', options: ['x₁² + … + xₙ²', 'a·x₁² + x₂² + … (a a non-square)'], value: 'x₁² + … + xₙ²'},
      {k: 'c', label: 'value c', min: 0, max: 12, step: 1, value: 0}],
    lean: ['RH.PlaneJoins.quadric_count', 'RH.PlaneJoins.nuQ', 'RH.PlaneJoins.split_count', 'RH.PlaneJoins.nonsplit_count', 'RH.PlaneJoins.photonCount_sum_cosh', 'RH.ShtukaFamily.photonCount'],
    draw(v) {
      const p = v.p, n = v.n, k = n / 2, c = v.c % p, a = nonres(p);
      const w = new Array(n).fill(1); if (!v.f.startsWith('x₁²')) w[0] = a;
      const det = w.reduce((s, x) => s * x, 1), chi = legendre((k % 2 ? -1 : 1) * det, p), N = counts(p, w);
      let ok = true;
      for (let t = 0; t < p; t++) { const nu = t === 0 ? p - 1 : -1; if (p * N[t] !== p ** (2 * k) + nu * p ** k * chi) ok = false; }
      const nz = N[0] - 1;
      let what;
      if (chi === 1) {
        const pc = photonCount(n, p); let ch = 0; for (let j = 0; j < k; j++) ch += 2 * Math.cosh(j * Math.log(p));
        if (nz !== (p ** k - 1) * (p ** (k - 1) + 1) || nz !== (p - 1) * pc || Math.abs(p ** (k - 1) * ch / pc - 1) > 1e-12) ok = false;
        what = `split_count: χ = +1, N(0) − 1 = ${nz} = (p^k − 1)(p^{k−1} + 1) = (p − 1)·photonCount(${n}, ${p}); photonCount_sum_cosh: ${pc} = p^{k−1}·Σ_{j<k} 2cosh(j log p)`;
      } else {
        if (nz !== (p ** k + 1) * (p ** (k - 1) - 1)) ok = false;
        what = `nonsplit_count: χ = −1, N(0) − 1 = ${nz} = (p^k + 1)(p^{k−1} − 1)`;
      }
      const base = p ** (n - 1), ys = N.map(x => x / base), lo = Math.min(...ys) - 0.15, hi = Math.max(...ys) + 0.15;
      const P = plot(-0.7, p - 0.3, Math.min(0.6, lo), Math.max(1.4, hi), 'value c ∈ F_p', 'N(c) / p^{n−1}');
      let bars = '';
      ys.forEach((y, t) => { const x0 = P.X(t - 0.33), x1 = P.X(t + 0.33), y0 = P.Y(1), y1 = P.Y(y);
        bars += `<rect x="${x0}" y="${Math.min(y0, y1)}" width="${x1 - x0}" height="${Math.max(1, Math.abs(y1 - y0))}" fill="${t === c ? C2 : C1}" opacity="${t === c ? 0.9 : 0.55}"/>`; });
      P.raw(bars).line([[-0.7, 1], [p - 0.3, 1]], CM, 1, '4 4');
      [0, 1].forEach(z => { const nu = z ? -1 : p - 1, val = (p ** (2 * k) + nu * p ** k * chi) / p / base; P.line(z ? [[0.6, val], [p - 0.3, val]] : [[-0.4, val], [0.4, val]], CA, 2); });
      const rows = [['form', w.map((x, i) => (x === 1 ? '' : x + '·') + 'x' + (i + 1) + '²').join(' + ')], ['(−1)^k det, χ', `${(k % 2 ? -1 : 1) * det}, ${chi === 1 ? '+1 (split)' : '−1 (non-split)'}`],
        [`N(${c})`, String(N[c])], ['formula (p^{2k} + ν p^k χ)/p', String((p ** (2 * k) + (c ? -1 : p - 1) * p ** k * chi) / p)],
        ['nonzero zeros N(0) − 1', String(nz)], ['isotropic lines (N(0) − 1)/(p − 1)', String(nz / (p - 1))]];
      return {svg: P.svg('Counts of a quadric over a finite field'), rows,
        check: [ok, `quadric_count at p = ${p}, n = ${n}: the counted N(c) satisfy p·N(c) = p^{2k} + ν(c)p^kχ at every c ∈ F_${p}; ` + what]};
    },
    note: 'The bars are the number of solutions of Σ wᵢxᵢ² = c over F_p, divided by p^{n−1}, counted coordinate by coordinate in the browser; the short lines are the formula, one value at c = 0 and one for every c ≠ 0. ' +
      'Whether the quadric is split is decided by one sign, χ((−1)^k det): sums of squares are split when that is a square, and a non-square coefficient turns it. On a split quadric the isotropic lines are photonCount(n, p), the row sum of every genus table, and photonCount is a sum of the traces 2cosh(j log p) of boosts. ' +
      'Lean proves the count for every nondegenerate quadric of even rank in odd characteristic (RH.PlaneJoins.quadric_count), through an orthogonal basis and Jacobsthal sums.'
  });

  // ---- the walls of AE₃ ----
  const A = [[2, -2, 0], [-2, 2, -1], [0, -1, 2]];
  const I3 = () => [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
  const mm = (X, Y) => X.map((r, i) => Y[0].map((_, j) => r.reduce((s, x, k) => s + x * Y[k][j], 0)));
  const madd = (X, Y, a = 1) => X.map((r, i) => r.map((x, j) => x + a * Y[i][j]));
  const tr = X => X[0][0] + X[1][1] + X[2][2], T = X => X[0].map((_, j) => X.map(r => r[j]));
  const eq = (X, Y) => X.every((r, i) => r.every((x, j) => x === Y[i][j]));
  const refl = i => I3().map((r, a) => r.map((x, b) => x - (a === i ? A[i][b] : 0)));
  const S = [refl(0), refl(1), refl(2)], C = mm(mm(S[0], S[1]), S[2]), SH = mm(S[0], S[1]);
  const mpow = (X, n) => { let R = I3(); for (let i = 0; i < n; i++) R = mm(R, X); return R; };
  const phi = (1 + Math.sqrt(5)) / 2, lucas = n => { let a = 2, b = 1; for (let i = 0; i < n; i++) [a, b] = [b, a + b]; return a; };
  const WORDS = {'one wall s₀ (a reflection)': S[0], 'two walls s₀s₁ (a shear)': SH, 'three walls s₀s₁s₂ (a boost)': C};
  const size = X => Math.max(...X.flat().map(Math.abs));

  LIVE.add('10.35', {
    title: 'One, two and three walls of the billiard AE₃: a reflection, a shear, a boost of rapidity 2 log φ',
    formula: 'Cartan matrix A = [[2, −2, 0], [−2, 2, −1], [0, −1, 2]];  sᵢ = 1 − (row i of A);  C = s₀s₁s₂ = [[3, 0, −2], [2, 0, −1], [0, 1, −1]];  ' +
      'growth of the largest entry of Wⁿ for W = s₀, s₀s₁, s₀s₁s₂;  (C + 1)(C² − 3C + 1) = 0, C·(2φ², φ² + 1, 1) = φ²·(2φ², φ² + 1, 1)',
    controls: [{k: 'w', label: 'word', options: Object.keys(WORDS), value: 'three walls s₀s₁s₂ (a boost)'}, {k: 'n', label: 'power n', min: 0, max: 14, step: 1, value: 6}],
    lean: ['RH.PlaneJoins.cartanAE3Z', 'RH.PlaneJoins.reflAE3', 'RH.PlaneJoins.coxAE3', 'RH.PlaneJoins.coxAE3_eq', 'RH.PlaneJoins.coxAE3_isometry',
      'RH.PlaneJoins.coxAE3_golden', 'RH.PlaneJoins.walls_one_two', 'RH.PlaneJoins.coxAE3_eigen', 'RH.PlaneJoins.coxAE3_rapidity', 'RH.PlaneJoins.coxAE3_infinite_order'],
    draw(v) {
      const W = WORDS[v.w], n = v.n, Wn = mpow(W, n), ns = range(0, 14, 14);
      let ok = eq(C, [[3, 0, -2], [2, 0, -1], [0, 1, -1]]) && S.every(s => eq(mm(s, s), I3()));
      const D = madd(SH, I3(), -1), D2 = mm(D, D), D3 = mm(D2, D);
      ok = ok && D3.flat().every(x => x === 0) && D2.flat().some(x => x !== 0);
      ok = ok && eq(mm(mm(T(C), A), C), A) && eq(mm(mm(T(Wn), A), Wn), A);
      ok = ok && mm(madd(C, I3()), madd(madd(mm(C, C), C, -3), I3())).flat().every(x => x === 0);
      const ev = [2 * phi * phi, phi * phi + 1, 1], Cv = C.map(r => r.reduce((s, x, j) => s + x * ev[j], 0));
      ok = ok && Cv.every((x, i) => Math.abs(x - phi * phi * ev[i]) < 1e-12) && Math.abs(Math.cosh(2 * Math.log(phi)) - 1.5) < 1e-12;
      for (let k = 1; k <= 14; k++) { const Ck = mpow(C, k); if (tr(Ck) !== (k % 2 ? -1 : 1) + lucas(2 * k) || eq(Ck, I3())) ok = false; }
      const curves = Object.entries(WORDS).map(([name, X]) => [name, ns.map(k => [k, Math.log10(size(mpow(X, k)))])]);
      const P = plot(0, 14, -0.2, 6.2, 'power n', 'log₁₀ of the largest entry of Wⁿ');
      P.line([[0, 0], [14, 14 * 2 * Math.log10(phi)]], CM, 1, '5 4').text(13, 13 * 2 * Math.log10(phi), 'slope 2 log₁₀ φ', 'end', -6, -8);
      curves.forEach(([name, pts], i) => { const sel = name === v.w; P.line(pts, [C1, C3, C2][i], sel ? 2.6 : 1.4, sel ? '' : '3 3'); if (sel) P.dot(n, pts[n][1], [C1, C3, C2][i], 6); });
      const rows = [['Wⁿ', '[' + Wn.map(r => '[' + r.join(', ') + ']').join(', ') + ']'], ['trace of Wⁿ', String(tr(Wn))],
        ['for C: (−1)ⁿ + L₂ₙ', String((n % 2 ? -1 : 1) + lucas(2 * n))], ['eigenvalues of C', `−1, φ² = ${fmt(phi * phi, 6)}, φ⁻² = ${fmt(1 / (phi * phi), 6)}`]];
      return {svg: P.svg('Growth of words in the walls of AE3'), rows,
        check: [ok, `walls_one_two: sᵢ² = 1 and (s₀s₁ − 1)³ = 0 ≠ (s₀s₁ − 1)²; coxAE3_eq: s₀s₁s₂ = [[3, 0, −2], [2, 0, −1], [0, 1, −1]]; coxAE3_isometry: Cᵀ A C = A, and Wⁿᵀ A Wⁿ = A for the word shown at n = ${n}; ` +
          `coxAE3_golden: (C + 1)(C² − 3C + 1) = 0; coxAE3_eigen: C·(2φ², φ² + 1, 1) = φ²·(2φ², φ² + 1, 1) to 10⁻¹²; coxAE3_infinite_order: Cᵏ ≠ 1 and tr Cᵏ = (−1)ᵏ + L₂ₖ for k ≤ 14`]};
    },
    note: 'The billiard of three scale factors has three walls. One wall is a reflection: its powers repeat. Two walls make a shear: (s₀s₁ − 1)³ = 0, so its powers grow like n². Three walls make the Coxeter element, a boost: its powers grow like φ²ⁿ, the dashed slope. ' +
      'These are the same three kinds of move as the Kneser step (shear, boost, shear), and the boost has the rapidity 2 log φ of the golden clock of E8 → H4. The browser multiplies the integer matrices; Lean checks the identities by kernel computation (RH.PlaneJoins.coxAE3_golden and the rest).'
  });
})();
