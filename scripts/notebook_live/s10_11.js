(() => {
  const MATS = ['lineMatrix [[1,1,1,1],[0,1,2,3]]', 'four directions in the upper half plane'];
  const det2 = (u, v) => u[0] * v[1] - u[1] * v[0];

  LIVE.add('10.11', {
    title: "The Plücker relation, and the relation in Henry's Lemma 6.2, on a totally nonnegative 2 × 4 matrix",
    formula: 'Δᵢⱼ = det(column i, column j);  Plücker: Δ₀₂Δ₁₃ = Δ₀₁Δ₂₃ + Δ₀₃Δ₁₂;  Henry\'s display: Δ₀₂Δ₁₃ + Δ₀₃Δ₁₂ = Δ₀₁Δ₂₃;  ' +
      'columns (1, j) for lineMatrix, or (cos θⱼ, sin θⱼ) with θ₀ = 0.15, θⱼ = θⱼ₋₁ + gⱼ(π − 0.3)/3',
    controls: [{k: 'M', label: 'matrix', options: MATS, value: MATS[1]},
      {k: 'g1', label: 'gap g₁', min: 0, max: 1, step: 0.01, value: 0.7}, {k: 'g2', label: 'gap g₂', min: 0, max: 1, step: 0.01, value: 0.5},
      {k: 'g3', label: 'gap g₃', min: 0, max: 1, step: 0.01, value: 0.9}],
    lean: ['RH.GrassmannJoin.minor', 'RH.GrassmannJoin.plucker_three_term', 'RH.GrassmannJoin.grassmannPlucker', 'RH.GrassmannJoin.lineMatrix',
      'RH.GrassmannJoin.plucker_example', 'RH.GrassmannJoin.henry_relation_fails'],
    draw(v) {
      let cols;
      if (v.M === MATS[0]) cols = [[1, 0], [1, 1], [1, 2], [1, 3]];
      else { const th = [0.15]; [v.g1, v.g2, v.g3].forEach(g => th.push(th[th.length - 1] + g * (Math.PI - 0.3) / 3)); cols = th.map(t => [Math.cos(t), Math.sin(t)]); }
      const d = (i, j) => det2(cols[i], cols[j]);
      const L = d(0, 2) * d(1, 3), R = d(0, 1) * d(2, 3) + d(0, 3) * d(1, 2), H = d(0, 2) * d(1, 3) + d(0, 3) * d(1, 2), HR = d(0, 1) * d(2, 3);
      const sc = Math.max(1, ...cols.map(c => Math.abs(c[0]) + Math.abs(c[1])));
      const okP = Math.abs(L - R) <= 1e-12 * sc ** 4;
      const henryHolds = Math.abs(H - HR) <= 1e-12 * sc ** 4, okH = henryHolds === (Math.abs(d(0, 3) * d(1, 2)) <= 1e-12 * sc ** 4);
      const okEx = v.M !== MATS[0] || (L === 4 && R === 1 + 3 && H === 7 && HR === 1);
      const tnn = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]].every(([i, j]) => d(i, j) >= -1e-15);
      const ext = v.M === MATS[0] ? 3.4 : 1.2, P = plot(-ext * 1.6, ext * 1.6, -0.15 * ext, ext, 'first row', 'second row: the four columns as vectors');
      cols.forEach((c, i) => { P.line([[0, 0], c], [C1, C2, C3, CA][i], 2.5).dot(c[0], c[1], [C1, C2, C3, CA][i], 4).text(c[0], c[1], 'col ' + i, 'middle', 0, -8); });
      const tri = (i, j, col) => P.raw(`<polygon points="${P.X(0)},${P.Y(0)} ${P.X(cols[i][0])},${P.Y(cols[i][1])} ${P.X(cols[j][0])},${P.Y(cols[j][1])}" fill="${col}" opacity="0.12"/>`);
      tri(0, 3, C2); tri(1, 2, C2);
      const f = x => fmt(x, 4);
      return {svg: P.svg('Plücker relation'), rows: [
        ['Δ₀₁, Δ₀₂, Δ₀₃', [d(0, 1), d(0, 2), d(0, 3)].map(f).join(', ')], ['Δ₁₂, Δ₁₃, Δ₂₃', [d(1, 2), d(1, 3), d(2, 3)].map(f).join(', ')],
        ['totally nonnegative', String(tnn)], ['Plücker: Δ₀₂Δ₁₃ | Δ₀₁Δ₂₃ + Δ₀₃Δ₁₂', f(L) + ' | ' + f(R)],
        ["Henry's: Δ₀₂Δ₁₃ + Δ₀₃Δ₁₂ | Δ₀₁Δ₂₃", f(H) + ' | ' + f(HR)], ["Henry's left − right = 2Δ₀₃Δ₁₂", f(H - HR) + ' = ' + f(2 * d(0, 3) * d(1, 2))]],
        check: [okP && okH && okEx, 'plucker_three_term: Δ₀₂Δ₁₃ = Δ₀₁Δ₂₃ + Δ₀₃Δ₁₂ to 10⁻¹²; Henry\'s display holds only where Δ₀₃Δ₁₂ = 0 (here it ' + (henryHolds ? 'holds' : 'fails') + ')' +
          (v.M === MATS[0] ? '; plucker_example: 4 = 1 + 3; henry_relation_fails: 4 + 3 ≠ 1' : '')]};
    },
    note: 'The four columns of a 2 × 4 matrix, each minor Δᵢⱼ twice the area of the triangle on columns i and j. In the upper half plane in ' +
      'order, all six minors are nonnegative. The true three-term relation holds at every setting; the relation displayed in Henry\'s proof ' +
      'differs from it by 2Δ₀₃Δ₁₂ (the shaded pair), so it holds only when columns 1 and 2 are parallel (set g₂ = 0). Computed here; Lean ' +
      'proves the general exchange relation for maximal minors over any commutative ring (RH.GrassmannJoin.grassmannPlucker), the three-term ' +
      'relation, and the failure of Henry\'s display on lineMatrix (henry_relation_fails).'
  });

  // ---- the Euler product over a set of primes is an alternating sum over the Grassmann levels ----
  const PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29];

  LIVE.add('10.11', {
    title: 'The Euler product over a set of primes is the alternating sum of traces on the levels Gr(k, S)',
    formula: '∏_{p ∈ S} (1 − p^{−s}) against Σₖ (−1)ᵏ tr ∧ᵏ diag(p^{−s}) = Σₖ (−1)ᵏ eₖ, eₖ = Σ_{T ⊆ S, |T| = k} ∏_{p ∈ T} p^{−s};  ' +
      'four primes a < b < c < d: w_ac·w_bd against w_ab·w_cd + w_ad·w_bc with w_pq = (pq)^{−s}',
    controls: [{k: 'N', label: 'number of primes in S', min: 1, max: 10, step: 1, value: 6}, {k: 's', label: 's (real)', min: 0.2, max: 3, step: 0.05, value: 0.5}],
    lean: ['RH.Sections.eulerDet', 'RH.Sections.primeDiag', 'RH.GrassmannLevels.trace_compound_eq_sum_minors', 'RH.GrassmannLevels.eulerDet_eq_sum_trace_compound',
      'RH.GrassmannLevels.primes_weights_not_plucker'],
    draw(v) {
      const S = PR.slice(0, v.N), s = v.s, w = S.map(p => p ** (-s));
      const prod = w.reduce((a, x) => a * (1 - x), 1);
      const e = Array(S.length + 1).fill(0); e[0] = 1;                       // by the recursion eₖ ← eₖ + x·eₖ₋₁
      w.forEach(x => { for (let k = S.length; k >= 1; k--) e[k] += x * e[k - 1]; });
      const eb = Array(S.length + 1).fill(0);                                // by summing the principal minors of the diagonal over all T
      for (let T = 0; T < 1 << S.length; T++) { let pr = 1, c = 0; for (let i = 0; i < S.length; i++) if (T >> i & 1) { pr *= w[i]; c++; } eb[c] += pr; }
      const alt = e.reduce((a, x, k) => a + (k % 2 ? -x : x), 0);
      const okE = e.every((x, k) => Math.abs(x - eb[k]) <= 1e-12 * Math.max(1, x)), okAlt = Math.abs(alt - prod) <= 1e-12 * Math.max(1, ...e);
      let pl = '—', okPl = true;
      if (S.length >= 4) { const [a, b, c, d] = S, W = (p, q) => (p * q) ** (-s), Q = W(a, c) * W(b, d), R2 = W(a, b) * W(c, d) + W(a, d) * W(b, c);
        okPl = Math.abs(R2 - 2 * Q) <= 1e-12 * R2 && Q > 0; pl = fmt(Q, 8) + ' against ' + fmt(R2, 8) + ' = 2·' + fmt(Q, 8); }
      const ym = Math.max(...e) * 1.15, P = plot(-0.6, S.length + 0.6, -ym, ym, 'level k (the Grassmannian Gr(k, S))', '(−1)ᵏ e_k (bars), the running alternating sum (line), ∏(1 − p⁻ˢ) (dashed)');
      let g = '';
      e.forEach((x, k) => { const y = k % 2 ? -x : x, y0 = P.Y(0), y1 = P.Y(y); g += `<rect x="${P.X(k - 0.3)}" y="${Math.min(y0, y1)}" width="${P.X(k + 0.3) - P.X(k - 0.3)}" height="${Math.abs(y1 - y0)}" fill="${k % 2 ? C2 : C1}" opacity="0.5"/>`; });
      P.raw(g).line([[-0.6, 0], [S.length + 0.6, 0]], CM, 1).line([[-0.6, prod], [S.length + 0.6, prod]], CA, 1.5, '6 4');
      let run = 0; P.line(e.map((x, k) => [k, (run += k % 2 ? -x : x)]), C3, 2.5);
      return {svg: P.svg('Grassmann levels of the Euler product'), rows: [
        ['S', '{' + S.join(', ') + '}'], ['∏(1 − p⁻ˢ)', fmt(prod, 10)], ['Σ (−1)ᵏ eₖ', fmt(alt, 10)],
        ['e₀ … e_N', e.map(x => fmt(x, 4)).join(', ')], ['Plücker test of the weights (first four primes)', pl]],
        check: [okE && okAlt && okPl, `trace_compound_eq_sum_minors: each eₖ by the recursion equals the sum over all ${1 << S.length} subsets; ` +
          `eulerDet_eq_sum_trace_compound: ∏(1 − p^{−s}) = Σ(−1)ᵏeₖ to 10⁻¹²` + (S.length >= 4 ? '; primes_weights_not_plucker: the three-term relation would need Q = 2Q with Q ≠ 0' : '')]};
    },
    note: 'The torus element diag(p^{−s}) acts on the Plücker coordinates of Gr(k, S) with weights ∏_{p ∈ T} p^{−s}; its trace there is eₖ, and ' +
      'the Euler product over S is the alternating sum of these traces, level by level. The last row shows why the trace is not the value at a ' +
      'point: the weights would have to satisfy the three-term Plücker relation, which turns into Q = 2Q. Computed here; Lean proves both ' +
      'statements for every finite set of primes and every complex s (RH.GrassmannLevels.eulerDet_eq_sum_trace_compound, primes_weights_not_plucker).'
  });
})();
