(() => {
  // 10.29 The rank proof's local model: the graphs of Frobenius powers on C × C.
  // graphNum t: T₀ = 2, T₁ = t, T_{j+2} = t T_{j+1} − T_j (RH.BsdRank.graphNum); the form Σ c_i c_k T_{|i−k|} on M graphs;
  // GraphPositive t ⟺ t² ≤ 4 (graphPositive_iff); at t = a/√p this is a² ≤ 4p (ramanujan_iff_graphPositive).
  const graphNum = (t, J) => { const T = [2, t]; for (let j = 2; j <= J; j++) T.push(t * T[j - 1] - T[j - 2]); return T; };
  // smallest eigenvalue of a symmetric matrix, cyclic Jacobi
  function minEig(A) {
    const n = A.length, a = A.map(r => r.slice());
    for (let sweep = 0; sweep < 60; sweep++) {
      let off = 0;
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j];
      if (off < 1e-22) break;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
        if (Math.abs(a[p][q]) < 1e-300) continue;
        const th = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
        for (let k = 0; k < n; k++) { const akp = a[k][p], akq = a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq; }
        for (let k = 0; k < n; k++) { const apk = a[p][k], aqk = a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk; }
      }
    }
    return Math.min(...a.map((r, i) => r[i]));
  }
  const gram = (t, M) => { const T = graphNum(t, M); return Array.from({length: M}, (_, i) => Array.from({length: M}, (_, k) => T[Math.abs(i - k)])); };

  LIVE.add('10.29', {
    title: 'The graphs of Frobenius are positive exactly inside Ramanujan\'s bound a² ≤ 4p',
    formula: 'T₀ = 2, T₁ = t, T_{j+2} = t·T_{j+1} − T_j with t = a/√p;  the form Q(c) = Σ_{i,k<M} c_i c_k T_{|i−k|} on M graphs;  ' +
      'λ_min = least eigenvalue of [T_{|i−k|}], computed;  at |t| ≤ 2, T_j = 2cos(jθ), cos θ = t/2',
    controls: [{k: 'p', label: 'prime p', options: [2, 3, 5, 7, 11, 13], value: 5},
      {k: 'a', label: 'trace a', min: -9, max: 9, step: 0.05, value: 3.2},
      {k: 'M', label: 'graphs M', min: 2, max: 12, step: 1, value: 6}],
    lean: ['RH.BsdRank.graphNum', 'RH.BsdRank.GraphPositive', 'RH.BsdRank.graphPositive_iff', 'RH.BsdRank.ramanujan_iff_graphPositive', 'RH.BsdRank.graphNum_two_cos'],
    draw(v) {
      const p = v.p, a = v.a, M = v.M, sp = Math.sqrt(p), t = a / sp, edge = 2 * sp;
      const xs = range(-9, 9, 240), ys = xs.map(x => minEig(gram(x / sp, M)));
      const lam = minEig(gram(t, M)), T = graphNum(t, M);
      const ylo = Math.max(-6, Math.min(...ys)), yhi = Math.max(...ys) + 0.3;
      const P = plot(-9, 9, ylo, yhi, 'trace a', 'least eigenvalue of [T_|i−k|] on M graphs');
      P.line([[-9, 0], [9, 0]], CM, 1).line([[edge, ylo], [edge, yhi]], C3, 1.5, '4 4').line([[-edge, ylo], [-edge, yhi]], C3, 1.5, '4 4')
        .text(edge, yhi, 'a = 2√p', 'start', 4, 12).line(xs.map((x, i) => [x, ys[i]]), CA, 2).dot(a, Math.max(ylo, lam), lam >= -1e-9 ? C1 : C2, 6);
      const inside = a * a <= 4 * p;
      let ok;
      if (inside) {
        const th = Math.acos(t / 2);
        ok = lam >= -1e-9 && T.every((x, j) => Math.abs(x - 2 * Math.cos(j * th)) < 1e-9 * (1 + Math.abs(x)));
      } else {
        const q2 = [4 + 2 * t, 4 - 2 * t];               // Q at c = (1, 1) and (1, −1), the two graphs of the proof
        ok = lam < 0 && Math.min(...q2) < 0;
      }
      const rows = [['t = a/√p', fmt(t, 5)], ['a² and 4p', fmt(a * a, 4) + ' and ' + 4 * p],
        ['T₀ … T₅', T.slice(0, 6).map(x => fmt(x, 3)).join(', ')], ['least eigenvalue on ' + M + ' graphs', fmt(lam, 6)],
        [inside ? 'angle θ = arccos(t/2)' : 'two graphs: Q(1, 1), Q(1, −1)', inside ? fmt(Math.acos(t / 2), 5) : fmt(4 + 2 * t, 4) + ', ' + fmt(4 - 2 * t, 4)]];
      return {svg: P.svg('Positivity of the Frobenius graphs against the trace'), rows,
        check: [ok, inside ? `ramanujan_iff_graphPositive at p = ${p}, a = ${fmt(a, 2)}: a² ≤ 4p, and the form on ${M} graphs has least eigenvalue ${fmt(lam, 6)} ≥ 0; graphNum_two_cos: T_j = 2cos(jθ) for j ≤ ${M}`
          : `ramanujan_iff_graphPositive at p = ${p}, a = ${fmt(a, 2)}: a² > 4p, and positivity fails, as in the proof, already on two graphs: Q(1, ±1) = 4 ± 2t has the negative value ${fmt(Math.min(4 + 2 * t, 4 - 2 * t), 4)}; on ${M} graphs the least eigenvalue is ${fmt(lam, 4)} < 0`]};
    },
    note: 'The curve is the least eigenvalue of the M × M matrix of normalised intersection numbers T_{|i−k|} of the graphs of Frobenius powers, computed in the browser for every trace a on the axis. ' +
      'It is nonnegative exactly between the dashed lines a = ±2√p, the light cone, and it goes negative outside for every M ≥ 2. Lean proves the equivalence for every number of graphs at once ' +
      '(RH.BsdRank.graphPositive_iff, ramanujan_iff_graphPositive), by writing the form as 2((Σ c_i cos iθ)² + (Σ c_i sin iθ)²); the browser shows it for M ≤ 12.'
  });
})();
