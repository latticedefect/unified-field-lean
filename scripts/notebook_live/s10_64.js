(() => {
  // small 3-regular ferromagnets: every edge has coupling +1, as the Hecke step couples a lattice to its p + 1 = 3 sublattices at p = 2
  const edges = {
    'K₄': [4, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]],
    'K₃,₃': [6, [[0, 3], [0, 4], [0, 5], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5]]],
    'cube': [8, [[0, 1], [1, 3], [3, 2], [2, 0], [4, 5], [5, 7], [7, 6], [6, 4], [0, 4], [1, 5], [2, 6], [3, 7]]],
    'Petersen': [10, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [0, 5], [1, 6], [2, 7], [3, 8], [4, 9], [5, 7], [7, 9], [9, 6], [6, 8], [8, 5]]],
    'two K₄': [8, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [4, 5], [4, 6], [4, 7], [5, 6], [5, 7], [6, 7]]]};
  // Jacobi rotations: the eigenvalues of a small symmetric matrix
  const eig = A0 => {
    const n = A0.length, A = A0.map(r => r.slice());
    for (let sweep = 0; sweep < 100; sweep++) {
      let off = 0;
      for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] * A[i][j];
      if (off < 1e-24) break;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
        if (Math.abs(A[p][q]) < 1e-300) continue;
        const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
        for (let k = 0; k < n; k++) { const akp = A[k][p], akq = A[k][q]; A[k][p] = c * akp - s * akq; A[k][q] = s * akp + c * akq; }
        for (let k = 0; k < n; k++) { const apk = A[p][k], aqk = A[q][k]; A[p][k] = c * apk - s * aqk; A[q][k] = s * apk + c * aqk; }
      }
    }
    return A.map((r, i) => r[i]).sort((a, b) => b - a);
  };
  // the tree's isingZ with every z_i = z: Z(z) = Σ_S z^|S| exp(−β · (coupling across S and its complement)), and its zeros by Durand–Kerner
  const zeros = (n, E, beta) => {
    const c = Array(n + 1).fill(0);
    for (let S = 0; S < 1 << n; S++) {
      let cut = 0, k = 0;
      for (let i = 0; i < n; i++) if (S >> i & 1) k++;
      for (const [a, b] of E) if ((S >> a & 1) !== (S >> b & 1)) cut++;
      c[k] += Math.exp(-beta * cut);
    }
    const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], div = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
    const P = z => { let r = [c[n], 0]; for (let k = n - 1; k >= 0; k--) { r = mul(r, z); r[0] += c[k]; } return r; };
    let r = Array.from({length: n}, (_, k) => [0.9 * Math.cos(2 * Math.PI * k / n + 0.4), 0.9 * Math.sin(2 * Math.PI * k / n + 0.4)]);
    for (let it = 0; it < 3000; it++) r = r.map((z, i) => {
      let d = [c[n], 0];
      r.forEach((w, j) => { if (j !== i) d = mul(d, [z[0] - w[0], z[1] - w[1]]); });
      const q = div(P(z), d); return [z[0] - q[0], z[1] - q[1]];
    });
    return r;
  };
  LIVE.add('10.64', {
    title: 'Every ferromagnet has its Lee–Yang zeros on the circle; only some keep their spin waves inside 2√p',
    formula: 'A = adjacency, couplings +1 (a ferromagnet, as the Hecke step at p = 2);  Z(z) = Σ_S z^|S| e^{−β·cut(S)} has |z| = 1 at every zero;  Ramanujan: every eigenvalue but ±3 lies in [−2√2, 2√2]',
    controls: [{k: 'G', label: 'ferromagnet', options: Object.keys(edges), value: 'two K₄'}, {k: 'b', label: 'β', min: 0.05, max: 1.5, step: 0.05, value: 0.5}],
    lean: ['RH.ColeyProblems.waves_ferromagnet', 'RH.ColeyProblems.ferromagnet_without_ramanujan', 'RH.HeckeLeeYang.leeYang_circle',
           'RH.ColeyProblems.tempered_iff', 'RH.ColeyProblems.rp_iff_no_bound_magnon'],
    draw(v) {
      const [n, E] = edges[v.G], A = Array.from({length: n}, () => Array(n).fill(0));
      E.forEach(([a, b]) => { A[a][b] = 1; A[b][a] = 1; });
      const ev = eig(A), band = 2 * Math.SQRT2, zs = zeros(n, E, +v.b);
      // the trivial eigenvalues are 3 once (the vacuum), and −3 once on a connected bipartite graph (K₃,₃, the cube); the rest are the spin waves
      const bip = v.G === 'K₃,₃' || v.G === 'cube', rest = bip ? ev.slice(1, -1) : ev.slice(1);
      const bound = rest.filter(x => Math.abs(x) > band + 1e-9), circ = Math.max(...zs.map(z => Math.abs(Math.hypot(z[0], z[1]) - 1)));
      const P = plot(-3.4, 3.4, -0.5, 4.5, 'eigenvalue of the coupling (the vacuum is at p + 1 = 3)', 'multiplicity');
      P.raw(`<rect x="${P.X(-band)}" y="${P.Y(4.5)}" width="${P.X(band) - P.X(-band)}" height="${P.Y(-0.5) - P.Y(4.5)}" fill="${C1}" opacity="0.12"/>`);
      P.text(-band, 4.2, 'the band ±2√2 of the tree of 2-adic lattices', 'start', 4, 0);
      const seen = {};
      ev.forEach((x, i) => { const key = x.toFixed(6), m = seen[key] = (seen[key] || 0) + 1, out = i > 0 && bound.some(y => Math.abs(y - x) < 1e-9); P.dot(x, m - 0.5, i === 0 ? CM : out ? C2 : C1, 6); });
      // inset: the Lee–Yang zeros in the z-plane, against the unit circle
      const cx = P.X(2.3), cy = P.Y(2.6), R = 46;
      let ins = `<rect x="${cx - R - 8}" y="${cy - R - 8}" width="${2 * R + 16}" height="${2 * R + 16}" fill="var(--bg)" opacity="0.85"/><circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="${CM}" stroke-dasharray="3 3"/>`;
      zs.forEach(z => { ins += `<circle cx="${cx + R * z[0]}" cy="${cy - R * z[1]}" r="3.5" fill="${C2}"/>`; });
      P.raw(ins).text(2.3, 2.6 - 1.25, 'zeros of Z(z)', 'middle', 0, 18);
      const ok = circ < 1e-5 && Math.abs(ev[0] - 3) < 1e-9 && (v.G === 'two K₄') === (bound.length > 0);
      return {svg: P.svg('spectrum of a small ferromagnet against the band, with its Lee–Yang zeros'), rows: [
        ['eigenvalues', ev.map(x => fmt(x, 3)).join(', ')],
        ['vacuum', `${fmt(ev[0], 6)} = p + 1 at p = 2`],
        ['outside the band ±2√2 = ±' + fmt(band, 4), bound.length ? `${bound.map(x => fmt(x, 4)).join(', ')}: a bound magnon, the ferromagnet is not Ramanujan` : 'none: every spin wave is in the band'],
        ['Lee–Yang', `${n} zeros, largest distance from |z| = 1: ${circ.toExponential(1)}`]],
        check: [ok, 'every ferromagnet shown has its zeros on the circle; only two K₄ has a non-trivial eigenvalue outside ±2√2 (ferromagnet_without_ramanujan)']};
    },
    note: 'Five small ferromagnets, each with every vertex joined to three others by coupling +1, the shape of the Hecke step at p = 2, which joins each lattice to its p + 1 = 3 sublattices of index 2. Lee–Yang (leeYang_circle) puts every zero of the partition function on the circle for all of them, at every β: alignment alone. The dots are the eigenvalues of the coupling: the vacuum at 3 (grey), the spin waves in blue, and in red any that leave the band ±2√2 of the infinite tree. K₄, K₃,₃, the cube and the Petersen graph keep every spin wave in the band; two K₄ has a second 3, a bound state of the same height as the vacuum (ferromagnet_without_ramanujan). So the alignment that gives Lee–Yang does not give Ramanujan. For the waves themselves, the profile along the tree of p-adic lattices stays in the band exactly when λ² ≤ 4p (tempered_iff), and Ramanujan for every wave is the absence of a red dot for every wave and every prime (rp_iff_no_bound_magnon). The eigenvalues by Jacobi rotations, the zeros by Durand–Kerner, computed here.'
  });
})();
