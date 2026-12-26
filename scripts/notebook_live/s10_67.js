(() => {
  // the rectangle seed of Gr(k, n) without its frozen vertices: the grid quiver on a × b vertices (i, j) ↦ i·b + j (RH GrassmannCluster.grid)
  const grid = (a, b) => { const N = a * b, B = Array.from({length: N}, () => Array(N).fill(0)), add = (u, v) => { B[u][v] += 1; B[v][u] -= 1; };
    for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) { const u = i * b + j; if (i + 1 < a) add(u, u + b); if (j + 1 < b) add(u, u + 1); if (i + 1 < a && j + 1 < b) add(u + b + 1, u); } return B; };
  // Fomin–Zelevinsky mutation at k
  const mutate = (B, k) => B.map((row, i) => row.map((x, j) => (i === k || j === k) ? -x : x + Math.sign(B[i][k]) * Math.max(B[i][k] * B[k][j], 0)));
  const companion = B => B.map((row, i) => row.map((x, j) => i === j ? 2 : -Math.abs(x)));
  // the determinant of an integer matrix, exactly (Bareiss, in BigInt)
  const det = M => { const n = M.length, A = M.map(r => r.map(x => BigInt(x))); let prev = 1n, sign = 1n;
    for (let k = 0; k < n - 1; k++) { if (A[k][k] === 0n) { const r = A.findIndex((row, i) => i > k && row[k] !== 0n); if (r < 0) return 0n; [A[k], A[r]] = [A[r], A[k]]; sign = -sign; }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev; prev = A[k][k]; } return sign * A[n - 1][n - 1]; };
  // the roots of a symmetric Cartan matrix: the orbit of the simple roots under the simple reflections
  const roots = A => { const n = A.length, key = v => v.join(','), seen = new Map(), queue = [];
    for (let i = 0; i < n; i++) { const v = Array(n).fill(0); v[i] = 1; seen.set(key(v), v); queue.push(v); }
    while (queue.length) { const v = queue.pop(); for (let i = 0; i < n; i++) { let c = 0; for (let j = 0; j < n; j++) c += A[i][j] * v[j]; if (!c) continue; const w = v.slice(); w[i] -= c; const k = key(w);
        if (!seen.has(k)) { seen.set(k, w); queue.push(w); if (seen.size > 5000) return -1; } } } return seen.size; };   // the orbit holds the negative roots too
  // the shape of a tree: the degree-3 node and the lengths of its arms
  const shape = A => { const n = A.length, adj = A.map((r, i) => r.map((x, j) => i !== j && x !== 0 ? j : -1).filter(j => j >= 0)), edges = adj.reduce((s, a) => s + a.length, 0) / 2;
    if (edges !== n - 1) return 'not a tree'; const deg3 = adj.map((a, i) => [a.length, i]).filter(([d]) => d >= 3); if (deg3.length !== 1 || deg3[0][0] !== 3) return 'a tree, not of type E';
    const c = deg3[0][1], arms = adj[c].map(s => { let prev = c, cur = s, len = 1; while (adj[cur].length === 2) { const nx = adj[cur].find(x => x !== prev); prev = cur; cur = nx; len++; } return len; }).sort((x, y) => x - y);
    return 'arms ' + arms.join(', ') + (arms.join() === '1,2,4' ? ': E₈' : arms.join() === '1,2,2' ? ': E₆' : arms.join() === '1,2,3' ? ': E₇' : ''); };
  const PATH = [0, 1, 6, 7, 2, 3], seeds = [grid(2, 4)]; PATH.forEach(k => seeds.push(mutate(seeds[seeds.length - 1], k)));
  LIVE.add('10.67', {
    title: 'Six mutations turn the seed of Gr(3, 8) into E₈',
    formula: 'B′ᵢⱼ = −Bᵢⱼ if i or j = k, else Bᵢⱼ + sgn(Bᵢₖ) max(BᵢₖBₖⱼ, 0);  companion 2I − |B|;  after mutations at 0, 1, 6, 7, 2, 3 it is the Cartan matrix of E₈',
    controls: [{k: 's', label: 'mutations applied', min: 0, max: 6, step: 1, value: 6}],
    lean: ['RH.GrassmannCluster.gr38_typeE8', 'RH.GrassmannCluster.gr38_lattice', 'RH.GrassmannCluster.gr47_typeE6', 'RH.GrassmannCluster.gr48_elliptic_E7', 'RH.GrassmannCluster.gr39_elliptic_E8'],
    draw(v) {
      const B = seeds[v.s], A = companion(B), d = det(A), sh = shape(A), nr = sh.endsWith('E₈') ? roots(A) : null;
      const P = plot(-0.6, 3.6, -0.6, 1.6, 'the eight mutable vertices of the 2 × 4 grid', '');
      const pos = u => [u % 4, 1 - Math.floor(u / 4)];
      let h = '';
      for (let i = 0; i < 8; i++) for (let j = 0; j < 8; j++) if (B[i][j] > 0) { const [x1, y1] = pos(i), [x2, y2] = pos(j), X1 = P.X(x1), Y1 = P.Y(y1), X2 = P.X(x2), Y2 = P.Y(y2), L = Math.hypot(X2 - X1, Y2 - Y1), ux = (X2 - X1) / L, uy = (Y2 - Y1) / L;
        const ex = X2 - ux * 14, ey = Y2 - uy * 14; h += `<line x1="${X1 + ux * 14}" y1="${Y1 + uy * 14}" x2="${ex}" y2="${ey}" stroke="${C1}" stroke-width="${1.5 + B[i][j]}"/><polygon points="${ex},${ey} ${ex - ux * 9 - uy * 5},${ey - uy * 9 + ux * 5} ${ex - ux * 9 + uy * 5},${ey - uy * 9 - ux * 5}" fill="${C1}"/>`; }
      for (let u = 0; u < 8; u++) { const [x, y] = pos(u), next = v.s < 6 && PATH[v.s] === u; h += `<circle cx="${P.X(x)}" cy="${P.Y(y)}" r="12" fill="${next ? C3 : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.5"/><text x="${P.X(x)}" y="${P.Y(y) + 4}" text-anchor="middle" class="k">${u}</text>`; }
      P.raw(h);
      const ok = v.s < 6 || (d === 1n && sh.endsWith('E₈') && nr === 240);
      return {svg: P.svg('the quiver of the Gr(3, 8) seed after mutations'), rows: [
        ['mutations', v.s ? PATH.slice(0, v.s).join(', ') + (v.s < 6 ? ` (next at ${PATH[v.s]}, gold)` : '') : 'none: the grid seed'],
        ['the companion 2I − |B|', `determinant ${d}; its graph: ${sh}`], ['roots of the companion', nr === null ? '—' : `${nr}`]],
        check: [ok, 'after the six mutations the companion is a tree with arms 1, 2, 4, of determinant 1, whose Weyl group makes 240 roots of the simple ones: E₈']};
    },
    note: 'The cluster algebra of Gr(3, 8) has finitely many seeds exactly because its exchange matrix mutates to an orientation of the E₈ diagram (Fomin and Zelevinsky). The page mutates the grid seed and reads the result; the tree proves the same six steps by the kernel\'s decide and joins the companion to its own E₈ lattice, determinant 1 and 240 roots.'
  });

  LIVE.add('10.67', {
    title: 'Up the ladder Gr(3, n) the determinant has period 6',
    formula: 'allPlus(grid 2 b) = 2I + |B|, pentadiagonal Toeplitz in snake order with symbol (1 + z + z²)(1 + z⁻²);  det over b mod 6: 1, 3, 4, 3, 1, 0',
    controls: [{k: 'b', label: 'up to b', min: 6, max: 30, step: 1, value: 24}],
    lean: ['RH.GrassmannCluster.penta_eq', 'RH.GrassmannCluster.det_penta_periodic', 'RH.GrassmannCluster.ladder_periodic', 'RH.GrassmannCluster.ladder_det_mod6', 'RH.GrassmannCluster.ladder_values'],
    draw(v) {
      const allPlus = B => B.map((row, i) => row.map((x, j) => i === j ? 2 : Math.abs(x)));
      const ds = Array.from({length: v.b}, (_, i) => Number(det(allPlus(grid(2, i + 1)))));
      const P = plot(0.3, v.b + 0.7, 0, 5, 'b, for Gr(3, b + 4)', 'det of the all-plus form');
      const names = {1: 'A₂', 2: 'D₄', 3: 'E₆', 4: 'E₈', 5: 'elliptic'};
      ds.forEach((d, i) => { const b = i + 1; P.raw(`<rect x="${P.X(b - 0.36)}" y="${P.Y(d)}" width="${P.X(b + 0.36) - P.X(b - 0.36)}" height="${P.Y(0) - P.Y(d)}" fill="${b <= 5 ? C2 : C1}" opacity="0.8"/>`);
        if (b <= 5) P.text(b, d, names[b], 'middle', 0, -6); });
      const want = [1, 3, 4, 3, 1, 0], ok = ds.every((d, i) => d === want[(i + 1) % 6]);
      return {svg: P.svg('determinants up the Grassmannian ladder'), rows: [['determinants, b = 1, 2, …', ds.join(', ')], ['the pattern by b mod 6', '1, 3, 4, 3, 1, 0 (b ≡ 0, 1, …, 5)']],
        check: [ok, `every b from 1 to ${v.b} gives the value of b mod 6, computed here exactly by Bareiss's elimination`]};
    },
    note: 'Each rectangle seed of Gr(3, b + 4) is b copies of the Gr(3, 5) seed, A₂, joined along one seam. Its all-plus form runs A₂, D₄, E₆, E₈ (determinants 3, 4, 3, 1), the elliptic E₈ with determinant 0, and then repeats: the symbol factors into (1 + z + z²), period 3, and (1 + z⁻²), period 4, and over twelve vertices, six columns, the two cancel. The tree proves the period for every b; the bars here are computed one by one.'
  });

  // Mertens' function from the zeros: M(x) ≈ Σ x^ρ/(ρ ζ′(ρ)) − 2, each zero a wave of loudness 1/|ρ ζ′(ρ)|, the inverse Hilbert–Pólya weight
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], ca = (a, b) => [a[0] + b[0], a[1] + b[1]], cs = (a, b) => [a[0] - b[0], a[1] - b[1]];
  const cexp = z => { const e = Math.exp(z[0]); return [e * Math.cos(z[1]), e * Math.sin(z[1])]; }, cdiv = (a, b) => { const q = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / q, (a[1] * b[0] - a[0] * b[1]) / q]; };
  const clog = z => [Math.log(Math.hypot(z[0], z[1])), Math.atan2(z[1], z[0])], rpow = (x, s) => cexp([s[0] * Math.log(x), s[1] * Math.log(x)]);
  const LG = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const lgamI = z => { const w = [z[0] - 1, z[1]]; let x = [LG[0], 0]; for (let i = 1; i < 9; i++) x = ca(x, cdiv([LG[i], 0], [w[0] + i, w[1]])); const t = [w[0] + 7.5, w[1]]; return ca(ca([0.5 * Math.log(2 * Math.PI), 0], cm([w[0] + 0.5, w[1]], clog(t))), cs(clog(x), t))[1]; };
  const zeta = s => { const N = Math.max(30, Math.ceil(Math.abs(s[1]) / 2)), B = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66], f = [2, 24, 720, 40320, 3628800]; let z = [0, 0];
    for (let n = 1; n < N; n++) z = ca(z, rpow(n, [-s[0], -s[1]])); z = ca(z, cdiv(rpow(N, [1 - s[0], -s[1]]), [s[0] - 1, s[1]])); z = ca(z, cm([0.5, 0], rpow(N, [-s[0], -s[1]]))); let po = s.slice();
    for (let k = 1; k <= 5; k++) { if (k > 1) po = cm(cm(po, [s[0] + 2 * k - 3, s[1]]), [s[0] + 2 * k - 2, s[1]]); z = ca(z, cm(cm([B[k - 1] / f[k - 1], 0], po), rpow(N, [-s[0] - 2 * k + 1, -s[1]]))); } return z; };
  const Zt = t => { const th = lgamI([0.25, t / 2]) - t / 2 * Math.log(Math.PI), z = zeta([0.5, t]); return Math.cos(th) * z[0] - Math.sin(th) * z[1]; };
  const Z = []; { let prev = Zt(10), tp = 10; for (let t = 10.05; t < 130; t += 0.05) { const v = Zt(t); if (v * prev < 0) { let a = tp, b = t, fa = prev; for (let k = 0; k < 40; k++) { const m = (a + b) / 2, fm = Zt(m); if (fm * fa < 0) b = m; else { a = m; fa = fm; } } Z.push((a + b) / 2); } prev = v; tp = t; } }
  const AMP = Z.map(g => { const h = 1e-5, d = cs(zeta([0.5 + h, g]), zeta([0.5 - h, g])), dz = [d[0] / (2 * h), d[1] / (2 * h)]; return {g, c: cdiv([1, 0], cm([0.5, g], dz))}; });   // 1/(ρ ζ′(ρ))
  const XM = 20000, mu = new Int8Array(XM + 1).fill(1), Mx = new Float64Array(XM + 1); { const isC = new Uint8Array(XM + 1); mu[0] = 0;
    for (let p = 2; p <= XM; p++) if (!isC[p]) { for (let m = p; m <= XM; m += p) { if (m > p) isC[m] = 1; mu[m] = -mu[m]; } for (let m = p * p; m <= XM; m += p * p) mu[m] = 0; }
    let s = 0; for (let n = 1; n <= XM; n++) { s += mu[n]; Mx[n] = s; } }
  const explicit = (x, K) => { let s = -2; for (let k = 0; k < K; k++) { const {g, c} = AMP[k], e = rpow(x, [0.5, g]), w = cm(e, c); s += 2 * w[0]; } return s; };
  LIVE.add('10.67', {
    title: 'Mertens\' function rebuilt from the zeros, each as loud as its inverse Hilbert–Pólya weight',
    formula: 'res_{s=ρ} x^s/(s ζ(s)) = x^ρ/(ρ ζ′(ρ)),  res_{s=0} = 1/ζ(0) = −2;  M(x) ≈ −2 + Σ_{γ<T} 2 Re x^ρ/(ρ ζ′(ρ))',
    controls: [{k: 'K', label: 'zeros used', min: 1, max: Z.length, step: 1, value: Math.min(30, Z.length)}],
    lean: ['RH.ZetaDirac.residue_rho', 'RH.ZetaDirac.residue_zero', 'RH.ZetaDirac.rect_explicit', 'RH.ZetaDirac.inv_norm_rho_deriv_le', 'RH.ZetaDirac.mertens_omega_of_zero', 'RH.ZetaDirac.mertens_not_littleO'],
    draw(v) {
      const xs = Array.from({length: 600}, (_, i) => Math.exp(Math.log(2) + (Math.log(XM) - Math.log(2)) * i / 599));
      const P = plot(Math.log10(2), Math.log10(XM), -1, 1, 'log₁₀ x', 'M(x)/√x');
      P.line(xs.map(x => [Math.log10(x), Mx[Math.floor(x)] / Math.sqrt(x)]), C1, 1.4).line(xs.map(x => [Math.log10(x), explicit(x, v.K) / Math.sqrt(x)]), C2, 1.8);
      P.text(0.4, 0.85, 'blue: M(x) from the Möbius function; red: from the first ' + v.K + ' zeros', 'start', 0, 0);
      const err = K => { let s = 0, n = 0; xs.forEach(x => { if (x < 50) return; const d = (Mx[Math.floor(x)] - explicit(x, K)) / Math.sqrt(x); s += d * d; n++; }); return Math.sqrt(s / n); };
      const e1 = err(3), eK = err(Math.min(Z.length, 30));
      const ok = Z.length >= 30 && Math.abs(Z[0] - 14.134725) < 1e-4 && eK < e1;
      return {svg: P.svg('Mertens function and its explicit formula'), rows: [
        ['zeros found', `${Z.length} below 130, the first ${Z.slice(0, 3).map(z => z.toFixed(6)).join(', ')}`],
        ['loudness 1/|ρζ′(ρ)| of the first zeros', AMP.slice(0, 5).map(a => `γ = ${a.g.toFixed(2)}: ${Math.hypot(...a.c).toFixed(4)}`).join('; ')],
        ['rms of (M − formula)/√x over 50 ≤ x ≤ 20000', `${fmt(e1, 4)} with 3 zeros, ${fmt(eK, 4)} with 30`]],
        check: [ok, 'more zeros fit M(x) better: the explicit formula converges, and its terms are the residues x^ρ/(ρ ζ′(ρ))']};
    },
    note: 'Perron\'s formula writes M(x) = Σ_{n ≤ x} μ(n) as an integral of x^s/(sζ(s)); moving the line left past the zeros leaves their residues x^ρ/(ρ ζ′(ρ)), and 1/ζ(0) = −2. Each zero is a wave √x · x^{iγ} of loudness 1/|ρ ζ′(ρ)|, the inverse of its Hilbert–Pólya weight with the archimedean factor taken out. The tree has the residues and the formula on every finite rectangle; the limit needs Perron\'s formula for 1/ζ and good heights, named there as hypotheses. Read the other way, no zero\'s wave is cancelled by the rest, and M(x) is not o(√x).'
  });
})();
