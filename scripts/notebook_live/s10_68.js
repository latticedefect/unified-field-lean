// 10.68: the Grassmannian ladder is a ladder of singularities. The seed of Gr(3, b + 4) and the Milnor lattice of z² + x³ + y^(b+1).
(() => {
  // the rectangle seed of Gr(3, b + 4): the 2 × b grid quiver, vertex (i, j) ↦ i·b + j (RH.GrassmannCluster.grid)
  const grid = (a, b) => { const N = a * b, B = Array.from({length: N}, () => Array(N).fill(0)), add = (u, v) => { B[u][v] += 1; B[v][u] -= 1; };
    for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) { const u = i * b + j; if (i + 1 < a) add(u, u + b); if (j + 1 < b) add(u, u + 1); if (i + 1 < a && j + 1 < b) add(u + b + 1, u); } return B; };
  // the Seifert form of x^(n+1) in a distinguished basis (RH.GrassmannCluster.seifertA), and the Kronecker product of Sebastiani and Thom
  const seifert = n => Array.from({length: n}, (_, r) => Array.from({length: n}, (_, s) => r === s ? 1 : s === r + 1 ? -1 : 0));
  const kron = (A, B) => { const a = A.length, b = B.length; return Array.from({length: a * b}, (_, r) => Array.from({length: a * b}, (_, c) => A[Math.floor(r / b)][Math.floor(c / b)] * B[r % b][c % b])); };
  const det = M => { const n = M.length, A = M.map(r => r.map(x => BigInt(x))); let prev = 1n, sign = 1n;
    for (let k = 0; k < n - 1; k++) { if (A[k][k] === 0n) { const r = A.findIndex((row, i) => i > k && row[k] !== 0n); if (r < 0) return 0n; [A[k], A[r]] = [A[r], A[k]]; sign = -sign; }
      for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev; prev = A[k][k]; } return sign * A[n - 1][n - 1]; };
  const NAME = b => ({1: 'A₂, the quotient by the cyclic group of order 3', 2: 'D₄, the quotient by the quaternion group', 3: 'E₆, the quotient by the binary tetrahedral group',
    4: 'E₈, the quotient by the binary icosahedral group: its link is Poincaré’s sphere', 5: 'E₈ ⊕ 0², the simple elliptic Ẽ₈', 6: 'E₈ ⊕ U ⊕ U, Arnold’s exceptional E₁₂'}[b]
    || (b % 6 === 4 ? `a rung, χ = ${(b + 2) / 6}: E₈^χ ⊕ U^(2χ−2)` : `the rung below plus E₈ ⊕ U ⊕ U, ${Math.floor((b - 4) / 6) + (b % 6 >= 4 ? 1 : 0)} time(s)`));
  LIVE.add('10.68', {
    title: 'The seed of Gr(3, b + 4) is the singularity z² + x³ + y^(b+1)',
    formula: 'V = V(x³) ⊗ V(y^(b+1)), V(xⁿ⁺¹) = I − N (Sebastiani–Thom);  (−1)^(i+j) (V + Vᵀ) (−1)^(i′+j′) = 2I + |B| of the 2 × b grid, vertex (i, j) = i·b + j',
    controls: [{k: 'b', label: 'b, for y^(b+1)', min: 1, max: 24, step: 1, value: 4}],
    lean: ['RH.GrassmannCluster.milnor_ladder', 'RH.GrassmannCluster.milnor_base', 'RH.GrassmannCluster.milnor_det', 'RH.GrassmannCluster.milnor_icosian', 'RH.GrassmannCluster.klein_relation'],
    draw(v) {
      const b = v.b, n = 2 * b, V = kron(seifert(2), seifert(b)), S = V.map((r, i) => r.map((x, j) => x + V[j][i])), G = grid(2, b);
      const sg = u => ((Math.floor(u / b) + u % b) % 2 ? -1 : 1);
      let diff = 0; for (let u = 0; u < n; u++) for (let w = 0; w < n; w++) if (sg(u) * sg(w) * S[u][w] !== (u === w ? 2 : Math.abs(G[u][w]))) diff++;
      const d = det(S), want = [1, 3, 4, 3, 1, 0][b % 6];
      const W = 640, H = 330, side = 260, cell = side / n, col = x => x === 2 ? C2 : x === 1 ? C1 : x === -1 ? C3 : x ? CA : 'none';
      let s = '';
      const mat = (M, x0, y0, title) => { s += `<text class="k" x="${x0}" y="${y0 - 10}">${title}</text><rect x="${x0}" y="${y0}" width="${side}" height="${side}" fill="none" stroke="var(--grid)"/>`;
        for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) if (M[r][c]) s += `<rect x="${(x0 + c * cell).toFixed(2)}" y="${(y0 + r * cell).toFixed(2)}" width="${(cell - 0.6).toFixed(2)}" height="${(cell - 0.6).toFixed(2)}" fill="${col(M[r][c])}"/>`; };
      mat(S, 30, 40, `the Milnor lattice of z² + x³ + y^${b + 1}, V + Vᵀ`);
      mat(G.map((r, i) => r.map((x, j) => i === j ? 2 : Math.abs(x))), 350, 40, `the seed of Gr(3, ${b + 4}), 2I + |B|`);
      s += `<text class="k" x="30" y="${H - 14}">2 gold, +1 red, −1 blue; the signs (−1)^(i+j) turn the left into the right</text>`;
      return {svg: `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the Milnor lattice and the ladder's form">${s}</svg>`, rows: [
        ['the singularity', `z² + x³ + y^${b + 1}, Milnor number 1 · 2 · ${b} = ${n}`], ['its lattice, from the ladder', NAME(b)],
        ['determinant', `${d}; by b mod 6 the table is 1, 3, 4, 3, 1, 0`], ['entries that differ after the signs', String(diff)]],
        check: [diff === 0 && Number(d) === want, `the signed Milnor form equals the ladder's form at all ${n * n} entries, and its determinant is the table's ${want}`]};
    },
    note: 'Sebastiani and Thom: the Seifert form of a sum of functions in separate variables is the tensor product of theirs, and x³ is A₂, y^(b+1) is A_b. So the 2 × b grid of the Grassmannian is the tensor product of two Dynkin chains, and the singularity z² + x³ + y^(b+1) has the same lattice. The tree proves the identity for every b (milnor_ladder); the formula itself is the definition there, since Mathlib has no Milnor fibres. Classically the determinant is the order of H₁ of the link Σ(2, 3, b + 1), which is a homology sphere exactly where the determinant is 1.'
  });
})();
