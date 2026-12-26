(() => {
  // 10.37 The states.
  // Cell 1: the rank-16 genus {E8 ⊕ E8, D16⁺}: N16 p = Σ_{j<15} p^j + p^7, mu16 p = τ(p)(1 + p + p² + p³) + Σ_{j<7} p^{j+4} + p^7
  //   (RH.Rank16Holonomy), gap16 = N16 − mu16 = (1 + p + p² + p³)(1 + p¹¹ − τ(p)); the walk H_p = [[a, −a], [−b, b]] has
  //   spectrum {0, 691 t(p)}, eigenvector (405, −286) (RH.WittSixteen.massGap_691, every prime); CountCL is 691 t(p) = gap16 p
  //   (RH.D16Rung.countCL_iff_gap), proved at p = 2 from the lattice (countCL_two_lattice).
  // Cell 2: the SU(3) torus Σ (m² + mn + n²)^{−s} = 6 L(η₀, s) (RH.EisensteinTorus.hasSum_lattice), read on coefficients, and the
  //   two corners y² = x³ + 1, y² = x³ − x, supersingular exactly at the inert primes of ℚ(ζ₃), ℚ(i).
  const PR = primesTo(97);
  const tau = (() => { const M = 97, c = new Array(M + 1).fill(0n); c[0] = 1n; for (let k = 1; k <= M; k++) for (let r = 0; r < 24; r++) for (let m = M; m >= k; m--) c[m] -= c[m - k]; return [0n].concat(c.slice(0, M)); })();
  const fact = n => { let r = 1n; for (let i = 2n; i <= BigInt(n); i++) r *= i; return r; };
  const W8 = 696729600n, K = 2397195730944000n;
  const bs = x => String(x).replace('-', '−');

  LIVE.add('10.37', {
    title: 'The rank-16 walk: spectrum {0, 691·t(p)} from two lattices, and the value of t(p) from τ',
    formula: 'N16(p) = Σ_{j<15} p^j + p⁷;  μ16(p) = τ(p)(1 + p + p² + p³) + Σ_{j<7} p^{j+4} + p⁷;  N16 − μ16 = (1 + p + p² + p³)(1 + p¹¹ − τ(p));  ' +
      'CountCL value: t(p) = (1 + p + p² + p³)(1 + p¹¹ − τ(p))/691, a = 405·t, b = 286·t;  H = [[a, −a], [−b, b]], eigenvalues 0 and a + b = 691·t;  |Aut E8²| : |Aut D16⁺| = 405 : 286',
    controls: [{k: 'i', label: 'prime p (index)', min: 1, max: PR.length, step: 1, value: 1}],
    lean: ['RH.Rank16Holonomy.N16', 'RH.Rank16Holonomy.mu16', 'RH.Rank16Holonomy.gap16', 'RH.Rank16Holonomy.N16_sub_mu16_vendored', 'RH.SpectralShtuka.tau_zmod691',
      'RH.WittSixteen.massGap_691', 'RH.D16Rung.massGap16_of_ward', 'RH.D16Rung.countCL_iff_gap', 'RH.D16Rung.aut_rank16', 'RH.D16Rung.aut_ratio',
      'RH.D16Rung.count2_certH', 'RH.D16Rung.count2_certD', 'RH.D16Rung.countCL_two_lattice', 'RH.GluedGenus.d16Neighbours'],
    draw(v) {
      const p = PR[v.i - 1], P_ = BigInt(p);
      const N16 = q => { let s = 0n; for (let j = 0n; j < 15n; j++) s += q ** j; return s + q ** 7n; };
      const mu16 = (q, t) => { let s = t * (1n + q + q ** 2n + q ** 3n); for (let j = 0n; j < 7n; j++) s += q ** (j + 4n); return s + q ** 7n; };
      let ok = true;
      const pts = PR.map(q => { const Q = BigInt(q), g = N16(Q) - mu16(Q, tau[q]), f = (1n + Q + Q ** 2n + Q ** 3n) * (1n + Q ** 11n - tau[q]);
        if (g !== f || (1n + Q ** 11n - tau[q]) % 691n !== 0n) ok = false; return [q, Number(g) / Number(N16(Q))]; });
      const gap = N16(P_) - mu16(P_, tau[p]), t = gap / 691n, a = 405n * t, b = 286n * t;
      const Hv = [a * 405n + a * 286n, -b * 405n - b * 286n];
      if (Hv[0] !== 691n * t * 405n || Hv[1] !== -691n * t * 286n) ok = false;
      // the automorphism groups: 2|W(E8)|² and 2^15·16!
      if (2n * W8 * W8 !== 405n * K || 2n ** 15n * fact(16) !== 286n * K || 18225n * 286n * K !== 12870n * 405n * K) ok = false;
      // p = 2: the lattice's own table
      const t2 = (N16(2n) - mu16(2n, tau[2])) / 691n;
      if (t2 !== 45n || 405n * t2 !== 18225n || 286n * t2 !== 12870n || 14670n + 18225n !== N16(2n) || 12870n + 20025n !== N16(2n)) ok = false;
      const P = plot(0, 100, 0.9, 1.04, 'prime p', 'gap16(p) / N16(p): the gap against the row sum');
      P.line([[0, 1], [100, 1]], CM, 1, '4 4'); pts.forEach(([q, r]) => P.dot(q, r, q === p ? C2 : C1, q === p ? 6 : 3.5));
      const rows = [['p', String(p)], ['τ(p)', bs(tau[p])], ['row sum N16(p) = d16Neighbours(p)', bs(N16(P_))], ['gap16(p) = 691·t(p)', bs(gap)], ['t(p)', bs(t)],
        ['a = 405t, b = 286t (if CountCL)', `${bs(a)}, ${bs(b)}`], ['H at those entries', `[[${bs(a)}, −${bs(a)}], [−${bs(b)}, ${bs(b)}]]`],
        ['at p = 2, the lattice\'s table', '(14670, 18225 | 12870, 20025), 18225 = 405·45']];
      return {svg: P.svg('The rank-16 gap against the row sum'), rows,
        check: [ok, `N16_sub_mu16 and tau_zmod691 at the 25 primes ≤ 97: N16 − μ16 = (1 + p + p² + p³)(1 + p¹¹ − τ(p)) exactly and 691 | 1 + p¹¹ − τ(p), so t(p) is an integer; massGap16_of_ward at a = 405t, b = 286t: H(1, 1) = 0, H(405, −286) = 691t·(405, −286); ` +
          `aut_rank16: 2|W(E8)|² = 405·K and 2¹⁵·16! = 286·K with K = 2397195730944000, so aut_ratio 18225|Aut D16⁺| = 12870|Aut E8²| holds; count2_certH, count2_certD, countCL_two_lattice: at p = 2 the rows 14670 + 18225 and 12870 + 20025 are N16(2) = 32895 and 18225 = 405·t(2), t(2) = 45`]};
    },
    note: 'Two lattices of rank 16, E8 ⊕ E8 and D16⁺; the p-neighbour walk between them is a 2 × 2 matrix whose rows sum to N16(p). Lean proves at every prime, from Witt\'s classification and reciprocity alone, that its spectrum is {0, 691·t(p)} with eigenvector (405, −286), the two automorphism orders in ratio (RH.WittSixteen.massGap_691): 405 + 286 = 691. ' +
      'What the value t(p) is waits for CountCL, a named hypothesis: if it holds, 691·t(p) is (1 + p + p² + p³)(1 + p¹¹ − τ(p)), which the dots show as a fraction of the row sum. At p = 2 it is proved from the lattice (18225 = 405·45). The integrality of t(p) is Ramanujan\'s congruence, checked here at every prime up to 97.'
  });

  // ---- the SU(3) torus and the two corners ----
  const KMAX = 200;
  const rHex = new Array(KMAX + 1).fill(0), rSq = new Array(KMAX + 1).fill(0);
  for (let m = -20; m <= 20; m++) for (let n = -20; n <= 20; n++) { const h = m * m + m * n + n * n, s = m * m + n * n; if (h <= KMAX) rHex[h]++; if (s <= KMAX) rSq[s]++; }
  const chi3 = d => d % 3 === 0 ? 0 : d % 3 === 1 ? 1 : -1, chi4 = d => d % 2 === 0 ? 0 : d % 4 === 1 ? 1 : -1;
  const divSum = (k, chi) => { let s = 0; for (let d = 1; d <= k; d++) if (k % d === 0) s += chi(d); return s; };
  const sqTable = p => { const t = new Array(p).fill(0); for (let y = 0; y < p; y++) t[y * y % p]++; return t; };
  const trace = (p, f) => { const t = sqTable(p); let c = 1; for (let x = 0; x < p; x++) c += t[((f(x) % p) + p) % p]; return p + 1 - c; };
  const LP = primesTo(199).filter(p => p >= 5);

  LIVE.add('10.37', {
    title: 'The SU(3) torus and the Gauss torus: their shells, and the primes where the corners j = 0 and j = 1728 are supersingular',
    formula: 'r(k) = #{(m, n) ∈ ℤ² : m² + mn + n² = k} against 6·Σ_{d|k} χ₋₃(d);  r₄(k) = #{a² + b² = k} against 4·Σ_{d|k} χ₄(d);  ' +
      'a_ℓ = ℓ + 1 − #E(F_ℓ) for y² = x³ + 1 and y² = x³ − x, counted;  supersingular ⟺ ℓ | a_ℓ ⟺ ℓ inert (ℓ ≡ 2 mod 3, resp. ℓ ≡ 3 mod 4) ⟺ r(ℓ) = 0',
    controls: [{k: 'i', label: 'prime ℓ ≥ 5 (index)', min: 1, max: LP.length, step: 1, value: 3}],
    lean: ['RH.EisensteinTorus.hasSum_lattice', 'RH.EisensteinTorus.flux_supersingular_iff_inertiaDegIn', 'RH.EisensteinTorus.schwarzschild_supersingular_iff_inertiaDegIn',
      'RH.BilliardBound.fluxCurve', 'RH.FreyStitch.freyAB'],
    draw(v) {
      const l = LP[v.i - 1];
      let ok = true;
      for (let k = 1; k <= KMAX; k++) { if (rHex[k] !== 6 * divSum(k, chi3) || rSq[k] !== 4 * divSum(k, chi4)) ok = false; }
      const tab = LP.map(p => { const a0 = trace(p, x => x * x * x + 1), a1 = trace(p, x => x * x * x - x);
        const ss0 = a0 % p === 0, ss1 = a1 % p === 0;
        if (ss0 !== (p % 3 === 2) || ss0 !== (rHex[p] === 0) || ss1 !== (p % 4 === 3) || ss1 !== (rSq[p] === 0)) ok = false;
        return {p, a0, a1, ss0, ss1}; });
      const me = tab[v.i - 1], R = Math.sqrt(l) * 1.25, S = 290 / (2 * R + 1), g0 = 170;
      let g = '';
      const panel = (ox, pts, title, shell) => {
        g += `<text class="k" x="${ox}" y="16" text-anchor="middle">${title}</text>`;
        pts.forEach(([x, y, k]) => { const on = k === l; g += `<circle cx="${(ox + S * x).toFixed(1)}" cy="${(g0 - S * y).toFixed(1)}" r="${on ? 4.5 : 1.6}" fill="${on ? C2 : CM}"/>`; });
        const r = S * Math.sqrt(l); g += `<circle cx="${ox}" cy="${g0}" r="${r.toFixed(1)}" fill="none" stroke="${C3}" stroke-dasharray="4 4"/>`;
        g += `<text class="k" x="${ox}" y="335" text-anchor="middle">${shell}</text>`;
      };
      const hex = [], sq = [], B = Math.ceil(R) + 2;
      for (let m = -B; m <= B; m++) for (let n = -B; n <= B; n++) {
        const x = m + n / 2, y = n * Math.sqrt(3) / 2; if (x * x + y * y <= R * R) hex.push([x, y, m * m + m * n + n * n]);
        if (m * m + n * n <= R * R) sq.push([m, n, m * m + n * n]); }
      panel(160, hex, 'ℤ[ζ₃]: m² + mn + n²', `shell ℓ = ${l}: ${rHex[l]} points; y² = x³ + 1 has a_ℓ = ${me.a0}${me.ss0 ? ', supersingular' : ''}`);
      panel(480, sq, 'ℤ[i]: a² + b²', `shell ℓ = ${l}: ${rSq[l]} points; y² = x³ − x has a_ℓ = ${me.a1}${me.ss1 ? ', supersingular' : ''}`);
      const svg = `<svg viewBox="0 0 640 350" role="img" aria-label="Shells of the hexagonal and square lattices">${g}</svg>`;
      const ssList = tab.filter(x => x.ss0).map(x => x.p).slice(0, 12).join(', ');
      const rows = [['ℓ, ℓ mod 3, ℓ mod 4', `${l}, ${l % 3}, ${l % 4}`], ['r(ℓ) and 6Σχ₋₃', `${rHex[l]} and ${6 * divSum(l, chi3)}`], ['r₄(ℓ) and 4Σχ₄', `${rSq[l]} and ${4 * divSum(l, chi4)}`],
        ['a_ℓ(x³ + 1), a_ℓ(x³ − x)', `${me.a0}, ${me.a1}`], ['first supersingular ℓ for j = 0', ssList + ', …']];
      return {svg, rows,
        check: [ok, `hasSum_lattice, coefficient by coefficient: r(k) = 6Σ_{d|k}χ₋₃(d) and r₄(k) = 4Σ_{d|k}χ₄(d) for every k ≤ ${KMAX}; flux_supersingular_iff_inertiaDegIn and schwarzschild_supersingular_iff_inertiaDegIn at the ${LP.length} primes 5 ≤ ℓ ≤ 199: ` +
          `ℓ | a_ℓ(y² = x³ + 1) exactly when ℓ ≡ 2 (mod 3), and ℓ | a_ℓ(y² = x³ − x) exactly when ℓ ≡ 3 (mod 4), which are the primes with no lattice point on the shell ℓ`]};
    },
    note: 'Left the lattice of the SU(3) torus, right the Gauss lattice; the red points are the shell of norm ℓ. When ℓ is inert in the field the shell is empty, and exactly then the elliptic curve of the corresponding corner of the billiard (j = 0 on the left, j = 1728 on the right) is supersingular at ℓ. ' +
      'The browser counts lattice points, divisor sums and points on the curves over F_ℓ. Lean proves the Epstein sum of the hexagonal lattice equal to 6 L(η₀, s) (RH.EisensteinTorus.hasSum_lattice) and both supersingularity criteria by inertia degree, at every prime ℓ ≥ 5 (resp. ℓ ≠ 2).'
  });
})();
