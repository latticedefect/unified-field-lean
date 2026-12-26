(() => {
  // 10.28 Theta functions of the pairs.
  // Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ)) for Construction A of a code (RH.PlaneJoins.thetaA_eq_wEnum). The weight enumerator W_C is
  // counted here from the code's words; θ₃(2τ) = Σ q^{n²}, θ₂(2τ) = Σ q^{(n+½)²}, so in t = q^{1/4}: a = Σ t^{4n²}, b = Σ t^{(2n+1)²}.
  // Rank 16: r(m) = 480σ₇(m) (rA_sixteen). Rank 24: r(m) = r_Λ(m) + r(1)τ(m) (rA_twentyfour), r_Λ the coefficients of E₄³ − 720Δ.
  const M = 12;
  const bits = s => s.split('').map(Number);
  const E8G = ['11110000', '00111100', '00001111', '01010101'].map(bits);
  const block = (G, k) => { const n = G[0].length, out = []; for (let b = 0; b < k; b++) G.forEach(r => { const w = new Array(n * k).fill(0); r.forEach((x, i) => { w[b * n + i] = x; }); out.push(w); }); return out; };
  function d16Gen() {
    const out = [];
    for (let s = 0; s <= 12; s += 2) { const w = new Array(16).fill(0); for (let i = s; i < s + 4; i++) w[i] = 1; out.push(w); }
    out.push(Array.from({length: 16}, (_, i) => i % 2)); return out;
  }
  // the extended quadratic-residue code of length 24 (p = 23 ≡ −1 mod 8): shifts of the nonzero squares, bit 23 = ∞ set
  function golayGen() {
    const p = 23, rows = [];
    for (let k = 0; k < p; k++) { const w = new Array(24).fill(0); for (let y = 1; y < p; y++) w[(y * y + k) % p] = 1; w[23] = 1; rows.push(w); }
    // row reduce over F₂ to a basis
    const basis = [];
    for (const r0 of rows) { let r = r0.slice();
      for (const b of basis) { const piv = b.indexOf(1); if (r[piv]) r = r.map((x, i) => x ^ b[i]); }
      if (r.some(x => x)) { const piv = r.indexOf(1); basis.forEach((b, j) => { if (b[piv]) basis[j] = b.map((x, i) => x ^ r[i]); }); basis.push(r); } }
    return basis;
  }
  function weightEnum(G) {
    const n = G[0].length, k = G.length, A = new Array(n + 1).fill(0);
    for (let c = 0; c < (1 << k); c++) { const w = new Array(n).fill(0); for (let j = 0; j < k; j++) if (c >> j & 1) G[j].forEach((x, i) => { w[i] ^= x; }); A[w.reduce((s, x) => s + x, 0)]++; }
    return A;
  }
  const T = 4 * M;
  const pmul = (x, y) => { const z = new Array(T + 1).fill(0n); for (let i = 0; i <= T; i++) if (x[i]) for (let j = 0; i + j <= T; j++) if (y[j]) z[i + j] += x[i] * y[j]; return z; };
  const ta = new Array(T + 1).fill(0n), tb = new Array(T + 1).fill(0n);
  for (let n = -4; n <= 4; n++) { if (4 * n * n <= T) ta[4 * n * n] += 1n; const o = (2 * n + 1) ** 2; if (o <= T) tb[o] += 1n; }
  function thetaFromEnum(A) {           // Σ_w A_w a^{n−w} b^w, coefficients of q^m = t^{4m}
    const n = A.length - 1, pa = [new Array(T + 1).fill(0n)], pb = [new Array(T + 1).fill(0n)];
    pa[0][0] = 1n; pb[0][0] = 1n;
    for (let k = 1; k <= n; k++) { pa.push(pmul(pa[k - 1], ta)); pb.push(pmul(pb[k - 1], tb)); }
    let W = new Array(T + 1).fill(0n);
    A.forEach((c, w) => { if (c) { const term = pmul(pa[n - w], pb[w]); for (let i = 0; i <= T; i++) W[i] += BigInt(c) * term[i]; } });
    const odd = W.some((x, i) => x !== 0n && i % 4 !== 0);
    return {r: Array.from({length: M + 1}, (_, m) => W[4 * m]), odd};
  }
  const sigma = (k, n) => { let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d) ** BigInt(k); return s; };
  const tau = (() => { const c = new Array(M + 1).fill(0n); c[0] = 1n; for (let k = 1; k <= M; k++) for (let r = 0; r < 24; r++) for (let m = M; m >= k; m--) c[m] -= c[m - k]; return [0n].concat(c.slice(0, M)); })();
  const E4 = Array.from({length: M + 1}, (_, m) => m ? 240n * sigma(3, m) : 1n);
  const conv = (x, y) => Array.from({length: M + 1}, (_, m) => { let s = 0n; for (let i = 0; i <= m; i++) s += x[i] * y[m - i]; return s; });
  const E43 = conv(conv(E4, E4), E4), rLeech = E43.map((c, m) => c - 720n * tau[m]);
  const CODES = {
    'e8 ⊕ e8 (E8 ⊕ E8, rank 16)': () => block(E8G, 2),
    'd16⁺ code (D16⁺, rank 16)': d16Gen,
    'e8³ (E8³, rank 24)': () => block(E8G, 3),
    'Golay code (N(A₁²⁴), rank 24)': golayGen,
    'Leech lattice (no code)': null};
  const memo = {};
  const bs = x => String(x).replace('-', '−');

  LIVE.add('10.28', {
    title: 'Shell counts of Construction A from the code\'s weights, against the modular form; rank 24 differs from Leech by r(1)·τ',
    formula: 'Θ_L = Σ_w A_w θ₃(2τ)^{n−w} θ₂(2τ)^w with A_w the number of code words of weight w, counted;  rank 16: r(m) = 480σ₇(m);  ' +
      'rank 24: r(m) = r_Λ(m) + r(1)·τ(m), r_Λ = coefficients of E₄³ − 720Δ;  691·r_Λ(m) = 65520·(σ₁₁(m) − τ(m))',
    controls: [{k: 'c', label: 'code', options: Object.keys(CODES), value: 'Golay code (N(A₁²⁴), rank 24)'},
      {k: 'm', label: 'shell m (norm 2m)', min: 1, max: M, step: 1, value: 2}],
    lean: ['RH.PlaneJoins.thetaA_eq_wEnum', 'RH.PlaneJoins.rA_sixteen', 'RH.PlaneJoins.rA_d16_eq_H2', 'RH.PlaneJoins.rA_twentyfour',
      'RH.PlaneJoins.roots_twentyfour', 'RH.PlaneJoins.leechQ_shell_sigma', 'RH.PlaneJoins.lattice_shell_two', 'RH.PlaneJoins.leech_theta_contrast'],
    draw(v) {
      const key = v.c, m = v.m;
      if (!(key in memo)) {
        if (CODES[key]) { const G = CODES[key](), A = weightEnum(G), th = thetaFromEnum(A); memo[key] = {A, r: th.r, odd: th.odd, n: G[0].length, k: G.length}; }
        else memo[key] = {A: null, r: rLeech, odd: false, n: 24, k: 0};
      }
      const D = memo[key], r = D.r, n = D.n, rows = [];
      let ok = !D.odd && r[0] === 1n, what;
      if (D.A) rows.push(['weight enumerator A_w', D.A.map((c, w) => c ? `${c}·y^${w}` : '').filter(Boolean).join(' + ')]);
      let P;
      if (n === 16) {
        for (let j = 1; j <= M; j++) if (r[j] !== 480n * sigma(7, j)) ok = false;
        P = plot(0.5, M + 0.5, 0.9, 1.05, 'shell m', 'r(m) / (480 m⁷): dots counted from the code, line σ₇(m)/m⁷');
        P.line(range(1, M, M - 1).map(j => [j, Number(sigma(7, j)) / j ** 7]), CA, 2);
        for (let j = 1; j <= M; j++) P.dot(j, Number(r[j]) / (480 * j ** 7), j === m ? C2 : C1, j === m ? 6 : 4);
        rows.push([`r(${m}) counted`, bs(r[m])], [`480σ₇(${m})`, bs(480n * sigma(7, m))]);
        what = `rA_sixteen: for this Type II code of length 16 the shell counts from W_C(θ₃(2τ), θ₂(2τ)) equal 480σ₇(m) at m = 1 … ${M} (and the two codes of rank 16 give the same counts, rA_d16_eq_H2)`;
      } else {
        const r1 = r[1];
        for (let j = 1; j <= M; j++) {
          if (r[j] !== rLeech[j] + r1 * tau[j]) ok = false;
          if (691n * rLeech[j] !== 65520n * (sigma(11, j) - tau[j])) ok = false;
        }
        if (r[2] + 24n * r1 !== 196560n) ok = false;
        if (key.startsWith('Golay') && r1 !== 48n) ok = false;
        if (key.startsWith('e8³') && r1 !== 720n) ok = false;
        if (!D.A && r1 !== 0n) ok = false;
        const yv = j => Number(tau[j]) / j ** 5.5;
        P = plot(0.5, M + 0.5, -1.2, 1.2, 'shell m', '(r(m) − r_Λ(m)) / (r(1)·m^{11/2}): dots counted, line τ(m)/m^{11/2}');
        P.line([[0.5, 0], [M + 0.5, 0]], CM, 1).line(range(1, M, M - 1).map(j => [j, yv(j)]), CA, 2);
        if (r1 > 0n) for (let j = 1; j <= M; j++) P.dot(j, Number(r[j] - rLeech[j]) / (Number(r1) * j ** 5.5), j === m ? C2 : C1, j === m ? 6 : 4);
        else for (let j = 1; j <= M; j++) P.dot(j, 0, j === m ? C2 : C1, j === m ? 6 : 4);
        rows.push([`r(${m}) counted`, bs(r[m])], [`r_Λ(${m}) from E₄³ − 720Δ`, bs(rLeech[m])], [`r(1)·τ(${m})`, `${bs(r1)}·(${bs(tau[m])}) = ${bs(r1 * tau[m])}`],
          ['r(2) + 24·r(1)', bs(r[2] + 24n * r1)], [`(65520/691)(σ₁₁(${m}) − τ(${m}))`, bs(65520n * (sigma(11, m) - tau[m]) / 691n)]);
        what = (D.A ? `rA_twentyfour: the counts from the code's weights equal r_Λ(m) + r(1)τ(m) at m = 1 … ${M}, with r(1) = ${r1} (roots_twentyfour: 48 for the Golay code, 720 for e8³); `
          : `the Leech row: r(1) = 0, and its counts are the coefficients of E₄³ − 720Δ; `) +
          `leechQ_shell_sigma: 691 r_Λ(m) = 65520 (σ₁₁(m) − τ(m)) at every m ≤ ${M}; lattice_shell_two: r(2) + 24 r(1) = 196560`;
      }
      rows.unshift(['rank n, words', n + ', ' + (D.k ? 2 ** D.k : '—')]);
      return {svg: P.svg('Theta coefficients of Construction A against the modular form'), rows, check: [ok, what]};
    },
    note: 'For each code the browser lists its words, counts them by weight, and substitutes θ₃(2τ), θ₂(2τ) into the weight enumerator: the dots are the shell counts of the lattice that this gives. ' +
      'At rank 16 they fall on 480σ₇(m) for both E8 ⊕ E8 and D16⁺ (two lattices, one theta function). At rank 24 the counts minus Leech\'s are r(1)·τ(m): the line is τ(m)/m^{11/2} and the dots sit on it, so the whole difference from the Leech lattice is a multiple of Δ fixed by the number of roots. ' +
      'Lean proves Θ_L = W_C(θ₃(2τ), θ₂(2τ)) for every code, the rank-16 and rank-24 counts, and that Leech and N(A₁²⁴) differ by exactly 48Δ (RH.PlaneJoins.leech_theta_contrast); the browser checks them shell by shell up to m = 12.'
  });
})();
