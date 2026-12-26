(() => {
  // 10.27 The plane of the step, over any field and any ring of integers.
  // Cell 1: photonCount n p = Σ_{j < n−1} p^j + p^{n/2 − 1} (RH.ShtukaFamily.photonCount), the isotropic lines of the
  //         hyperbolic form u·v on F_p^{n/2} × F_p^{n/2} (photonCount_isotropic), and the plane added (photon_plane).
  // Cell 2: the golden clock of the E8 → H4 fold on the integers (B, A) of A + Bφ: goldenClass = [[2, 1], [1, 1]],
  //         read at φ and ψ it is the boost by φ² (clock_golden_element, clock_pow_rapidity, clock_hole).
  const photonCount = (n, p) => { let s = 0; for (let j = 0; j < n - 1; j++) s += p ** j; return s + p ** (n / 2 - 1); };
  // #{(u, v) : u·v = 0 mod p}, u, v in F_p^h, by running over every pair
  function isoCount(p, h) {
    const N = p ** h, vecs = [];
    for (let i = 0; i < N; i++) { const v = []; let t = i; for (let k = 0; k < h; k++) { v.push(t % p); t = Math.floor(t / p); } vecs.push(v); }
    let c = 0;
    for (let a = 0; a < N; a++) { const u = vecs[a];
      for (let b = 0; b < N; b++) { const w = vecs[b]; let s = 0; for (let k = 0; k < h; k++) s += u[k] * w[k]; if (s % p === 0) c++; } }
    return c;
  }
  const cache = {};
  const iso = (p, n) => { const key = p + ',' + n; if (!(key in cache)) cache[key] = p ** n <= 600000 ? isoCount(p, n / 2) : null; return cache[key]; };

  LIVE.add('10.27', {
    title: 'The isotropic lines of the plane sum, counted, and what adding one plane does to them',
    formula: 'photonCount(n, p) = Σ_{j<n−1} p^j + p^{n/2−1};  N(n, p) = #{(u, v) ∈ F_p^{n/2} × F_p^{n/2} : u·v = 0}, counted pair by pair;  ' +
      'lines = (N − 1)/(p − 1);  plane added: photonCount(n + 2, p) = 1 + pⁿ + p·photonCount(n, p)',
    controls: [{k: 'p', label: 'p', options: [2, 3, 5, 7], value: 3}, {k: 'n', label: 'rank n', min: 2, max: 16, step: 2, value: 6}],
    lean: ['RH.ShtukaFamily.photonCount', 'RH.ShtukaFamily.photonCount_isotropic', 'RH.PlaneJoins.photon_plane'],
    draw(v) {
      const p = v.p, n = v.n, ns = [];
      for (let k = 2; k <= 16; k += 2) ns.push(k);
      const pc = ns.map(k => photonCount(k, p)), top = Math.log10(photonCount(16, p)) * 1.06;
      const P = plot(1, 17, 0, top, 'rank n (the plane added at each step of 2)', 'log₁₀ of the number of isotropic lines');
      P.line(ns.map((k, i) => [k, Math.log10(pc[i])]), CA, 2);
      let okIso = true, okPlane = true, counted = 0;
      ns.forEach((k, i) => {
        const N = iso(p, k);
        if (N !== null) { counted++; const lines = (N - 1) / (p - 1); if (lines !== pc[i]) okIso = false; P.dot(k, Math.log10(lines), C1, k === n ? 6 : 4); }
        if (k + 2 <= 16 && photonCount(k + 2, p) !== 1 + p ** k + p * pc[i]) okPlane = false;
      });
      P.dot(n, Math.log10(photonCount(n, p)), C2, 3).text(n, Math.log10(photonCount(n, p)), 'n = ' + n, 'start', 8, -6);
      const N = iso(p, n), prev = n >= 4 ? photonCount(n - 2, p) : null;
      const rows = [['photonCount(' + n + ', ' + p + ')', String(photonCount(n, p))],
        ['counted: (N − 1)/(p − 1)', N === null ? 'p^n too large to run over here' : `(${N} − 1)/${p - 1} = ${(N - 1) / (p - 1)}`],
        ['plane added: 1 + p^' + (n - 2) + ' + p·photonCount(' + (n - 2) + ')', prev === null ? '(n = 2 is the start)' : `1 + ${p ** (n - 2)} + ${p}·${prev} = ${1 + p ** (n - 2) + p * prev}`],
        ['isotropic vectors 1 + (p − 1)·photonCount', String(1 + (p - 1) * photonCount(n, p))]];
      return {svg: P.svg('Isotropic lines of the hyperbolic form by rank'), rows,
        check: [okIso && okPlane, `photonCount_isotropic at p = ${p}: the pairs (u, v) with u·v = 0 were run over at ${counted} ranks n ≤ 16 (those with pⁿ ≤ 600000), and (N − 1)/(p − 1) equals photonCount(n, p) at each; ` +
          `photon_plane: photonCount(k + 2) = 1 + p^k + p·photonCount(k) at k = 2, 4, …, 14`]};
    },
    note: 'The line is photonCount(n, p) from its definition; the dots are the isotropic lines of the hyperbolic form u·v over F_p, found in the browser by testing every pair (u, v). ' +
      'Each step of 2 in the rank is one plane added: the count becomes 1 + pⁿ + p times the old count. Lean proves the isotropic count at every rank and every prime ' +
      '(RH.ShtukaFamily.photonCount_isotropic) and the step (RH.PlaneJoins.photon_plane); here they are tested at the ranks small enough to run over.'
  });

  // ---- the golden clock on (B, A) ----
  const phi = (1 + Math.sqrt(5)) / 2, psi = (1 - Math.sqrt(5)) / 2;
  const STARTS = {'4 + 0φ (a root)': [4, 0], '3 + 1φ': [3, 1], '2 + 1φ': [2, 1], '1 + 1φ': [1, 1], '5 + 2φ': [5, 2]};
  const lucas = n => { let a = 2, b = 1; for (let i = 0; i < n; i++) [a, b] = [b, a + b]; return a; };

  LIVE.add('10.27', {
    title: 'The golden clock is a boost: n ticks on the integers (B, A) of A + Bφ',
    formula: '(B, A) ↦ (2B + A, B + A), the matrix [[2, 1], [1, 1]];  par = A + Bφ, perp = A + Bψ (ψ = −1/φ);  ' +
      'after n ticks par → φ²ⁿ·par, perp → φ⁻²ⁿ·perp, N = par·perp = A² + AB − B² fixed;  2cosh(2n log φ) = L₂ₙ',
    controls: [{k: 's', label: 'start A + Bφ', options: Object.keys(STARTS), value: '4 + 0φ (a root)'},
      {k: 'n', label: 'ticks n', min: 0, max: 10, step: 1, value: 3}],
    lean: ['YangMills.GoldenTree.goldenClass', 'RH.PlaneJoins.FieldPlane.clock_golden_element', 'RH.PlaneJoins.FieldPlane.clock_pow_rapidity',
      'RH.PlaneJoins.FieldPlane.clock_hole', 'RH.PlaneJoins.FieldPlane.lightCone_form', 'RH.PlaneJoins.FieldPlane.roots_two_points'],
    draw(v) {
      const [A0, B0] = STARTS[v.s], n = v.n, orb = [[B0, A0]];
      for (let k = 0; k < 10; k++) { const [B, A] = orb[k]; orb.push([2 * B + A, B + A]); }
      const par0 = A0 + B0 * phi, perp0 = A0 + B0 * psi, N0 = A0 * A0 + A0 * B0 - B0 * B0;
      let ok = true;
      orb.forEach(([B, A], k) => {
        const par = A + B * phi, perp = A + B * psi;
        if (Math.abs(par / (phi ** (2 * k) * par0) - 1) > 1e-9 || Math.abs(perp - psi ** (2 * k) * perp0) > 1e-12 * (Math.abs(A) + Math.abs(B))) ok = false;
        if (A * A + A * B - B * B !== N0) ok = false;
        if (Math.abs(2 * Math.cosh(k * 2 * Math.log(phi)) / lucas(2 * k) - 1) > 1e-10) ok = false;
      });
      const tr = 3, horiz = [phi * phi / 2, 1 / (2 * phi * phi)], kd = r => r * r - 2 * (tr / 4) * r + 0.25;
      if (Math.abs(phi * phi + 1 / (phi * phi) - tr) > 1e-12 || horiz.some(r => Math.abs(kd(r)) > 1e-12)) ok = false;
      const L = orb.map(([B, A]) => [Math.log10(A + B * phi), Math.log10(A + B * psi)]);
      const lo = Math.min(...L.map(x => x[1])) - 0.4, hi = Math.max(...L.map(x => x[0])) + 0.4;
      const P = plot(lo, hi, lo, hi, 'log₁₀ par = log₁₀(A + Bφ)', 'log₁₀ perp = log₁₀(A + Bψ)', {h: 360});
      P.line([[lo, Math.log10(N0) - lo], [hi, Math.log10(N0) - hi]], CM, 1.5, '5 4')
        .text(lo + 0.2, Math.log10(N0) - lo - 0.2, 'par·perp = N = ' + N0, 'start', 4, 14);
      P.line(L.slice(0, n + 1), C1, 2);
      L.forEach((q, k) => P.dot(q[0], q[1], k === n ? C2 : C1, k === n ? 6 : 3));
      const [Bn, An] = orb[n];
      const rows = [['tick n', String(n)], ['(B, A) after n ticks', `(${Bn}, ${An})`],
        ['par = A + Bφ', fmt(An + Bn * phi, 6) + ' = φ^' + 2 * n + ' · ' + fmt(par0, 4)],
        ['perp = A + Bψ', fmt(An + Bn * psi, 8) + ' = φ^−' + 2 * n + ' · ' + fmt(perp0, 4)],
        ['N = A² + AB − B²', String(An * An + An * Bn - Bn * Bn)],
        ['2cosh(2n log φ) and L₂ₙ', fmt(2 * Math.cosh(2 * n * Math.log(phi)), 4) + ' and ' + lucas(2 * n)],
        ['horizons of the hole of trace 3', fmt(horiz[0], 6) + ', ' + fmt(horiz[1], 6) + '  (φ^{±2}/2)']];
      return {svg: P.svg('Orbit of the golden clock in the light-cone plane'), rows,
        check: [ok, `clock_golden_element at ticks 0 … 10 from ${v.s}: the integer orbit of [[2, 1], [1, 1]] read at φ is φ^{2k}·par and read at ψ is φ^{−2k}·perp (par to relative error 10⁻⁹; perp, which is a difference of large integers, to 10⁻¹²·(|A| + |B|)), and A² + AB − B² = ${N0} stays fixed (lightCone_form); ` +
          `clock_pow_rapidity: 2cosh(2k log φ) = L_{2k}; clock_hole: trace 3 = φ² + φ⁻², and r² − (3/2)r + ¼ vanishes at φ^{±2}/2`]};
    },
    note: 'Each dot is one tick of the clock, computed on integers by the matrix [[2, 1], [1, 1]] and then read at the two real places of ℚ(√5). On logarithmic axes the boost is a slide along the line par·perp = N: one tick moves par up and perp down by the same factor φ². ' +
      'The start 4 + 0φ is the point (4, 4) of the plane where half the 240 roots of E8 sit; one tick takes it to (4φ², 4φ⁻²), where the other half sit (RH.PlaneJoins.FieldPlane.roots_two_points). ' +
      'Lean proves the matrix identity, the rapidity 2 log φ with 2cosh = L₂ₙ, and the hole with horizons φ^{±2}/2; the browser checks them on the orbit drawn.'
  });
})();
