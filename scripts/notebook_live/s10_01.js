(() => {
  // ---- shared: E8 shells in doubled coordinates (RH.E8Anisotropy.e8ShellDbl), tau from q∏(1 − qᵏ)²⁴ ----
  const NMAX = 12;
  const mod4 = x => ((x % 4) + 4) % 4;
  // counts of k-tuples, all coordinates ≡ par (mod 2), by norm R ≤ Rmax and coordinate sum mod 4
  function tupleCounts(par, k, Rmax) {
    const B = Math.floor(Math.sqrt(Rmax)), vals = [];
    for (let y = -B; y <= B; y++) if (((y % 2) + 2) % 2 === par) vals.push(y);
    let T = Array.from({length: Rmax + 1}, () => [0, 0, 0, 0]);
    T[0][0] = 1;
    for (let s = 0; s < k; s++) {
      const U = Array.from({length: Rmax + 1}, () => [0, 0, 0, 0]);
      for (let R = 0; R <= Rmax; R++) for (let c = 0; c < 4; c++) {
        const t = T[R][c];
        if (!t) continue;
        for (const y of vals) { const R2 = R + y * y; if (R2 <= Rmax) U[R2][mod4(c + y)] += t; }
      }
      T = U;
    }
    return T;
  }
  let shells = null;
  function allShells() {
    if (shells) return shells;
    const Rmax = 8 * NMAX, T = [tupleCounts(0, 7, Rmax), tupleCounts(1, 7, Rmax)];
    shells = [];
    for (let n = 1; n <= NMAX; n++) {
      const N = 8 * n, B = Math.floor(Math.sqrt(N));
      let card = 0n;
      const mom = [0n, 0n, 0n, 0n, 0n];           // Σ y₀^{2k}, k = 0..4
      for (let y0 = -B; y0 <= B; y0++) {
        const par = ((y0 % 2) + 2) % 2, cnt = BigInt(T[par][N - y0 * y0][mod4(-y0)]);
        if (!cnt) continue;
        card += cnt;
        for (let k = 0; k <= 4; k++) mom[k] += cnt * BigInt(y0) ** BigInt(2 * k);
      }
      shells.push({n, card, mom});
    }
    return shells;
  }
  let taus = null;
  function tauList() {                              // τ(0..NMAX) from Δ = q ∏ (1 − qᵏ)²⁴
    if (taus) return taus;
    let c = Array(NMAX + 1).fill(0n); c[0] = 1n;
    for (let k = 1; k <= NMAX; k++) for (let r = 0; r < 24; r++)
      for (let m = NMAX; m >= k; m--) c[m] -= c[m - k];
    taus = [0n].concat(c.slice(0, NMAX));
    return taus;
  }
  const sigma3 = n => { let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d) ** 3n; return s; };
  const bs = x => String(x).replace('-', '−');
  const dfact = k => { let r = 1; for (let j = 2 * k - 1; j > 1; j -= 2) r *= j; return r; };

  LIVE.add('10.1', {
    title: 'Along an axis an E8 shell is round through degree 6, and at degree 8 it is off by −(3/2)τ(n)',
    formula: 'Sₙ = {y ∈ ℤ⁸ : all yᵢ ≡ y₀ (mod 2), Σyᵢ ≡ 0 (mod 4), Σyᵢ² = 8n} (doubled coordinates y = 2x of E8);  ' +
      'Σ_{Sₙ} y₀⁸ against 32·|Sₙ|·n⁴ − 384·τ(n), with τ from q∏(1 − qᵏ)²⁴;  D(n) = Σ_{Sₙ} x₀⁸ − |Sₙ|·n⁴/8',
    controls: [{k: 'n', label: 'shell n (norm 2n)', min: 1, max: NMAX, step: 1, value: 2}],
    lean: ['RH.LisiTriality.moment_eq', 'RH.LisiTriality.e8_defect_eq_tau_all', 'RH.E8Anisotropy.e8ShellDbl',
      'RH.E8Anisotropy.defect8', 'RH.E8Anisotropy.sphereMoment_eight_eight', 'RH.LeechLock.tau'],
    draw(v) {
      const S = allShells(), tau = tauList(), n = v.n, sh = S[n - 1], nn = BigInt(n);
      const rhs = 32n * sh.card * nn ** 4n - 384n * tau[n];
      const ok1 = sh.mom[4] === rhs, ok2 = sh.card === 240n * sigma3(n);
      // the plot: D(m)/m^{11/2} from the shell sums (bars) and −(3/2)τ(m)/m^{11/2} (dots)
      const D = S.map(s => (Number(s.mom[4]) - 32 * Number(s.card) * s.n ** 4) / 256);
      const nz = D.map((d, i) => d / (i + 1) ** 5.5), tz = tau.slice(1).map((t, i) => -1.5 * Number(t) / (i + 1) ** 5.5);
      const P = plot(0.3, NMAX + 0.7, -2, 2, 'shell m', 'D(m) / m^(11/2): bars from the shell sums, dots −(3/2)τ(m) / m^(11/2)');
      let bars = '';
      nz.forEach((z, i) => {
        const m = i + 1, x0 = P.X(m - 0.32), x1 = P.X(m + 0.32), y0 = P.Y(0), y1 = P.Y(z);
        bars += `<rect x="${x0}" y="${Math.min(y0, y1)}" width="${x1 - x0}" height="${Math.abs(y1 - y0)}" fill="${m === n ? CA : C1}" opacity="${m === n ? 0.85 : 0.45}"/>`;
      });
      P.raw(bars).line([[0.3, 0], [NMAX + 0.7, 0]], CM, 1);
      tz.forEach((z, i) => P.dot(i + 1, z, C2, 4));
      // moments through degree 8, shell mean against the round sphere of R⁸
      const rows = [['|Sₙ| (= 240σ₃(n))', String(sh.card)]];
      for (let k = 1; k <= 4; k++) {
        const shellMean = Number(sh.mom[k]) / Number(sh.card);
        let sph = (8 * n) ** k * dfact(k); for (let j = 0; j < k; j++) sph /= (8 + 2 * j);
        rows.push([`degree ${2 * k}: mean y₀^${2 * k} on Sₙ / sphere`, fmt(shellMean, 4) + ' / ' + fmt(sph, 4)]);
      }
      rows.push(['Σ y₀⁸ on Sₙ', bs(sh.mom[4])], ['32|Sₙ|n⁴ − 384τ(n)', bs(rhs)], ['τ(n)', bs(tau[n])],
        ['D(n) = Σx₀⁸ − |Sₙ|n⁴/8', bs(D[n - 1]) + ' = −(3/2)·(' + bs(tau[n]) + ')']);
      return {svg: P.svg('E8 degree-8 defect by shell'), rows,
        check: [ok1 && ok2, `moment_eq at n = ${n}: the shell sum Σ y₀⁸ = ${sh.mom[4]} counted over the ${sh.card} vectors equals 32|Sₙ|n⁴ − 384τ(n) = ${bs(rhs)}, with τ(${n}) = ${bs(tau[n])} from the product; and |Sₙ| = 240σ₃(${n})`]};
    },
    note: 'The bars are the degree-8 defect of each E8 shell along the first axis, computed in the browser by counting the shell ' +
      '(coordinate by coordinate, exact integers); the dots are −(3/2)τ(m) from the product q∏(1 − qᵏ)²⁴. Both are divided by m^{11/2}. ' +
      'The rows show that the shell mean of y₀², y₀⁴, y₀⁶ is the round sphere\'s and that y₀⁸ is not. Lean proves the degree-8 statement ' +
      'at every n (RH.LisiTriality.e8_defect_eq_tau_all, from two relations of Lisi\'s triality, |y|⁸ = (8n)⁴ and the harmonic theta ' +
      'series); the degrees 2, 4, 6 are only computed here.'
  });

  // ---- the triality t on a shell, seen in its rotation plane ----
  function enumShell(n) {
    const N = 8 * n, B = Math.floor(Math.sqrt(N)), out = [], y = new Array(8);
    for (const par of [0, 1]) {
      const rec = (i, R, s) => {
        if (i === 8) { if (R === N && mod4(s) === 0) out.push(y.slice()); return; }
        for (let a = -B; a <= B; a++) {
          if (((a % 2) + 2) % 2 !== par) continue;
          const R2 = R + a * a;
          if (R2 > N) continue;
          if (i === 7 && R2 !== N) continue;
          y[i] = a; rec(i + 1, R2, s + a);
        }
      };
      rec(0, 0, 0);
    }
    return out;
  }
  const triNum = y => [y[0] - y[1] + y[2] + y[3], y[0] - y[1] - y[2] - y[3], y[0] + y[1] + y[2] - y[3], y[0] + y[1] - y[2] + y[3],
    -y[4] + y[5] + y[6] + y[7], -y[4] + y[5] - y[6] - y[7], -y[4] - y[5] + y[6] - y[7], -y[4] - y[5] - y[6] + y[7]];
  const tri = y => triNum(y).map(z => z / 2);
  const inE8Dbl = y => y.every(a => Number.isInteger(a) && ((a - y[0]) % 2 === 0)) && mod4(y.reduce((p, q) => p + q, 0)) === 0;
  // the rotation plane of t₁ (first four coordinates): the image of t₁ − 1, made orthonormal
  const t1 = [[1, -1, 1, 1], [1, -1, -1, -1], [1, 1, 1, -1], [1, 1, -1, 1]].map(r => r.map(a => a / 2));
  const col = j => t1.map((r, i) => r[j] - (i === j ? 1 : 0));
  const dot4 = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const e1 = (() => { const c = col(0), l = Math.sqrt(dot4(c, c)); return c.map(x => x / l); })();
  const e2 = (() => { let best = null; for (let j = 1; j < 4; j++) { const c = col(j), d = dot4(c, e1), w = c.map((x, i) => x - d * e1[i]), l = Math.sqrt(dot4(w, w)); if (l > 1e-9 && (!best || l > best[1])) best = [w.map(x => x / l), l]; } return best[0]; })();
  const proj = y => [dot4(y.slice(0, 4), e1) / 2, dot4(y.slice(0, 4), e2) / 2];   // in E8 units (x = y/2)
  const cache = {};

  LIVE.add('10.1', {
    title: "Lisi's triality permutes each shell in triangles, and keeps its degree-8 sums",
    formula: '2t·y = (y₀−y₁+y₂+y₃, y₀−y₁−y₂−y₃, y₀+y₁+y₂−y₃, y₀+y₁−y₂+y₃, −y₄+y₅+y₆+y₇, −y₄+y₅−y₆−y₇, −y₄−y₅+y₆−y₇, −y₄−y₅−y₆+y₇);  ' +
      'each y ∈ Sₙ projected to the plane where t₁ turns by 120°;  Σ_{Sₙ} (y₀ − y₁ + y₂ + y₃)⁸ against 256·Σ_{Sₙ} y₀⁸',
    controls: [{k: 'n', label: 'shell n', options: [1, 2, 3], value: 1}, {k: 'i', label: 'vector', min: 0, max: 239, step: 1, value: 17}],
    lean: ['RH.LisiTriality.triNum', 'RH.LisiTriality.tri', 'RH.LisiTriality.tri_tri_tri', 'RH.LisiTriality.tri_mem_e8ShellDbl',
      'RH.LisiTriality.e8ShellDbl_moment_tri', 'RH.LisiTriality.tri_glue'],
    draw(v) {
      const n = +v.n, S = cache[n] || (cache[n] = enumShell(n)), y = S[v.i % S.length];
      let okCube = true, okShell = true, fixed = 0;
      let lhs = 0n, rhs = 0n;
      for (const z of S) {
        const a = tri(z), b = tri(a), c = tri(b);
        if (c.some((x, k) => x !== z[k])) okCube = false;
        if (!inE8Dbl(a) || a.reduce((s, x) => s + x * x, 0) !== 8 * n) okShell = false;
        if (a.every((x, k) => x === z[k])) fixed++;
        lhs += BigInt(z[0] - z[1] + z[2] + z[3]) ** 8n; rhs += BigInt(z[0]) ** 8n;
      }
      const okMom = lhs === 256n * rhs, g = tri([2, 0, 0, 0, 2, 0, 0, 0]), okGlue = g.join() === '1,1,1,1,-1,-1,-1,-1';
      const R = Math.sqrt(2 * n) * 1.08, P = plot(-R, R, -R * 0.5, R * 0.5, 'first axis of the rotation plane of t₁', 'second axis', {h: 320});
      let pts = '';
      for (const z of S) { const [a, b] = proj(z); pts += `<circle cx="${P.X(a)}" cy="${P.Y(b)}" r="1.6" fill="${CM}" opacity="0.6"/>`; }
      P.raw(pts);
      const orb = [y, tri(y), tri(tri(y))].map(proj);
      P.line([orb[0], orb[1], orb[2], orb[0]], CA, 2);
      orb.forEach((q, k) => P.dot(q[0], q[1], [C1, C2, C3][k], 5));
      const nm = z => '(' + z.map(a => (a / 2).toString().replace('-', '−')).join(', ') + ')';
      return {svg: P.svg('triality orbits on an E8 shell'), rows: [
        ['|Sₙ|', S.length], ['x = y/2', nm(y)], ['t x', nm(tri(y))], ['t² x', nm(tri(tri(y)))],
        ['vectors of Sₙ fixed by t', fixed], ['orbits of three', (S.length - fixed) / 3],
        ['Σ (y₀−y₁+y₂+y₃)⁸ / Σ y₀⁸', String(lhs) + ' / ' + String(rhs)]],
        check: [okCube && okShell && okMom && okGlue, `on all ${S.length} vectors of S${n}: t³y = y (tri_tri_tri), t y is again in S${n} (tri_mem_e8ShellDbl); ` +
          `Σ(y₀−y₁+y₂+y₃)⁸ = ${lhs} = 256·${rhs} (e8ShellDbl_moment_tri); t(2,0,0,0,2,0,0,0) = (1,1,1,1,−1,−1,−1,−1) (tri_glue)`]};
    },
    note: 'Every vector of the shell is drawn by its shadow on the 2-plane of the first four coordinates where t₁ is a rotation by 120°; ' +
      'the chosen vector and its two images form a triangle about the centre (vectors in the fixed 4-plane of t sit at the centre). ' +
      'The shell is enumerated in the browser. Lean proves t³ = 1 on the lattice, that t keeps every shell, and the relation of the ' +
      'degree-8 sums used in the proof of the defect theorem; the picture is a projection chosen here.'
  });
})();
