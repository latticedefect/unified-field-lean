(() => {
  // τ(n) from q∏(1 − qⁿ)²⁴ in exact integers, n < 200
  const NT = 200, c = Array(NT).fill(0n); c[0] = 1n;
  for (let n = 1; n < NT; n++) for (let r = 0; r < 24; r++) for (let k = NT - 1; k >= n; k--) c[k] -= c[k - n];
  const tau = m => c[m - 1];

  LIVE.add('10.56', {
    title: 'Every prime step of Δ in the band, and its distance from the corner',
    formula: 'x_p = τ(p)/p^{11/2};  boost = x_p²/4 − 1;  |τ(p)| = 2p^{11/2}/cosh u, u = the hyperbolic distance from i of the point of Δ\'s hole at p',
    controls: [{k: 'P', label: 'primes below', min: 10, max: 199, step: 1, value: 100}, {k: 'show', label: 'axis', options: ['trace', 'distance u'], value: 'trace'}],
    lean: ['RH.PictureJoins.LehmerTurn.deltaStep', 'RH.PictureJoins.LehmerTurn.lehmerTau_iff_no_quarter_turn', 'RH.PictureJoins.LehmerTurn.deligne_lehmer_iff_rapidity',
           'RH.PictureJoins.LehmerTurn.dvd_step_energy', 'RH.PictureJoins.LehmerTurn.no_quarter_turn_lt', 'RH.HoleComplexTime.wave_distance'],
    draw(v) {
      const ps = primesTo(v.P - 1), pts = ps.map(p => { const x = Number(tau(p)) / p ** 5.5; return {p, x, u: Math.acosh(2 / Math.abs(x))}; });
      const byU = v.show !== 'trace', umax = Math.max(4, ...pts.map(q => q.u)) * 1.05;
      const P = byU ? plot(0, umax, 0, ps.length + 1, 'u = distance from i on the circle wall', 'prime (in order)') : plot(-2.2, 2.2, 0, ps.length + 1, 'trace τ(p)/p^{11/2}', 'prime (in order)');
      if (!byU) P.line([[-2, 0], [-2, ps.length + 1]], CM, 1.5).line([[2, 0], [2, ps.length + 1]], CM, 1.5).line([[0, 0], [0, ps.length + 1]], C2, 1.5, '5 4').text(0, ps.length + 1, 'quarter turn: τ(p) = 0', 'middle', 0, 12);
      pts.forEach((q, i) => P.dot(byU ? q.u : q.x, i + 1, C1, 3.5));
      let d691 = 0; ps.forEach(p => { const P_ = BigInt(p); if ((P_ ** 11n + 1n - tau(p)) % 691n === 0n) d691++; });
      const near = pts.reduce((a, b) => Math.abs(b.x) < Math.abs(a.x) ? b : a), inband = pts.every(q => Math.abs(q.x) <= 2), far = pts.reduce((a, b) => b.u > a.u ? b : a);
      const known = tau(2) === -24n && tau(3) === 252n && tau(5) === 4830n && tau(7) === -16744n;
      return {svg: P.svg('The steps of Δ'), rows: [['primes', `${ps.length}, from 2 to ${ps[ps.length - 1]}`], ['in the band |x_p| ≤ 2', inband ? 'all' : 'not all'],
        ['nearest the centre', `p = ${near.p}, x = ${fmt(near.x, 5)}, so its hole is at distance u = ${fmt(near.u, 4)} from i`], ['farthest from i', `p = ${far.p}, u = ${fmt(far.u, 4)}`],
        ['691 divides (p¹¹ + 1) − τ(p)', `${d691} of ${ps.length}`]],
        check: [known && inband && d691 === ps.length && pts.every(q => q.x !== 0), 'τ(2), τ(3), τ(5), τ(7) are −24, 252, 4830, −16744; every step is in the band (Deligne, computed); 691 divides the vacuum\'s value less Δ\'s at every prime (dvd_step_energy); none is a quarter turn (no_quarter_turn_lt covers all p below 396156469247999)']};
    },
    note: 'A prime step of Δ is the matrix of trace τ(p)/p^{11/2}. In the band it turns; at trace 0 it would be a quarter turn, and Lehmer\'s statement is that none is. On the half-plane of 10.54 the step\'s hole sits on the circle wall at hyperbolic distance u from the corner i, with |τ(p)| = 2p^{11/2}/cosh u: Deligne\'s bound puts every step on that wall, Lehmer\'s statement keeps every one at finite distance, away from the ideal points ±1. The distance reading joins three proved statements (wave_distance, deligne_lehmer_iff_rapidity, rp_iff_circle); it is not yet one Lean statement. τ is computed here in exact integers.'
  });

  LIVE.add('10.56', {
    title: 'A wave of the Gowdy lattice is one of Penrose\'s benches',
    formula: 'u″ = −(ω e^{−t})² u from its lowest state;  bench = [[√2 √W a, −√2 √W b], [√2 p/√W, −√2 q/√W]], W = ω e^{−t};  (tr/2)² − 1 ≤ occ ≤ sinh²(t/2)',
    controls: [{k: 'lw', label: 'log₁₀ ω', min: -1.5, max: 0.7, step: 0.01, value: -0.2}, {k: 'T', label: 'time t', min: 0.2, max: 5, step: 0.05, value: 3}],
    lean: ['RH.GravityLaw.RootIILimit.Heat.modeBench', 'RH.GravityLaw.RootIILimit.Heat.det_modeBench', 'RH.GravityLaw.RootIILimit.Heat.bench_chain',
           'RH.GravityLaw.RootIILimit.Heat.occ_eq_zero_iff_rotation', 'RH.GravityLaw.RootIILimit.Heat.touch_heat', 'RH.GravityLaw.RootIILimit.Free.Mode'],
    draw(v) {
      const w = 10 ** v.lw, h = 0.002, n = Math.round(v.T / h), F = (t, y) => { const W2 = (w * Math.exp(-t)) ** 2; return [y[2], y[3], -W2 * y[0], -W2 * y[1]]; };
      let y = [1 / Math.sqrt(2 * w), 0, 0, -w / Math.sqrt(2 * w)]; const tr = [[0, 0]], oc = [[0, 0]], ub = [[0, 0]]; let bad = 0, det = 0, B = null;
      for (let i = 1; i <= n; i++) { y = rk4(F, (i - 1) * h, y, h); const t = i * h, W = w * Math.exp(-t), sW = Math.sqrt(W);
        B = [[Math.SQRT2 * sW * y[0], -Math.SQRT2 * sW * y[1]], [Math.SQRT2 * y[2] / sW, -Math.SQRT2 * y[3] / sW]];
        const T_ = B[0][0] + B[1][1], occ = ((y[2] ** 2 + y[3] ** 2 + W * W * (y[0] ** 2 + y[1] ** 2)) / W - 1) / 2, bt = (T_ / 2) ** 2 - 1;
        det = Math.max(det, Math.abs(B[0][0] * B[1][1] - B[0][1] * B[1][0] - 1));
        if (bt > occ + 1e-7 || occ > Math.sinh(t / 2) ** 2 + 1e-7) bad++;
        if (i % 10 === 0) { tr.push([t, bt]); oc.push([t, occ]); ub.push([t, Math.sinh(t / 2) ** 2]); } }
      const top = Math.sinh(v.T / 2) ** 2 * 1.1 + 0.2, P = plot(0, v.T, Math.min(-1.05, ...tr.map(q => q[1])), top, 'time t', 'flips and the boost of the trace');
      P.line(ub, CM, 1.5, '5 4').line(oc, C1, 2).line(tr, C2, 2).line([[0, 0], [v.T, 0]], 'var(--edge)', 1);
      [2, 3, 5, 7, 11, 13, 23, 47, 97].forEach(p => { if (Math.log(p) <= v.T) P.line([[Math.log(p), top * 0.97], [Math.log(p), top]], CM, 1).text(Math.log(p), top, p, 'middle', 0, 12); });
      const occT = oc[oc.length - 1][1];
      return {svg: P.svg('Bench of a lattice wave'), rows: [['ω', fmt(w, 4)], ['the bench at t', `[[${fmt(B[0][0], 3)}, ${fmt(B[0][1], 3)}], [${fmt(B[1][0], 3)}, ${fmt(B[1][1], 3)}]], |det − 1| ≤ ${det.toExponential(1)}`],
        ['flips occ at t', `${fmt(occT, 5)} ≤ sinh²(t/2) = ${fmt(Math.sinh(v.T / 2) ** 2, 5)}`], ['the boost of the trace at t', fmt(tr[tr.length - 1][1], 5)]],
        check: [bad === 0 && det < 1e-6, 'determinant one (det_modeBench) and, at every step of the run, boost of the trace ≤ flips ≤ sinh²(t/2) (bench_chain); RK4, step 0.002']};
    },
    note: 'A wave of the linear Gowdy lattice, carried from the time 0 to the time t, is a matrix of SL(2, ℝ): one of Penrose\'s benches. Its flips are its distance from a rotation (none exactly when it is one, occ_eq_zero_iff_rotation) and lie between the boost of its trace, red, and the vacuum\'s boost sinh²(t/2), dashed: Hecke\'s trivial bound at Q = eᵗ. The ticks on top are one touch at the primes, t = log p, where sinh²(½ log p) = (p − 1)²/(4p) (touch_heat). A slow wave is pumped almost to the bound; a fast one turns and hardly flips. Computed here by Runge–Kutta; the chain is Lean\'s.'
  });

  LIVE.add('10.56', {
    title: 'Frobenius turns or scales every corner of a bench',
    formula: 'corner(t) = [[t − 1, 1], [t − 2, 1]] mod p;  its order divides p + 1 if (t² − 4 | p) = −1 (it turns), p − 1 if +1 (it scales)',
    controls: [{k: 'p', label: 'prime p', options: [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 83, 107, 167], value: 167}],
    lean: ['RH.LensFrobenius.corner', 'RH.LensFrobenius.corner_frob', 'RH.LensFrobenius.three_inert_iff', 'RH.LensFrobenius.frob_root', 'RH.LensFrobenius.corners_turn_167'],
    draw(v) {
      const p = v.p, md = x => ((x % p) + p) % p, pw = (b, e) => { let r = 1; b = md(b); while (e > 0) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r; };
      const mul = (A, B) => [md(A[0] * B[0] + A[1] * B[2]), md(A[0] * B[1] + A[1] * B[3]), md(A[2] * B[0] + A[3] * B[2]), md(A[2] * B[1] + A[3] * B[3])];
      const res = []; let ok = true;
      for (let t = 0; t <= 8; t++) { const D = md(t * t - 4), C = [md(t - 1), 1, md(t - 2), 1]; let X = C.slice(), k = 1;
        while (!(X[0] === 1 && X[1] === 0 && X[2] === 0 && X[3] === 1) && k <= 2 * p + 2) { X = mul(X, C); k++; }
        if (D === 0) { res.push({t, k, leg: 0}); continue; } const leg = pw(D, (p - 1) / 2) === 1 ? 1 : -1, N = leg > 0 ? p - 1 : p + 1; if (N % k) ok = false; res.push({t, k, leg, N}); }
      const basic = [0, 1, 3].every(t => md(t * t - 4) !== 0 && pw(md(t * t - 4), (p - 1) / 2) !== 1), pred = p % 60 === 23 || p % 60 === 47;
      if (p > 5 && basic !== pred) ok = false;
      const W = 640, H = 230, xs = t => 50 + t * 66; let s = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Orders of the corners">`;
      const mx = Math.log(2 * p + 2);
      res.forEach(r => { const hgt = 150 * Math.log(r.k) / mx, col = r.leg < 0 ? 'var(--hi)' : r.leg > 0 ? 'var(--matter)' : 'var(--muted)';
        s += `<rect x="${xs(r.t) - 20}" y="${180 - hgt}" width="40" height="${hgt}" rx="3" fill="${col}"/><text class="k" x="${xs(r.t)}" y="${175 - hgt}" text-anchor="middle">${r.k}</text>` +
          `<text x="${xs(r.t)}" y="198" text-anchor="middle">t = ${r.t}</text><text x="${xs(r.t)}" y="214" text-anchor="middle">${r.leg < 0 ? 'turns' : r.leg > 0 ? 'scales' : 'parabolic'}</text>`; });
      s += `<text class="k" x="20" y="20">order of the corner with t triangles, mod ${p} (log scale): red divides ${p + 1}, blue divides ${p - 1}</text></svg>`;
      return {svg: s, rows: [['p mod 60', `${p % 60}: the corners with 0, 1, 3 triangles ${basic ? 'all turn' : 'do not all turn'}`], ['orders', res.map(r => `t=${r.t}: ${r.k}`).join(', ')]],
        check: [ok, 'every corner\'s order divides p + 1 or p − 1 as the Legendre symbol of t² − 4 says (corner_frob), and the three basic corners all turn exactly when p ≡ 23, 47 mod 60 (three_inert_iff)']};
    },
    note: 'A corner of a triangulation\'s bench with t triangles is a whole matrix of trace t and determinant 1. Over the reals it turns the light when t² < 4 and scales it when t² > 4; mod p, Frobenius makes the same choice with the Legendre symbol of t² − 4, the way p is inert or split in ℚ(√(t² − 4)). The trace of a partial bench is a difference of two Plücker coordinates of the amplituhedron point (amplituhedron_frob). The orders are computed here by multiplying the matrix mod p.'
  });

  LIVE.add('10.56', {
    title: 'One negative square per focus, and Fibonacci\'s bound',
    formula: 'row form Σ c_j x_j² − 2 Σ x_j x_{j+1} (c_j = triangles at the vertex j);  ground ray g₀ = 1, g₁ = c₀ + 1, g_{j+2} = c_{j+1} g_{j+1} − g_j;  Plücker coordinates ≤ F(n − 1)',
    controls: [{k: 'n', label: 'n-gon', min: 4, max: 18, step: 1, value: 9}, {k: 'seed', label: 'triangulation', min: 1, max: 60, step: 1, value: 7}, {k: 'zig', label: 'kind', options: ['random', 'zigzag'], value: 'random'}],
    lean: ['RH.LensIndex.rowForm', 'RH.LensIndex.tri_index_one', 'RH.LensIndex.weights_sum', 'RH.LensIndex.row_form_ground', 'RH.LensIndex.tri_plucker_le_fib', 'RH.LensIndex.fib_attained'],
    draw(v) {
      const n = v.n; let seed = v.seed * 7919 + n; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647, tris = [];
      if (v.zig === 'zigzag') { let lo = 0, hi = n - 1, t = 0; while (hi - lo >= 2) { if (t % 2 === 0) { tris.push([lo, lo + 1, hi]); lo++; } else { tris.push([lo, hi - 1, hi]); hi--; } t++; } }
      else (function split(vv) { if (vv.length < 3) return; if (vv.length === 3) { tris.push(vv); return; } const k = 1 + Math.floor(rnd() * (vv.length - 2)); tris.push([vv[0], vv[k], vv[vv.length - 1]]); split(vv.slice(0, k + 1)); split(vv.slice(k)); })([...Array(n).keys()]);
      const cc = Array(n).fill(0); tris.forEach(t => t.forEach(j => cc[j]++));
      let neg = 0, q = 0; for (let j = 0; j < n; j++) { q = j === 0 ? cc[0] : cc[j] - 1 / q; if (q === 0) q = 1e-300; if (q < 0) neg++; }
      const g = [1, cc[0] + 1]; for (let j = 0; j + 2 < n; j++) g.push(cc[j + 1] * g[j + 1] - g[j]); let ws = 0; for (let k = 0; k + 1 < n; k++) ws += 1 / (g[k] * g[k + 1]);
      let form = 0; for (let j = 0; j < n; j++) form += cc[j] * g[j] * g[j]; for (let j = 0; j + 1 < n; j++) form -= 2 * g[j] * g[j + 1];
      let mx = 0; for (let i = 0; i < n; i++) { let a = 0, b = 1; for (let j = i + 1; j < n; j++) { mx = Math.max(mx, b); const nb = cc[j] * b - a; a = b; b = nb; } }
      const F = fibs(n)[n - 1], pos = j => [320 + 120 * Math.cos(2 * Math.PI * j / n - Math.PI / 2), 150 + 120 * Math.sin(2 * Math.PI * j / n - Math.PI / 2)];
      let s = '<svg viewBox="0 0 640 300" role="img" aria-label="A triangulation">';
      tris.forEach(t => { s += `<polygon points="${t.map(j => pos(j).map(z => z.toFixed(1)).join(',')).join(' ')}" fill="var(--matter)" fill-opacity=".12" stroke="var(--matter)" stroke-width="1.5"/>`; });
      for (let j = 0; j < n; j++) { const [x, y] = pos(j), lx = 320 + 138 * Math.cos(2 * Math.PI * j / n - Math.PI / 2), ly = 150 + 138 * Math.sin(2 * Math.PI * j / n - Math.PI / 2);
        s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="3.5" fill="var(--ink)"/><text class="k" x="${lx.toFixed(1)}" y="${(ly + 4).toFixed(1)}" text-anchor="middle">${cc[j]}</text>`; }
      s += '<text class="k" x="10" y="20">triangles at each vertex: the lens powers are 2 less</text></svg>';
      return {svg: s, rows: [['negative squares of the row', String(neg)], ['ground ray g', g.join(', ')], ['Σ 1/(g_k g_{k+1}), and the form at g', `${fmt(ws, 9)}, ${form}`],
        ['largest Plücker coordinate, F(n − 1)', `${mx}, ${F}${mx === F ? ': attained' : ''}`]],
        check: [neg === 1 && Math.abs(ws - 1) < 1e-9 && form === -2 && g[n - 1] === 1 && mx <= F && (v.zig !== 'zigzag' || mx === F),
                'exactly one negative square (tri_index_one, by the signs of the pivots), Σ 1/(g_k g_{k+1}) = 1 (weights_sum), the form is −2 at the ground ray (row_form_ground), and every minor is at most F(n − 1), attained by the zigzag (tri_plucker_le_fib, fib_attained)']};
    },
    note: 'Put the lenses of a triangulation in a row: their quadratic form has exactly one negative square, the bench\'s one focus. The frieze\'s ground ray, 1 at both ends, is the null vector of the ring closed with the bench\'s sign −1. The largest Plücker coordinate of the triangulation\'s point of Gr(2, n) is at most F(n − 1), and the zigzags reach it. One direction of one sign and the rest of the other is also the shape of the Hodge index the tree puts on Weil\'s form; that the two are one is a reading.'
  });
})();
