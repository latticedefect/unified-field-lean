(() => {
  const PI = Math.PI;
  // RH.KerrComplexTime (horizons, with the record's clamped root), RH.KerrCFT (temperatures), RH.FabricEntropy (charge, Cardy, areas)
  const Dq = (M, a) => Math.sqrt(Math.max(0, M * M - a * a)), rp = (M, a) => M + Dq(M, a), rm = (M, a) => M - Dq(M, a);
  const tL = (M, a) => (rp(M, a) + rm(M, a)) / (4 * PI * a), tR = (M, a) => (rp(M, a) - rm(M, a)) / (4 * PI * a);
  const angMom = (M, a) => M * a, charge = (M, a) => 12 * angMom(M, a);
  const cardy = (M, a) => PI * PI / 3 * (charge(M, a) * tL(M, a) + charge(M, a) * tR(M, a));
  const area = (M, a) => 4 * PI * (rp(M, a) ** 2 + a * a), innerArea = (M, a) => 4 * PI * (rm(M, a) ** 2 + a * a);
  const near = (x, y) => Math.abs(x - y) <= 1e-11 * Math.max(1, Math.abs(x), Math.abs(y));

  LIVE.add('10.13', {
    title: "Cardy's formula is the area on the hole of a Hecke value, and the two horizons' entropies multiply to (2πJ)²",
    formula: 'M = λ/4, a = √q/2, J = Ma, c = 12J;  T_L = (r₊ + r₋)/(4πa), T_R = (r₊ − r₋)/(4πa);  S_Cardy = (π²/3)(cT_L + cT_R) against A/4 = π(r₊² + a²);  ' +
      'S₊S₋ = (A₊/4)(A₋/4) against (2πJ)²;  √q·2π(T_L ± T_R) against the roots of X² − λX + q',
    controls: [{k: 'q', label: 'q', options: [2, 3, 4, 5, 7, 9, 11, 13], value: 4}, {k: 'c', label: 'λ/(2√q) (real horizons from 1 on)', min: 1, max: 3, step: 0.01, value: 1.4}],
    lean: ['RH.FabricEntropy.cardy', 'RH.FabricEntropy.area', 'RH.FabricEntropy.innerArea', 'RH.FabricEntropy.charge', 'RH.KerrCFT.tL', 'RH.KerrCFT.tR',
      'RH.FabricEntropy.cardy_eq_area', 'RH.FabricEntropy.entropy_product', 'RH.KerrCFT.frobenius_of_temps'],
    draw(v) {
      const q = +v.q, sq = Math.sqrt(q), lam = 2 * sq * v.c, M = lam / 4, a = sq / 2, J = angMom(M, a);
      const S = cardy(M, a), A4 = area(M, a) / 4, B4 = innerArea(M, a) / 4;
      const al = sq * (2 * PI * tL(M, a) + 2 * PI * tR(M, a)), be = sq * (2 * PI * tL(M, a) - 2 * PI * tR(M, a));
      const ok = near(S, A4) && near(A4, PI * (rp(M, a) ** 2 + a * a)) && near(A4 * B4, (2 * PI * J) ** 2) &&
        near(al + be, lam) && near(al * be, q) && Math.abs(al * al - lam * al + q) <= 1e-10 * Math.max(1, al * al);
      // the picture: S₊, S₋, their geometric mean 2πJ, against λ from the edge 2√q to 6√q; Cardy's value as dots
      const ls = range(2 * sq, 6 * sq, 160), ymax = area(1.5 * sq, a) / 4 * 1.05;
      const P = plot(2 * sq, 6 * sq, 0, ymax, 'λ (the edge λ = 2√q at the left)', 'entropy: S₊ = A₊/4 (red), S₋ = A₋/4 (blue), 2πJ (dashed), Cardy (dots)');
      P.line(ls.map(l => [l, area(l / 4, a) / 4]), C2, 2.5).line(ls.map(l => [l, innerArea(l / 4, a) / 4]), C1, 2.5)
        .line(ls.map(l => [l, 2 * PI * angMom(l / 4, a)]), CM, 1.5, '6 4');
      range(2 * sq, 6 * sq, 16).forEach(l => P.dot(l, cardy(l / 4, a), CA, 3));
      P.line([[lam, 0], [lam, ymax]], C3, 1, '3 3').dot(lam, A4, C2, 6).dot(lam, B4, C1, 6);
      if (q + 1 >= 2 * sq && q + 1 <= 6 * sq) P.line([[q + 1, 0], [q + 1, ymax * 0.12]], CA, 2).text(q + 1, ymax * 0.12, 'photon q + 1', 'middle', 0, -4);
      return {svg: P.svg('Cardy entropy and horizon areas'), rows: [
        ['λ, M, a, J = Ma', [lam, M, a, J].map(x => fmt(x, 4)).join(', ')], ['r₋, r₊', fmt(rm(M, a), 5) + ', ' + fmt(rp(M, a), 5)],
        ['2πT_L, 2πT_R', fmt(2 * PI * tL(M, a), 5) + ', ' + fmt(2 * PI * tR(M, a), 5)], ['Cardy (π²/3)(cT_L + cT_R)', fmt(S, 8)], ['A₊/4 = π(r₊² + a²)', fmt(A4, 8)],
        ['S₊·S₋, (2πJ)²', fmt(A4 * B4, 8) + ', ' + fmt((2 * PI * J) ** 2, 8)], ['Frobenius pair √q·2π(T_L ± T_R)', fmt(al, 6) + ', ' + fmt(be, 6)],
        ['S₊/S₋ (= q at the photon)', fmt(A4 / B4, 6)]],
        check: [ok, `cardy_eq_area at q = ${q}, λ = ${fmt(lam, 4)}: Cardy = ${fmt(S, 6)} = A/4; entropy_product: S₊S₋ = (2πJ)² = ${fmt((2 * PI * J) ** 2, 6)}; ` +
          `frobenius_of_temps: α + β = λ, αβ = q, both roots of X² − λX + q`]};
    },
    note: 'The Hecke value λ at q is the Kerr hole M = λ/4, a = √q/2. Its hidden conformal symmetry has central charge 12J and temperatures ' +
      'T_L, T_R, and Cardy\'s count of states equals a quarter of the horizon area; the inner horizon\'s entropy times the outer is (2πJ)² for ' +
      'every λ, which is αβ = q for the Frobenius pair carried by the temperatures. Computed here from the definitions; Lean proves the ' +
      'identities for every q > 0 and λ² ≥ 4q (RH.FabricEntropy.cardy_eq_area, entropy_product; RH.KerrCFT.frobenius_of_temps). That 12J is ' +
      'the central charge is the Kerr/CFT convention the file adopts.'
  });

  // ---- the second law on a reversible walk ----
  const WALKS = ['birth–death on 6 states, π ∝ (1, 2, 3, 3, 2, 1)', 'cycle of 7, π ∝ (1, 1, 2, 3, 5, 8, 13)', 'star of 6, centre heavy'];
  function makeWalk(kind) {
    let pi, nb;
    if (kind === 0) { pi = [1, 2, 3, 3, 2, 1]; nb = i => [i - 1, i + 1].filter(j => j >= 0 && j < 6); }
    else if (kind === 1) { pi = [1, 1, 2, 3, 5, 8, 13]; nb = i => [(i + 6) % 7, (i + 1) % 7]; }
    else { pi = [5, 1, 1, 2, 1, 3]; nb = i => (i === 0 ? [1, 2, 3, 4, 5] : [0]); }
    const n = pi.length, dmax = Math.max(...pi.map((_, i) => nb(i).length));
    const P = pi.map((_, i) => { const row = Array(n).fill(0); nb(i).forEach(j => { row[j] = Math.min(1, pi[j] / pi[i]) / (dmax + 1); });
      row[i] = 1 - row.reduce((s, x) => s + x, 0); return row; });              // Metropolis: π_i P_ij = π_j P_ji
    return {pi, P, n};
  }
  const step = (W, f) => W.P.map(row => row.reduce((s, p, j) => s + p * f[j], 0));
  const Rent = (W, f) => -W.pi.reduce((s, p, i) => s + p * Math.log(f[i]), 0);
  const cij = (W, i, j) => W.pi[i] * W.P[i][j];
  const dissipation = (W, f) => 0.5 * f.reduce((s, fi, i) => s + f.reduce((t, fj, j) => t + cij(W, i, j) * (fi - fj) ** 2 / (fi * fj), 0), 0);
  const loss = (W, u) => 0.5 * u.reduce((s, ui, i) => s + u.reduce((t, uj, j) => t + cij(W, i, j) * (ui - uj) ** 2, 0), 0);
  const flow = (W, f0, T, h) => { let f = f0.slice(); if (T === 0) return f; const n = Math.max(1, Math.ceil(Math.abs(T) / h - 1e-9)); h = T / n;   // T < 0 runs the linear flow backwards
    const F = g => step(W, g).map((x, i) => x - g[i]);
    for (let k = 0; k < n; k++) f = rk4((t, y) => F(y), 0, f, h);
    return f; };

  LIVE.add('10.13', {
    title: 'The second law on a reversible walk is an identity: dR/dt = −½ Σ c_ij (f_i − f_j)²/(f_i f_j)',
    formula: 'df/dt = (P − 1)f from f(0);  R(f) = −Σᵢ πᵢ log fᵢ;  dR/dt (central difference) against −½ Σᵢⱼ πᵢPᵢⱼ (fᵢ − fⱼ)²/(fᵢfⱼ);  ' +
      'R(Pf) ≤ R(f);  ½ Σ πᵢPᵢⱼ (log fᵢ − log fⱼ)² ≤ the dissipation',
    controls: [{k: 'w', label: 'walk', options: WALKS, value: WALKS[0]}, {k: 't', label: 'time t', min: 0, max: 6, step: 0.05, value: 1}],
    lean: ['YangMills.Walk.R', 'YangMills.Walk.dissipation', 'YangMills.Walk.loss', 'YangMills.Walk.hasDerivAt_R', 'YangMills.Walk.sum_rate_eq_dissipation',
      'YangMills.Walk.R_step_le', 'YangMills.Walk.loss_log_le_dissipation'],
    draw(v) {
      const W = makeWalk(WALKS.indexOf(v.w)), n = W.n;
      let okBal = true; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (Math.abs(cij(W, i, j) - cij(W, j, i)) > 1e-14) okBal = false;
      const g0 = Array.from({length: n}, (_, i) => 0.3 + 2.4 * (((i * 7 + 3) % n) / (n - 1)));
      const Z = W.pi.reduce((s, p) => s + p, 0) / W.pi.reduce((s, p, i) => s + p * g0[i], 0), f0 = g0.map(x => x * Z);   // Σ πᵢ fᵢ = Σ πᵢ, so R ≥ 0
      const h = 0.005, t = v.t, f = flow(W, f0, t, h), e = 1e-3;
      const fp = flow(W, f, e, e / 4), fm = flow(W, f, -e, e / 4);
      const dR = (Rent(W, fp) - Rent(W, fm)) / (2 * e);
      const dis = dissipation(W, f), okD = Math.abs(dR + dis) <= 1e-5 * Math.max(1, dis);
      const rate = f.reduce((s, fi, i) => s + W.pi[i] * ((step(W, f)[i] - fi) / fi), 0), okRate = Math.abs(rate - dis) <= 1e-12 * Math.max(1, dis);
      const okStep = Rent(W, step(W, f)) <= Rent(W, f) + 1e-14, okLog = loss(W, f.map(Math.log)) <= dis + 1e-14;
      // the curve R(f(s)) for s in [0, 6], and the tangent at t
      const ts = range(0, 6, 60), Rs = []; let g = f0.slice();
      ts.forEach((s, k) => { if (k) g = flow(W, g, ts[k] - ts[k - 1], h * 2); Rs.push(Rent(W, g)); });
      const lo = Math.min(...Rs), hi = Math.max(...Rs), pad = (hi - lo) * 0.15 + 1e-6;
      const P = plot(0, 6, lo - pad, hi + pad, 'time t', 'R(f(t)) = −Σ πᵢ log fᵢ(t), and its tangent of slope −dissipation at t');
      P.line(ts.map((s, k) => [s, Rs[k]]), C1, 2.5);
      const R0 = Rent(W, f); P.line([[t - 0.8, R0 + 0.8 * dis], [t + 0.8, R0 - 0.8 * dis]], C2, 2).dot(t, R0, C2, 5);
      return {svg: P.svg('entropy along a reversible walk'), rows: [
        ['weights π', W.pi.join(', ')], ['f(t)', f.map(x => fmt(x, 3)).join(', ')], ['R(f(t))', fmt(R0, 8)],
        ['dR/dt (finite difference)', fmt(dR, 8)], ['−dissipation', fmt(-dis, 8)], ['Σ πᵢ (Pf − f)ᵢ / fᵢ', fmt(rate, 8)],
        ['R(Pf) − R(f)', fmt(Rent(W, step(W, f)) - R0, 8)], ['loss of log f', fmt(loss(W, f.map(Math.log)), 8)]],
        check: [okBal && okD && okRate && okStep && okLog, `detailed balance πᵢPᵢⱼ = πⱼPⱼᵢ; hasDerivAt_R at t = ${t}: dR/dt = ${fmt(dR, 6)} against −dissipation = ${fmt(-dis, 6)}; ` +
          'sum_rate_eq_dissipation; R_step_le: one step does not raise R; loss_log_le_dissipation']};
    },
    note: 'A reversible walk (Metropolis kernels for the weights shown) carries a positive density f by df/dt = (P − 1)f. The reverse ' +
      'relative entropy R falls, and its rate of fall is the dissipation, a sum of squares over the conductances; the tangent drawn at t has ' +
      'that slope. The flow is integrated here by Runge–Kutta and the derivative taken by a finite difference: a check of the identity at ' +
      'computed numbers, not a proof. Lean proves the identity for every reversible walk and every positive f (YangMills.Walk.hasDerivAt_R, ' +
      'sum_rate_eq_dissipation), that one step does not increase R, and that the dissipation bounds the loss of log f.'
  });
})();
