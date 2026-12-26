(() => {
  // ---- the interior of the hole of λ in the area-time chart (RH.GravityLaw.KerrInterior, RH.GravityLaw.KerrChiral) ----
  const kerrDelta = (M, a, r) => r * r - 2 * M * r + a * a;                         // RH.HeckeHoles.kerrDelta
  const chart = (M, k, t, Z) => {                                                    // Af, Bf, al, be, uK, thK, rK, cK
    const Af = (Z + Math.exp(-t)) / k, Bf = (Z - Math.exp(-t)) / k, al = Math.acos(Af), be = Math.acos(Bf);
    const u = (be - al) / 2, th = (al + be) / 2;
    return {al, be, u, th, r: M + k * Math.cos(u), c: Math.cos(th)};
  };
  const inWedge = (k, t, Z) => -k < Z - Math.exp(-t) && Z + Math.exp(-t) < k;      // RH.GravityLaw.KerrInterior.wedge

  LIVE.add('10.21', {
    title: 'Inside the hole of λ: the wedge of bulk time exists exactly when λ² > 4q, and there the chart solves for Kerr’s torus area',
    formula: 'M = λ/4, a = √q/2, k = √(M² − a²);  wedge = {(τ, Z) : |Z| + e^{−τ} < k};  θ ∓ u = arccos((Z ± e^{−τ})/k), r = M + k cos u;  ' +
      'Kerr’s torus area √(−Δ(r)) sin θ = e^{−τ}, Δ(r) = r² − 2Mr + a²;  2πa T_R = k, 2πa T_L = M',
    controls: [{k: 'x', label: 'λ/(2√q)', min: 0.5, max: 2.5, step: 0.05, value: 1.5}, {k: 'q', label: 'q', options: [2, 3, 5, 7], value: 3}],
    lean: ['RH.GravityLaw.KerrChiral.bulk_time_iff_two_horizons', 'RH.GravityLaw.KerrChiral.wedge_nonempty_iff', 'RH.GravityLaw.KerrInterior.wedge',
      'RH.GravityLaw.KerrInterior.al', 'RH.GravityLaw.KerrInterior.be', 'RH.GravityLaw.KerrInterior.kerr_chart_area', 'RH.GravityLaw.KerrInterior.kerr_interior_isVacuum', 'RH.GravityLaw.KerrInterior.trig',
      'RH.GravityLaw.KerrChiral.Dp_al', 'RH.GravityLaw.KerrChiral.Dm_be', 'RH.GravityLaw.KerrChiral.right_temperature',
      'RH.GravityLaw.KerrChiral.left_temperature', 'RH.KerrCFT.tR', 'RH.KerrCFT.tL', 'RH.HeckeHoles.kerrDelta', 'RH.HeckeHoles.hole_two_horizons_iff'],
    draw(v) {
      const q = v.q, lam = 2 * Math.sqrt(q) * v.x, M = lam / 4, a = Math.sqrt(q) / 2, d2 = M * M - a * a, k = d2 > 1e-12 ? Math.sqrt(d2) : 0;
      const rp = M + k, rm = M - k, tR = (rp - rm) / (4 * Math.PI * a), tL = (rp + rm) / (4 * Math.PI * a);
      const two = lam * lam - 4 * q > 1e-11, say = [];
      let ok = (k > 0) === two;
      let P;
      if (k > 0) {
        const t0 = -Math.log(k), P0 = plot(t0 - 0.3, t0 + 5, -1.15 * k, 1.15 * k, 'area time τ', 'Z = k cos u cos θ');
        P = P0;
        const ts = range(t0 + 1e-6, t0 + 5, 300);
        P.raw(`<path d="M${ts.map(t => P.X(t).toFixed(1) + ' ' + P.Y(k - Math.exp(-t)).toFixed(1)).join('L')}L${ts.slice().reverse().map(t => P.X(t).toFixed(1) + ' ' + P.Y(-(k - Math.exp(-t))).toFixed(1)).join('L')}Z" fill="var(--matter)" fill-opacity=".16"/>`);
        P.line(ts.map(t => [t, k - Math.exp(-t)]), C1, 2).line(ts.map(t => [t, -(k - Math.exp(-t))]), C1, 2);
        [0.35, 0.7, 1.05, 1.4, 1.75, 2.1, 2.45, 2.8].forEach(A => {           // null curves: θ − u = A (Dp) and θ + u = A (Dm)
          P.line(ts.map(t => { const Z = k * Math.cos(A) - Math.exp(-t); return [t, inWedge(k, t, Z) ? Z : NaN]; }), C2, 1);
          P.line(ts.map(t => { const Z = k * Math.cos(A) + Math.exp(-t); return [t, inWedge(k, t, Z) ? Z : NaN]; }), C3, 1);
        });
        // the chart at sample points of the wedge
        let eA = 0, eZ = 0, eN = 0, order = true, n = 0;
        for (let i = 0; i < 8; i++) { const t = t0 + 0.25 + 0.6 * i, w = k - Math.exp(-t);
          for (let j = -3; j <= 3; j++) { const Z = 0.9 * w * j / 3; if (!inWedge(k, t, Z)) continue; n++;
            const C = chart(M, k, t, Z), area = Math.sqrt(-kerrDelta(M, a, C.r)) * Math.sin(C.th);
            eA = Math.max(eA, Math.abs(area - Math.exp(-t)) / Math.exp(-t)); eZ = Math.max(eZ, Math.abs(k * Math.cos(C.u) * Math.cos(C.th) - Z) / k);
            order = order && C.al > 0 && C.al < C.be && C.be < Math.PI && Math.cos(C.u) > 0 && Math.sin(C.u) > 0;
            const h = 1e-6, f = (g, tt, zz) => chart(M, k, tt, zz)[g];
            const dp = (f('al', t + h, Z) - f('al', t - h, Z)) / (2 * h) + Math.exp(-t) * (f('al', t, Z + h) - f('al', t, Z - h)) / (2 * h);
            const dm = (f('be', t + h, Z) - f('be', t - h, Z)) / (2 * h) - Math.exp(-t) * (f('be', t, Z + h) - f('be', t, Z - h)) / (2 * h);
            const sc = Math.abs((f('al', t + h, Z) - f('al', t - h, Z)) / (2 * h)) + Math.abs((f('be', t + h, Z) - f('be', t - h, Z)) / (2 * h)) + 1;
            eN = Math.max(eN, (Math.abs(dp) + Math.abs(dm)) / sc); } }
        const hor = Math.abs(kerrDelta(M, a, rp)) + Math.abs(kerrDelta(M, a, rm));
        ok = ok && eA < 1e-9 && eZ < 1e-9 && order && eN < 1e-5 && hor < 1e-12 && Math.abs(2 * Math.PI * a * tR - k) < 1e-12 && Math.abs(2 * Math.PI * a * tL - M) < 1e-12;
        say.push(`λ² > 4q: two horizons r± = ${fmt(rp, 4)}, ${fmt(rm, 4)} (Δ(r±) = 0) and a wedge; at ${n} points of it √(−Δ(r)) sin θ = e^{−τ} (error ${eA.toExponential(1)}) and ` +
          `k cos u cos θ = Z (${eZ.toExponential(1)}), 0 < θ − u < θ + u < π; θ − u is constant along ∂_τ + e^{−τ}∂_Z and θ + u along ∂_τ − e^{−τ}∂_Z (differences, ${eN.toExponential(1)}); 2πaT_R = k, 2πaT_L = M`);
      } else {
        P = plot(0, 4 * M + 1, -0.2, Math.max(1, kerrDelta(M, a, 4 * M + 1)), 'r', 'Δ(r) = r² − 2Mr + a²');
        const rs = range(0, 4 * M + 1, 400), mn = Math.min(...rs.map(r => kerrDelta(M, a, r)));
        P.line([[0, 0], [4 * M + 1, 0]], CM, 1).line(rs.map(r => [r, kerrDelta(M, a, r)]), C1, 2.4).dot(M, a * a - M * M, CA, 5).text(M, a * a - M * M, 'min a² − M² at r = M', 'start', 8, -6);
        let any = false; for (let t = -3; t <= 8; t += 0.25) for (let Z = -2; Z <= 2; Z += 0.05) if (inWedge(k, t, Z)) any = true;
        ok = ok && !any && mn >= -1e-12;
        say.push(`λ² ≤ 4q: Δ(r) ≥ ${fmt(mn, 4)} has no pair of distinct roots, k = 0 and no point (τ, Z) of the grid lies in the wedge`);
      }
      return {svg: P.svg('Wedge of bulk time of the hole'), rows: [
        ['M = λ/4, a = √q/2', fmt(M, 4) + ', ' + fmt(a, 4)], ['k = √(M² − a²), half-width of the wedge', fmt(k, 6)],
        ['right temperature T_R = (r₊ − r₋)/(4πa)', fmt(tR, 6)], ['left temperature T_L = (r₊ + r₋)/(4πa)', fmt(tL, 6)],
        ['the wedge opens at τ = −log k', k > 0 ? fmt(-Math.log(k), 4) : 'never']],
        check: [ok, say.join('; ')]};
    },
    note: 'The hole of an eigenvalue λ at q has M = λ/4, a = √q/2. Between its horizons Kerr’s two commuting symmetries have tori of area ' +
      '√(−Δ) sin θ, and taking that area as time τ = −log(area) gives the chart (τ, Z) on the shaded wedge |Z| + e^{−τ} < k; the red and blue curves ' +
      'are its two null directions θ − u, θ + u. Lean proves that the Kerr metric pulled back through this chart is a vacuum Gowdy space-time ' +
      '(<code>kerr_interior_isVacuum</code> in KerrInterior), that e^{−τ} is the torus area (<code>kerr_chart_area</code>), that the wedge’s ' +
      'half-width is 2πa T_R (<code>right_temperature</code>), and that the wedge exists exactly when the hole has two horizons, λ² > 4q ' +
      '(<code>bulk_time_iff_two_horizons</code>); inside the Ramanujan cone there is no bulk time. The browser evaluates the chart at sample ' +
      'points and differentiates it numerically; it does not check the field equations.'
  });
})();
