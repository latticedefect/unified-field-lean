(() => {
  // ---- trapping on the (q + 1)-regular tree: A + V δ₀ in its radial (Jacobi) form (RH.TreeTrapping) ----
  const NJ = 400;
  // the number of eigenvalues below x of the Jacobi matrix: V at the root, √(q + 1) then √q off the diagonal (Sturm)
  function below(q, V, x) {
    let d = V - x, c = d < 0 ? 1 : 0;
    for (let i = 1; i < NJ; i++) {
      const b2 = i === 1 ? q + 1 : q;
      d = -x - b2 / (d === 0 ? 1e-300 : d);
      if (d < 0) c++;
    }
    return c;
  }
  function eig(q, V, which) {                       // which = NJ − 1: the top eigenvalue; 0: the bottom one
    let lo = -Math.abs(V) - 2 * Math.sqrt(q + 1) - 1, hi = -lo;
    for (let it = 0; it < 200; it++) { const mid = (lo + hi) / 2; if (below(q, V, mid) > which) hi = mid; else lo = mid; if (hi - lo < 1e-14) break; }
    return (lo + hi) / 2;
  }
  const eta = q => Math.log(q) / 2;                 // RH.BoostRotation.rapidity

  LIVE.add('10.16', {
    title: 'A defect at the root of the tree traps a state exactly when V > 2 sinh η',
    formula: 'H = A + Vδ₀ on the (q + 1)-regular tree, radial sector: V at the root, √(q + 1) then √q off the diagonal;  η = ½ log q;  ' +
      'a bound state above the band exists iff V > 2 sinh η = (q − 1)/√q, at E = 2√q cosh(arsinh(V/2) − η), with ψ_{r+1}/ψ_r = e^{−ξ}/√q, ξ = arsinh(V/2) − η',
    controls: [{k: 'V', label: 'defect V', min: -6, max: 6, step: 0.05, value: 1.5}, {k: 'q', label: 'q', options: [2, 3, 4, 5, 7, 9], value: 2}],
    lean: ['RH.TreeTrapping.bound_state_iff', 'RH.TreeTrapping.bound_state_energy', 'RH.TreeTrapping.bound_state_below_iff',
      'RH.TreeTrapping.bound_state_energy_below', 'RH.TreeTrapping.jacobi_eqs', 'RH.TreeTrapping.no_bound_state_in_band',
      'RH.TreeTrapping.vacuum_bound_state', 'RH.TreeTrapping.threshold_eq', 'RH.BoostRotation.rapidity'],
    draw(v) {
      const q = v.q, V = v.V, s = Math.sqrt(q), et = eta(q), Vc = 2 * Math.sinh(et), Vv = (q * q - 1) / q;
      const top = eig(q, V, NJ - 1), bot = eig(q, V, 0), edge = 2 * s;
      const Eup = x => 2 * s * Math.cosh(Math.asinh(x / 2) - et);
      const checks = [], say = [];
      // above the band
      if (V > Vc + 1e-12) {
        const xi = Math.asinh(V / 2) - et, E = Eup(V);
        checks.push(top <= E + 1e-9);
        if (xi * NJ > 25) {
          let u0 = 1, u1 = (top - V) / Math.sqrt(q + 1), u2 = (top * u1 - Math.sqrt(q + 1) * u0) / s, worst = Math.abs(u2 / u1 - Math.exp(-xi));
          for (let r = 2; r <= 5; r++) { const u3 = (top * u2 - s * u1) / s; worst = Math.max(worst, Math.abs(u3 / u2 - Math.exp(-xi))); u1 = u2; u2 = u3; }
          checks.push(Math.abs(top - E) < 1e-9, worst < 1e-6);
          say.push(`top eigenvalue of the ${NJ}-site Jacobi matrix ${top.toFixed(10)} = 2√q cosh(arsinh(V/2) − η) = ${E.toFixed(10)}; its vector decays by e^{−ξ} per sphere (error ${worst.toExponential(1)})`);
        } else say.push(`just above threshold (ξ = ${xi.toExponential(2)}): the state is wider than the ${NJ} sites; top eigenvalue ${top.toFixed(6)} ≤ E = ${E.toFixed(6)}`);
      } else {
        checks.push(top <= edge + 1e-9);
        say.push(`V ≤ 2 sinh η: no state above the band; top eigenvalue ${top.toFixed(6)} ≤ 2√q = ${edge.toFixed(6)}`);
      }
      // below the band (the bipartite flip)
      if (V < -Vc - 1e-12) {
        const xi = Math.asinh(-V / 2) - et, E = -Eup(-V);
        checks.push(bot >= E - 1e-9);
        if (xi * NJ > 25) { checks.push(Math.abs(bot - E) < 1e-9); say.push(`bottom eigenvalue ${bot.toFixed(10)} = −2√q cosh(arsinh(−V/2) − η)`); }
      } else { checks.push(bot >= -edge - 1e-9); say.push(`no state below the band (bottom ${bot.toFixed(6)} ≥ −2√q)`); }
      checks.push(Math.abs(Vc - (q - 1) / s) < 1e-12);
      // the picture: energies against V
      const ymax = Math.max(q + 3, Eup(6) + 0.5), P = plot(-6, 6, -ymax, ymax, 'defect V', 'energy E');
      P.raw(`<rect x="${P.X(-6)}" y="${P.Y(edge)}" width="${P.X(6) - P.X(-6)}" height="${P.Y(-edge) - P.Y(edge)}" fill="var(--matter)" fill-opacity=".14"/>`);
      P.text(-5.8, edge, 'band |E| ≤ 2√q', 'start', 0, 14);
      const up = range(Vc, 6, 300), dn = range(-6, -Vc, 300);
      P.line(up.map(x => [x, Eup(x)]), C2, 2.4).line(dn.map(x => [x, -Eup(-x)]), C2, 2.4);
      P.line([[Vc, -ymax], [Vc, ymax]], C3, 1, '4 4').line([[-Vc, -ymax], [-Vc, ymax]], C3, 1, '4 4').text(Vc, -ymax, 'V = 2 sinh η', 'start', 4, -6);
      if (Vv <= 6) P.dot(Vv, q + 1, CA, 5).text(Vv, q + 1, 'vacuum E = q + 1 at V = 2 sinh 2η', 'end', -8, -6);
      P.dot(V, top, 'var(--hi)', 5).dot(V, bot, 'var(--hi)', 5);
      return {svg: P.svg('Bound states of a root defect'), rows: [
        ['rapidity η = ½ log q', fmt(et, 6)], ['threshold 2 sinh η = (q − 1)/√q', fmt(Vc, 6)], ['band edge 2√q', fmt(edge, 6)],
        ['top and bottom eigenvalues (Jacobi, ' + NJ + ' sites)', fmt(top, 8) + ', ' + fmt(bot, 8)],
        ['bound state above: E = 2√q cosh(arsinh(V/2) − η)', V > Vc ? fmt(Eup(V), 8) : 'none'],
        ['vacuum defect 2 sinh 2η = (q² − 1)/q', fmt(Vv, 6)]],
        check: [checks.every(Boolean), say.join('; ')]};
    },
    note: 'The shaded band is the spectrum of the tree, |E| ≤ 2√q. A defect V at the root pulls one state out of the band once V passes the ' +
      'threshold 2 sinh η = (q − 1)/√q, η = ½ log q the rapidity of the step; the curve is its energy 2√q cosh(arsinh(V/2) − η), and below the band its ' +
      'mirror under the bipartite flip. At V = 2 sinh 2η the trapped state sits at the vacuum energy q + 1. Lean proves all of this on the radial ' +
      'equations (<code>bound_state_iff</code>, <code>bound_state_energy</code>, <code>bound_state_below_iff</code>, <code>vacuum_bound_state</code>); ' +
      'the reduction of the tree to its radial sector is cited there. The dots are computed here independently: the top and bottom eigenvalues ' +
      'of the 400-site Jacobi matrix (<code>jacobi_eqs</code>) by Sturm bisection.'
  });

  // ---- the harmonics of a Hecke step are Lucas sequences, and their norm is a boost or a rotation (RH.LucasDiophantine) ----
  const lucas = (P, Q, K) => { const U = [0n, 1n], V = [2n, P]; for (let k = 2; k <= K; k++) { U.push(P * U[k - 1] - Q * U[k - 2]); V.push(P * V[k - 1] - Q * V[k - 2]); } return {U, V}; };

  LIVE.add('10.16', {
    title: 'The k-th power of a Hecke step: Lucas’s V_k² − (λ² − 4q)U_k² = 4q^k, a boost off the cone and a rotation on it',
    formula: 'U₀ = 0, U₁ = 1, V₀ = 2, V₁ = λ, X_{k+2} = λX_{k+1} − qX_k;  V_k² − (λ² − 4q)U_k² = 4q^k;  a_k = U_{k+1}(λ, q);  ' +
      'λ = 2√q cos θ: (V_k, √|D|U_k) = 2√q^k(cos kθ, sin kθ);  λ = 2√q cosh ξ: (V_k, √D U_k) = 2√q^k(cosh kξ, sinh kξ)',
    controls: [{k: 'lam', label: 'eigenvalue λ', min: 0, max: 14, step: 1, value: 2}, {k: 'K', label: 'powers k ≤', min: 4, max: 40, step: 1, value: 16},
      {k: 'q', label: 'q', options: [2, 3, 5, 7, 11, 13], value: 3}],
    lean: ['RH.LucasDiophantine.lucasU', 'RH.LucasDiophantine.lucasV', 'RH.LucasDiophantine.lucas_norm', 'RH.LucasDiophantine.heckePow_eq_lucasU',
      'RH.LucasDiophantine.rotation_pair', 'RH.LucasDiophantine.boost_pair', 'RH.BoostRotation.heckePow'],
    draw(v) {
      const q = v.q, lam = v.lam, K = v.K, {U, V} = lucas(BigInt(lam), BigInt(q), K), D = BigInt(lam * lam - 4 * q);
      let normOK = true;
      for (let k = 0; k <= K; k++) if (V[k] * V[k] - D * U[k] * U[k] !== 4n * BigInt(q) ** BigInt(k)) normOK = false;
      // heckePow by its own recursion against U_{k+1}
      const hp = [1n, BigInt(lam)]; for (let k = 2; k <= K - 1; k++) hp.push(BigInt(lam) * hp[k - 1] - BigInt(q) * hp[k - 2]);
      const hpOK = hp.every((h, k) => h === U[k + 1]);
      const s = Math.sqrt(q), x = lam / (2 * s), Dn = Number(D), rot = Dn < 0, ang = rot ? Math.acos(x) : Math.acosh(x);
      const pts = [];
      let worst = 0;
      for (let k = 0; k <= K; k++) {
        const sc = 2 * s ** k, X = Number(V[k]) / sc, Y = Math.sqrt(Math.abs(Dn)) * Number(U[k]) / sc;
        const X0 = rot ? Math.cos(k * ang) : Math.cosh(k * ang), Y0 = rot ? Math.sin(k * ang) : Math.sinh(k * ang);
        worst = Math.max(worst, Math.abs(X - X0) / Math.max(1, Math.abs(X0)), Math.abs(Y - Y0) / Math.max(1, Math.abs(X0)));
        pts.push([X, Y]);
      }
      const P = plot(-1.5, 4.5, -1.5, 2.5, 'V_k/(2√q^k)', '√|λ² − 4q|·U_k/(2√q^k)', {h: 431});
      const ts = range(0, 2 * Math.PI, 300), us = range(-2, 2, 300);
      P.line(ts.map(t => [Math.cos(t), Math.sin(t)]), rot ? C1 : CM, rot ? 2 : 1, rot ? '' : '3 4');
      P.line(us.map(u => [Math.cosh(u), Math.sinh(u)]), rot ? CM : C2, rot ? 1 : 2, rot ? '3 4' : '');
      P.line([[-1.5, 0], [4.5, 0]], 'var(--grid)', 1).line([[0, -1.5], [0, 2.5]], 'var(--grid)', 1);
      pts.forEach(([X, Y], k) => { if (X < 4.6 && Y < 2.6 && Y > -1.6) P.dot(X, Y, k === 1 ? 'var(--hi)' : CA, k === 1 ? 5.5 : 3.5); });
      P.text(1, 0, 'k = 0', 'start', 6, 14);
      const tail = pts[Math.min(K, 6)];
      return {svg: P.svg('Lucas norm: circle or hyperbola'), rows: [
        ['discriminant λ² − 4q', String(D) + (rot ? ' < 0: inside the Ramanujan cone, a rotation' : ' > 0: a boost')],
        [rot ? 'Satake angle θ = arccos(λ/2√q)' : 'rapidity ξ = arcosh(λ/2√q)', fmt(ang, 6)],
        ['U_k for k ≤ 8', U.slice(0, 9).join(', ')], ['V_k for k ≤ 8', V.slice(0, 9).join(', ')],
        ['k = ' + K + ': V_K² − DU_K² = 4q^K', (V[K] * V[K] - D * U[K] * U[K]).toString().slice(0, 40) + (K > 20 ? '…' : '')],
        ['point k = 6 on the ' + (rot ? 'circle' : 'hyperbola'), f3(tail[0]) + ', ' + f3(tail[1])]],
        check: [normOK && hpOK && worst < 1e-9, `V_k² − (λ² − 4q)U_k² = 4q^k exactly (BigInt) for every k ≤ ${K}; heckePow q λ k = U_{k+1} for k < ${K}; ` +
          `the normalised pairs lie on ${rot ? 'cos² + sin² = 1 at the angles kθ' : 'cosh² − sinh² = 1 at the rapidities kξ'} (worst error ${worst.toExponential(1)})`]};
    },
    note: 'The k-th harmonic of a Hecke eigenvalue λ at q (gluing k times at one prime) is the Lucas sequence U_{k+1}(λ, q), and the pair ' +
      '(V_k, U_k) always satisfies the norm equation V_k² − (λ² − 4q)U_k² = 4q^k (Lean: <code>lucas_norm</code>, for all P, Q). Scaled by 2√q^k, ' +
      'the points sit on the unit circle when λ² < 4q (matter, Ramanujan’s cone: the vector turns by θ each step, <code>rotation_pair</code>) ' +
      'and on the hyperbola when λ² > 4q (the vacuum side: it is boosted by ξ each step, <code>boost_pair</code>). The browser computes the ' +
      'sequences exactly in BigInt from the recursion and checks the norm equation at every k, then the angles in floating point. ' +
      'λ = q + 1 is the vacuum, whose rapidity is η = ½ log q.'
  });
})();
