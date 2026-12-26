(() => {
  // 10.50 item 6: heat, entropy and the partition function. Gibbs' inequality, as the tree states it for any levels e (e₀ = 0, e_k ≥ 0, Z finite):
  // ent p ≤ t·Q + log gZ(e, t) for every law p with mean level Q and every t > 0, equality exactly at the thermal weights gW(e, t)
  // (RH.GravityLaw.RootIILimit.Gibbs.gibbs_le, gibbs_eq_iff); on the lattice of Root II with e_k = λ_k − λ₀: flipEntropy_le, flipEntropy_eq_iff.
  const K = 600;
  const LEV = {
    'one free mode, e_k = k': k => k,
    'SU(2) Casimir, e_k = k(k + 2)/4': k => k * (k + 2) / 4,
    'rotor, e_k = k²': k => k * k
  };
  const negMulLog = x => x > 0 ? -x * Math.log(x) : 0;
  const thermal = (e, t) => { const w = e.map(x => Math.exp(-t * x)), Z = w.reduce((a, b) => a + b, 0); return [w.map(x => x / Z), Z]; };
  LIVE.add('10.50', {
    title: 'Gibbs’ inequality: the entropy of the levels is at most t · heat + log Z(t), with equality only in the thermal state',
    formula: 'p = (1 − μ) w(s) + μ δ₁, w_k(s) = e^{−s e_k}/Z(s), Z(t) = Σ_k e^{−t e_k} (k < 600);  S = −Σ p_k log p_k, Q = Σ e_k p_k;  drawn: f(t) = tQ + log Z(t) for 0.1 ≤ t ≤ 6, against S',
    controls: [{k: 'lev', label: 'levels', options: Object.keys(LEV), value: 'one free mode, e_k = k'}, {k: 's', label: 'temperature of the state, 1/s', min: 0.2, max: 4, step: 0.05, value: 1},
      {k: 'mu', label: 'flip μ onto level 1', min: 0, max: 1, step: 0.05, value: 0.25}],
    lean: ['RH.GravityLaw.RootIILimit.Gibbs.gibbs_le', 'RH.GravityLaw.RootIILimit.Gibbs.gibbs_eq_iff', 'RH.GravityLaw.RootIILimit.Gibbs.gZ', 'RH.GravityLaw.RootIILimit.Gibbs.gW',
      'RH.GravityLaw.RootIILimit.Gibbs.ent', 'RH.GravityLaw.RootIILimit.flipEntropy_le', 'RH.GravityLaw.RootIILimit.flipEntropy_eq_iff'],
    draw(v) {
      const e = Array.from({length: K}, (_, k) => LEV[v.lev](k)), s = v.s, mu = v.mu;
      const [w] = thermal(e, s), p = w.map((x, k) => (1 - mu) * x + (k === 1 ? mu : 0));
      const S = p.reduce((a, x) => a + negMulLog(x), 0), Q = p.reduce((a, x, k) => a + x * e[k], 0);
      const f = t => t * Q + Math.log(thermal(e, t)[1]), ts = range(0.1, 6, 240);
      let ok = true, fmin = Infinity, tmin = 0;
      ts.forEach(t => { const y = f(t); if (y < fmin) { fmin = y; tmin = t; } if (S > y + 1e-10) ok = false; if (mu > 0 && !(S < y - 1e-12)) ok = false; });
      const eqGap = Math.abs(f(s) - S);
      if (mu === 0 && eqGap > 1e-9) ok = false;
      const ytop = Math.max(...ts.map(f).filter(y => y < 1e6).slice(0, 240)), ylo = Math.min(0, S) - 0.2;
      const yhi = Math.min(ytop, fmin + 6), P = plot(0, 6, ylo, yhi, 't', 't · Q + log Z(t)');
      P.line(ts.map(t => [t, f(t)]), C1, 2.5).line([[0, S], [6, S]], C2, 2, '6 4').line([[s, ylo], [s, yhi]], CM, 1, '3 3').dot(tmin, fmin, C1, 4.5)
        .text(6, S, 'entropy S', 'end', -4, 14).text(s, yhi, 't = s', 'start', 4, 14);
      return {
        svg: P.svg('Gibbs inequality on a list of levels'),
        rows: [['entropy S of the state', fmt(S, 6)], ['heat Q = Σ e_k p_k', fmt(Q, 6)], ['flip probability 1 − p₀', fmt(1 - p[0], 6)],
          ['least of tQ + log Z(t) on the grid, at t', `${fmt(fmin, 6)}, t = ${fmt(tmin, 3)}`], ['gap at t = s', eqGap.toExponential(2)]],
        check: [ok, `gibbs_le: S = ${fmt(S, 6)} ≤ tQ + log Z(t) at all 241 grid points of [0.1, 6]` + (mu === 0 ? `; gibbs_eq_iff: the state is thermal at s, and the two sides agree at t = s to ${eqGap.toExponential(1)}` :
          `; gibbs_eq_iff: the state is not thermal (μ = ${fmt(mu, 2)}), and the inequality is strict at every grid point, least gap ${fmt(fmin - S, 6)}`)]
      };
    },
    note: 'Blue: f(t) = t · heat + log Z(t) for one state of a list of levels; dashed red: the entropy of the state’s level probabilities. f stays above the entropy at every t. ' +
      'With μ = 0 the state is thermal at t = s and the curve touches the line there; any flip onto level 1 lifts the curve off the line. The least of f is the thermal entropy at the temperature with the same heat. ' +
      'Proved in Lean: <code>gibbs_le</code> and <code>gibbs_eq_iff</code> for any such levels, and their lattice form <code>flipEntropy_le</code>, <code>flipEntropy_eq_iff</code> with the levels λ_k − λ₀ of the Hamiltonian of n + 1 points. ' +
      'The lattice’s levels are not computed here: the three lists are stand-ins, and the file itself says the inequality holds for any discrete spectrum with finite partition function; what is the lattice’s is the gap and the convergence. ' +
      'The inequality bounds the entropy by the heat and not the other way: a state with entropy log 2 can carry any heat (<code>entropy_not_heat</code>), and nothing here says the evolution brings a state to thermal weights.'
  });
})();
