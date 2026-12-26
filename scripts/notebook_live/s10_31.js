(() => {
  // 10.31 The chemical potential.
  // Cell 1: one Ricci step on a law of three edges (RH.ChemicalPotential, RicciStep.lean):
  //   lawStep h κ p e = (1 − hκ_e) p_e / Σ_f (1 − hκ_f) p_f;  stepCost h k = −log(1 − hk)/h;
  //   stepAction h κ p x = Σ_e stepCost(κ_e) x_e + (1/h) Σ_e x_e log(x_e/p_e).
  // Cell 2: the poles of the local factor 1/(1 − λX + qX²), X = q^{−s}, and the potential m with λ = 2√q cosh m (ChargedGas.lean).
  const P0 = [0.5, 0.3, 0.2];
  const stepCost = (h, k) => -Math.log(1 - h * k) / h;
  const xlogx = (x, p) => x > 0 ? x * Math.log(x / p) : 0;
  const action = (h, kap, p, x) => x.reduce((s, xe, e) => s + stepCost(h, kap[e]) * xe + xlogx(xe, p[e]) / h, 0);
  const lawStep = (h, kap, p) => { const w = p.map((pe, e) => (1 - h * kap[e]) * pe), Z = w.reduce((a, b) => a + b, 0); return w.map(x => x / Z); };

  LIVE.add('10.31', {
    title: 'One Ricci step is the only minimiser of cost plus relative entropy',
    formula: 'law after the step: x*_e = (1 − hκ_e)·p_e / Σ_f (1 − hκ_f)·p_f;  action A(x) = Σ_e C_e x_e + (1/h)·Σ_e x_e log(x_e/p_e), C_e = −log(1 − hκ_e)/h;  ' +
      'A(x) = C(κ̄) + (1/h)·Σ_e x_e log(x_e/x*_e) with κ̄ = Σ κ_e p_e;  shaded: A on the triangle of laws on three edges, p = (0.5, 0.3, 0.2)',
    controls: [{k: 'h', label: 'step h', min: 0.05, max: 0.9, step: 0.05, value: 0.5},
      {k: 'k1', label: 'curvature κ₁', min: -1, max: 1, step: 0.05, value: 0.8},
      {k: 'k2', label: 'curvature κ₂', min: -1, max: 1, step: 0.05, value: -0.4},
      {k: 'k3', label: 'curvature κ₃', min: -1, max: 1, step: 0.05, value: 0.1}],
    lean: ['RH.ChemicalPotential.lawStep', 'RH.ChemicalPotential.stepAction', 'RH.ChemicalPotential.stepCost', 'RH.ChemicalPotential.relEnt',
      'RH.ChemicalPotential.lawStep_unique_min', 'RH.ChemicalPotential.step_decomp', 'RH.ChemicalPotential.stepAction_lawStep'],
    draw(v) {
      const h = v.h, kap = [v.k1, v.k2, v.k3], p = P0, xs = lawStep(h, kap, p), Amin = action(h, kap, p, xs);
      const mean = kap.reduce((s, k, e) => s + k * p[e], 0), cMean = stepCost(h, mean);
      const V = [[90, 330], [410, 330], [250, 52]], at = x => [x[0] * V[0][0] + x[1] * V[1][0] + x[2] * V[2][0], x[0] * V[0][1] + x[1] * V[1][1] + x[2] * V[2][1]];
      const G = 30, vals = {};
      let ok = Math.abs(Amin - cMean) < 1e-9, worst = 0, amax = -Infinity;
      for (let i = 0; i <= G; i++) for (let j = 0; i + j <= G; j++) {
        const x = [i / G, j / G, (G - i - j) / G], A = action(h, kap, p, x), rel = x.reduce((s, xe, e) => s + xlogx(xe, xs[e]), 0);
        const dec = Math.abs(A - (cMean + rel / h)); worst = Math.max(worst, dec);
        if (dec > 1e-9 || A < Amin - 1e-12) ok = false;
        vals[i + ',' + j] = A; amax = Math.max(amax, A);
      }
      let g = '';
      const cell = (a, b, c) => { const A = (vals[a.join(',')] + vals[b.join(',')] + vals[c.join(',')]) / 3, d = Math.min(1, (A - Amin) / (amax - Amin + 1e-12));
        const pts = [a, b, c].map(([i, j]) => at([i / G, j / G, (G - i - j) / G]).map(z => z.toFixed(1)).join(',')).join(' ');
        g += `<polygon points="${pts}" fill="${CA}" fill-opacity="${(0.85 * (1 - Math.sqrt(d))).toFixed(3)}" stroke="none"/>`; };
      for (let i = 0; i < G; i++) for (let j = 0; i + j < G; j++) { cell([i, j], [i + 1, j], [i, j + 1]); if (i + j + 1 < G) cell([i + 1, j], [i + 1, j + 1], [i, j + 1]); }
      g += `<polygon points="${V.map(z => z.join(',')).join(' ')}" fill="none" stroke="var(--edge)" stroke-width="1.2"/>`;
      const [px, py] = at(p), [sx, sy] = at(xs);
      g += `<circle cx="${px}" cy="${py}" r="5" fill="${CM}"/><text class="k" x="${px + 8}" y="${py + 4}">p</text>`;
      g += `<circle cx="${sx}" cy="${sy}" r="6" fill="${C2}"/><text class="k" x="${sx + 8}" y="${sy - 6}">the step</text>`;
      ['edge 1', 'edge 2', 'edge 3'].forEach((t, e) => { g += `<text class="k" x="${V[e][0] + (e === 2 ? 8 : e ? 6 : -50)}" y="${V[e][1] + (e === 2 ? 0 : 16)}">${t}</text>`; });
      const lines = [`h = ${fmt(h, 2)}, κ = (${kap.map(k => fmt(k, 2)).join(', ')})`, `step x* = (${xs.map(x => fmt(x, 4)).join(', ')})`,
        `least action A(x*) = ${fmt(Amin, 6)}`, `cost of the mean curvature C(κ̄) = ${fmt(cMean, 6)}`, `largest |A − C(κ̄) − KL/h| on the grid: ${worst.toExponential(1)}`];
      lines.forEach((t, i) => { g += `<text class="k" x="440" y="${80 + 28 * i}">${t}</text>`; });
      const svg = `<svg viewBox="0 0 900 370" role="img" aria-label="Action of a Ricci step on the triangle of laws">${g}</svg>`;
      return {svg, rows: [['step law x*', xs.map(x => fmt(x, 5)).join(', ')], ['A(x*)', fmt(Amin, 8)], ['C(κ̄), κ̄ = ' + fmt(mean, 4), fmt(cMean, 8)], ['grid points tested', String((G + 1) * (G + 2) / 2)]],
        check: [ok, `lawStep_unique_min, step_decomp and stepAction_lawStep at h = ${fmt(h, 2)}: at all ${(G + 1) * (G + 2) / 2} laws of the grid A(x) = C(κ̄) + KL(x‖x*)/h to ${worst.toExponential(1)}, ` +
          `no grid law has a smaller action than the step, and A(x*) = C(κ̄) = ${fmt(cMean, 6)}`]};
    },
    note: 'The triangle is the set of laws on three edges; darker means smaller action. The grey point is the law p before the step, the red point the law after one Ricci step with the chosen curvatures. ' +
      'The browser evaluates the action on a grid of 496 laws and confirms that it is the cost of the mean curvature plus the relative entropy to the step over h, so the step is the darkest point. ' +
      'Lean proves this for any finite set of edges and every law (RH.ChemicalPotential.lawStep_unique_min): a curvature step is a chemical equilibrium in which each edge\'s potential is its cost.'
  });

  // ---- the poles of the local factor ----
  const cx = (re, im = 0) => ({re, im});
  const csqrt = z => { const r = Math.hypot(z.re, z.im), a = Math.sqrt((r + z.re) / 2), b = Math.sign(z.im || 1) * Math.sqrt(Math.max(0, (r - z.re) / 2)); return cx(a, b); };
  const clog = z => cx(Math.log(Math.hypot(z.re, z.im)), Math.atan2(z.im, z.re));
  const cdiv = (z, w) => { const d = w.re * w.re + w.im * w.im; return cx((z.re * w.re + z.im * w.im) / d, (z.im * w.re - z.re * w.im) / d); };
  // m with cosh m = c, c real: imaginary iθ for |c| ≤ 1, real for c > 1, real + iπ for c < −1
  const acoshR = c => c >= 1 ? cx(Math.acosh(c)) : c <= -1 ? cx(Math.acosh(-c), Math.PI) : cx(0, Math.acos(c));
  function poles(q, lam) {
    const D = csqrt(cx(lam * lam - 4 * q)), L = Math.log(q);
    return [1, -1].map(sg => { const X = cx((lam + sg * D.re) / (2 * q), sg * D.im / (2 * q)), l = clog(X); return {X, s: cx(-l.re / L, -l.im / L)}; });
  }

  LIVE.add('10.31', {
    title: 'The poles of the local factor: on the line while the potential is imaginary, off it by |Re m|/log q once it is real',
    formula: 'poles of 1/(1 − λX + qX²), X = q^{−s}: X = (λ ± √(λ² − 4q))/(2q), s = −log X / log q;  λ = 2√q·cosh m;  ' +
      '|Re s − ½|·log q = |Re m|;  |λ| ≤ 2√q ⟺ m = iθ imaginary;  at λ = q + 1, m = ½ log q and the poles are s = 0, 1',
    controls: [{k: 'q', label: 'prime q', options: [2, 3, 5, 7, 11], value: 5}, {k: 'lam', label: 'eigenvalue λ', min: -14, max: 14, step: 0.05, value: 3}],
    lean: ['RH.ChemicalPotential.pole_re', 'RH.ChemicalPotential.ramanujan_iff_imaginary', 'RH.ChemicalPotential.real_iff_photonic',
      'RH.ChemicalPotential.photon_potential', 'RH.ChemicalPotential.photon_condenses', 'RH.ChemicalPotential.prime_summable_iff'],
    draw(v) {
      const q = v.q, lam = v.lam, L = Math.log(q), sq = Math.sqrt(q), edge = 2 * sq, Tm = Math.PI / L;
      const m = acoshR(lam / edge), ps = poles(q, lam);
      let ok = true;
      ps.forEach(({X, s}) => {
        const res = cx(1 - lam * X.re + q * (X.re * X.re - X.im * X.im), -lam * X.im + q * 2 * X.re * X.im);
        if (Math.hypot(res.re, res.im) > 1e-9) ok = false;
        if (Math.abs(Math.abs(s.re - 0.5) * L - Math.abs(m.re)) > 1e-9) ok = false;
      });
      const coshm = cx(Math.cosh(m.re) * Math.cos(m.im), Math.sinh(m.re) * Math.sin(m.im));
      if (Math.abs(edge * coshm.re - lam) > 1e-9 || Math.abs(edge * coshm.im) > 1e-9) ok = false;
      if ((Math.abs(lam) <= edge) !== (Math.abs(m.re) < 1e-12)) ok = false;
      if (lam >= edge && !(m.im === 0 && m.re >= 0)) ok = false;
      const ph = acoshR((q + 1) / edge), pp = poles(q, q + 1).map(z => z.s.re).sort((a, b) => a - b);
      if (Math.abs(ph.re - L / 2) > 1e-12 || Math.abs(pp[0]) > 1e-12 || Math.abs(pp[1] - 1) > 1e-12) ok = false;
      const P = plot(-0.7, 1.7, -Tm - 0.15, Tm + 0.15, 'σ = Re s', 't = Im s', {h: 360});
      P.line([[0.5, -Tm - 1], [0.5, Tm + 1]], C3, 1.5).line([[1, -Tm - 1], [1, Tm + 1]], CM, 1, '4 4').line([[0, -Tm - 1], [0, Tm + 1]], CM, 1, '4 4')
        .text(0.5, Tm + 0.15, 'Re s = ½', 'start', 5, 14).text(1, -Tm - 0.15, 's = 1', 'start', 4, -6);
      [1, -1].forEach(i => {
        const path = range(-14, 14, 560).map(l => poles(q, l)[i === 1 ? 0 : 1].s).map(z => [z.re, z.im]);
        let seg = []; path.forEach((z, j) => { if (j && Math.abs(z[1] - path[j - 1][1]) > Tm) { P.line(seg, CM, 1.2); seg = []; } seg.push(z); }); P.line(seg, CM, 1.2);
      });
      ps.forEach(({s}, i) => P.dot(s.re, s.im, i ? C1 : C2, 6));
      const fm = z => fmt(z.re, 4) + (z.im ? ' + ' + fmt(z.im, 4) + 'i' : '');
      const rows = [['2√q', fmt(edge, 4)], ['potential m (λ = 2√q cosh m)', fm(m)], ['poles s', ps.map(z => fm(z.s)).join(',  ')],
        ['|Re s − ½|·log q and |Re m|', fmt(Math.abs(ps[0].s.re - 0.5) * L, 6) + ' and ' + fmt(Math.abs(m.re), 6)],
        ['the pair converges for Re s >', fmt(0.5 + Math.abs(m.re) / L, 4)]];
      return {svg: P.svg('Poles of the local factor in the s-plane'), rows,
        check: [ok, `pole_re at q = ${q}, λ = ${fmt(lam, 2)}: both roots X of 1 − λX + qX² solve it to 10⁻⁹ and their s satisfy |Re s − ½|·log q = |Re m| = ${fmt(Math.abs(m.re), 6)}; ` +
          `ramanujan_iff_imaginary / real_iff_photonic: |λ| ${Math.abs(lam) <= edge ? '≤' : '>'} 2√q and m is ${Math.abs(m.re) < 1e-12 ? 'imaginary' : 'not imaginary'}, with 2√q cosh m = λ; photon_potential: at λ = q + 1, m = ½ log q and the poles are s = 0 and 1`]};
    },
    note: 'The two dots are the poles of the local factor at the prime q, in the strip of one period of t; the grey curves are their paths as λ runs from −14 to 14. ' +
      'While |λ| ≤ 2√q the chemical potential m of the charge is imaginary and both poles sit on Re s = ½; past the edge m is real and the poles leave the line along the real axis, |Re s − ½| = |Re m|/log q, reaching s = 0 and s = 1 at the photon λ = q + 1. ' +
      'Lean proves the distance formula for every pole (RH.ChemicalPotential.pole_re) and the two readings of the bound; the browser solves the quadratic.'
  });
})();
