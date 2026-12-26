(() => {
  // Pólya's kernel Φ(u) = Σ (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}, the tree's RH.Thesis.Polya.Phi
  const Phi = u => { let s = 0; for (let n = 1; n <= 8; n++) { const e = Math.PI * n * n * Math.exp(2 * u); if (e > 800) break;
    s += (2 * Math.PI ** 2 * n ** 4 * Math.exp(4.5 * u) - 3 * Math.PI * n * n * Math.exp(2.5 * u)) * Math.exp(-e); } return s; };
  const NB = 4000, TB = 2.5, hB = TB / NB, grid = Array.from({length: NB + 1}, (_, i) => Phi(i * hB));
  // Ξ(z) = 2 ∫ Φ(t) e^{izt} dt = 4 ∫₀^∞ Φ(t) cos(zt) dt (Φ is even), by Simpson's rule
  const Xi = z => { let s = grid[0] + grid[NB] * Math.cos(z * TB); for (let i = 1; i < NB; i++) s += (i % 2 ? 4 : 2) * grid[i] * Math.cos(z * i * hB); return 4 * s * hB / 3; };
  const dXi = z => { let s = -grid[NB] * TB * Math.sin(z * TB); for (let i = 1; i < NB; i++) { const t = i * hB; s -= (i % 2 ? 4 : 2) * grid[i] * t * Math.sin(z * t); } return 4 * s * hB / 3; };
  const zs = [], zpts = range(0, 38, 760).map(z => [z, Xi(z)]);
  for (let i = 1; i < zpts.length; i++) if (zpts[i - 1][1] * zpts[i][1] < 0) { let a = zpts[i - 1][0], b = zpts[i][0]; for (let k = 0; k < 50; k++) { const m = (a + b) / 2; if (Xi(a) * Xi(m) <= 0) b = m; else a = m; } zs.push((a + b) / 2); }
  const KNOWN = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178];

  LIVE.add('10.57', {
    title: 'The zeros of ζ as the eigenvalues of momentum dressed by Pólya\'s kernel',
    formula: 'T = Φ ∘ (−i d/dt) ∘ Φ⁻¹;  eigenfunction w_z = Φ(t) e^{izt};  ∫ w_z dt = Ξ(z)/2;  on ∫ w = 0 there is an eigenfunction at z exactly when Ξ(z) = 0;  a Jordan chain exactly when Ξ′(z) = 0 too',
    controls: [{k: 'z', label: 'z', min: 0, max: 38, step: 0.01, value: 14.13}],
    lean: ['RH.Thesis.Polya.Phi', 'RH.ZetaDirac.eig', 'RH.ZetaDirac.ell_eig', 'RH.ZetaDirac.exists_eigenfunction_iff', 'RH.ZetaDirac.spectrum_real',
           'RH.ZetaDirac.ell_chain', 'RH.ZetaDirac.exists_chain_iff', 'RH.ZetaDirac.simple_iff_no_chain', 'RH.ZetaDirac.third_chainFree'],
    draw(v) {
      const z = v.z, sc = x => x[1] * Math.exp(Math.PI * x[0] / 4), P = plot(0, 38, -1.2, 1.2, 'z', 'e^{πz/4} Ξ(z), scaled', {h: 300});
      const ys = zpts.map(q => [q[0], sc(q)]), m = Math.max(...ys.map(q => Math.abs(q[1])));
      P.line([[0, 0], [38, 0]], 'var(--edge)', 1).line(ys.map(q => [q[0], q[1] / m]), CA, 2).line([[z, -1.2], [z, 1.2]], CM, 1);
      zs.forEach(g => P.dot(g, 0, C2, 4.5));
      const w = range(-1.2, 1.2, 240).map(t => [t, Phi(Math.abs(t)) * Math.cos(z * t)]), wm = Math.max(...w.map(q => Math.abs(q[1])));
      const P2 = plot(-1.2, 1.2, -1.1, 1.1, 't', 'Re w_z(t) = Φ(t) cos(zt), scaled', {h: 220});
      P2.line([[-1.2, 0], [1.2, 0]], 'var(--edge)', 1).line(w.map(q => [q[0], q[1] / wm]), C1, 2);
      const near = zs.reduce((a, b) => Math.abs(b - z) < Math.abs(a - z) ? b : a), slope = dXi(near);
      const ok = zs.length === KNOWN.length && zs.every((g, i) => Math.abs(g - KNOWN[i]) < 2e-6) && zs.every(g => Math.abs(Xi(g)) < 1e-4 * Math.abs(dXi(g))) && Math.abs(Xi(0) - 0.4971207782) < 1e-9;
      return {svg: P.svg('Xi along the line') + P2.svg('An eigenfunction'), rows: [
        ['∫ w_z = Ξ(z)/2 at the slider', `${Xi(z).toExponential(4)} / 2`], ['Ξ(0), against ξ(½) = 0.4971207782', fmt(Xi(0), 10)],
        ['eigenvalues found in 0 ≤ z ≤ 38', zs.map(g => fmt(g, 6)).join(', ')], [`nearest eigenvalue, ${fmt(near, 6)}: Ξ′ there`, `${slope.toExponential(3)}, not 0: no Jordan chain`]],
        check: [ok, 'Ξ computed from Pólya\'s kernel has Ξ(0) = ξ(½), vanishes exactly at the six known ordinates below 38 to 2·10⁻⁶ (the eigenvalues, exists_eigenfunction_iff), and Ξ′ is not 0 at any of them (no chain, simple_iff_no_chain)']};
    },
    note: 'Laugesen\'s operator is momentum conjugated by Pólya\'s kernel Φ. Every e^{izt} is an eigenfunction of momentum, the kernel makes Φ e^{izt} integrable, and its integral is Ξ(z)/2 by Riemann\'s Fourier formula; on the hyperplane ∫ w = 0 an eigenfunction at z exists exactly when Ξ(z) = 0, and with the tree\'s Riemann hypothesis every eigenvalue is real. A Jordan chain at a zero exists exactly when Ξ′ vanishes too, which is ζ′(ρ) = 0: so for this operator Hilbert–Pólya is the question of simple zeros, and at least a third of the zeros are chain-free (third_chainFree). Move z through an eigenvalue: the curve crosses zero with a nonzero slope. Ξ is computed here by quadrature of the kernel, scaled by e^{πz/4} to show its sign changes.'
  });
})();
