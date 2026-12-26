// 10.72: the kernel tuned to a wave. Its transform near T, and the local Weyl size k₂(0) on both sides of the trace formula.
(() => {
  const simpson = (f, a, b, n) => { if (n % 2) n++; const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return s * h / 3; };
  LIVE.add('10.72', {
    title: 'The kernel tuned to T: large on the band, of local Weyl size T',
    formula: 'g_T(u) = cos(Tu) φ(u);  hh g_T(r) = (φ̂(r − T) + φ̂(r + T))/2;  k₂(0) = (1/4π) ∫ (hh g_T)² r tanh(πr) dr = −(1/2π) ∫₀^{2δ} (g_T ∗ g_T)′(t)/sinh(t/2) dt',
    controls: [{k: 'd', label: 'δ, the radius of φ', min: 0.2, max: 1, step: 0.05, value: 0.5}, {k: 'T', label: 'T, the spectral parameter', min: 2, max: 60, step: 1, value: 20}],
    lean: ['RH.QUE.hh_tuned', 'RH.QUE.tuned_lower', 'RH.QUE.hh_csq', 'RH.QUE.kinv_zero_spec', 'RH.QUE.weyl_size', 'RH.QUE.norm_kvec_sq', 'RH.QUE.local_weyl_table'],
    draw(v) {
      const delta = v.d, T = v.T;
      // the profile: the smooth bump of radius δ
      const phi = u => { const x = u / delta; return Math.abs(x) < 1 ? Math.exp(-1 / (1 - x * x)) : 0; };
      const dphi = u => { const x = u / delta; if (Math.abs(x) >= 1) return 0; const q = 1 - x * x; return phi(u) * (-2 * u / (delta * delta)) / (q * q); };
      const I = simpson(phi, -delta, delta, 1200), I2 = simpson(u => phi(u) ** 2, -delta, delta, 1200);
      const ph = xi => 2 * simpson(u => phi(u) * Math.cos(xi * u), 0, delta, 600);
      const hT = r => (ph(r - T) + ph(r + T)) / 2;
      // the spectral side, with the constants of weyl_size: A = (1/4π)∫ φ̂² |ξ|, B = (1/4π)∫ φ̂²
      const L = T + 200 / delta, nL = Math.ceil(L / 0.04);
      const dens = r => { const h = hT(r); return h * h * r * Math.tanh(Math.PI * r) / (4 * Math.PI); };
      const spec = 2 * simpson(dens, 0, L, nL);
      const A = 2 * simpson(x => ph(x) ** 2 * x, 0, 200 / delta, Math.ceil(200 / delta / 0.04)) / (4 * Math.PI);
      const B = 2 * simpson(x => ph(x) ** 2, 0, 200 / delta, Math.ceil(200 / delta / 0.04)) / (4 * Math.PI);
      // the geometric side: the tree's kinv_zero for g_T ∗ g_T
      const gT = u => Math.cos(T * u) * phi(u), dgT = u => -T * Math.sin(T * u) * phi(u) + Math.cos(T * u) * dphi(u);
      const M = Math.max(800, Math.ceil(80 * T * delta));
      const g2d = t => simpson(w => gT(w) * dgT(t - w), Math.max(-delta, t - delta), Math.min(delta, t + delta), M);
      const gdens = t => { const tt = Math.max(t, 1e-5); return -g2d(tt) / Math.sinh(tt / 2) / (2 * Math.PI); };
      const geo = simpson(gdens, 0, 2 * delta, M);
      // the band
      let mn = Infinity; for (let k = 0; k <= 40; k++) mn = Math.min(mn, hT(T - 1 + k / 20));
      // three panels
      const W = 660, H = 330, top = 40, bot = 270, pw = 190, gap = 30, xs = [40, 40 + pw + gap, 40 + 2 * (pw + gap)];
      let s = '';
      const panel = (k, xa, xb, ys, f, n, title, xl, band) => {
        const x0 = xs[k], X = x => x0 + (x - xa) / (xb - xa) * pw;
        const pts = Array.from({length: n + 1}, (_, i) => { const x = xa + (xb - xa) * i / n; return [x, f(x)]; });
        const lo = Math.min(0, ...pts.map(p => p[1]), ...(ys || [])), hi = Math.max(...pts.map(p => p[1]), ...(ys || [])) * 1.08 || 1;
        const Y = y => bot - (y - lo) / (hi - lo) * (bot - top);
        if (band) s += `<rect x="${X(band[0]).toFixed(1)}" y="${top}" width="${(X(band[1]) - X(band[0])).toFixed(1)}" height="${bot - top}" fill="${C2}" opacity="0.18"/>`;
        s += `<line x1="${x0}" x2="${x0 + pw}" y1="${Y(0).toFixed(1)}" y2="${Y(0).toFixed(1)}" stroke="var(--grid)"/>`;
        (ys || []).forEach(y => { s += `<line x1="${x0}" x2="${x0 + pw}" y1="${Y(y).toFixed(1)}" y2="${Y(y).toFixed(1)}" stroke="${C3}" stroke-dasharray="4 3"/>`; });
        s += `<polyline fill="none" stroke="${C1}" stroke-width="2" points="${pts.map(p => X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1)).join(' ')}"/>`;
        s += `<text class="k" x="${x0}" y="${top - 12}">${title}</text><text class="k" x="${x0}" y="${bot + 18}">${xl[0]}</text><text class="k" x="${x0 + pw}" y="${bot + 18}" text-anchor="end">${xl[1]}</text>`;
      };
      const ra = Math.max(0, T - 14 / delta), rb = T + 14 / delta;
      panel(0, ra, rb, [I / 8], hT, 260, 'hh g_T (r), the band |r − T| ≤ 1', [`r = ${ra.toFixed(0)}`, `${rb.toFixed(0)}`], [T - 1, T + 1]);
      panel(1, ra, rb, null, r => 2 * dens(r), 260, 'spectral density, area k₂(0)', [`r = ${ra.toFixed(0)}`, `${rb.toFixed(0)}`]);
      panel(2, 0, 2 * delta, null, gdens, 200, 'geometric density, area k₂(0)', ['t = 0', `2δ = ${(2 * delta).toFixed(2)}`]);
      s += `<text class="k" x="40" y="${H - 12}">dashed: (∫φ)/8, the lower bound of tuned_lower; shaded: the band of waves the kernel is tuned to</text>`;
      const rel = Math.abs(geo / spec - 1);
      return {svg: `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the tuned transform, and the two densities of k₂(0)">${s}</svg>`, rows: [
        ['the profile φ', `the smooth bump of radius ${delta.toFixed(2)}, ∫φ = ${I.toPrecision(5)}`],
        ['on the band |r − T| ≤ 1', `min hh g_T = ${mn.toPrecision(5)}, and (∫φ)/8 = ${(I / 8).toPrecision(5)}`],
        ['k₂(0), spectral', `(1/4π) ∫ (hh g_T)² r tanh(πr) dr = ${spec.toPrecision(10)}`],
        ['k₂(0), geometric', `−(1/2π) ∫₀^{2δ} (g_T ∗ g_T)′(t)/sinh(t/2) dt = ${geo.toPrecision(10)}; relative difference ${rel.toExponential(1)}`],
        ['the local Weyl size', `k₂(0)/T = ${(spec / T).toPrecision(5)}; for large T it tends to ¼∫φ² = ${(I2 / 4).toPrecision(5)}`],
        ['weyl_size', `k₂(0) ≤ A + B T = ${A.toPrecision(4)} + ${B.toPrecision(4)} · ${T} = ${(A + B * T).toPrecision(5)}`],
        ['so on the band', `|ψ_j(a)|² ≤ 64 k₂(0)/(∫φ)² = ${(64 * spec / (I * I)).toPrecision(5)} at every point a whose ball of radius √(R_{2δ}) lies in the table`]],
        check: [rel < 1e-6 && spec <= A + B * T + 1e-12, `the two sides of kinv_zero_spec agree (to ${rel.toExponential(1)}) and k₂(0) ≤ A + B T`]};
    },
    note: 'The middle panel is the formula proved here, kinv_zero_spec: the kernel of a test function g at the origin is (1/4π) ∫ hh g(r) r tanh(πr) dr, the density of waves near r times the size of the transform. The right panel is the tree’s own kinv_zero for the same kernel, an integral over lengths t < 2δ. For g_T ∗ g_T the transform is (hh g_T)² (hh_csq), so this one number k₂(0) is ‖v_a‖² = Σ_j |h(s_j)|² |ψ_j(a)|² at a point away from the walls (norm_kvec_sq). On the band the transform is at least (∫φ)/8 once T passes a T₀ fixed by φ (tuned_lower); here the bump’s transform decays so fast that the band minimum is far above that level already. The density is a bump of width about 1/δ around r = T, weighted by r ≈ T: k₂(0) grows like T, which is the local Weyl law, and every single wave on the band has |ψ_j(a)|² ≪ T. Amplification has to beat this T.'
  });
})();
