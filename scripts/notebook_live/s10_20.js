(() => {
  // ---- the density of a prime: Poisson's kernel of radius p^{−σ} turned to the Satake angle (RH.DensityFunctional) ----
  const poissonK = (r, t) => (1 - r * r) / (1 - 2 * r * Math.cos(t) + r * r);      // RH.Hammer.WeilCohnElkies.poissonK
  const NQ = 4096;

  LIVE.add('10.20', {
    title: 'The density of a prime: its first moment is the Hecke eigenvalue, and its value at the photon’s angle fixes it',
    formula: 'θ_p = arccos(λ_p/(2√p)),  ρ_p(θ) = P_{p^{−σ}}(θ − θ_p),  P_r(θ) = (1 − r²)/(1 − 2r cos θ + r²);  ' +
      '∫₀^{2π} ρ_p = 2π,  λ_p = √p·p^σ/π · ∫₀^{2π} cos θ ρ_p(θ) dθ;  ρ_p(0) determines cos θ_p',
    controls: [{k: 'x', label: 'λ_p/(2√p)', min: -1, max: 1, step: 0.01, value: 0.3}, {k: 's', label: 'σ', min: 0.05, max: 3, step: 0.05, value: 0.5},
      {k: 'p', label: 'p', options: [2, 3, 5, 7, 11], value: 2}],
    lean: ['RH.DensityFunctional.angle', 'RH.DensityFunctional.density', 'RH.DensityFunctional.density_moments',
      'RH.DensityFunctional.eigenvalue_of_density', 'RH.DensityFunctional.lam_eq_of_factor', 'RH.DensityFunctional.hohenberg_kohn',
      'RH.DensityFunctional.wave_functional'],
    draw(v) {
      const p = v.p, sg = v.s, lam = 2 * Math.sqrt(p) * v.x, th = Math.acos(lam / Math.sqrt(p) / 2), r = p ** -sg;
      const rho = t => poissonK(r, t - th);
      let m0 = 0, mc = 0, ms = 0, mx = 0;
      for (let i = 0; i < NQ; i++) { const t = 2 * Math.PI * i / NQ, d = rho(t); m0 += d; mc += Math.cos(t) * d; ms += Math.sin(t) * d; mx = Math.max(mx, d); }
      const h = 2 * Math.PI / NQ; m0 *= h; mc *= h; ms *= h;
      const back = Math.sqrt(p) * p ** sg / Math.PI * mc;
      const r0 = rho(0), cosBack = ((1 + r * r) - (1 - r * r) / r0) / (2 * r), lamHK = 2 * Math.sqrt(p) * cosBack;
      const e1 = Math.abs(m0 - 2 * Math.PI), e2 = Math.abs(back - lam), e3 = Math.abs(ms - 2 * Math.PI * r * Math.sin(th)), e4 = Math.abs(lamHK - lam);
      // the picture: the density as a polar curve, the order parameter p^{−σ} e^{iθ_p}, the photon's angle 0
      const P = plot(-2, 2, -1.2, 1.2, '', '', {h: 393}), ts = range(0, 2 * Math.PI, 720), R = t => 0.35 + 0.65 * rho(t) / mx;
      P.line(ts.map(t => [Math.cos(t), Math.sin(t)]), 'var(--grid)', 1).line(ts.map(t => [R(t) * Math.cos(t), R(t) * Math.sin(t)]), C1, 2.4);
      P.line([[0, 0], [1.15, 0]], CM, 1, '4 4').text(1.15, 0, 'photon θ = 0', 'start', 4, 4);
      P.line([[0, 0], [Math.cos(th), Math.sin(th)]], C3, 1.2, '3 3').line([[0, 0], [r * Math.cos(th), r * Math.sin(th)]], CA, 3)
        .dot(r * Math.cos(th), r * Math.sin(th), CA, 4).text(Math.cos(th), Math.sin(th), 'θ_p', 'start', 6, -4)
        .dot(R(0), 0, 'var(--hi)', 5).text(R(0), 0, 'ρ_p(0)', 'start', 6, 14);
      return {svg: P.svg('Density of a prime on the circle'), rows: [
        ['λ_p, Satake angle θ_p', fmt(lam, 6) + ', ' + fmt(th, 6)], ['radius p^{−σ}', fmt(r, 6)], ['mass ∫ρ_p (2π = ' + fmt(2 * Math.PI, 6) + ')', fmt(m0, 10)],
        ['√p·p^σ/π · ∫ cos θ ρ_p', back.toFixed(10)], ['ρ_p(0), the factor of the wave’s L-function', fmt(r0, 8)], ['λ_p recovered from ρ_p(0) alone', lamHK.toFixed(10)]],
        check: [Math.max(e1, e2, e3, e4) < 1e-9, `mass 2π (${e1.toExponential(1)}), first moment gives back λ_p (${e2.toExponential(1)}), ` +
          `sine moment 2πp^{−σ} sin θ_p (${e3.toExponential(1)}), and λ_p from the one value ρ_p(0) (${e4.toExponential(1)}); trapezoid rule on ${NQ} points`]};
    },
    note: 'The curve is the density of the prime p at the time σ, Poisson’s kernel of radius p^{−σ} turned to the Satake angle θ_p of the ' +
      'eigenvalue (2 cos θ_p = λ_p/√p); the orange arrow is its order parameter p^{−σ}e^{iθ_p}. Small σ sharpens it towards a spike at θ_p. ' +
      'Lean proves the moments (<code>density_moments</code>), that the eigenvalue is the first moment, the potential read off the density ' +
      '(<code>eigenvalue_of_density</code>), that the one value ρ_p(0) already fixes λ_p (<code>lam_eq_of_factor</code>), and Hohenberg–Kohn: ' +
      'two odd Hecke waves inside the cone with the same densities are the same wave (<code>hohenberg_kohn</code>); the L-function is ' +
      'ζ(2σ)∏_p ρ_p(0) (<code>wave_functional</code>). Here λ_p is a slider value inside the cone, not the eigenvalue of a computed wave; ' +
      'the integrals are done numerically. That the density plays chemistry’s electron density is a reading.'
  });

  // ---- Eichler's link at level 2: the Hurwitz sums are 24 times the Hecke eigenvalues (RH.EichlerLink, RH.EichlerHurwitz) ----
  const MM = 30;
  const symTrace = (n, a, q) => { if (n === 0) return 1; let s0 = 1, s1 = a; for (let k = 2; k <= n; k++) [s0, s1] = [s1, a * s1 - q * s0]; return s1; };
  let VECS = null;
  function vecs() {                                  // the points v ∈ ℤ⁴ with |v|² = 4m, m ≤ MM (doubled coordinates of the Hurwitz quaternions)
    if (VECS) return VECS;
    VECS = Array.from({length: MM + 1}, () => []);
    const B = Math.floor(Math.sqrt(4 * MM));
    for (let a = -B; a <= B; a++) for (let b = -B; b <= B; b++) for (let c = -B; c <= B; c++) {
      const s = a * a + b * b + c * c; if (s > 4 * MM) continue;
      for (let d = -B; d <= B; d++) { const t = s + d * d; if (t > 0 && t <= 4 * MM && t % 4 === 0) VECS[t / 4].push(a); }
    }
    return VECS;
  }
  const heckeTr = (n, m) => vecs()[m].reduce((acc, tr) => acc + symTrace(n, tr, m), 0);
  const invDim = n => n % 2 === 1 ? 0 : Math.floor(n / 12) + ([0, 6, 8].includes(n % 12) ? 1 : 0);
  // the normalized eigenforms of weight 8 and 10 on Γ₀(2): η(z)⁸η(2z)⁸ and η(z)⁸η(2z)⁸ (2E₂(2z) − E₂(z))
  function etaForm() {
    const c = Array(MM + 1).fill(0); c[0] = 1;
    for (let k = 1; k <= MM; k++) for (let r = 0; r < 8; r++) { for (let j = MM; j >= k; j--) c[j] -= c[j - k]; if (2 * k <= MM) for (let j = MM; j >= 2 * k; j--) c[j] -= c[j - 2 * k]; }
    return [0].concat(c.slice(0, MM));               // q · ∏(1 − qᵏ)⁸(1 − q²ᵏ)⁸
  }
  const sig = n => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += d; return s; };
  function form(n) {
    const f = etaForm();
    if (n === 6) return f;
    const E = Array(MM + 1).fill(0); E[0] = 1;
    for (let k = 1; k <= MM; k++) { E[k] += 24 * sig(k); if (2 * k <= MM) E[2 * k] -= 48 * sig(k); }
    const g = Array(MM + 1).fill(0); for (let i = 0; i <= MM; i++) for (let j = 0; i + j <= MM; j++) g[i + j] += f[i] * E[j];
    return g;
  }

  LIVE.add('10.20', {
    title: 'Eichler’s link at level 2: summing the character of Sym^n over the Hurwitz quaternions of norm m gives 24 times a Hecke eigenvalue',
    formula: 'heckeTr(n, m) = Σ_{x Hurwitz, N(x) = m} h_n(tr x, m), h₀ = 1, h₁ = a, h_{k+2} = a·h_{k+1} − m·h_k;  ' +
      '= 24 Σ_{i ≤ invDim n} a_{g_i}(m) over the normalized eigenforms of weight n + 2 on Γ₀(2);  n = 6: g = η(z)⁸η(2z)⁸;  n = 8: g = η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z))',
    controls: [{k: 'm', label: 'norm m', min: 1, max: MM, step: 1, value: 2}, {k: 'n', label: 'Sym^n: n', options: [2, 4, 6, 8, 10], value: 6}],
    lean: ['RH.EichlerHurwitz.heckeTr', 'RH.EichlerHurwitz.invDim', 'RH.LefschetzTau.symTrace', 'RH.EichlerLink.eichler_link',
      'RH.EichlerLink.eichler_link_empty', 'RH.EichlerLink.eichler_link_one', 'RH.EichlerLink.eichler_link_six', 'RH.EichlerLink.heckeTr_eq_box',
      'RH.EichlerHurwitz.heckeTr_one'],
    draw(v) {
      const n = v.n, m = v.m, d = invDim(n), H = []; for (let k = 1; k <= MM; k++) H.push(heckeTr(n, k));
      const g = d === 1 ? form(n) : null;
      let ok = H[0] === 24 * d, worst = 0;
      for (let k = 1; k <= MM; k++) { const want = d === 0 ? 0 : 24 * g[k]; if (H[k - 1] !== want) ok = false; worst = Math.max(worst, Math.abs(H[k - 1] - want)); }
      if (n === 6) ok = ok && H[1] === -192 && H[2] === 288;
      const cnt = vecs()[m].length, absSum = vecs()[m].reduce((a, t) => a + Math.abs(symTrace(n, t, m)), 0);
      const P = plot(0.3, MM + 0.7, -3, 3, 'norm m', 'heckeTr(n, m)/(24 m^{(n+1)/2})  bars;  a_g(m)/m^{(n+1)/2}  dots');
      let bars = '';
      for (let k = 1; k <= MM; k++) { const z = H[k - 1] / (24 * k ** ((n + 1) / 2)), x0 = P.X(k - 0.32), x1 = P.X(k + 0.32), y0 = P.Y(0), y1 = P.Y(z);
        bars += `<rect x="${x0}" y="${Math.min(y0, y1)}" width="${x1 - x0}" height="${Math.max(0.8, Math.abs(y1 - y0))}" fill="${k === m ? CA : C1}" opacity="${k === m ? 0.9 : 0.5}"/>`; }
      P.raw(bars).line([[0.3, 0], [MM + 0.7, 0]], CM, 1);
      if (g) for (let k = 1; k <= MM; k++) P.dot(k, g[k] / k ** ((n + 1) / 2), C2, 3.5);
      return {svg: P.svg('Hurwitz sums against eigenform coefficients'), rows: [
        ['invDim n (forms fixed by the 24 units)', String(d)], ['Hurwitz quaternions of norm m', String(cnt)],
        ['Σ |h_n(tr x, m)| over them', String(absSum)], ['heckeTr(n, m)', String(H[m - 1])],
        [d === 1 ? '24·a_g(m), from the η-product' : 'no eigenform: Lean says every heckeTr(n, m) = 0', d === 1 ? String(24 * g[m]) : '0'],
        ['heckeTr(n, 1) = 24·invDim n', String(H[0])]],
        check: [ok, d === 1 ? `heckeTr(${n}, m) = 24·a_g(m) for every m ≤ ${MM}, g = ${n === 6 ? 'η(z)⁸η(2z)⁸' : 'η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z))'}` + (n === 6 ? '; heckeTr(6, 2) = −192, heckeTr(6, 3) = 288' : '') :
          `heckeTr(${n}, m) = 0 for every m ≤ ${MM}, though each sum has up to ${absSum} in absolute terms`]};
    },
    note: 'Each bar sums the character of the n-th symmetric power over the Hurwitz quaternions of norm m (counted here in doubled coordinates, ' +
      'the points of ℤ⁴ of norm 4m, as Lean’s <code>heckeTr_eq_box</code> does); the dots are the coefficients of the eigenform, computed here ' +
      'from η-products. Lean proves, for every n ≥ 1 and m ≥ 1, that the sum is 24 times the sum of a(m) over invDim n normalized Hecke ' +
      'eigenforms of weight n + 2 on Γ₀(2) (<code>eichler_link</code>); for n = 2, 4, 10 there are none and every sum vanishes ' +
      '(<code>eichler_link_empty</code>); n = 6 is checked by the kernel at m = 2, 3 (<code>eichler_link_six</code>). That the eigenforms are ' +
      'these η-products is the dimension count dim S_k(Γ₀(2)) = 1 for k = 8, 10, used here and not taken from Lean.'
  });
})();
