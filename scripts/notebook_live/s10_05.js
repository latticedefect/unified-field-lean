(() => {
  const phi = (1 + Math.sqrt(5)) / 2, e8 = 2 + 2 * Math.SQRT2;
  const kasner = u => { const d = 1 + u + u * u; return [-u / d, (1 + u) / d, u * (1 + u) / d]; };   // RH.BilliardBound.kasner
  const jLeg = m => 256 * (m * m - m + 1) ** 3 / (m * m * (m - 1) ** 2);                          // RH.CMCorners.jLegendre
  const bkl = u => (2 <= u ? u - 1 : 1 / (u - 1));                                                  // RH.BilliardBound.bkl
  const START = ['the slider u', 'u = φ (j = 2048)', 'u = 2 + 2√2 (j = 8000)'];

  LIVE.add('10.5', {
    title: 'Every Kasner epoch is an elliptic curve: its exponents are the roots of X³ − X² + 256/j(−u)',
    formula: 'p(u) = (−u, 1 + u, u(1 + u))/(1 + u + u²);  j(m) = 256(m² − m + 1)³/(m²(m − 1)²);  ' +
      'X³ − X² + 256/j(−u) at X = p₁, p₂, p₃;  bkl(u) = u − 1 for u ≥ 2, 1/(u − 1) for 1 < u < 2',
    controls: [{k: 'start', label: 'epoch', options: START, value: START[0]},
      {k: 'u', label: 'Kasner parameter u', min: 1.01, max: 8, step: 0.01, value: 3.3}],
    lean: ['RH.BilliardBound.kasner', 'RH.CMCorners.jLegendre', 'RH.BilliardBound.kasner_cubic', 'RH.BilliardBound.kasner_sum',
      'RH.BilliardBound.kasner_sum_sq', 'RH.BilliardBound.bkl', 'RH.BilliardBound.golden_epoch', 'RH.BilliardBound.epoch8_periodic'],
    draw(v) {
      const k = START.indexOf(v.start), u = k === 1 ? phi : k === 2 ? e8 : v.u;
      const p = kasner(u), c = 256 / jLeg(-u), cubic = X => X ** 3 - X ** 2 + c;
      const res = p.map(cubic), sum = p[0] + p[1] + p[2], sq = p[0] ** 2 + p[1] ** 2 + p[2] ** 2;
      let ok = res.every(r => Math.abs(r) < 1e-12) && Math.abs(sum - 1) < 1e-12 && Math.abs(sq - 1) < 1e-12;
      // the BKL orbit
      const orb = [u]; for (let i = 0; i < 24; i++) orb.push(bkl(orb[orb.length - 1]));
      let extra = '';
      if (k === 1) { const j = jLeg(-phi), f = bkl(phi); ok = ok && Math.abs(j - 2048) < 1e-8 && Math.abs(f - phi) < 1e-12 && Math.abs(p[1] - 0.5) < 1e-12;
        extra = `; golden_epoch: j(−φ) = ${fmt(j, 6)}, bkl(φ) = φ, exponents (−1/(2φ), ½, φ/2)`; }
      if (k === 2) { let w = e8; for (let i = 0; i < 5; i++) w = bkl(w); const j = jLeg(-e8);
        ok = ok && Math.abs(j - 8000) < 1e-7 && Math.abs(w - e8) < 1e-9; extra = `; epoch8_periodic: j(−u) = ${fmt(j, 4)}, bkl⁵(u) = ${fmt(w, 9)} = u`; }
      const P = plot(-0.45, 1.1, -0.35, 0.35, 'X', 'X³ − X² + 256/j(−u), its three zeros the Kasner exponents');
      P.line([[-0.45, 0], [1.1, 0]], CM, 1).line(range(-0.45, 1.1, 300).map(X => [X, cubic(X)]), C1, 2.5);
      p.forEach((x, i) => P.dot(x, 0, [C2, C3, CA][i], 5).text(x, 0, 'p' + '₁₂₃'[i], 'middle', 0, 16));
      // inset: the Kasner circle Σp = Σp² = 1, with the orbit's epochs
      const ox = 124, oy = 74, R = 46, e1 = [1 / Math.SQRT2, -1 / Math.SQRT2, 0], e2 = [1 / Math.sqrt(6), 1 / Math.sqrt(6), -2 / Math.sqrt(6)];
      const toC = q => { const d = q.map(x => x - 1 / 3); return [ox + R / Math.sqrt(2 / 3) * (d[0] * e1[0] + d[1] * e1[1] + d[2] * e1[2]), oy - R / Math.sqrt(2 / 3) * (d[0] * e2[0] + d[1] * e2[1] + d[2] * e2[2])]; };
      let ins = `<circle cx="${ox}" cy="${oy}" r="${R}" fill="none" stroke="var(--muted)"/>`;
      orb.slice(0, 18).forEach((w, i) => { if (w > 1 && isFinite(w)) { const [x, y] = toC(kasner(w)); ins += `<circle cx="${x}" cy="${y}" r="${i === 0 ? 5 : 3}" fill="${i === 0 ? C2 : C1}" opacity="${i === 0 ? 1 : Math.max(0.25, 1 - i / 18)}"/>`; } });
      ins += `<text x="${ox}" y="${oy + R + 14}" text-anchor="middle" class="k">Kasner circle, 18 epochs</text>`;
      P.raw(ins);
      return {svg: P.svg('Kasner cubic'), rows: [
        ['u', fmt(u, 6)], ['p₁, p₂, p₃', p.map(x => fmt(x, 6)).join(', ')], ['j(−u)', fmt(jLeg(-u), 4)],
        ['cubic at p₁, p₂, p₃', res.map(r => r.toExponential(1).replace('-', '−')).join(', ')], ['Σp, Σp²', fmt(sum, 12) + ', ' + fmt(sq, 12)],
        ['bkl orbit', orb.slice(0, 7).map(w => fmt(w, 3)).join(' → ') + ' …']],
        check: [ok, `kasner_cubic at u = ${fmt(u, 6)}: each exponent is a zero of X³ − X² + 256/j(−u) to 10⁻¹²; kasner_sum, kasner_sum_sq: Σp = Σp² = 1` + extra]};
    },
    note: 'A BKL epoch near the singularity is a Kasner metric with exponents p(u). The curve is the cubic whose coefficient is 256 over ' +
      'Legendre\'s j at −u; its three zeros are where the coloured dots are. The inset is the Kasner circle (the two conditions Σp = 1, ' +
      'Σp² = 1) with the epochs that the BKL map runs through. Computed in the browser; Lean proves the cubic for every u ≠ −1 ' +
      '(RH.BilliardBound.kasner_cubic), the golden epoch u = φ with j = 2048 as a fixed point, and the period 5 of the epoch with j = 8000.'
  });

  // ---- the Gauss measure is invariant under the Gauss map ----
  const L2 = Math.log(2), cdf = x => Math.log(1 + x) / L2, dens = x => 1 / ((1 + x) * L2);
  const gauss = x => { const y = 1 / x; return y - Math.floor(y); };   // RH.BilliardBound.gaussMap

  LIVE.add('10.5', {
    title: 'The eras of the billiard: the Gauss measure dx/((1 + x) log 2) is invariant under x ↦ frac(1/x)',
    formula: 'G(x) = frac(1/x);  G⁻¹[0, t] ∩ (0, 1] = ⋃_{m ≥ 1} [1/(m + t), 1/m];  ' +
      'μ(G⁻¹[0, t]) = Σ_{m=1}^{M} ∫_{1/(m+t)}^{1/m} dx/((1 + x) log 2), M = 200000, against μ[0, t] = log(1 + t)/log 2',
    controls: [{k: 't', label: 't', min: 0, max: 0.99, step: 0.01, value: 0.4}],
    lean: ['RH.BilliardBound.gaussMap', 'RH.BilliardBound.gaussMeasure', 'RH.BilliardBound.gaussMap_preimage_Iic',
      'RH.BilliardBound.gaussMeasure_Iic', 'RH.BilliardBound.integral_gaussDensity', 'RH.BilliardBound.gaussMap_measurePreserving'],
    draw(v) {
      const t = v.t, M = 200000;
      let mass = 0, comp = 0;                       // compensated sum, smallest pieces first
      for (let m = M; m >= 1; m--) { const y = (cdf(1 / m) - cdf(1 / (m + t))) - comp, z = mass + y; comp = (z - mass) - y; mass = z; }
      const tail = t / (M * L2), target = cdf(t), okMass = mass <= target + 1e-10 && target - mass <= tail + 1e-10;
      // the pieces are the preimage: sample inside each of the first 40 pieces and in the gaps between them
      let okPre = true;
      for (let m = 1; m <= 40; m++) {
        const a = 1 / (m + t), b = 1 / m;
        for (const u of [0.1, 0.5, 0.9]) { const x = a + u * (b - a); if (gauss(x) > t + 1e-12) okPre = false; }
        const c = 1 / (m + 1), gx = c + 0.5 * (a - c);
        if (a - c > 1e-9 && gauss(gx) <= t) okPre = false;
      }
      const P = plot(0, 1, 0, 1.6, 'x', 'G(x) = frac(1/x), the line y = t, the preimage of [0, t] (shaded) and the density (dashed)');
      let sh = '';
      for (let m = 1; m <= 60; m++) { const a = 1 / (m + t), b = 1 / m; sh += `<rect x="${P.X(a)}" y="${P.Y(1)}" width="${Math.max(0.3, P.X(b) - P.X(a))}" height="${P.Y(0) - P.Y(1)}" fill="${CA}" opacity="0.18"/>`; }
      P.raw(sh);
      for (let m = 1; m <= 30; m++) { const xs = range(1 / (m + 1) + 1e-9, 1 / m, 40); P.line(xs.map(x => [x, gauss(x)]), C1, 1.6); }
      P.line([[0, t], [1, t]], C2, 1.5, '5 4').line(range(0, 1, 100).map(x => [x, dens(x)]), C3, 2, '6 4');
      return {svg: P.svg('Gauss map preimage'), rows: [
        ['μ(G⁻¹[0, t]) over 200000 pieces', fmt(mass, 10)], ['μ[0, t] = log(1 + t)/log 2', fmt(target, 10)],
        ['difference, bound t/(M log 2) on the tail', fmt(target - mass, 10) + ', ' + fmt(tail, 10)]],
        check: [okMass && okPre, `gaussMap_preimage_Iic: G sends sampled points of the first 40 pieces [1/(m + t), 1/m] into [0, ${t}] and points between them above it; ` +
          `gaussMap_measurePreserving at [0, ${t}]: the preimage has mass ${fmt(mass, 8)} over the first ${M} pieces, below log(1 + t)/log 2 = ${fmt(target, 8)} by at most the tail bound t/(M log 2) (and 10⁻¹⁰ for rounding)`]};
    },
    note: 'The Gauss map sends the parameter of one era of the BKL billiard to the next. The preimage of [0, t] is a union of intervals, one ' +
      'under each branch; their Gauss masses add up to the mass of [0, t] itself. The masses here use the integral of the density in ' +
      'closed form (RH.BilliardBound.integral_gaussDensity) and a bound on the omitted tail; the preimage is tested by sampling. ' +
      'Lean proves the invariance for every Borel set (RH.BilliardBound.gaussMap_measurePreserving).'
  });
})();
