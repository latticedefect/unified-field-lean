(() => {
  // m(β) = mean of ½tr U under Haar measure tilted by e^{β ½tr U}: on the class angle, density sin²θ, ½tr = cos θ
  const meanPlaq = b => simpson(t => Math.cos(t) * Math.sin(t) ** 2 * Math.exp(b * (Math.cos(t) - 1)), 0, Math.PI, 4000) /
                        simpson(t => Math.sin(t) ** 2 * Math.exp(b * (Math.cos(t) - 1)), 0, Math.PI, 4000);
  const B0 = 0.5, B1 = 1000, bs = Array.from({length: 121}, (_, i) => B0 * (B1 / B0) ** (i / 120)), ms = bs.map(meanPlaq);

  LIVE.add('10.55', {
    title: 'One link at weak coupling: SU(2) keeps a drop, U(1) loses it',
    formula: 'm(β) = ∫ ½tr U e^{β ½tr U} dU / ∫ e^{β ½tr U} dU;  two plaquettes: 2m² ≤ drop ≤ 6m − 4m²;  six plaquettes on a 4D link: 4m/(6m + 2/β) ≤ drop ≤ 2/3 + 15/β;  U(1): drop ≤ 64/β;  full 4D lattice: drop ≥ m³/(36 + 27m + 6m/β) with m ≥ 1 − 8/√β',
    controls: [{k: 'lb', label: 'log₁₀ β', min: -0.3, max: 3, step: 0.01, value: 1.2}],
    lean: ['RH.SharedLink.meanPlaq', 'RH.SharedLink.meanPlaq_ge', 'RH.SharedLink.two_mul_sq_le_gluedDrop', 'RH.SharedLink.gluedDrop_le', 'RH.SharedLink.U1.gluedDrop_le',
           'RH.SharedLink.starDrop_ge', 'RH.SharedLink.tendsto_linkDrop4', 'RH.SharedLink.linkDrop_ge', 'RH.SharedLink.meanPlaquette_ge', 'RH.SharedLink.linkDrop_pos_uniform'],
    draw(v) {
      const beta = 10 ** v.lb, m = meanPlaq(beta), L = Math.log10, P = plot(L(B0), L(B1), 0, 2.4, 'log₁₀ β', 'drop of the twist cost');
      P.line(bs.map((b, i) => [L(b), 2 * ms[i] ** 2]), C1, 2).line(bs.map((b, i) => [L(b), 6 * ms[i] - 4 * ms[i] ** 2]), C1, 2)
       .line(bs.map((b, i) => [L(b), 4 * ms[i] / (6 * ms[i] + 2 / b)]), C3, 2).line(bs.map((b, i) => [L(b), Math.min(2.4, 2 / 3 + 15 / b)]), C3, 1.5, '6 3')
       .line(bs.map(b => [L(b), 64 / b]), C2, 2).line([[L(B0), 2 / 3], [L(B1), 2 / 3]], CM, 1, '4 4').line([[v.lb, 0], [v.lb, 2.4]], CM, 1)
       .text(L(B1), 2, 'SU(2), two plaquettes → 2', 'end', -4, -8).text(L(B1), 2 / 3, 'SU(2), 4D link → 2/3', 'end', -4, -8).text(L(B1), 0.1, 'U(1) → 0', 'end', -4, -6);
      const full = beta > 64 ? (1 - 8 / Math.sqrt(beta)) ** 3 / (36 + 27 * (1 - 8 / Math.sqrt(beta)) + 6 * (1 - 8 / Math.sqrt(beta)) / beta) : null;
      const ok = m >= 1 - 3 / (2 * beta) - 1e-9 && m <= 1 && 2 * m * m <= 6 * m - 4 * m * m + 1e-12 && (beta < 256 || full >= 1 / 400);
      return {svg: P.svg('Drop of the twist cost at one link'), rows: [
        ['β, mean plaquette m', `${fmt(beta, 3)}, ${fmt(m, 6)} (at least 1 − 3/(2β) = ${fmt(1 - 3 / (2 * beta), 6)})`],
        ['SU(2), two plaquettes glued on a link', `${fmt(2 * m * m, 4)} ≤ drop ≤ ${fmt(6 * m - 4 * m * m, 4)}`],
        ['SU(2), the six plaquettes of a 4D link, outer links free', `${fmt(4 * m / (6 * m + 2 / beta), 4)} ≤ drop ≤ ${fmt(2 / 3 + 15 / beta, 4)}`],
        ['U(1), two plaquettes', `drop ≤ ${fmt(64 / beta, 4)}`],
        ['SU(2), one link of the full 4D lattice', full === null ? 'the floor needs β > 64 for m ≥ 1 − 8/√β to be positive' : `drop ≥ ${fmt(full, 5)}${beta >= 256 ? ' ≥ 1/400' : ''}, on every lattice size`]],
        check: [ok, 'm(β) ≥ 1 − 3/(2β) (meanPlaq_ge), the band 2m² ≤ 6m − 4m² is ordered, and from β = 256 the full lattice\'s floor with m ≥ 1 − 8/√β is at least 1/400 (linkDrop_pos_uniform)']};
    },
    note: 'Integrating one link out of the plaquettes around it removes part of the variance of the twist current: that is the drop of the cost of a twist at the first scale. For SU(2) it survives weak coupling: two in a sheet, 2/(d − 1) on a link in d dimensions, 2/3 in four, and with every plaquette of the 4D lattice in Wilson\'s weight at least 1/400 from β = 256 on, on every lattice size. For U(1) it dies like 1/β: the move that integrates the link conjugates one plaquette by the other, so the gain lives in what does not commute. m(β) is computed by quadrature over the class angle; the bounds are Lean\'s.'
  });

  LIVE.add('10.55', {
    title: 'Glued plaquettes are a Myers–Perry hole',
    formula: 'Uᵢ = (r + i aᵢ)/√(r² + aᵢ²);  h(r) = ∏(r² + aᵢ²) − μr = 0;  κ = h′(r)/(2∏(r² + aᵢ²));  κr + ½ = Σ(½tr Uᵢ)²;  area/unit sphere = ∏(½tr Uᵢ)⁻²',
    controls: [{k: 'n', label: 'planes', options: [1, 2, 3, 4], value: 3}, {k: 'a1', label: 'a₁/r', min: 0, max: 2, step: 0.01, value: 0.4},
               {k: 'a2', label: 'a₂/r', min: 0, max: 2, step: 0.01, value: 0.8}, {k: 'a3', label: 'a₃/r', min: 0, max: 2, step: 0.01, value: 0.2}, {k: 'a4', label: 'a₄/r', min: 0, max: 2, step: 0.01, value: 1.1}],
    lean: ['RH.SharedLink.plane', 'RH.SharedLink.temperature_is_plaquettes', 'RH.SharedLink.area_is_plaquettes', 'RH.SharedLink.drop_limit_is_hole', 'RH.SharedLink.hole_is_blind', 'RH.HoleComplexTime.kap'],
    draw(v) {
      const r = 1, a = [v.a1, v.a2, v.a3, v.a4].slice(0, v.n), prod = x => a.reduce((s, ai) => s * (x * x + ai * ai), 1), mu = prod(r) / r;
      const h = x => prod(x) - mu * x, dh = (h(r + 1e-5) - h(r - 1e-5)) / 2e-5, kap = dh / (2 * prod(r));
      const tr = a.map(ai => r / Math.sqrt(r * r + ai * ai)), sum = tr.reduce((s, c) => s + c * c, 0), area = prod(r) / r ** (2 * v.n), areaP = tr.reduce((s, c) => s / (c * c), 1);
      let svg = '<svg viewBox="0 0 640 220" role="img" aria-label="The plaquettes of the hole">';
      tr.forEach((c, i) => { const x0 = 80 + i * 150, y0 = 110, R = 55, psi = Math.acos(c);
        svg += `<circle cx="${x0}" cy="${y0}" r="${R}" fill="none" stroke="var(--grid)"/><line x1="${x0}" y1="${y0}" x2="${x0 + R}" y2="${y0}" stroke="var(--muted)"/>` +
          `<line x1="${x0}" y1="${y0}" x2="${(x0 + R * Math.cos(psi)).toFixed(1)}" y2="${(y0 - R * Math.sin(psi)).toFixed(1)}" stroke="var(--matter)" stroke-width="3"/>` +
          `<text class="k" x="${x0}" y="${y0 + R + 20}" text-anchor="middle">plane ${i + 1}: ψ = ${fmt(psi * 180 / Math.PI, 1)}°, ½tr U = ${fmt(c, 3)}</text>`; });
      svg += `<text class="k" x="20" y="22">each plane of the hole is one SU(2) plaquette, turned by ψ with tan ψ = aᵢ/r; ${2 * v.n + 2} dimensions</text></svg>`;
      const ok = Math.abs(kap * r + 0.5 - sum) < 1e-6 && Math.abs(area - areaP) < 1e-9;
      return {svg, rows: [['dimensions, planes', `${2 * v.n + 2}, ${v.n}`], ['κr + ½ from the metric\'s h′(r)', fmt(kap * r + 0.5, 7)], ['Σ (½tr Uᵢ)²', fmt(sum, 7)],
        ['area over the unit sphere, ∏(r² + aᵢ²)/r²ⁿ', `${fmt(area, 6)} = ∏(½tr Uᵢ)⁻² = ${fmt(areaP, 6)}`],
        ['without spin', `κr + ½ = ${v.n}, and 2/(κr + ½) = ${fmt(2 / v.n, 4)} is the weak-coupling drop at a link of the ${v.n + 1}-dimensional lattice`]],
        check: [ok, 'the surface gravity from the derivative of the horizon function (by finite differences) equals the sum of the plaquettes\' squared half-traces (temperature_is_plaquettes), and the area is their product (area_is_plaquettes)']};
    },
    note: 'Each spin plane of a Myers–Perry hole read at its horizon is one SU(2) plaquette, a rotation by ψ with tan ψ = aᵢ/r. The metric\'s own temperature is then a sum over the plaquettes and its area a product; gluing one more plaquette adds two dimensions. With no spin, d − 1 planes give κr + ½ = d − 1 and the weak-coupling drop 2/(d − 1) of a link of the d-dimensional lattice is 2/(κr + ½): the four-dimensional link is the eight-dimensional hole with three planes. The hole keeps only the traces (hole_is_blind); the drop is made of how the plaquettes lie to each other. No dynamics carries the lattice to a hole; two counts are compared.'
  });
})();
