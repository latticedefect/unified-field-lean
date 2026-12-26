(() => {
  // 10.40 The twist costs area (RH.ToricCode).
  // Cell 1: the odd flux sector of the box L⁴ at strong coupling, ε = 1 − e^{−2β}, sheetBase = 576:
  //   ≤ (L²/2)(576ε)^{L²} (fluxZ_div_boxZ_le, when 576ε ≤ ½) ≤ ½(1152ε)^{L²} (fluxZ_div_boxZ_le_pow) ≤ ½(2304β)^{L²} (fluxZ_div_boxZ_le_beta),
  //   and ≤ ½e^{−log 2·L²} when 576ε ≤ ¼ (fluxZ_div_boxZ_le_exp); Wilson loops |⟨W(R × T)⟩| ≤ 3(1152ε)^{RT} for SU(2) (wilson_area_strong).
  // Cell 2: the matched coupling: r₁(β) = classMoment 1 β/(2 classZ β) = ⟨cos θ⟩ under e^{2β cos θ} sin²θ (RH.ClassGaugeBridge.r1);
  //   β*(q) solves r₁(β) = sech(½ log q) = 2√q/(q + 1) = ρ (couplingStar); matchedCoupling q = 2β*(q); for q ≥ 4·10⁸:
  //   (β/2)e^{−4β} ≤ r₁(β) (r1_ge), matchedCoupling ≤ 4.1ρ, 9500ρ ≤ 19/20, |⟨W(R × T)⟩| ≤ 3(9500ρ)^{RT} (wilson_area_matched).
  const L10 = Math.log10;

  LIVE.add('10.40', {
    title: 'The odd flux of the box falls like the area L² at strong coupling: the chain of bounds',
    formula: 'ε = 1 − e^{−2β};  B₁ = (L²/2)(576ε)^{L²},  B₂ = ½(1152ε)^{L²},  B₃ = ½(2304β)^{L²},  B₄ = ½·e^{−log 2·L²};  ' +
      'the flux sector ≤ B₁ ≤ B₂ ≤ B₃ when 576ε ≤ ½, and ≤ B₄ when 576ε ≤ ¼;  Wilson loop of area RT: ≤ 3(1152ε)^{RT} for SU(2), (N² + 1)(1152ε)^{RT} for SU(N)',
    controls: [{k: 'b', label: 'coupling β', min: 0.00001, max: 0.00043, step: 0.00001, value: 0.0001}, {k: 'L', label: 'side L', min: 1, max: 10, step: 1, value: 3}],
    lean: ['RH.ToricCode.sheetBase', 'RH.ToricCode.fluxZ_div_boxZ_le', 'RH.ToricCode.fluxZ_div_boxZ_le_pow', 'RH.ToricCode.fluxZ_div_boxZ_le_beta', 'RH.ToricCode.fluxZ_div_boxZ_le_exp',
      'RH.ToricCode.vortexArea_box', 'RH.ToricCode.word_deficit_area', 'RH.ToricCode.wilson_area_strong', 'RH.ToricCode.wilson_area_strong_su'],
    draw(v) {
      const b = v.b, eps = 1 - Math.exp(-2 * b), hyp = 576 * eps <= 0.5, hyp4 = 576 * eps <= 0.25;
      const lB = L => [L10(L * L / 2) + L * L * L10(576 * eps), L10(0.5) + L * L * L10(1152 * eps), L10(0.5) + L * L * L10(2304 * b), L10(0.5) - L * L * L10(2)];
      let ok = hyp && 2304 * b <= 1;
      const Ls = range(1, 10, 9), vals = Ls.map(lB);
      vals.forEach((x, i) => { if (!(x[0] <= x[1] + 1e-12 && x[1] <= x[2] + 1e-12)) ok = false; if (hyp4 && !(x[1] <= x[3] + 1e-12)) ok = false; });
      const lo = Math.min(...vals.map(x => Math.min(x[0], x[3]))), P = plot(1, 10, Math.max(lo, -320), 1, 'side L of the box', 'log₁₀ of the bound on the odd flux sector');
      ['(L²/2)(576ε)^{L²}', '½(1152ε)^{L²}', '½(2304β)^{L²}', '½·2^{−L²}'].forEach((nm, j) => {
        if (j === 3 && !hyp4) return;
        P.line(Ls.map((L, i) => [L, vals[i][j]]), [C1, C3, CA, CM][j], j === 0 ? 2.4 : 1.6, j === 3 ? '5 4' : '');
        P.text(10, vals[9][j], nm, 'end', -4, j === 3 ? 14 : -6);
      });
      const cur = lB(v.L); P.dot(v.L, cur[0], C2, 6);
      const A = v.L * v.L, lw2 = L10(3) + A * L10(1152 * eps), lw3 = L10(10) + A * L10(1152 * eps);
      const e10 = x => '10^' + fmt(x, 2);
      const rows = [['ε = 1 − e^{−2β}', eps.toExponential(4)], ['576ε (at most ½ here)', fmt(576 * eps, 5)], [`B₁ at L = ${v.L}`, e10(cur[0])], ['B₂, B₃', e10(cur[1]) + ', ' + e10(cur[2])],
        ['B₄ = ½·2^{−L²}', hyp4 ? e10(cur[3]) : 'not claimed: 576ε > ¼'], [`Wilson bound at area ${A}: SU(2), SU(3)`, e10(lw2) + ', ' + e10(lw3)]];
      return {svg: P.svg('Bounds on the odd flux sector of the box at strong coupling'), rows,
        check: [ok, `fluxZ_div_boxZ_le, _le_pow, _le_beta at β = ${b.toExponential(2)}: 576ε = ${fmt(576 * eps, 4)} ≤ ½ and 2304β ≤ 1, and at every side L = 1 … 10 the bounds are in the order B₁ ≤ B₂ ≤ B₃ (since ε ≤ 2β and L² ≤ 2^{L²})` +
          (hyp4 ? `; fluxZ_div_boxZ_le_exp: 576ε ≤ ¼ and B₂ ≤ ½·2^{−L²}` : '; 576ε > ¼, so the bound ½·2^{−L²} is not claimed here')]};
    },
    note: 'Lines are the bounds on the weight of the odd flux sector of the box of side L, as functions of L, at the chosen strong coupling; all are powers of a number below 1 raised to L², an area law. ' +
      'The reason is a code: a twist that no change of link signs can undo forces an odd sheet, a codeword of the 4D toric code not made of cubes, and those have at least L² faces, at most L²·576^{n−1} of them with n faces. ' +
      'Lean proves each bound for every side (RH.ToricCode.fluxZ_div_boxZ_le and the rest) and the Wilson loop bounds for SU(2) and every SU(N); the browser evaluates the formulas and checks their order. Weak coupling, ε → 1, is not reached by these bounds.'
  });

  // ---- the matched coupling ----
  function r1(beta) {                         // ⟨cos θ⟩ under e^{2β cos θ} sin²θ dθ on [0, π], Simpson; in the moment e^{2β cos θ} is
    // replaced by e^{2β cos θ} − 1, which changes it by ∫ 2cos θ sin²θ dθ = 0 and keeps the small-β values accurate
    const n = 2000, h = Math.PI / n; let z = 0, m = 0;
    for (let i = 0; i <= n; i++) { const t = i * h, w = (i === 0 || i === n) ? 1 : i % 2 ? 4 : 2, c = Math.cos(t), s2 = Math.sin(t) ** 2; z += w * Math.exp(2 * beta * c) * s2; m += w * 2 * c * Math.expm1(2 * beta * c) * s2; }
    return m / (2 * z);
  }
  function coupling(rho) { let lo = 0, hi = 1; for (let k = 0; k < 60; k++) { const mid = (lo + hi) / 2; if (r1(mid) < rho) lo = mid; else hi = mid; } return (lo + hi) / 2; }
  const memo = {};

  LIVE.add('10.40', {
    title: 'At the coupling matched to a Hecke degree q the Wilson loops fall like (9500ρ)^{area}, ρ = 2√q/(q + 1)',
    formula: 'r₁(β) = ∫₀^π 2cos θ·(e^{2β cos θ} − 1) sin²θ dθ / (2∫₀^π e^{2β cos θ} sin²θ dθ) (the −1 adds ∫ 2cos θ sin²θ = 0; Simpson, 2000 intervals);  β*(q): r₁(β*) = sech(½ log q) = 2√q/(q + 1) = ρ (bisection);  ' +
      'matched coupling 2β*;  (β/2)e^{−4β} ≤ r₁(β);  2β* ≤ 4.1ρ;  9500ρ ≤ 19/20 for q ≥ 4·10⁸;  |⟨W(R × T)⟩| ≤ 3(9500ρ)^{RT}',
    controls: [{k: 'lq', label: 'log₁₀ q', min: 8.65, max: 14, step: 0.05, value: 9}, {k: 'A', label: 'area RT', min: 1, max: 16, step: 1, value: 4}],
    lean: ['RH.ClassGaugeBridge.r1', 'RH.ClassGaugeBridge.decayRatio', 'RH.ClassGaugeBridge.classMoment', 'RH.ClassGaugeBridge.classZ', 'RH.ClassGaugeBridge.couplingStar',
      'RH.YangMillsTheta.matchedCoupling', 'RH.ToricCode.r1_ge', 'RH.ToricCode.matchedCoupling_le_ratio', 'RH.ToricCode.matched_base_lt_one',
      'RH.ToricCode.wilson_area_matched', 'RH.ToricCode.fluxZ_div_boxZ_matched'],
    draw(v) {
      const q = 10 ** v.lq, rho = 2 * Math.sqrt(q) / (q + 1), key = v.lq.toFixed(2);
      const bs = memo[key] || (memo[key] = coupling(rho)), matched = 2 * bs;
      const grid = range(-8, Math.log10(2), 80).map(x => 10 ** x);
      const rs = grid.map(r1);
      let ok = q >= 4e8 && Math.abs(r1(bs) - rho) < 1e-9 * rho && bs <= 1 / 320 && matched <= 4.1 * rho && 9500 * rho <= 0.95;
      grid.forEach((b, i) => { if (b / 2 * Math.exp(-4 * b) > rs[i] * (1 + 1e-12)) ok = false; });
      if (bs / 2 * Math.exp(-4 * bs) > rho * (1 + 1e-12)) ok = false;
      const P = plot(-8, Math.log10(2), -8.6, 0, 'log₁₀ β', 'log₁₀ r₁(β): line computed, dashed (β/2)e^{−4β}');
      P.line(grid.map((b, i) => [Math.log10(b), Math.log10(rs[i])]), CA, 2.2).line(grid.map(b => [Math.log10(b), Math.log10(b / 2 * Math.exp(-4 * b))]), C1, 1.6, '5 4')
        .line([[-8, Math.log10(rho)], [Math.log10(2), Math.log10(rho)]], C3, 1.2).text(-8, Math.log10(rho), 'ρ = 2√q/(q + 1)', 'start', 4, -6)
        .dot(Math.log10(bs), Math.log10(rho), C2, 6).text(Math.log10(bs), Math.log10(rho), 'β*(q)', 'start', 8, 14);
      const A = v.A, e10 = x => '10^' + fmt(x, 3);
      const rows = [['q', q.toExponential(3)], ['ρ = 2√q/(q + 1)', rho.toExponential(5)], ['β*(q)', bs.toExponential(5)], ['matched coupling 2β* and 4.1ρ', matched.toExponential(4) + ' ≤ ' + (4.1 * rho).toExponential(4)],
        ['9500ρ (at most 19/20)', fmt(9500 * rho, 5)], [`Wilson bound 3(9500ρ)^${A}`, e10(Math.log10(3) + A * Math.log10(9500 * rho))], [`one flat sheet ρ^${A}`, e10(A * Math.log10(rho))]];
      return {svg: P.svg('The one-link ratio and the matched coupling'), rows,
        check: [ok, `r1_ge: (β/2)e^{−4β} ≤ r₁(β) at 81 couplings 10⁻⁸ ≤ β ≤ 2 and at β*; couplingStar: r₁(β*) = ρ to 10⁻⁹ with β* = ${bs.toExponential(4)} ≤ 1/320; matchedCoupling_le_ratio: 2β* ≤ 4.1ρ; ` +
          `matched_base_lt_one: q = ${q.toExponential(2)} ≥ 4·10⁸ and 9500ρ = ${fmt(9500 * rho, 4)} ≤ 19/20, so the bound of wilson_area_matched falls with the area`]};
    },
    note: 'The curve is the one-link spin-½ ratio r₁(β) of SU(2), computed by quadrature; the dashed curve its linear lower bound, proved in Lean (RH.ToricCode.r1_ge). The coupling β*(q) is where r₁ meets ρ = 2√q/(q + 1), the number of a Ramanujan step at q. ' +
      'At that coupling the Wilson loops of the four-dimensional lattice fall at least like (9500ρ)^{area}, for every q ≥ 4·10⁸ (RH.ToricCode.wilson_area_matched). The ρ here enters as a number: by the file\'s own note nothing uses or proves Ramanujan\'s bound for a Hecke eigenvalue, and 9500 is not sharp.'
  });
})();
