(() => {
  // complex arithmetic for Ψ₂ = −M/(r − i a cos θ)³
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  const cd = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };

  LIVE.add('10.60', {
    title: 'Kerr\'s one metric: the Penrose band, the bound J ≤ M², and K = 48 Re Ψ₂²',
    formula: 'M = 1, spin s = a/M:  A/(16πM²) = (1 + √(1 − s²))/2 for s ≤ 1;  Δ(r) = r² − 2r + s² < 0 somewhere iff s² < 1;  K = 48(r⁶ − 15r⁴c² + 15r²c⁴ − c⁶)/(r² + c²)⁶ with c = s cos θ;  Ψ₂ = −1/(r − i c)³',
    controls: [{k: 's', label: 'spin a/M', min: 0, max: 1.3, step: 0.005, value: 0.8}, {k: 'r', label: 'radius r/M', min: 0.3, max: 4, step: 0.01, value: 1.2},
               {k: 'th', label: 'angle θ', min: 0, max: 1.57, step: 0.01, value: 0.6}],
    lean: ['RH.ColeyProblems.penrose_kerr', 'RH.ColeyProblems.penrose_kerr_eq_iff', 'RH.ColeyProblems.penrose_kerr_komar', 'RH.ColeyProblems.kerr_censorship',
           'RH.ColeyProblems.kerr_kretschmann_weyl', 'RH.ColeyProblems.kretschmann_invariant'],
    draw(v) {
      const share = s => s <= 1 ? (1 + Math.sqrt(1 - s * s)) / 2 : NaN;   // A/(16πM²) = irrShare
      const P = plot(0, 1.3, 0.3, 1.1, 'spin a/M', 'area / 16πM²');
      P.line([[0, 1], [1.3, 1]], CM, 1, '4 4').line([[0, 0.5], [1.3, 0.5]], CM, 1, '4 4');
      P.line(range(0, 1, 200).map(s => [s, share(s)]), C1, 2.5);
      P.text(0.02, 1, 'Penrose: A ≤ 16πM²', 'start', 0, -6).text(0.02, 0.5, 'extremality: A ≥ 8πM²', 'start', 0, -6).text(1.02, 0.75, 'no horizon', 'start');
      if (v.s <= 1) P.dot(v.s, share(v.s), C2, 5); else P.dot(v.s, 0.75, C3, 5);
      // trapping: Δ has a negative value iff s² < 1 (its minimum is s² − 1 at r = 1)
      const trapped = v.s * v.s < 1, minDel = v.s * v.s - 1;
      // Kretschmann from the metric's formula and from the Weyl scalar
      const c = v.s * Math.cos(v.th), r = v.r, S = r * r + c * c;
      const K = 48 * (r ** 6 - 15 * r ** 4 * c * c + 15 * r * r * c ** 4 - c ** 6) / S ** 6;
      const z = [r, -c], z3 = cm(cm(z, z), z), psi = cd([-1, 0], z3), psi2 = cm(psi, psi), Kw = 48 * psi2[0];
      const ok = Math.abs(K - Kw) <= 1e-9 * Math.max(1, Math.abs(K)) && (v.s > 1 || (share(v.s) >= 0.5 - 1e-12 && share(v.s) <= 1 + 1e-12)) && (trapped === (minDel < 0));
      return {svg: P.svg('The Penrose band of the Kerr family'), rows: [
        ['A/(16πM²)', v.s <= 1 ? `${fmt(share(v.s), 5)}  (equal to 1 only at a = 0)` : 'no horizon: a² > M², the principal rays run through r = 0 to infinity'],
        ['light trapped somewhere', trapped ? `yes: min Δ = ${fmt(minDel, 4)} < 0` : `no: min Δ = ${fmt(minDel, 4)} ≥ 0`],
        ['K from the metric at (r, θ)', fmt(K, 8)], ['48 Re Ψ₂² at (r, θ)', fmt(Kw, 8)], ['Ψ₂', `${fmt(psi[0], 6)} + ${fmt(psi[1], 6)} i`]],
        check: [ok, 'K = 48 Re Ψ₂² at the chosen point (kerr_kretschmann_weyl); ½ ≤ A/(16πM²) ≤ 1 on the subextremal family (penrose_kerr); trapping exactly when a² < M² (kerr_censorship)']};
    },
    note: 'The joins of 10.60 on one picture. For Kerr\'s hole the area of the outer horizon over 16πM² is the irreducible share (1 + √(1 − a²/M²))/2: it lies between ½ (the extremal hole) and 1 (Schwarzschild), which is the Penrose inequality and the extremality bound on this family, with the mass read as the Komar integral and the area as the integral of the induced metric (penrose_kerr_komar). Past a = M there is no horizon and no trapped light, and the principal null rays are complete through r = 0 (kerr_censorship). The Kretschmann scalar of the metric field is 48 times the real part of the square of Newman and Penrose\'s Ψ₂ (kerr_kretschmann_weyl), compared here at the chosen point; Kretschmann\'s scalar is the same in every chart (kretschmann_invariant). Computed here from the formulas, not a receipt.'
  });
})();
