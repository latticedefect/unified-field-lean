(() => {
  LIVE.add('10.63', {
    title: 'Unitarity buys one rung of Langlands\' tower; Ramanujan needs every rung',
    formula: 'a₀ = 1, a₁ = λ, a_{k+1} = λ a_k − p a_{k−1} (the Hecke eigenvalue at p^k);  cover bound: |a_k| ≤ 1 + p + … + p^k;  Ramanujan scale: |a_k| ≤ (k + 1) p^{k/2}, every k, iff λ² ≤ 4p',
    controls: [{k: 'p', label: 'prime p', options: [2, 3, 5, 7, 11, 13], value: 3}, {k: 'x', label: 'λ as a fraction of p + 1', min: 0, max: 1, step: 0.005, value: 0.95}],
    lean: ['RH.ColeyProblems.lam_lt', 'RH.ColeyProblems.vacuum_every_rung_iff', 'RH.ColeyProblems.vacuum_every_rung_not_ramanujan',
           'RH.ColeyProblems.rp_of_symPowBorn', 'RH.ColeyProblems.ramanujanExponent_of_symPowBorn'],
    draw(v) {
      const p = +v.p, lam = v.x * (p + 1), K = 40, a = [1, lam];
      for (let k = 1; k < K; k++) a.push(lam * a[k] - p * a[k - 1]);
      const cover = k => (p ** (k + 1) - 1) / (p - 1), ram = k => (k + 1) * p ** (k / 2);
      const rc = a.map((x, k) => [k, Math.abs(x) / cover(k)]), rr = a.map((x, k) => [k, Math.log10(Math.max(1e-300, Math.abs(x) / ram(k)))]);
      const P = plot(0, K, -3, 3, 'rung k (the power p^k)', 'log₁₀ of |a_k| over the Ramanujan scale');
      P.line([[0, 0], [K, 0]], CM, 1, '4 4').line(rr, C1, 2.5).line(rc.map(([k, y]) => [k, Math.log10(Math.max(1e-300, y))]), C2, 1.5);
      P.text(1, 0, 'Ramanujan scale (k + 1)p^{k/2}', 'start', 0, -6);
      const coverOK = rc.every(([, y]) => y <= 1 + 1e-9), rp = lam * lam <= 4 * p + 1e-12, worst = Math.max(...rr.map(q => q[1]));
      return {svg: P.svg('Hecke eigenvalues at the powers of p against two bounds'), rows: [
        ['λ', `${fmt(lam, 4)}   (2√p = ${fmt(2 * Math.sqrt(p), 4)}, p + 1 = ${p + 1})`],
        ['cover bound |a_k| ≤ 1 + p + … + p^k', coverOK ? 'holds at every rung shown (it holds at all rungs exactly when |λ| ≤ p + 1)' : 'fails'],
        ['Ramanujan λ² ≤ 4p', rp ? 'holds: the thick curve stays at or below the scale' : `fails: the thick curve grows like (λ/(2√p))^k, up to 10^${fmt(worst, 2)} by k = ${K}`]],
        check: [coverOK, 'every λ up to p + 1 passes the cover bound at every rung (vacuum_every_rung_iff), Ramanujan or not (vacuum_every_rung_not_ramanujan)']};
    },
    note: 'Langlands\' tower for one prime. The thin curve is |a_k| over the cover bound 1 + p + … + p^k, which is what unitarity of the quantum Bianchi IX universe gives at each rung (the Hecke operator of p^k is an average of that many isometries): it never exceeds 1 for |λ| ≤ p + 1, and the walls make |λ| < p + 1 strict for every wave (lam_lt). The thick curve is |a_k| over the Ramanujan scale (k + 1)p^{k/2}: it stays bounded exactly when λ² ≤ 4p, and otherwise grows geometrically. Between 2√p and p + 1 every cover bound holds and Ramanujan fails (vacuum_every_rung_not_ramanujan): unitarity read as norms cannot climb the tower. Born positivity of the k-th symmetric power would give the exponent 1/(2k) (ramanujanExponent_of_symPowBorn), and all of them Ramanujan (rp_of_symPowBorn). Computed here from the recursion, not a receipt.'
  });
})();
