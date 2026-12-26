(() => {
  // 10.46 PointCounts: Klein's quartic and Bolza's surface by point counts over 𝔽_p.
  // kleinF x y z = x³y + y³z + z³x; kleinCount p = #{(y, z) : kleinF 1 y z = 0} + #{z : kleinF 0 1 z = 0} + [kleinF 0 0 1 = 0]   (RH.RHCurves.kleinCount)
  // bolzaCount p = #{(x, y) : y² = x⁵ − x} + 1   (RH.RHCurves.bolzaCount)
  // Hasse–Weil as integers: (p + 1 − N)² ≤ 4g²p, g = 3 and 2   (RH.RHCurves.klein_hasse_weil_counts, RH.RHCurves.bolza_hasse_weil)
  const CURVES = {
    'Klein quartic x³y + y³z + z³x = 0': {g: 3, ps: [2, 3, 5, 11, 13, 17, 19, 23, 29, 31], lean: [3, 4, 6, 12, 14, 18, 20, 24, 24, 32]},
    'Bolza surface y² = x⁵ − x': {g: 2, ps: [3, 5, 7, 11, 13, 17, 19, 23, 29, 31], lean: [4, 6, 8, 12, 14, 30, 20, 24, 30, 32]}
  };
  const md = (a, p) => ((a % p) + p) % p;
  const kF = (x, y, z, p) => md(x * x * x * y + y * y * y * z + z * z * z * x, p);
  const klein = p => { const pts = []; let n = 0;
    for (let y = 0; y < p; y++) for (let z = 0; z < p; z++) if (kF(1, y, z, p) === 0) { n++; pts.push([y, z]); }
    for (let z = 0; z < p; z++) if (kF(0, 1, z, p) === 0) n++;
    if (kF(0, 0, 1, p) === 0) n++;
    let cone = 0; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) for (let z = 0; z < p; z++) if ((x || y || z) && kF(x, y, z, p) === 0) cone++;
    return {n, pts, cone}; };
  const bolza = p => { const pts = []; let n = 1;
    for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if (md(y * y, p) === md(x ** 5 - x, p)) { n++; pts.push([x, y]); }
    return {n, pts}; };
  LIVE.add('10.46', {
    title: 'Klein’s quartic and Bolza’s surface counted over 𝔽_p, against Hasse–Weil',
    formula: 'Klein: N = #{(y, z) ∈ 𝔽_p² : F(1, y, z) = 0} + #{z : F(0, 1, z) = 0} + [F(0, 0, 1) = 0], F = x³y + y³z + z³x (that is, #{y + y³z + z³ = 0} + 2);  ' +
      'Bolza: N = #{(x, y) : y² = x⁵ − x} + 1;  test N against the Lean value and (p + 1 − N)² ≤ 4g²p',
    controls: [{k: 'C', label: 'curve', options: Object.keys(CURVES), value: 'Klein quartic x³y + y³z + z³x = 0'}, {k: 'k', label: 'p, the k-th prime of the Lean list', min: 1, max: 10, step: 1, value: 9}],
    lean: ['RH.RHCurves.kleinCount', 'RH.RHCurves.kleinF', 'RH.RHCurves.klein_hasse_weil_counts', 'RH.RHCurves.kleinCount_29', 'RH.RHCurves.kleinCone_eq_13',
      'RH.RHCurves.bolzaCount', 'RH.RHCurves.bolza_hasse_weil', 'RH.RHCurves.bolzaCount_17'],
    draw(v) {
      const c = CURVES[v.C], p = c.ps[v.k - 1], isK = v.C.startsWith('Klein'), r = isK ? klein(p) : bolza(p);
      const a = p + 1 - r.n, hw = a * a <= 4 * c.g * c.g * p, coneOk = !isK || p > 13 || r.cone === (p - 1) * r.n;
      const ok = r.n === c.lean[v.k - 1] && hw && coneOk;
      const P = plot(-0.5, p - 0.5, -0.5, p - 0.5, isK ? 'y (chart x = 1)' : 'x', isK ? 'z' : 'y', {h: 340});
      r.pts.forEach(([u, w]) => P.dot(u, w, C1, Math.max(2.5, 7 - p / 6)));
      return {
        svg: P.svg('Affine points of the curve over F_p'),
        rows: [['p, genus g', `${p}, ${c.g}`], ['points N', r.n], ['Lean value', c.lean[v.k - 1]], ['p + 1 − N', a], ['2g√p', fmt(2 * c.g * Math.sqrt(p), 3)],
          ['(p + 1 − N)/(2g√p)', fmt(a / (2 * c.g * Math.sqrt(p)), 4)]].concat(isK ? [['cone points, (p − 1)N', `${r.cone}, ${(p - 1) * r.n}`]] : []),
        check: [ok, `${isK ? 'kleinCount' : 'bolzaCount'} ${p} = ${r.n}, the value proved by kernel evaluation; Hasse–Weil (${a})² = ${a * a} ≤ 4·${c.g}²·${p} = ${4 * c.g * c.g * p}` +
          (isK && p <= 13 ? `; kleinCone ${p} = ${r.cone} = (p − 1)·N` : '')]
      };
    },
    note: 'The dots are the affine points of the chart, counted here by the formula of <code>kleinCount</code> or <code>bolzaCount</code>; the points at infinity are added as the definitions add them. ' +
      'Proved in Lean, by kernel evaluation: each count at the primes listed, and Hasse–Weil in the integer form (p + 1 − N)² ≤ 4g²p (<code>klein_hasse_weil_counts</code>, <code>bolza_hasse_weil</code>). ' +
      'In the list, Klein’s count is p + 1 except at 29 (≡ 1 mod 7), where it is 24; Bolza’s is p + 1 except at 17, where it is 30. The file says what is not proved: that the zeta function has the shape L(T)/((1 − T)(1 − pT)), and that these point sets are the points of the scheme. ' +
      'Klein’s quartic has the automorphism group PSL₂(𝔽₇) of order 168 (<code>TriangleGroups</code>); that is not computed here.'
  });
})();
