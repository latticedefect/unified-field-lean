(() => {
  // 10.38 Today's folders.
  // Cell 1: one band, five shapes (RH.WaveDoors.Band λ q := λ² ≤ 4q, band_shapes): |λ| ≤ 2√q; λ = 2√q cos θ; the hole M = λ/4,
  //   a = √q/2 (kerrDelta M a r = r² − 2Mr + a²) has no two real horizons; the wedge of bulk time of D = √(M² − a²) is empty;
  //   λ = q^ρ + q^{1−ρ} at a point ρ = ½ + it of the line.
  // Cell 2: the Hurwitz plaquette weight (RH.HurwitzGauge): κ_n(p) = mean over the 24(p + 1) Hurwitz quaternions of norm p of
  //   χ_n(θ) = Σ_{j≤n} cos((n − 2j)θ), cos θ = tr x/(2√p), over n + 1; Wilson loops W_n(A) = κ_nᴬ (hurwitzLoop_eq).
  const kerrDelta = (M, a, r) => r * r - 2 * M * r + a * a;

  LIVE.add('10.38', {
    title: 'One band λ² ≤ 4q in five shapes: absolute value, angle, horizons, bulk time, the critical line',
    formula: 'Band: λ² ≤ 4q;  (1) |λ| ≤ 2√q;  (2) λ = 2√q·cos θ for a real θ;  (3) r² − (λ/2)r + q/4 has no two distinct real roots (searched on a grid);  ' +
      '(4) the wedge {(x, y) : −D < y − e^{−x}, y + e^{−x} < D}, D = √max(0, λ²/16 − q/4), is empty (tested);  (5) q^{½+it} + q^{½−it} = λ for some t (searched on t·log q ∈ [0, π])',
    controls: [{k: 'l', label: 'λ', min: -10, max: 10, step: 0.05, value: 3.4}, {k: 'q', label: 'q', min: 1.25, max: 25, step: 0.25, value: 3}],
    lean: ['RH.WaveDoors.Band', 'RH.WaveDoors.band_iff_abs', 'RH.WaveDoors.band_iff_angle', 'RH.WaveDoors.band_iff_no_two_horizons', 'RH.WaveDoors.band_iff_no_bulk_time',
      'RH.WaveDoors.band_iff_line', 'RH.WaveDoors.band_shapes', 'RH.HeckeHoles.kerrDelta', 'RH.KerrComplexTime.D', 'RH.GravityLaw.KerrInterior.wedge'],
    draw(v) {
      const l = v.l, q = v.q, sq = Math.sqrt(q), band = l * l <= 4 * q;
      const s1 = Math.abs(l) <= 2 * sq + 1e-12;
      const c = l / (2 * sq), s2 = Math.abs(c) <= 1 + 1e-12, th = s2 ? Math.acos(Math.max(-1, Math.min(1, c))) : NaN, w2 = s2 ? Math.abs(2 * sq * Math.cos(th) - l) < 1e-9 : true;
      const M = l / 4, a = sq / 2; let neg = kerrDelta(M, a, M) < -1e-12;
      for (let r = -12; r <= 12 && !neg; r += 0.001) if (kerrDelta(M, a, r) < -1e-12) neg = true;
      const s3 = !neg;
      const D = Math.sqrt(Math.max(0, M * M - a * a)), inW = (x, y) => -D < y - Math.exp(-x) && y + Math.exp(-x) < D;
      const s4 = ![0, 2, 5, 10, 20, 40].some(x => [-0.5 * D, 0, 0.5 * D].some(y => inW(x, y)));
      const L = Math.log(q), f = t => 2 * sq * Math.cos(t * L) - l;          // the line: q^{½+it} + q^{½−it} = 2√q cos(t log q)
      let lo = 0, hi = Math.PI / L, s5 = false, tw = NaN;
      if (f(lo) >= 0 && f(hi) <= 0) { for (let k = 0; k < 80; k++) { const mid = (lo + hi) / 2; if (f(mid) >= 0) lo = mid; else hi = mid; } tw = lo; s5 = Math.abs(f(tw)) < 1e-9; }
      const shapes = [s1, s2 && w2, s3, s4, s5], ok = shapes.every(s => s === band) && w2;
      const P = plot(-10, 10, 0, 26, 'λ', 'q');
      const xs = range(-10, 10, 200);
      P.raw(`<path d="M${P.X(-10)} ${P.Y(26)} ${xs.map(x => 'L' + P.X(x).toFixed(1) + ' ' + P.Y(Math.min(26, x * x / 4)).toFixed(1)).join(' ')} L${P.X(10)} ${P.Y(26)} Z" fill="${C1}" fill-opacity="0.15"/>`);
      P.line(xs.map(x => [x, x * x / 4]), C1, 2).text(6, 24, 'λ² ≤ 4q', 'middle', 0, 0).dot(l, q, band ? C1 : C2, 7);
      const yes = b => b ? 'yes' : 'no';
      const rows = [['λ² and 4q', fmt(l * l, 4) + ' and ' + fmt(4 * q, 4)], ['(1) |λ| ≤ 2√q', yes(s1)], ['(2) θ with 2√q cos θ = λ', s2 ? 'θ = ' + fmt(th, 5) : 'none (|λ|/2√q > 1)'],
        ['(3) no two real horizons', yes(s3) + (neg ? `: r± = ${fmt(M + Math.sqrt(M * M - a * a), 4)}, ${fmt(M - Math.sqrt(M * M - a * a), 4)}` : '')],
        ['(4) bulk-time wedge empty', yes(s4) + ', D = ' + fmt(D, 5)], ['(5) a point ½ + it of the line', s5 ? 't = ' + fmt(tw, 6) : 'none on t·log q ∈ [0, π]']];
      return {svg: P.svg('The Ramanujan band in the (λ, q) plane'), rows,
        check: [ok, `band_shapes at λ = ${fmt(l, 2)}, q = ${fmt(q, 2)}: Band is ${band}; the five shapes, each found by its own computation (a comparison, an arccos, a grid search for negative values of the horizon function, a test of points of the wedge, a bisection along the line), all give ${band}`]};
    },
    note: 'The shaded region is the band λ² ≤ 4q. Each row tests one shape of it at the chosen point by its own computation: the angle by arccos, the horizons of the hole of mass λ/4 and spin √q/2 by a search for points where the horizon function is negative, the wedge of bulk time by testing points, the critical line by bisection in t. ' +
      'Lean proves all five equivalent for one real λ and one q > 1 (RH.WaveDoors.band_shapes); the wave statements and the walk\'s are its instances q = p and q = p^{n+1}. By the file\'s own note the band is exactly as strong as the open input RamanujanPetersson for the waves, no more and no less.'
  });

  // ---- the Hurwitz plaquette weight ----
  const ODD = primesTo(97).filter(p => p > 2);
  const memo = {};
  function traces(p) {                                   // the traces 2 Re x = x₀ of the Hurwitz quaternions of norm p, doubled coordinates
    if (memo[p]) return memo[p];
    const out = [], B = Math.floor(Math.sqrt(4 * p));
    for (let a = -B; a <= B; a++) for (let b = -B; b <= B; b++) for (let c = -B; c <= B; c++) {
      const r = 4 * p - a * a - b * b - c * c; if (r < 0) continue; const d = Math.round(Math.sqrt(r)); if (d * d !== r) continue;
      const par = ((a % 2) + 2) % 2; if ([b, c, d].some(x => ((x % 2) + 2) % 2 !== par)) continue;
      out.push(a); if (d) out.push(a);
    }
    return memo[p] = out;
  }
  const su2Char = (n, th) => { let s = 0; for (let j = 0; j <= n; j++) s += Math.cos((n - 2 * j) * th); return s; };
  const symTrace = (n, t, m) => { let h0 = 1n, h1 = BigInt(t); if (n === 0) return 1n; for (let k = 1; k < n; k++) { const h2 = BigInt(t) * h1 - BigInt(m) * h0; h0 = h1; h1 = h2; } return h1; };
  const invDim = n => n % 2 === 1 ? 0 : Math.floor(n / 12) + ((n % 12 === 0 || n % 12 === 6 || n % 12 === 8) ? 1 : 0);

  LIVE.add('10.38', {
    title: 'A gauge theory whose plaquette weight is a Hecke step: its Wilson loops fall with the area at every odd prime',
    formula: 'κ_n(p) = (1/(24(p + 1))) Σ_{N(x) = p} χ_n(θ_x)/(n + 1), χ_n(θ) = Σ_{j≤n} cos((n − 2j)θ), cos θ_x = tr x/(2√p);  W_n(A) = κ_n(p)ᴬ;  ' +
      'κ_n = heckeTr(n, p)/(24(p + 1)·√pⁿ·(n + 1));  |κ_n| ≤ 2√p/(√3(n + 1));  |κ_n| ≤ (1 + √(1 − 3/(4p)))/2;  tr² ≤ 4p − 3',
    controls: [{k: 'i', label: 'odd prime p (index)', min: 1, max: ODD.length, step: 1, value: 1}, {k: 'n', label: 'spin n/2', min: 1, max: 14, step: 1, value: 8}],
    lean: ['RH.HurwitzGauge.hurwitzKappa', 'RH.SpinCharacters.hurwitzMean', 'RH.HurwitzGauge.hurwitzKappa_eq', 'RH.HurwitzGauge.hurwitzKappa_eq_zero',
      'RH.HurwitzGauge.abs_hurwitzKappa_le_inv', 'RH.HurwitzGauge.abs_hurwitzKappa_le_gap', 'RH.HurwitzGauge.hurwitzPoint_off_centre', 'RH.HurwitzGauge.gapR',
      'RH.HurwitzGauge.hurwitzLoop_eq', 'RH.HurwitzGauge.hurwitz_loop_gap', 'RH.HurwitzGauge.hurwitz_loop_three', 'RH.SpinCharacters.card_S_odd'],
    draw(v) {
      const p = ODD[v.i - 1], n = v.n, T = traces(p), sp = Math.sqrt(p);
      const kap = T.reduce((s, t) => s + su2Char(n, Math.acos(t / (2 * sp))), 0) / T.length / (n + 1);
      const hT = T.reduce((s, t) => s + symTrace(n, t, p), 0n), kap2 = Number(hT) / (24 * (p + 1) * sp ** n * (n + 1));
      const sig = Math.sqrt(3 / (4 * p)), gapR = (1 + Math.sqrt(1 - sig * sig)) / 2, inv = 1 / (sig * (n + 1));
      const vanish = n % 2 === 1 || n === 2 || n === 4 || n === 10;
      let ok = T.length === 24 * (p + 1) && T.every(t => t * t <= 4 * p - 3) && Math.abs(kap - kap2) < 1e-9 && Math.abs(kap) <= inv + 1e-12 && Math.abs(kap) <= gapR + 1e-12 && gapR < 1;
      if (vanish) ok = ok && Math.abs(kap) < 1e-9 && hT === 0n;
      // at p = 3 the file's values: κ₆ = 1/63, κ₈ = −13/243
      const T3 = traces(3), k3 = m => T3.reduce((s, t) => s + su2Char(m, Math.acos(t / (2 * Math.sqrt(3)))), 0) / T3.length / (m + 1);
      ok = ok && Math.abs(k3(6) - 1 / 63) < 1e-12 && Math.abs(k3(8) + 13 / 243) < 1e-12;
      const Amax = 20, lg = x => Math.log10(Math.max(x, 1e-300)), ram = invDim(n) * 2 * sp / ((p + 1) * (n + 1));
      const lo = Math.max(-12, Amax * lg(Math.abs(kap) || 1e-12)) - 0.5;
      const P = plot(0, Amax, Math.min(-1, lo), 0.3, 'area A (plaquettes)', 'log₁₀ |W_n(A)|');
      P.line([[0, 0], [Amax, Amax * lg(gapR)]], C3, 1.8).text(Amax, Amax * lg(gapR), 'gap bound', 'end', -4, -6);
      if (ram > 0) P.line([[0, 0], [Amax, Amax * lg(ram)]], CM, 1.2, '5 4').text(Amax * 0.6, Amax * 0.6 * lg(ram), 'under RamanujanAtTwo', 'start', 4, 14);
      if (!vanish) P.line(range(0, Amax, Amax).map(A => [A, A * lg(Math.abs(kap))]), C2, 2.4);
      else P.text(Amax / 2, -0.4, 'κ = 0: every loop of this spin vanishes', 'middle', 0, 0);
      const rows = [['p, quaternions of norm p', `${p}, ${T.length} = 24(p + 1)`], ['κ_n from the angles', fmt(kap, 10)], ['κ_n from heckeTr(n, p)', fmt(kap2, 10)],
        ['bounds 2√p/(√3(n + 1)), gapR', fmt(inv, 5) + ', ' + fmt(gapR, 6)], ['largest tr² against 4p − 3', `${Math.max(...T.map(t => t * t))} ≤ ${4 * p - 3}`], ['W_n(4)', fmt(kap ** 4, 10)]];
      return {svg: P.svg('Wilson loops of the Hurwitz plaquette theory'), rows,
        check: [ok, `card_S_odd: ${T.length} quaternions of norm ${p}; hurwitzPoint_off_centre: tr² ≤ 4p − 3 for each; hurwitzKappa_eq: the mean over the angles equals heckeTr/(24(p + 1)√pⁿ(n + 1)) to 10⁻⁹; ` +
          `abs_hurwitzKappa_le_inv and abs_hurwitzKappa_le_gap hold${vanish ? '; hurwitzKappa_eq_zero: κ = 0 at this spin' : ''}; hurwitz_loop_three: at p = 3, κ₆ = 1/63 and κ₈ = −13/243`]};
    },
    note: 'The plaquette variable of this gauge theory is x/√p for a Hurwitz quaternion x of norm p, conjugated by Haar: its coefficient at spin n/2 is κ_n, the mean character of the 24(p + 1) quaternions, and a Wilson loop through A plaquettes is κ_nᴬ. ' +
      'The red line is that loop, computed from the quaternions enumerated in the browser; the green line is the bound with no hypothesis, which holds because no quaternion of prime norm is central (tr² ≤ 4p − 3); the dashed line is the bound under the named hypothesis RamanujanAtTwo, drawn and not tested. ' +
      'As the files say and the picture of 10.38 repeats, these loops are two-dimensional (independent plaquettes), and κ₈ < 0 at p = 3, so the weight is not of positive type.'
  });
})();
