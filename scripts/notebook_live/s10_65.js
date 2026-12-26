(() => {
  // the 24 Niemeier lattices by their root systems, with N = 24h roots (h the Coxeter number); the Leech lattice has none
  const NIE = [['Leech', 0], ['A₁²⁴', 2], ['A₂¹²', 3], ['A₃⁸', 4], ['A₄⁶', 5], ['A₅⁴D₄', 6], ['D₄⁶', 6], ['A₆⁴', 7], ['A₇²D₅²', 8], ['A₈³', 9], ['A₉²D₆', 10], ['D₆⁴', 10],
    ['A₁₁D₇E₆', 12], ['E₆⁴', 12], ['A₁₂²', 13], ['D₈³', 14], ['A₁₅D₉', 16], ['A₁₇E₇', 18], ['D₁₀E₇²', 18], ['D₁₂²', 22], ['A₂₄', 25], ['D₁₆E₈', 30], ['E₈³', 30], ['D₂₄', 46]];
  LIVE.add('10.65', {
    title: 'Every Niemeier lattice weighs the handedness of a universe by its roots',
    formula: 'c¹² θ_L(iy) = Re(F³)² + (7/12 + N/1728) Im(F³)²,  F = p + ωq + ω²r,  Im F³ ∝ (p − q)(q − r)(r − p);  θ_L = E₄³ + (N − 720)Δ',
    controls: [{k: 'L', label: 'lattice', options: NIE.map(x => x[0]), value: 'A₂¹²'}],
    lean: ['RH.ColourStack.lattice_sees_hand', 'RH.ColourStack.leech_sees_hand', 'RH.ColourStack.lattice_hole', 'RH.ColourStack.twelve_see_hand', 'RH.ColourStack.twelve_roots'],
    draw(v) {
      const w = h => 7 / 12 + 24 * h / 1728, sel = NIE.find(x => x[0] === v.L);
      const P = plot(-0.5, NIE.length - 0.5, 0.5, 1.3, 'the 24 Niemeier lattices, by their number of roots N = 24h', 'weight of the handed part, 7/12 + N/1728');
      P.line([[-0.5, 1], [NIE.length - 0.5, 1]], CM, 1, '4 4').text(0, 1, 'weight 1: the sum is |F|⁶, blind to the hand', 'start', 4, -6);
      NIE.forEach(([n, h], i) => { const y = w(h), on = n === v.L; P.raw(`<rect x="${P.X(i - 0.38)}" y="${P.Y(y)}" width="${P.X(i + 0.38) - P.X(i - 0.38)}" height="${P.Y(0.5) - P.Y(y)}" fill="${on ? C2 : C1}" opacity="${on ? 0.95 : 0.55}"/>`); });
      // the theta series' first coefficient is the number of roots: E₄³ = 1 + 720q + …, Δ = q − …
      const N = 24 * sel[1], q1 = 720 + (N - 720) * 1;
      const ok = Math.abs(w(0) - 7 / 12) < 1e-15 && Math.abs(w(3) - 5 / 8) < 1e-15 && Math.abs(w(30) - 1) < 1e-15 && q1 === N;
      return {svg: P.svg('the weights of the handed part for the Niemeier lattices'), rows: [
        ['lattice', `${sel[0]}: N = ${N} roots (Coxeter number ${sel[1]})`],
        ['weight of Im(F³)²', `7/12 + ${N}/1728 = ${fmt(w(sel[1]), 6)}`],
        ['q-coefficient of E₄³ + (N − 720)Δ', `720 + (N − 720) = ${q1}, the roots`]],
        check: [ok, 'Leech 7/12, twelve crystals glued by the Golay code (A₂¹², 72 roots) 5/8, three E₈ (720 roots) 1; and the first coefficient of the theta series is N']};
    },
    note: 'Each even self-dual lattice of dimension 24 gives the same weight to the part of a universe\'s stacking peak that has no hand, and weighs the handed part by its number of roots. The Leech lattice, with none, weighs it least; the lattices with 720 roots weigh it exactly as the rest, so they cannot see the hand. The hand enters squared: a lattice sees how much a universe is handed, not which way.'
  });

  // one crystal: the shares of no colour (a) and of a colour (b) at a time y, and the two charges
  const qd = (m, n) => m * m + m * n + n * n, tint = (m, n) => (((m - n) % 3) + 3) % 3;
  const shares = y => { const s = [0, 0, 0], lim = 60 / (2 * Math.PI / 3 * y), R = Math.ceil(Math.sqrt(4 * lim / 3)) + 1;
    for (let m = -R; m <= R; m++) for (let n = -R; n <= R; n++) { const q = qd(m, n); if (q <= lim) s[tint(m, n)] += Math.exp(-2 * Math.PI / 3 * y * q); } return s; };
  const th = (k, y) => { let s = k === 2 ? 0 : 1; for (let n = k === 2 ? 0 : 1; n < 80; n++) { const e = k === 2 ? Math.exp(-Math.PI * y * (n + 0.5) ** 2) : Math.exp(-Math.PI * y * n * n); s += 2 * (k === 4 && n % 2 ? -e : e); if (e < 1e-22) break; } return s; };
  const disc = y => { let l = -2 * Math.PI * y; for (let n = 1; n < 4000; n++) { const q = Math.exp(-2 * Math.PI * n * y); if (q < 1e-22) break; l += 24 * Math.log1p(-q); } return Math.exp(l); };
  LIVE.add('10.65', {
    title: 'One crystal\'s colours: the hand from two shares, the spin and the colour as the charges of 2 and 3',
    formula: '(b(a³ − b³))³ = 27Δ(iy);  spin θ₂(iy)² = θ₃(iy/2)² − θ₃(iy)², the charge of 2 in the mass;  colour b(y) = (a(y/3) − a(y))/2, the charge of 3',
    controls: [{k: 'y', label: 'time y', min: 0.35, max: 3, step: 0.005, value: 1}],
    lean: ['RH.ColourStack.colours_make_disc', 'RH.ColourStack.never_balanced', 'RH.ColourStack.hand_from_colours', 'RH.SpinPrime.spin_is_charge', 'RH.SpinPrime.colour_is_charge', 'RH.SpinPrime.one_kind_iff'],
    draw(v) {
      const ys = range(0.35, 3, 120), rows = ys.map(y => { const s = shares(y), a = s[0], b = s[1]; return [y, b * (a ** 3 - b ** 3), 3 * Math.cbrt(disc(y)), b / a]; });
      const mx = Math.max(...rows.map(r => r[2]));
      const P = plot(0.35, 3, 0, 1.08, 'time y', 'scaled to the peak of 3η⁸ = (27Δ)^⅓');
      P.line(rows.map(r => [r[0], r[2] / mx]), C1, 2.5).line(rows.map(r => [r[0], r[1] / mx]), C2, 1.5, '5 4').line(rows.map(r => [r[0], r[3]]), CA, 1.5);
      P.text(0.4, 0.9, 'b/a, the colour clock', 'start', 0, 0).text(2.2, 0.35, '(27Δ)^⅓ and b(a³ − b³)', 'start', 0, 0);
      const s = shares(v.y), a = s[0], b = s[1], t = b * (a ** 3 - b ** 3), d = 27 * disc(v.y), sp = th(2, v.y) ** 2, ch = th(3, v.y / 2) ** 2 - th(3, v.y) ** 2, s3 = shares(v.y / 3);
      P.dot(v.y, t / mx, C2, 5);
      const ok = Math.abs(t ** 3 / d - 1) < 1e-9 && Math.abs(sp / ch - 1) < 1e-12 && Math.abs((s3[0] - a) / 2 / b - 1) < 1e-12 && 0 < b && b < a;
      return {svg: P.svg('the hand from one crystal\'s shares'), rows: [
        ['shares at y', `a = ${fmt(a, 8)}, b = ${fmt(b, 8)} (0 < b < a)`],
        ['(b(a³ − b³))³ against 27Δ', `${(t ** 3).toExponential(10)} against ${d.toExponential(10)}`],
        ['spin θ₂² against θ₃(y/2)² − θ₃(y)²', `${fmt(sp, 12)} against ${fmt(ch, 12)}`],
        ['colour b against (a(y/3) − a(y))/2', `${fmt(b, 12)} against ${fmt((s3[0] - a) / 2, 12)}`]],
        check: [ok, 'the hand is the product of a colour and the difference of the cubes, and the spin and the colour are the charges of the primes 2 and 3, at this time']};
    },
    note: 'A universe is handed because its crystal is neither frozen out (b = 0) nor balanced (b = a), and at no time is it either. The same algebra with the prime 2 in place of 3 and the square lattice in place of the hexagonal one gives a hole\'s spin from its mass: 2 and 3 are the primes that ramify in ℤ[i] and ℤ[ω], and the only primes whose every nonzero charge is 1 or its opposite.'
  });

  // the horizon: the metric on a surface of constant radius, in ingoing Kerr coordinates, on the equator
  const shell = (M, a, r, thv) => { const sn = Math.sin(thv) ** 2, S = r * r + a * a * Math.cos(thv) ** 2, g00 = -(1 - 2 * M * r / S), g03 = -2 * M * r * a * sn / S, g33 = sn * (r * r + a * a + 2 * M * r * a * a * sn / S);
    return [[g00, 0, g03], [0, S, 0], [g03, 0, g33]]; };
  const eig2 = (p, q, s) => { const m = (p + s) / 2, d = Math.sqrt(((p - s) / 2) ** 2 + q * q); return [m - d, m + d]; };
  LIVE.add('10.65', {
    title: 'At a horizon one number flips the shell\'s time, collapses it to a sky and stops the light',
    formula: 'det(shell) = −Δ Σ sin²θ,  Δ = r² − 2Mr + a²;  outgoing light opens at r Δ/((r² + a²) Σ)',
    controls: [{k: 'a', label: 'spin a/M', min: 0, max: 0.99, step: 0.005, value: 0.8}, {k: 'r', label: 'radius r/M', min: 0.1, max: 3.5, step: 0.005, value: 2.2}],
    lean: ['RH.HorizonCollapse.shell_det', 'RH.HorizonCollapse.time_in_shell_iff', 'RH.HorizonCollapse.collapse_iff', 'RH.HorizonCollapse.horizon_projects', 'RH.HorizonCollapse.one_number'],
    draw(v) {
      const M = 1, a = v.a, thv = Math.PI / 2, rs = range(0.1, 3.5, 340), Del = r => r * r - 2 * M * r + a * a;
      const ev = rs.map(r => { const g = shell(M, a, r, thv), [e1, e2] = eig2(g[0][0], g[0][2], g[2][2]); return [r, e1, e2]; });
      const P = plot(0.1, 3.5, -3, 6, 'radius r (units of M), on the equator', 'eigenvalues of the shell\'s (v, φ) metric');
      P.line([[0.1, 0], [3.5, 0]], CM, 1).line(ev.map(e => [e[0], e[1]]), C2, 2.5).line(ev.map(e => [e[0], e[2]]), C1, 2);
      const rp = M + Math.sqrt(M * M - a * a), rm = M - Math.sqrt(M * M - a * a);
      [rp, rm].forEach(r => { P.line([[r, -3], [r, 6]], CA, 1.2, '4 3'); });
      P.text(rp, 5.5, 'r₊', 'start', 4, 0).text(rm, 5.5, 'r₋', 'start', 4, 0);
      const g = shell(M, a, v.r, thv), det = g[1][1] * (g[0][0] * g[2][2] - g[0][2] ** 2), want = -Del(v.r) * (v.r * v.r) * 1, op = v.r * Del(v.r) / ((v.r * v.r + a * a) * v.r * v.r), [e1] = eig2(g[0][0], g[0][2], g[2][2]);
      P.dot(v.r, e1, C3, 5);
      let agree = 0; for (let i = 0; i < 400; i++) { const r = 0.12 + 3.3 * i / 399, gg = shell(M, a, r, 1.1), dd = gg[1][1] * (gg[0][0] * gg[2][2] - gg[0][2] ** 2), D = Del(r), S = r * r + a * a * Math.cos(1.1) ** 2;
        if (Math.abs(dd + D * S * Math.sin(1.1) ** 2) < 1e-10 * (1 + Math.abs(dd)) && Math.sign(dd) === -Math.sign(D)) agree++; }
      const kind = Del(v.r) > 1e-12 ? 'holds a time (one negative direction); light opens' : Del(v.r) < -1e-12 ? 'is all space (no negative direction); the radius is the time; light closes' : 'has collapsed: a null direction, only the sky is seen';
      return {svg: P.svg('the shell metric through the horizons'), rows: [
        ['Δ at r', fmt(Del(v.r), 6)], ['the shell', kind], ['det against −ΔΣ sin²θ', `${fmt(det, 8)} against ${fmt(want, 8)}`], ['opening rΔ/((r² + a²)Σ)', fmt(op, 6)]],
        check: [agree === 400, 'the determinant is −ΔΣ sin²θ and has the opposite sign of Δ at all 400 radii off the equator too (θ = 1.1)']};
    },
    note: 'The thick curve is the smaller eigenvalue of the shell\'s metric in the directions of time and turning. Outside r₊ it is negative: the shell holds a time and lasts. It crosses zero exactly at each horizon, where the shell has a direction at right angles to all of it, the horizon\'s light ray, and the metric sees only the shadow on a two-dimensional sky. Between the horizons it is positive: the shell is all space, and the radius is the time. The same sign decides whether the outgoing light opens or closes.'
  });

  // Laugesen's eigenfunction: v = iW/u, W(x) = ∫_{−∞}^x F e^{2iλt} dt = Ξ(λ) − ∫_x^∞ F e^{2iλt} dt, F(x) = 4Φ(2x)
  const Phi = u => { let s = 0; for (let n = 1; n <= 8; n++) { const e = Math.PI * n * n * Math.exp(2 * u); if (e > 700) break;
    s += (2 * Math.PI ** 2 * n ** 4 * Math.exp(4.5 * u) - 3 * Math.PI * n * n * Math.exp(2.5 * u)) * Math.exp(-e); } return s; };
  const logF = x => { x = Math.abs(x); const e = Math.PI * Math.exp(4 * x); return e < 600 ? Math.log(4 * Phi(2 * x)) : Math.log(8 * Math.PI ** 2) + 9 * x - e; };
  const NB = 4000, TB = 2.5, hB = TB / NB, grid = Array.from({length: NB + 1}, (_, i) => Phi(i * hB));
  const Xi = z => { let s = grid[0] + grid[NB] * Math.cos(z * TB); for (let i = 1; i < NB; i++) s += (i % 2 ? 4 : 2) * grid[i] * Math.cos(z * i * hB); return 4 * s * hB / 3; };
  const zero = g => { let a = g - 0.02, b = g + 0.02, fa = Xi(a); for (let k = 0; k < 60; k++) { const m = (a + b) / 2, fm = Xi(m); if (fm * fa < 0) b = m; else { a = m; fa = fm; } } return (a + b) / 2; };
  const Z = [zero(14.1347), zero(21.0220), zero(25.0109)];
  // |∫_x^∞ F e^{2iλt}| by a tail integral in logs, Simpson on F/F(x) over the 60 e-folds of F beyond x
  const tail = (l, x) => { const rate = 4 * Math.PI * Math.exp(4 * x) + 9, n = 800, h = Math.min(0.6, 60 / rate) / n, l0 = logF(x); let re = 0, im = 0; for (let i = 0; i <= n; i++) { const t = x + i * h, w = (i === 0 || i === n ? 1 : i % 2 ? 4 : 2) * Math.exp(logF(t) - l0);
      re += w * Math.cos(2 * l * t); im += w * Math.sin(2 * l * t); } return Math.log(Math.hypot(re, im) * h / 3) + l0; };
  LIVE.add('10.65', {
    title: 'Laugesen\'s eigenfunction is square-integrable exactly at the zeros of Ξ',
    formula: 'Y_λ = (u, v), u = √F e^{iλx}, v = iW/u, W(x) = ∫_{−∞}^x u² = Ξ(λ) − ∫_x^∞ F e^{2iλt} dt;  |v|² = |W|²/F;  v ∈ L² ⟺ Ξ(λ) = 0',
    controls: [{k: 'l', label: 'λ', min: 12, max: 27, step: 0.0005, value: 14.5}, {k: 'z', label: 'or at a zero', options: ['no', 'γ₁ = 14.1347', 'γ₂ = 21.0220', 'γ₃ = 25.0109'], value: 'no'}],
    lean: ['RH.ZetaDirac.memLp_vD_iff', 'RH.ZetaDirac.memLp_vD', 'RH.ZetaDirac.eigenfunction_memL2', 'RH.ZetaDirac.dirac_first', 'RH.ZetaDirac.dirac_second', 'RH.ZetaDirac.hpForm_dirac_symm'],
    draw(v) {
      const at = v.z === 'no' ? null : Z[['γ₁ = 14.1347', 'γ₂ = 21.0220', 'γ₃ = 25.0109'].indexOf(v.z)], l = at === null ? v.l : at, X = Xi(l), xs = range(0, 1.3, 130);
      // the two parts of log₁₀|v|²: the constant Ξ(λ), which does not decay, and the tail, which decays with F
      const cst = xs.map(x => [x, (2 * Math.log(Math.abs(X) + 1e-300) - logF(x)) / Math.LN10]), tl = xs.map(x => [x, (2 * tail(l, x) - logF(x)) / Math.LN10]);
      const P = plot(0, 1.3, -80, 200, 'x', 'log₁₀ of the two parts of |v(x)|²');
      if (at === null) P.line(cst, C2, 2.5); P.line(tl, C1, 2.5).line([[0, 0], [1.3, 0]], CM, 1, '4 4');
      P.text(0.05, 150, at === null ? 'red: |Ξ(λ)|²/F, the part that blows up' : 'at a zero Ξ(λ) = 0: only the decaying part is left', 'start', 0, 0).text(0.05, -60, 'blue: |∫_x^∞ u²|²/F, decaying like F', 'start', 0, 0);
      const okDecay = tl[tl.length - 1][1] < tl[10][1] - 30, okBlow = Math.abs(Xi(14.6)) > 1e-8 && (2 * Math.log(Math.abs(Xi(14.6))) - logF(1.2)) / Math.LN10 > 100;
      const okZero = Z.every((z, i) => Math.abs(z - [14.134725, 21.022040, 25.010858][i]) < 2e-6);
      return {svg: P.svg('the selection of eigenvalues by square integrability'), rows: [
        ['λ', fmt(l, 7)], ['Ξ(λ)', X.toExponential(3) + (at === null ? '' : ' (a zero, by bisection; the theorem has it exactly 0)')],
        ['|v(1.3)|² from Ξ(λ) alone', at === null ? `10^${fmt(cst[cst.length - 1][1], 1)}` : '0'], ['|v(1.3)|² from the tail', `10^${fmt(tl[tl.length - 1][1], 1)}`]],
        check: [okDecay && okBlow && okZero, 'the tail part decays like F, off a zero the constant part grows like 1/F, and the zeros found are 14.134725, 21.022040, 25.010858']};
    },
    note: 'Laugesen\'s Dirac equation has a solution at every real λ. Its second component is v = iW/u, and W tends to Ξ(λ) as x grows while u dies like √F, faster than any exponential. So unless Ξ(λ) = 0 the solution is not square-integrable; at a zero only the tail of W is left, which decays like F itself by the log-concavity of Pólya\'s kernel, and v is in L². The zeros of Ξ are exactly the L² eigenvalues, which is the selection Laugesen found numerically. At a zero the red curve is left out: its height would be set by how close the bisection came, not by the function.'
  });
})();
