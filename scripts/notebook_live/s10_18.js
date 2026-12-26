(() => {
  // ---- the SU(2) lattice torus and its continuum limit (RH.MigdalJoin, RH.YangMillsTheta) ----
  const LF = [0]; for (let i = 1; i <= 1200; i++) LF.push(LF[i - 1] + Math.log(i));      // log i!
  function logI(n, x) {                              // log I_n(x) from Σ_m (x/2)^{2m+n}/(m!(m+n)!), summed in logs
    const lx = Math.log(x / 2), ts = [];
    let best = -Infinity;
    for (let m = 0; m < 1200 - n; m++) { const t = (2 * m + n) * lx - LF[m] - LF[m + n]; ts.push(t); if (t > best) best = t; if (t < best - 50 && m > x) break; }
    let s = 0; for (const t of ts) s += Math.exp(t - best);
    return best + Math.log(s);
  }
  const weight = (k, x) => Math.exp(logI(k + 1, x) - logI(1, x));            // W_k(x) = I_{k+1}(x)/I₁(x)
  const ymTorus = t => { let s = 0; for (let k = 0; k < 400; k++) { const e = Math.exp(-k * (k + 2) * t); s += e; if (e < 1e-18) break; } return s; };

  LIVE.add('10.18', {
    title: 'The SU(2) lattice torus at coupling β tends to the continuum torus Σ_k e^{−k(k+2)t}, t = A/(2β)',
    formula: 'Z/Z_β^A = Σ_k W_k(β)^A, W_k(x) = I_{k+1}(x)/I₁(x) (Migdal);  x(1 − W_k(x)) → k(k + 2)/2;  ' +
      'as β → ∞ with A/(2β) → t: Z/Z_β^A → Σ_{k≥0} e^{−k(k+2)t}',
    controls: [{k: 'b', label: 'lattice coupling β', min: 2, max: 60, step: 1, value: 8}],
    lean: ['RH.MigdalJoin.migdal_torus', 'RH.YangMillsTheta.weight', 'RH.YangMillsTheta.weight_eq', 'RH.YangMillsTheta.weight_rec',
      'RH.YangMillsTheta.weight_le_pow', 'RH.YangMillsTheta.gap_le_two', 'RH.YangMillsTheta.le_gap', 'RH.YangMillsTheta.tendsto_weight',
      'RH.YangMillsTheta.tendsto_torus', 'RH.YangMillsTheta.ymTorus'],
    draw(v) {
      const x = v.b, KM = 160, W = []; for (let k = 0; k <= KM; k++) W.push(weight(k, x));
      const latt = A => { let s = 0; for (let k = 0; k <= KM; k++) { const e = W[k] ** A; s += e; if (e < 1e-18 && k > 2) break; } return s; };
      const P = plot(0, 1, 0.8, 7, 'area t', 'partition function');
      P.line(range(0.02, 1, 400).map(t => [t, ymTorus(t)]), C1, 2.4);
      let dev = 0, nA = 0;
      for (let A = 1; A <= 2 * x; A++) { const t = A / (2 * x), z = latt(A); P.dot(t, z, CA, 3.5); if (t >= 0.1) { dev = Math.max(dev, Math.abs(z - ymTorus(t))); nA++; } }
      // Lean's statements about the weights, at this coupling
      let recErr = 0, powOK = true;
      for (let k = 0; k <= 10; k++) {
        recErr = Math.max(recErr, Math.abs(x * (W[k] - W[k + 2]) - 2 * (k + 2) * W[k + 1]) / (2 * (k + 2) * W[k + 1]));
        if (W[k] > W[1] ** k * (1 + 1e-12)) powOK = false;
      }
      const m = W[1], g = x * (1 - m), gapOK = 3 * m / (1 + m) <= g + 1e-12 && g <= 2 + 1e-12;
      return {svg: P.svg('Lattice torus against the continuum torus'), rows: [
        ['W₁(β), the spin-½ weight', fmt(m, 8)], ['β(1 − W₁(β)) (→ 3/2)', fmt(g, 6)],
        ['β(1 − W_k(β)) for k = 2, 3, 4 (→ 4, 7.5, 12)', [2, 3, 4].map(k => fmt(x * (1 - W[k]), 4)).join(', ')],
        ['lattice at A = β (t = ½), continuum', fmt(latt(x), 6) + ', ' + fmt(ymTorus(0.5), 6)],
        ['largest |lattice − continuum| for t ≥ 0.1', fmt(dev, 5) + ' over ' + nA + ' areas']],
        check: [recErr < 1e-10 && powOK && gapOK, `x(W_k − W_{k+2}) = 2(k + 2)W_{k+1} for k ≤ 10 (relative error ${recErr.toExponential(1)}), ` +
          `W_k ≤ W₁^k for k ≤ 10, and 3W₁/(1 + W₁) = ${fmt(3 * m / (1 + m), 5)} ≤ β(1 − W₁) = ${fmt(g, 5)} ≤ 2, with W_k from the Bessel series`]};
    },
    note: 'The dots are the SU(2) lattice torus with A plaquettes at coupling β, written by Migdal’s expansion as Σ_k W_k(β)^A ' +
      '(<code>migdal_torus</code>, with ym_gap’s torus), placed at the area t = A/(2β); the curve is the continuum torus Σ_k e^{−k(k+2)t}. ' +
      'Move β up and the dots fall onto the curve: Lean proves that limit (<code>tendsto_torus</code>), from the weak-coupling rate ' +
      'x(1 − W_k(x)) → k(k + 2)/2, the quadratic Casimir (<code>tendsto_weight</code>). The browser computes W_k as I_{k+1}(β)/I₁(β) from the ' +
      'power series and tests the recursion, the bound W_k ≤ W₁^k and 3W₁/(1 + W₁) ≤ β(1 − W₁) ≤ 2 at this β; the limit itself is only watched.'
  });

  // ---- the area transform of the continuum torus is Γ(s)ζ(2s) (RH.YangMillsTheta.mellin_ymTorus) ----
  const LG = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
    12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const gamma = z => { if (z < 0.5) return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z)); z -= 1; let x = LG[0]; for (let i = 1; i < 9; i++) x += LG[i] / (z + i);
    const t = z + 7.5; return Math.sqrt(2 * Math.PI) * t ** (z + 0.5) * Math.exp(-t) * x; };
  const B2K = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6];
  function zeta(s) {                                 // Euler–Maclaurin, s > 1
    const N = 12; let z = 0; for (let n = 1; n < N; n++) z += n ** -s;
    z += N ** (1 - s) / (s - 1) + N ** -s / 2;
    let fac = 1, rise = s, pw = N ** (-s - 1);
    for (let k = 1; k <= 7; k++) { fac *= (2 * k - 1) * (2 * k); z += B2K[k - 1] / fac * rise * pw; rise *= (s + 2 * k - 1) * (s + 2 * k); pw /= N * N; }
    return z;
  }
  const heat = t => { let s = 0; for (let n = 1; n < 200; n++) { const e = Math.exp(-n * n * t); s += e; if (e < 1e-20) break; } return s; };
  const heatTw = t => { let s = 0; for (let n = 1; n < 200; n++) { const e = Math.exp(-n * n * t); s += (n % 2 ? 1 : -1) * e; if (e < 1e-20) break; } return s; };
  // small areas through the duality t ↦ π²/t: heat(t) = ½(√(π/t) − 1) + √(π/t) Σ_{n≥1} e^{−π²n²/t};  twisted: ½ − √(π/t) Σ_{n≥0} e^{−π²(n+½)²/t}
  const remH = t => { let s = 0; for (let n = 1; n < 50; n++) { const e = Math.exp(-(Math.PI ** 2) * n * n / t); s += e; if (e < 1e-300) break; } return Math.sqrt(Math.PI / t) * s; };
  const remT = t => { let s = 0; for (let n = 0; n < 50; n++) { const e = Math.exp(-(Math.PI ** 2) * (n + 0.5) ** 2 / t); s += e; if (e < 1e-300) break; } return -Math.sqrt(Math.PI / t) * s; };
  function mellin(s, tw) {
    const f = u => { const t = Math.exp(u); return Math.exp(s * u) * (tw ? heatTw(t) : heat(t)); };
    const g = u => { const t = Math.exp(u); return Math.exp(s * u) * (tw ? remT(t) : remH(t)); };
    const near = tw ? 1 / (2 * s) : 0.5 * (Math.sqrt(Math.PI) / (s - 0.5) - 1 / s);    // ∫₀¹ t^{s−1}(the terms in front) dt
    return simpson(f, 0, Math.log(60), 3000) + near + simpson(g, -12, 0, 3000);
  }

  LIVE.add('10.18', {
    title: 'The area transform of the continuum Yang–Mills torus is Γ(s)ζ(2s); with ’t Hooft flux, (1 − 2^{1−2s})Γ(s)ζ(2s)',
    formula: 'H(t) = e^{−t}Σ_{k≥0} e^{−k(k+2)t} = Σ_{n≥1} e^{−n²t},  ∫₀^∞ t^{s−1} H(t) dt = Γ(s)ζ(2s) for Re s > ½;  ' +
      'H̃(t) = Σ_{n≥1} (−1)^{n−1} e^{−n²t}: ∫₀^∞ t^{s−1} H̃(t) dt = (1 − 2^{1−2s})Γ(s)ζ(2s)',
    controls: [{k: 's', label: 's (real)', min: 0.55, max: 3, step: 0.01, value: 1}],
    lean: ['RH.YangMillsTheta.heatTrace', 'RH.YangMillsTheta.heatTraceTwisted', 'RH.YangMillsTheta.mellin_ymTorus',
      'RH.YangMillsTheta.mellin_ymTorusTwisted', 'RH.YangMillsTheta.area_duality', 'RH.YangMillsTheta.riemannHypothesis_iff_ymTorus'],
    draw(v) {
      const s = v.s, m0 = mellin(s, false), m1 = mellin(s, true), r0 = gamma(s) * zeta(2 * s), r1 = (1 - 2 ** (1 - 2 * s)) * r0;
      const e0 = Math.abs(m0 - r0) / r0, e1 = Math.abs(m1 - r1) / r1;
      const P = plot(0.5, 3, 0, 8, 's', 'area transform'), ss = range(0.505, 3, 500);
      P.line(ss.map(x => [x, gamma(x) * zeta(2 * x)]), C1, 2.2).line(ss.map(x => [x, (1 - 2 ** (1 - 2 * x)) * gamma(x) * zeta(2 * x)]), C2, 2.2);
      P.line([[0.5, 0], [0.5, 8]], CM, 1, '4 4').text(0.5, 7.6, 'pole at s = ½', 'start', 6, 0);
      P.dot(s, m0, CA, 5.5).dot(s, m1, CA, 5.5).text(2.2, gamma(2.2) * zeta(4.4), 'Γ(s)ζ(2s)', 'start', 4, -8).text(2.2, (1 - 2 ** -3.4) * gamma(2.2) * zeta(4.4), 'with flux', 'start', 4, 14);
      return {svg: P.svg('Area transform of the torus'), rows: [
        ['∫ t^{s−1} H(t) dt (quadrature)', m0.toFixed(12)], ['Γ(s)ζ(2s)', r0.toFixed(12)],
        ['∫ t^{s−1} H̃(t) dt (quadrature)', m1.toFixed(12)], ['(1 − 2^{1−2s})Γ(s)ζ(2s)', r1.toFixed(12)]],
        check: [e0 < 1e-9 && e1 < 1e-9, `Mellin transform by quadrature against Γ(s)ζ(2s) (Lanczos, Euler–Maclaurin): relative errors ${e0.toExponential(1)} untwisted, ${e1.toExponential(1)} twisted`]};
    },
    note: 'The curve is Γ(s)ζ(2s) and the second curve the same times 1 − 2^{1−2s}; the dots are the Mellin transforms in the area of the ' +
      'continuum SU(2) torus H(t) = Σ e^{−n²t} and of its ’t Hooft-twisted sector, integrated numerically here (for t < 1 through the ' +
      'duality t ↦ π²/t, Lean’s <code>area_duality</code>). Lean proves both identities for Re s > ½ (<code>mellin_ymTorus</code>, ' +
      '<code>mellin_ymTorusTwisted</code>) and, from them, that RH is the statement that the renormalised transform vanishes in the strip only ' +
      'on Re s = ¼ (<code>riemannHypothesis_iff_ymTorus</code>). The browser tests the identity on the real axis only.'
  });
})();
