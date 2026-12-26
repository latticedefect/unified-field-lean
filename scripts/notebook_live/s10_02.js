(() => {
  // 3×3 complex matrices as {re: [9], im: [9]}
  const Z = () => ({re: new Float64Array(9), im: new Float64Array(9)});
  const I3 = () => { const m = Z(); m.re[0] = m.re[4] = m.re[8] = 1; return m; };
  const mul = (A, B) => { const C = Z();
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) { let r = 0, s = 0;
      for (let k = 0; k < 3; k++) { const a = A.re[3 * i + k], b = A.im[3 * i + k], c = B.re[3 * k + j], d = B.im[3 * k + j]; r += a * c - b * d; s += a * d + b * c; }
      C.re[3 * i + j] = r; C.im[3 * i + j] = s; }
    return C; };
  const lin = (a, A, b, B) => { const C = Z(); for (let k = 0; k < 9; k++) { C.re[k] = a * A.re[k] + b * B.re[k]; C.im[k] = a * A.im[k] + b * B.im[k]; } return C; };
  const cscale = (c, A) => { const C = Z(); for (let k = 0; k < 9; k++) { C.re[k] = c[0] * A.re[k] - c[1] * A.im[k]; C.im[k] = c[0] * A.im[k] + c[1] * A.re[k]; } return C; };
  const tr = A => [A.re[0] + A.re[4] + A.re[8], A.im[0] + A.im[4] + A.im[8]];
  const cis = t => [Math.cos(t), Math.sin(t)];
  const PI = Math.PI;
  // RH.WallFlux.proj: the projector onto the line of (cos φ, e^{2πiu/3} sin φ, 0)
  function proj(phi, u) {
    const P = Z(), c = Math.cos(phi), s = Math.sin(phi), th = 2 * PI * u / 3;
    P.re[0] = c * c; P.re[4] = s * s;
    P.re[1] = c * s * Math.cos(-th); P.im[1] = c * s * Math.sin(-th);
    P.re[3] = c * s * Math.cos(th); P.im[3] = c * s * Math.sin(th);
    return P;
  }
  // RH.WallFlux.transport: U = e^{2πiσ/3}(1 − Π + e^{−2πiσ}Π), and its inverse e^{−2πiσ/3}(1 − Π + e^{2πiσ}Π)
  const lineOp = (P, w) => { const A = lin(1, I3(), -1, P), B = cscale(w, P); return lin(1, A, 1, B); };
  const U = (f, u, v, s) => cscale(cis(2 * PI * s / 3), lineOp(proj(f(v), u), cis(-2 * PI * s)));
  const Uinv = (f, u, v, s) => cscale(cis(-2 * PI * s / 3), lineOp(proj(f(v), u), cis(2 * PI * s)));
  const H = 1e-5;
  const dU = (f, u, v, s, which) => {
    const a = which === 0 ? U(f, u + H, v, s) : which === 1 ? U(f, u, v + H, s) : U(f, u, v, s + H);
    const b = which === 0 ? U(f, u - H, v, s) : which === 1 ? U(f, u, v - H, s) : U(f, u, v, s - H);
    return lin(1 / (2 * H), a, -1 / (2 * H), b);
  };
  // Tr(L_σ [L_u, L_v]) with L_x = U⁻¹ ∂_x U, the derivatives by central differences of U itself
  function density(f, u, v, s) {
    const Ui = Uinv(f, u, v, s), Lu = mul(Ui, dU(f, u, v, s, 0)), Lv = mul(Ui, dU(f, u, v, s, 1)), Ls = mul(Ui, dU(f, u, v, s, 2));
    return tr(mul(Ls, lin(1, mul(Lu, Lv), -1, mul(Lv, Lu))));
  }
  // the record's E8 root ½(1,1,−1,1,1,1,1,−1) in doubled coordinates, and RH.WallFlux.a2Part
  const glueRoot = [1, 1, -1, 1, 1, 1, 1, -1];
  const triple = y => y[0] + y[1] + y[2];
  const a2Part = y => [y[0] / 2 - triple(y) / 6, y[1] / 2 - triple(y) / 6, y[2] / 2 - triple(y) / 6];
  const isInt = x => Math.abs(x - Math.round(x)) < 1e-9;

  LIVE.add('10.2', {
    title: 'The period of the wall is −1/3 for every profile, the norm of an E8 root\'s A₂ part less 1',
    formula: 'U(u, v, σ) = e^{2πiσ/3}(1 − Π + e^{−2πiσ}Π), Π the projector on (cos f(v), e^{2πiu/3} sin f(v), 0), f(v) = (π/2)(v + c·sin(2πkv)/(2πk));  ' +
      'W = −(1/8π²) ∫₀¹∫₀¹∫₀¹ Tr(L_σ[L_u, L_v]) du dv dσ with L_x = U⁻¹∂ₓU;  |a₂(glue root)|² = 2/3;  residual flux 4 − (−4)(20/3 + 8m)/(−8)',
    controls: [{k: 'c', label: 'wiggle c', min: -1.5, max: 1.5, step: 0.05, value: 0.6},
      {k: 'k', label: 'wiggle frequency k', min: 1, max: 4, step: 1, value: 2},
      {k: 'm', label: 'flux branch m', min: -3, max: 3, step: 1, value: 0}],
    lean: ['RH.WallFlux.transport', 'RH.WallFlux.proj', 'RH.WallFlux.logSigma', 'RH.WallFlux.wall_period', 'RH.WallFlux.a2Part',
      'RH.WallFlux.wall_period_eq_glue', 'RH.WallFlux.flux_iff', 'RH.WallFlux.residual', 'RH.WallFlux.residual_flux_min'],
    draw(v) {
      const c = v.c, k = v.k, f = x => (PI / 2) * (x + c * Math.sin(2 * PI * k * x) / (2 * PI * k));
      const NS = 4, NU = 2, NV = 200;                  // midpoint in σ and u, Simpson in v
      const g = [], gi = [];
      for (let j = 0; j <= NV; j++) {
        const vv = j / NV; let re = 0, im = 0;
        for (let a = 0; a < NS; a++) for (let b = 0; b < NU; b++) {
          const d = density(f, (b + 0.5) / NU, vv, (a + 0.5) / NS); re += d[0]; im += d[1];
        }
        g.push(re / (NS * NU)); gi.push(im / (NS * NU));
      }
      const hv = 1 / NV, run = [0];
      let tot = 0, toti = 0;
      for (let j = 0; j < NV; j += 2) {
        tot += hv / 3 * (g[j] + 4 * g[j + 1] + g[j + 2]); toti += hv / 3 * (gi[j] + 4 * gi[j + 1] + gi[j + 2]);
        run.push(tot, tot);
      }
      const W = -tot / (8 * PI * PI), Wi = -toti / (8 * PI * PI);
      const a2 = a2Part(glueRoot), n2 = a2.reduce((s, x) => s + x * x, 0);
      const p3 = 20 / 3 + 8 * v.m, res = 4 - (-4) * p3 / (-8);
      const okW = Math.abs(W - (n2 - 1)) < 1e-5 && Math.abs(W + 1 / 3) < 1e-5 && Math.abs(Wi) < 1e-6;
      const okFlux = isInt((-8 + p3) / 4 + 1 / 3) && isInt((-8 + p3) / 8 + 1 / 6);
      const okRes = Math.abs(res - (2 / 3 - 4 * v.m)) < 1e-12 && Math.abs(res) >= n2 - 1e-12 && ((Math.abs(Math.abs(res) - n2) < 1e-12) === (v.m === 0));
      const P = plot(0, 1, -1.2, 2.6, 'v (the turning of the line from e₀ to e₁)', 'f(v), the density ∫∫Tr dσ du / (32π²/3), and the running W(v)');
      const xs = range(0, 1, NV);
      P.line([[0, 0], [1, 0]], CM, 1).line([[0, -1 / 3], [1, -1 / 3]], CM, 1, '4 4').line([[0, PI / 2], [1, PI / 2]], CM, 1, '4 4');
      P.line(xs.map(x => [x, f(x)]), C1, 2);
      P.line(xs.map((x, j) => [x, g[j] / (32 * PI * PI / 3)]), C3, 2);
      P.line(xs.map((x, j) => [x, -run[j] / (8 * PI * PI)]), C2, 2.5);
      P.text(1, -1 / 3, '−1/3', 'end', -4, -6).text(1, PI / 2, 'π/2', 'end', -4, -6);
      return {svg: P.svg('Chern–Simons period of the wall'), rows: [
        ['W = −(1/8π²)∫Tr(L_σ[L_u,L_v])', fmt(W, 7) + (Math.abs(Wi) > 5e-13 ? ' + ' + fmt(Wi, 7) + 'i' : '')],
        ['a₂(glue root)', '(' + a2.map(x => fmt(x, 4)).join(', ') + ')'], ['|a₂|², |a₂|² − 1', fmt(n2, 6) + ', ' + fmt(n2 - 1, 6)],
        ['flux p₃′ = 20/3 + 8m', fmt(p3, 4)], ['residual flux p − p′p₃′/c₀', fmt(res, 4)]],
        check: [okW && okFlux && okRes, `wall_period: the triple integral, from finite differences of U on a ${NS}×${NU}×${NV + 1} grid, gives W = ${fmt(W, 7)} = |a₂|² − 1 = −1/3 for this profile (c = ${c}, k = ${k}); ` +
          `flux_iff: (p₃′ − 8)/4 ≡ −1/3 and (p₃′ − 8)/8 ≡ −1/6 mod 1; residual_flux_min: |${fmt(res, 4)}| ≥ 2/3, with equality only at m = 0`]};
    },
    note: 'Blue: the profile f of the turning line, from 0 to π/2. Yellow: the Chern–Simons density integrated over σ and u, which ' +
      'changes with the profile. Red: the running integral W(v), which ends at −1/3 whatever the wiggle. Everything is computed in the ' +
      'browser from the transport matrix U of the file, with its log-derivatives taken numerically. Lean proves the value −1/3 for every ' +
      'C¹ profile from 0 to π/2 (RH.WallFlux.wall_period), equates it to the norm 2/3 of the A₂ part of the E8 root ½(1,1,−1,1,1,1,1,−1) ' +
      'less 1 (wall_period_eq_glue), and proves the allowed fluxes and the least residual flux 2/3 at m = 0.'
  });
})();
