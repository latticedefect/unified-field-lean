(() => {
  LIVE.add('10.3', {
    title: 'The vacuum energy at the well has the sign of the hole: de Sitter is B² < 4AC',
    formula: 'V(x) = xⁿ(A − Bx + Cx²) at A = C = 1, B = 2√(AC)·b;  wells: the zeros of nA − (n+1)Bx + (n+2)Cx² that are local minima of V;  ' +
      'hole: Δ(r) = r² − 2(B/4)r + AC/4;  s(1 − s) = AC/B²',
    controls: [{k: 'n', label: 'power n (6 is the paper\'s ρ⁻¹⁸)', options: [1, 2, 3, 4, 6, 8, 10], value: 6},
      {k: 'b', label: 'B/(2√(AC))', min: 0.95, max: 1.05, step: 0.0005, value: 0.995}],
    lean: ['RH.DeSitterWell.pot', 'RH.DeSitterWell.slope', 'RH.DeSitterWell.exists_well_iff', 'RH.DeSitterWell.vacuum_regime',
      'RH.DeSitterWell.exists_deSitter_iff', 'RH.HeckeHoles.kerrDelta', 'RH.HartnollTurokVacuum.vacuum_selberg'],
    draw(v) {
      const n = +v.n, A = 1, C = 1, B = 2 * Math.sqrt(A * C) * v.b;
      const V = x => x ** n * (A - B * x + C * x * x), dV = x => x ** (n - 1) * (n * A - (n + 1) * B * x + (n + 2) * C * x * x);
      // find interior local minima of V on a grid, then polish with Newton on the slope
      const X = 1.6, N = 6000, mins = [];
      let prev = V(X / N), cur = V(2 * X / N);
      for (let i = 2; i < N; i++) {
        const nxt = V((i + 1) * X / N);
        if (cur < prev && cur < nxt) {
          let x = i * X / N;
          for (let it = 0; it < 60; it++) { const h = 1e-7, d = dV(x), d2 = (dV(x + h) - dV(x - h)) / (2 * h); if (d2 === 0) break; x -= d / d2; }
          mins.push(x);
        }
        prev = cur; cur = nxt;
      }
      const hasWell = mins.length > 0, crit = B > 0 && 4 * (n * (n + 2)) * (A * C) < ((n + 1) * B) ** 2;
      const M = B / 4, a = Math.sqrt(A * C) / 2, disc = M * M - a * a;
      const regime = Math.abs(disc) < 1e-13 ? 'extremal' : disc < 0 ? 'no real horizon' : 'two horizons';
      let okSign = true, E = NaN, xw = NaN;
      if (hasWell) {
        xw = mins[mins.length - 1]; E = V(xw);
        const sE = Math.abs(E) < 1e-12 ? 0 : Math.sign(E), sH = regime === 'extremal' ? 0 : regime === 'no real horizon' ? 1 : -1;
        okSign = sE === sH;
      }
      const ok = (hasWell === crit) && okSign;
      // the picture
      // the window of the picture: around the two stationary points when there are two, else a fixed window
      const dq = ((n + 1) * B) ** 2 - 4 * n * (n + 2) * A * C;
      let x0 = 0.5, x1 = 1.3, lo, hi;
      if (dq > 0) {
        const xm = ((n + 1) * B - Math.sqrt(dq)) / (2 * (n + 2) * C), xp = ((n + 1) * B + Math.sqrt(dq)) / (2 * (n + 2) * C), w = xp - xm;
        x0 = Math.max(0.02, xm - 0.8 * w - 0.03); x1 = xp + 1.0 * w + 0.03;
        lo = Math.min(V(xp), 0); hi = Math.max(V(xm), 0);
        const pad = Math.max(hi - lo, 1e-9) * 0.7; lo -= pad; hi += pad;
      } else {
        const ys = range(x0, x1, 100).map(V); lo = Math.min(...ys, 0); hi = Math.max(...ys, 0); const pad = (hi - lo) * 0.15; lo -= pad; hi += pad;
      }
      const xs = range(x0, x1, 600), vs = xs.map(V);
      const P = plot(x0, x1, lo, hi, 'x = ρ⁻³', 'V(x) = xⁿ(A − Bx + Cx²)');
      P.line([[x0, 0], [x1, 0]], CM, 1).line(xs.map((x, i) => [x, vs[i]]), C1, 2.5);
      if (hasWell) P.dot(xw, E, E > 1e-12 ? CA : E < -1e-12 ? C2 : C3, 6).text(xw, E, E > 1e-12 ? 'de Sitter' : E < -1e-12 ? 'anti-de Sitter' : 'zero energy', 'middle', 0, -12);
      const r = A * C / (B * B), win = [0.25, 0.25 + 1 / (4 * n * (n + 2))];
      const s = r <= 0.25 ? ['½ ± ' + fmt(Math.sqrt(0.25 - r), 5), 'real'] : ['½ ± ' + fmt(Math.sqrt(r - 0.25), 5) + 'i', 'on the line'];
      return {svg: P.svg('volume potential well'), rows: [
        ['B (A = C = 1)', fmt(B, 5)], ['a well (computed)', hasWell ? 'at x = ' + fmt(xw, 6) : 'none'],
        ['B > 0 and 4n(n+2)AC &lt; ((n+1)B)²', String(crit)], ['energy V at the well', hasWell ? fmt(E, 9) : '—'],
        ['hole of (B, AC): Δ(r) = r² − 2(B/4)r + AC/4', regime], ['AC/B², window (¼, ¼ + 1/(4n(n+2)))', fmt(r, 6) + ', (0.25, ' + fmt(win[1], 6) + ')'],
        ['s with s(1 − s) = AC/B²', s[0] + ' (' + s[1] + ')']],
        check: [ok, `exists_well_iff: a local minimum was ${hasWell ? 'found' : 'not found'} on x > 0 and the criterion is ${crit}; ` +
          (hasWell ? `vacuum_regime: V at the well is ${E > 1e-12 ? 'positive' : E < -1e-12 ? 'negative' : 'zero'} and the hole has ${regime}` : 'no well, so no energy to compare')]};
    },
    note: 'The potential of the volume modulus, x⁶(A − Bx + Cx²) at x = ρ⁻³ for the paper, here with any power n. Move B through the ' +
      'value 2√(AC): above it the well sits below zero (anti-de Sitter, the hole has two horizons), at it the well touches zero (extremal ' +
      'hole), below it the well is above zero (de Sitter, no real horizon), and further down the well disappears. The well is found ' +
      'numerically in the browser. Lean proves when a well exists (RH.DeSitterWell.exists_well_iff) and that the sign of its energy is ' +
      'the regime of the hole (vacuum_regime); vacuum_selberg restates the same sign through s(1 − s) = AC/B².'
  });
})();
