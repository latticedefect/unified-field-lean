(() => {
  const PI = Math.PI;
  const tablePoly = top => {                       // the table 0 < x < ½, x² + y² > 1, cut at y = top
    const arc = range(0.5, 0, 40).map(x => [x, Math.sqrt(1 - x * x)]);
    return [[0, top], [0.5, top]].concat(arc).concat([[0, top]]);
  };
  const simpson = (f, a, b, n) => { const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return s * h / 3; };

  LIVE.add('10.8', {
    title: 'The gap at the bottom of the table: on every slice (π/width)²∫f² ≤ ∫f′², and the width is at most y/2',
    formula: 'slice at height y: a = √(1 − y²) (0 for y ≥ 1), b = ½, w = b − a;  f(x) = sin(πt) + c·sin(kπt), t = (x − a)/w;  ' +
      '(π/w)²∫ₐᵇ f² dx against ∫ₐᵇ f′² dx (Simpson, 400 steps), and 4π²/y² against (π/w)²',
    controls: [{k: 'y', label: 'height y', min: 0.9, max: 3, step: 0.01, value: 1.2},
      {k: 'c', label: 'second mode c', min: -1, max: 1, step: 0.02, value: 0.4},
      {k: 'k', label: 'its frequency k', min: 2, max: 5, step: 1, value: 3}],
    lean: ['RH.BilliardBound.table', 'RH.BilliardBound.slice_real', 'RH.BilliardBound.width_const', 'RH.BilliardBound.energy_bound',
      'RH.BilliardBound.wave_on_half_line'],
    draw(v) {
      const y = v.y, a = y < 1 ? Math.sqrt(1 - y * y) : 0, b = 0.5, w = b - a, c = v.c, k = v.k;
      const f = x => { const t = (x - a) / w; return Math.sin(PI * t) + c * Math.sin(k * PI * t); };
      const fp = x => { const t = (x - a) / w; return (PI / w) * (Math.cos(PI * t) + c * k * Math.cos(k * PI * t)); };
      const I0 = simpson(x => f(x) ** 2, a, b, 400), I1 = simpson(x => fp(x) ** 2, a, b, 400);
      const lhs = (PI / w) ** 2 * I0, low = 4 * PI * PI / (y * y);
      const ok = lhs <= I1 * (1 + 1e-10) && low <= (PI / w) ** 2 * (1 + 1e-12) && w <= y / 2 + 1e-12;
      const top = Math.max(2, y + 0.5);
      const P = plot(-0.08, 0.6, 0.75, top, 'x', 'the table 0 &lt; x &lt; ½, x² + y² &gt; 1, the slice at height y, and f on it');
      const poly = tablePoly(top).map(([x, z]) => `${P.X(x)},${P.Y(z)}`).join(' ');
      P.raw(`<polygon points="${poly}" fill="${C1}" opacity="0.12"/>`);
      P.line(range(0, 0.5, 60).map(x => [x, Math.sqrt(1 - x * x)]), C1, 2).line([[0, 1], [0, top]], C1, 2).line([[0.5, Math.sqrt(3) / 2], [0.5, top]], C1, 2);
      P.line([[a, y], [b, y]], C2, 2.5);
      const amp = 0.12 * (top - 0.75), fm = Math.max(...range(a, b, 200).map(x => Math.abs(f(x)))) || 1;
      P.line(range(a, b, 200).map(x => [x, y + amp * f(x) / fm]), CA, 2);
      return {svg: P.svg('table slice inequality'), rows: [
        ['slice', '(' + fmt(a, 4) + ', ½), width ' + fmt(w, 4) + ' ≤ y/2 = ' + fmt(y / 2, 4)],
        ['(π/w)² ∫f²', fmt(lhs, 6)], ['∫f′²', fmt(I1, 6)], ['ratio ∫f′² / ((π/w)²∫f²)', fmt(I1 / lhs, 6)],
        ['4π²/y² ≤ (π/w)²', fmt(low, 4) + ' ≤ ' + fmt((PI / w) ** 2, 4)]],
        check: [ok, `slice_real at y = ${y}: (π/w)²∫f² = ${fmt(lhs, 5)} ≤ ∫f′² = ${fmt(I1, 5)}; width_const: 4π²/y² = ${fmt(low, 4)} ≤ (π/w)² = ${fmt((PI / w) ** 2, 4)}`]};
    },
    note: 'A function that vanishes on the walls of the table vanishes at both ends of every horizontal slice, so on each slice its energy is ' +
      'at least (π/width)² times its mass; the width is at most y/2, which turns the slices into 4π²·(mass with dx dy/y²) ≤ energy on the ' +
      'whole table, and so every wave there has (Im s)² ≥ 4π² − ¼ on Re s = ½. The test function and both integrals are computed here; ' +
      'Lean proves the slice inequality for every C¹ function (RH.BilliardBound.slice_real), the table bound (energy_bound) and the ' +
      'statement about waves (wave_on_half_line).'
  });

  // ---- the p + 1 Hecke cosets in Hermite normal form ----
  const rmat = (p, k) => (k === p ? [[p, 0], [0, 1]] : [[1, k], [0, p]]);

  LIVE.add('10.8', {
    title: 'The p + 1 maps of the Hecke operator: every integer matrix of determinant ±p is B·rmat(p, k) for one k',
    formula: 'rmat(p, k) = [[1, k], [0, p]] for k < p, [[p, 0], [0, 1]] for k = p;  z ↦ (az + b)/d on the table;  ' +
      'for every N ∈ ℤ²ˣ² with entries in [−4, 4] and det N = ±p: the k ≤ p with N·rmat(p, k)⁻¹ ∈ GL₂(ℤ)',
    controls: [{k: 'p', label: 'prime p', options: [2, 3, 5, 7, 11], value: 3}],
    lean: ['RH.BilliardBound.rmat', 'RH.BilliardBound.rmat_det', 'RH.BilliardBound.hnf_exists', 'RH.BilliardBound.hnf_unique',
      'RH.BilliardBound.heckeOp_eq_sum'],
    draw(v) {
      const p = +v.p;
      let tested = 0, okAll = true;
      for (let a = -4; a <= 4; a++) for (let b = -4; b <= 4; b++) for (let c = -4; c <= 4; c++) for (let d = -4; d <= 4; d++) {
        const det = a * d - b * c;
        if (det !== p && det !== -p) continue;
        tested++;
        let hits = 0;
        for (let k = 0; k <= p; k++) {
          const R = rmat(p, k), adj = [[R[1][1], -R[0][1]], [-R[1][0], R[0][0]]];   // rmat⁻¹ = adj/p
          const M = [[a * adj[0][0] + b * adj[1][0], a * adj[0][1] + b * adj[1][1]], [c * adj[0][0] + d * adj[1][0], c * adj[0][1] + d * adj[1][1]]];
          if (M.every(r => r.every(x => x % p === 0))) hits++;
        }
        if (hits !== 1) okAll = false;
      }
      const top = 2.2, P = plot(-0.05, 1.05, 0, top, 'x', 'the table (blue) and its images under the p + 1 coset maps z ↦ (az + b)/d');
      const T = tablePoly(6 * p), poly = pts => pts.map(([x, z]) => `${P.X(x)},${P.Y(Math.min(z, top + 0.5))}`).join(' ');
      let g = `<polygon points="${poly(tablePoly(top + 0.5))}" fill="${C1}" opacity="0.25" stroke="${C1}"/>`;
      for (let k = 0; k <= p; k++) {
        const R = rmat(p, k), img = T.map(([x, z]) => [(R[0][0] * x + R[0][1]) / R[1][1], R[0][0] * z / R[1][1]]);
        g += `<polygon points="${poly(img)}" fill="${k === p ? C3 : C2}" fill-opacity="0.2" stroke="${k === p ? C3 : C2}" stroke-width="1.5"/>`;
        if (k < p) g += `<text class="k" x="${P.X((k + 0.25) / p)}" y="${P.Y(0.5 / p) + 14}" text-anchor="middle">k=${k}</text>`;
      }
      P.raw(g);
      const mats = Array.from({length: p + 1}, (_, k) => rmat(p, k)).map(R => `[${R[0].join(',')};${R[1].join(',')}]`);
      return {svg: P.svg('Hecke cosets'), rows: [['cosets rmat(p, k), k = 0 … p', mats.join(' ')], ['how many', p + 1],
        ['matrices of det ±p tested (entries in [−4, 4])', tested]],
        check: [okAll, `hnf_exists and hnf_unique on the ${tested} integer matrices of determinant ±${p} with entries in [−4, 4]: each is B·rmat(${p}, k) with B ∈ GL₂(ℤ) for exactly one k ∈ {0, …, ${p}}`]};
    },
    note: 'The Hecke operator averages a function over the p + 1 maps z ↦ (z + k)/p and z ↦ pz. Red: the images of the table under the first p ' +
      'maps, small copies along the real axis; yellow: under z ↦ pz, a copy p times larger (mostly above the frame for p ≥ 3). The test of ' +
      'the normal form runs over every integer matrix in the box, in the browser. Lean proves it for every matrix of determinant ±p ' +
      '(RH.BilliardBound.hnf_exists, hnf_unique), which is how T_p is shown to be symmetric and to commute with the smoothing operator, ' +
      'so that the odd wave of the table can be taken to be a Hecke eigenfunction (exists_hecke_wave).'
  });
})();
