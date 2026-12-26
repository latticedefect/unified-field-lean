(() => {
  // 10.39 The Hurwitz quaternions of norm ℓ up to units are the ℓ + 1 covers of degree ℓ of the torus (RH.TorusJoins, CoverQuaternion.lean).
  // Φ = phi0 ∘ rho : ℌ → M₂(F_ℓ) for σ² + τ² = −1 (RH.DLadder.Four.Phi): q = re + I i + J j + K k ↦
  //   [[re + Jσ + Kτ, I + Jτ − Kσ], [−I + Jτ − Kσ, re − Jσ − Kτ]] (phi0_apply), det Φ(x) = N(x) (Phi_det).
  // qline x = proj (a nonzero vector killed by Φ(x)), proj v = ∞ if v₀ = 0, else v₁/v₀. coverPt ℓ ∞ z = ℓz, coverPt ℓ j z = (z + j)/ℓ.
  const PR = primesTo(103).filter(p => p > 2);
  const md = (a, p) => ((a % p) + p) % p;
  const inv = (a, p) => { let r = 1, b = md(a, p), e = p - 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r; };
  // the Hurwitz quaternions of norm N, doubled coordinates (all even or all odd, Σx² = 4N)
  function hurwitz(N) {
    const out = [], B = Math.floor(Math.sqrt(4 * N));
    for (let a = -B; a <= B; a++) for (let b = -B; b <= B; b++) for (let c = -B; c <= B; c++) {
      const r = 4 * N - a * a - b * b - c * c; if (r < 0) continue; const d = Math.round(Math.sqrt(r)); if (d * d !== r) continue;
      const par = md(a, 2); if ([b, c, d].some(x => md(x, 2) !== par)) continue;
      out.push([a, b, c, d]); if (d) out.push([a, b, c, -d]);
    }
    return out;
  }
  const hmul = (x, y) => [x[0] * y[0] - x[1] * y[1] - x[2] * y[2] - x[3] * y[3], x[0] * y[1] + x[1] * y[0] + x[2] * y[3] - x[3] * y[2],
    x[0] * y[2] - x[1] * y[3] + x[2] * y[0] + x[3] * y[1], x[0] * y[3] + x[1] * y[2] - x[2] * y[1] + x[3] * y[0]].map(z => z / 2);   // doubled coordinates
  const UNITS = hurwitz(1);
  function Phi(x, p, s, t) {                    // x in doubled coordinates: q = x/2
    const h = inv(2, p), [re, I, J, K] = x.map(z => md(z * h, p));
    return [[md(re + J * s + K * t, p), md(I + J * t - K * s, p)], [md(-I + J * t - K * s, p), md(re - J * s - K * t, p)]];
  }
  function qline(M, p) {
    let v = M[0][0] || M[0][1] ? [M[0][1], md(-M[0][0], p)] : [M[1][1], md(-M[1][0], p)];
    return v[0] === 0 ? p : md(v[1] * inv(v[0], p), p);           // p stands for ∞
  }
  const memo = {};
  function data(p) {
    if (memo[p]) return memo[p];
    let s = -1, t = -1; for (let a = 0; a < p && s < 0; a++) for (let b = 0; b < p; b++) if (md(a * a + b * b + 1, p) === 0) { s = a; t = b; break; }
    const S = hurwitz(p), lines = S.map(x => qline(Phi(x, p, s, t), p)), fib = new Array(p + 1).fill(0); lines.forEach(o => fib[o]++);
    let ok = S.length === 24 * (p + 1) && fib.every(c => c === 24);
    for (let N = 1; N <= 12; N++) hurwitz(N).forEach(x => { const M = Phi(x, p, s, t); if (md(M[0][0] * M[1][1] - M[0][1] * M[1][0] - N, p) !== 0) ok = false; });
    S.forEach((x, i) => { const M = Phi(x, p, s, t), o = lines[i], v = o === p ? [0, 1] : [1, o];
      if (md(M[0][0] * v[0] + M[0][1] * v[1], p) || md(M[1][0] * v[0] + M[1][1] * v[1], p)) ok = false;
      if (M.flat().every(z => z === 0)) ok = false; });
    return memo[p] = {s, t, S, lines, fib, ok};
  }
  const cxF = (re, im) => 1 / (1 + re * re + im * im) + 0.3 * Math.cos(2 * Math.PI * re) * im;     // a test function F(z)

  LIVE.add('10.39', {
    title: 'The 24(ℓ + 1) Hurwitz quaternions of norm ℓ fall into ℓ + 1 unit orbits, one for each cover of degree ℓ of the torus',
    formula: 'Φ(q) = [[re + Jσ + Kτ, I + Jτ − Kσ], [−I + Jτ − Kσ, re − Jσ − Kτ]] mod ℓ, σ² + τ² ≡ −1;  det Φ(x) ≡ N(x);  for N(x) = ℓ, the line of x = the line of ℙ¹(F_ℓ) that Φ(x) kills;  ' +
      'each line: 24 quaternions, one orbit c·x₀ under the 24 units;  Σ_{N(x)=ℓ} F(cover(x, z)) = 24·[F(ℓz) + Σ_{j<ℓ} F((z + j)/ℓ)]',
    controls: [{k: 'i', label: 'odd prime ℓ (index)', min: 1, max: PR.length, step: 1, value: 2}, {k: 'o', label: 'line of ℙ¹(F_ℓ)', min: 0, max: 103, step: 1, value: 1}],
    lean: ['RH.DLadder.Four.Phi', 'RH.DLadder.Four.phi0_apply', 'RH.DLadder.Four.Phi_det', 'RH.TorusJoins.proj', 'RH.TorusJoins.qline', 'RH.TorusJoins.qline_eq_iff',
      'RH.TorusJoins.qline_surj', 'RH.TorusJoins.qline_card_fibre', 'RH.TorusJoins.coverPt', 'RH.TorusJoins.quaternion_cover_sum', 'RH.TorusJoins.hurwitz_covers',
      'RH.GravityLaw.HoleLattice.coverOp'],
    draw(v) {
      const p = PR[v.i - 1], D = data(p), o = v.o % (p + 1);
      let ok = D.ok;
      const mine = D.S.filter((x, i) => D.lines[i] === o), key = x => x.join(',');
      const orbit = new Set(UNITS.map(u => key(hmul(u, mine[0])))), fibre = new Set(mine.map(key));
      ok = ok && orbit.size === 24 && [...orbit].every(k => fibre.has(k));
      // the cover sum at z = 0.31 + 1.17i
      const z = [0.31, 1.17], cov = o2 => o2 === p ? [p * z[0], p * z[1]] : [(z[0] + o2) / p, z[1] / p];
      const lhs = D.lines.reduce((s, o2) => s + cxF(...cov(o2)), 0);
      let rhs = cxF(p * z[0], p * z[1]); for (let j = 0; j < p; j++) rhs += cxF((z[0] + j) / p, z[1] / p); rhs *= 24;
      ok = ok && Math.abs(lhs - rhs) < 1e-9 * Math.abs(rhs);
      // left: ℙ¹(F_ℓ) on a circle; right: the index-ℓ sublattice of ℤ² over the line
      let g = '';
      const cx = 160, cy = 175, R = 130;
      for (let k = 0; k <= p; k++) { const a = -Math.PI / 2 + 2 * Math.PI * k / (p + 1), x = cx + R * Math.cos(a), y = cy + R * Math.sin(a);
        g += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${k === o ? 7 : 3}" fill="${k === o ? C2 : C1}" opacity="${k === o ? 1 : 0.6}"/>`; }
      g += `<text class="k" x="${cx}" y="${cy - 6}" text-anchor="middle">ℙ¹(F_${p}): ${p + 1} lines</text><text class="k" x="${cx}" y="${cy + 14}" text-anchor="middle">24 quaternions on each</text>`;
      const ox = 470, oy = 175, Rn = 7, sc = 150 / Rn;
      for (let a = -Rn; a <= Rn; a++) for (let b = -Rn; b <= Rn; b++) {
        const inL = o === p ? md(a, p) === 0 : md(b - o * a, p) === 0;
        g += `<circle cx="${(ox + sc * a).toFixed(1)}" cy="${(oy - sc * b).toFixed(1)}" r="${inL ? 3.6 : 1.4}" fill="${inL ? C2 : CM}"/>`; }
      g += `<text class="k" x="${ox}" y="18" text-anchor="middle">the cover: {(a, b) ∈ ℤ² : ${o === p ? 'a ≡ 0' : 'b ≡ ' + o + 'a'} (mod ${p})}, index ${p}</text>`;
      const svg = `<svg viewBox="0 0 640 350" role="img" aria-label="Hurwitz quaternions of norm ell as covers of the torus">${g}</svg>`;
      const rows = [['ℓ, σ, τ', `${p}, ${D.s}, ${D.t}  (σ² + τ² ≡ −1)`], ['quaternions of norm ℓ', `${D.S.length} = 24·${p + 1}`], ['line chosen', o === p ? '∞ (cover z ↦ ℓz)' : `${o} (cover z ↦ (z + ${o})/ℓ)`],
        ['its quaternions (doubled coordinates, first 4)', mine.slice(0, 4).map(x => '(' + x.join(', ') + ')').join(' ')], ['24·coverOp F z and the quaternion sum', fmt(rhs, 8) + ' and ' + fmt(lhs, 8)]];
      return {svg, rows,
        check: [ok, `hurwitz_covers at ℓ = ${p}: Phi_det, det Φ(x) ≡ N(x) mod ℓ at every Hurwitz quaternion of norm ≤ 12; each of the ${D.S.length} quaternions of norm ℓ kills one line; qline_card_fibre: every one of the ${p + 1} lines is killed by exactly 24; ` +
          `qline_eq_iff: the 24 of the chosen line are the left unit multiples c·x₀; quaternion_cover_sum at a test function and z = 0.31 + 1.17i`]};
    },
    note: 'Left: the ℓ + 1 points of the projective line over F_ℓ. Right: for the chosen point, the sublattice of ℤ² of index ℓ over it, one of the ℓ + 1 covers of degree ℓ of the torus. The browser reduces each Hurwitz quaternion of norm ℓ modulo ℓ to a singular 2 × 2 matrix and reads off the line it kills; every line gets exactly 24, the left multiples of one quaternion by the 24 units. ' +
      'Lean proves this at every odd prime (RH.TorusJoins.hurwitz_covers). By the file\'s own triviality check the identity of the two sums needs only some 24-to-1 labelling; what is new is that the labelling by kernels is the unit orbits.'
  });
})();
