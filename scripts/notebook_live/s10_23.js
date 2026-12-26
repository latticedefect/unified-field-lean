(() => {
  // ---- the Frey curve y² = x(x − A)(x + B) at the primes of abc: a node, and a_p = ε (RH.FreyCollapse) ----
  const TRIPLES = {'1 + 8 = 9': [1, 8], '5 + 27 = 32': [5, 27], '3 + 125 = 128': [3, 125], '1 + 48 = 49': [1, 48], '32 + 49 = 81': [32, 49], '1 + 4374 = 4375': [1, 4374]};
  const ODD = primesTo(97).filter(p => p > 2);
  const md = (a, m) => ((a % m) + m) % m;
  const legendre = (c, p) => { c = md(c, p); if (c === 0) return 0; let r = 1, b = c, e = (p - 1) / 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r === 1 ? 1 : -1; };
  function curveData(A, B, p) {                      // affine points, singular points of y² = x(x − A)(x + B) over F_p
    const f = x => md(x * md(x - A, p) % p * md(x + B, p), p), df = x => md(3 * x * x + 2 * (B - A) * x - A * B, p);
    const sq = Array(p).fill(0); for (let y = 0; y < p; y++) sq[y * y % p]++;
    let N = 0; const sing = [], pts = [];
    for (let x = 0; x < p; x++) { const v = f(x); N += sq[v]; for (let y = 0; y < p; y++) if (y * y % p === v) { pts.push([x, y]); if (y === 0 && df(x) === 0) sing.push([x, 0]); } }
    return {N, sing, pts};
  }
  const cache = {};

  LIVE.add('10.23', {
    title: 'The Frey curve of an abc triple: at a prime of ABC it reduces to a node and a_p = ±1; at the others a_p is inside the Hasse bound',
    formula: 'E_{A,B}: y² = x(x − A)(x + B), Δ = 16(AB(A + B))²;  p ∣ ABC: one node, #E_ns(F_p) = p − ε with ε = (c/p), c = B, −A, A as p ∣ A, B, C, ' +
      'and a_p = p + 1 − #(points with the node) = ε;  p ∤ ABC: a_p = p + 1 − #E(F_p), a_p² < 4p',
    controls: [{k: 'i', label: 'the i-th odd prime', min: 1, max: ODD.length, step: 1, value: 1}, {k: 't', label: 'A + B = C', options: Object.keys(TRIPLES), value: '5 + 27 = 32'}],
    lean: ['RH.FreyCollapse.frey_switch', 'RH.FreyCollapse.frobSign', 'RH.FreyCollapse.freyC', 'RH.FreyStitch.freyAB', 'RH.FreyStitch.freyAB_Δ',
      'RH.FreyCollapse.card_freyAB', 'RH.FreyCollapse.ap_with_node_eq', 'RH.FreyCollapse.uOf_neg'],
    draw(v) {
      const [A, B] = TRIPLES[v.t], C = A + B;
      const all = cache[v.t] = cache[v.t] || ODD.map(p => {
        const d = curveData(A, B, p), bad = (A * B % p === 0) || (C % p === 0);
        const c = A % p === 0 ? B : B % p === 0 ? -A : A, eps = legendre(c, p);
        const ok = bad ? (d.sing.length === 1 && d.N === p - eps && Math.abs(eps) === 1 && (p + 1) - (d.N + 1) === eps)
                       : (d.sing.length === 0 && (p - d.N) ** 2 < 4 * p);
        return {p, d, bad, c, eps, ap: bad ? eps : p - d.N, ok};
      });
      const cur = all[v.i - 1], p = cur.p, P = plot(-0.5, p - 0.5, -0.5, p - 0.5, 'x (mod p)', 'y (mod p)', {h: 340});
      let s = '';
      cur.d.pts.forEach(([x, y]) => { s += `<circle cx="${P.X(x)}" cy="${P.Y(y)}" r="${Math.max(1.6, 5 - p / 25)}" fill="var(--matter)"/>`; });
      P.raw(s);
      cur.d.sing.forEach(([x, y]) => P.dot(x, y, 'var(--hi)', 7).text(x, y, 'node', 'start', 9, -6));
      const delta = md(16 * md(A * B % p * C, p) ** 2, p);
      return {svg: P.svg('Points of the Frey curve over F_p'), rows: [
        ['p, and does p divide ABC = ' + A * B * C + '?', p + ', ' + (cur.bad ? 'yes' : 'no')], ['Δ = 16(ABC)² mod p', String(delta)],
        ['affine points (the node included)', String(cur.d.N)], ['singular points', cur.d.sing.length ? cur.d.sing.map(q => '(' + q + ')').join(' ') : 'none'],
        cur.bad ? ['c and ε = (c/p)', cur.c + ', ' + cur.eps + (cur.eps === 1 ? ' (split: smooth points ≅ F_p^×)' : ' (non-split: the norm-one torus)')] : ['a_p = p − #affine, 2√p', cur.ap + ', ' + fmt(2 * Math.sqrt(p), 3)],
        ['Mathlib’s point count (smooth affine + ∞)', String(cur.bad ? cur.d.N : cur.d.N + 1)],
        ['a_p at the odd primes ≤ 97 (bad ones in brackets)', all.map(r => r.bad ? '[' + r.ap + ']' : String(r.ap)).join(' ')]],
        check: [all.every(r => r.ok), `at every odd p ≤ 97 for ${A} + ${B} = ${C}: where p ∣ ABC there is exactly one singular point, #E_ns = p − ε and p + 1 − (#E_ns + 1) = ε = (c/p) = ±1; ` +
          `elsewhere no singular point and a_p² < 4p`]};
    },
    note: 'The dots are the points of the Frey curve y² = x(x − A)(x + B) over F_p, counted here by brute force. At a prime dividing ABC two of ' +
      'the roots 0, A, −B meet and the curve gets a node (red); its smooth points form F_p^× or the norm-one torus, the curve’s P ↦ −P becomes ' +
      'u ↦ u⁻¹ (<code>uOf_neg</code>), and counting gives a_p = ε = ±1, the Legendre symbol of c. Lean proves both sides in <code>frey_switch</code>: ' +
      'at p ∣ ABC the node, #E_ns = p − ε and a_p = ε; at p ∤ ABC good reduction and a_p² < 4p (through P2M’s Hasse theorem). The check runs ' +
      'over every odd prime up to 97, not only the one drawn.'
  });

  // ---- the horizon of the rung D: its curvature at the pole, its area, and whether it embeds in E³ (RH.QueensKerr) ----
  LIVE.add('10.23', {
    title: 'The horizon of the rung D: negative curvature at the poles, and no embedding in Euclidean space, exactly below the photon rung D = 4',
    formula: 'M = D/4, a = √(D − 1)/2, r₊ = (D − 1)/2;  horizon metric ρ² dθ² + ((r₊² + a²)² sin²θ/ρ²) dφ², ρ² = r₊² + a² cos²θ;  ' +
      'K(pole) = 2Mr₊(r₊² − 3a²)/(r₊² + a²)³ = 4(D − 4)/((D − 1)D²);  area 8πM²(1 + √(1 − (a/M)²));  embeds in E³ iff a/M ≤ √3/2 iff D ≥ 4',
    controls: [{k: 'D', label: 'rung D', min: 2.1, max: 12, step: 0.1, value: 3}],
    lean: ['RH.QueensKerr.horizonPoleCurvature', 'RH.QueensKerr.horizonPoleCurvature_rung', 'RH.QueensKerr.horizonPoleCurvature_nonneg_iff',
      'RH.QueensKerr.embeds_rung_iff', 'RH.QueensKerr.embeds_prime_iff', 'RH.QueensKerr.horizonArea', 'RH.QueensKerr.horizonArea_eq',
      'RH.QueensKerr.ergoCurvature', 'RH.QueensKerr.poleDeficit', 'RH.QueensKerr.curvature_add_deficits'],
    draw(v) {
      const D = v.D, M = D / 4, a = Math.sqrt(D - 1) / 2, rp = M + Math.sqrt(M * M - a * a), S2 = rp * rp + a * a;
      const E = t => rp * rp + a * a * Math.cos(t) ** 2, sG = t => S2 * Math.abs(Math.sin(t)) / Math.sqrt(E(t));   // √E dθ, R = √G
      const h = 1e-4, dR = t => (sG(t + h) - sG(t - h)) / (2 * h);
      const K = t => { const f = s => dR(s) / Math.sqrt(E(s)); return -((f(t + h) - f(t - h)) / (2 * h)) / (Math.sqrt(E(t)) * sG(t)); };
      const K0 = (4 * K(0.01) - K(0.02)) / 3;                                    // Richardson to the pole
      const Kf = 2 * M * rp * (rp * rp - 3 * a * a) / S2 ** 3, Kr = 4 * (D - 4) / ((D - 1) * D * D);
      const area = 2 * Math.PI * simpson(t => Math.sqrt(E(t)) * sG(t), 0, Math.PI, 2000), areaF = 8 * Math.PI * M * M * (1 + Math.sqrt(1 - (a / M) ** 2));
      // the profile of the horizon as a surface of revolution: R(θ), z(θ) = ∫ √(E − R′²) dθ from the equator
      const ts = range(Math.PI / 2, 0.0005, 900);
      let z = 0, worst = 0, prof = [], badArc = [];
      for (let i = 0; i < ts.length; i++) {
        const t = ts[i], r2 = dR(t) ** 2 / E(t); worst = Math.max(worst, r2);
        if (i) { const dt = ts[i - 1] - t, w = E(t) - dR(t) ** 2; z += Math.sqrt(Math.max(0, w)) * dt; }
        (r2 > 1 + 1e-9 ? badArc : prof).push([sG(t), z]);
      }
      const embeds = worst <= 1 + 1e-9, edge = Math.abs(D - 4) < 1e-9;
      const okK = Math.abs(K0 - Kf) < 1e-5 * Math.max(1, Math.abs(Kf)) && Math.abs(Kf - Kr) < 1e-12;
      const okE = edge ? worst < 1 + 1e-6 : embeds === (D >= 4) && (a / M <= Math.sqrt(3) / 2) === (D >= 4);
      const okA = Math.abs(area - areaF) / areaF < 1e-9 && Math.abs(areaF - 4 * Math.PI * S2) / areaF < 1e-12;
      const zm = Math.max(1, z * 1.1), Rm = S2 / rp * 1.1, P = plot(-1.634 * zm, 1.634 * zm, -zm, zm, '', '', {h: 400});
      const sym = pts => [pts, pts.map(([x, y]) => [-x, y]), pts.map(([x, y]) => [x, -y]), pts.map(([x, y]) => [-x, -y])];
      sym(prof).forEach(q => P.line(q, C1, 2.6));
      sym(badArc).forEach(q => P.line(q, 'var(--hi)', 3, '3 3'));
      P.line(range(0, 2 * Math.PI, 200).map(t => [Math.sqrt(S2) * Math.cos(t), Math.sqrt(S2) * Math.sin(t)]), CM, 1, '2 4');
      return {svg: P.svg('Horizon of the rung as a surface of revolution'), rows: [
        ['a/M against √3/2', fmt(a / M, 5) + ' vs ' + fmt(Math.sqrt(3) / 2, 5)], ['K at the pole from the metric (differences)', fmt(K0, 8)],
        ['2Mr₊(r₊² − 3a²)/(r₊² + a²)³, and 4(D − 4)/((D − 1)D²)', fmt(Kf, 8) + ', ' + fmt(Kr, 8)],
        ['area by quadrature, 8πM²(1 + √(1 − (a/M)²))', fmt(area, 8) + ', ' + fmt(areaF, 8)],
        ['largest |dR/ds|² on the horizon', fmt(worst, 8) + (embeds ? ' ≤ 1: embeds in E³' : ' > 1: no embedding near the poles (red)')],
        ['ergosurface curvature + 2 pole deficits', fmt(4 * Math.PI * Math.sqrt(1 - (a / M) ** 2) + 2 * 2 * Math.PI * (1 - Math.sqrt(1 - (a / M) ** 2)), 8) + ' = 4π']],
        check: [okK && okE && okA, `pole curvature from the metric = Lean’s closed form = 4(D − 4)/((D − 1)D²) (tolerance 1e-5); area by quadrature = 8πM²(1 + √(1 − a²/M²)); ` +
          (edge ? 'D = 4: |dR/ds| reaches 1 exactly at the pole (the edge case)' : `|dR/ds| ≤ 1 on the whole horizon exactly when D ≥ 4, exactly when a/M ≤ √3/2 (here ${embeds ? 'it embeds' : 'it does not'})`)]};
    },
    note: 'The curve is the horizon of the Kerr hole of the rung D (M = D/4, a = √(D − 1)/2) drawn as a surface of revolution in Euclidean space, ' +
      'its meridian built from the intrinsic metric; the dotted circle is the round sphere of the same area. Below D = 4 the poles are too flat to ' +
      'embed (red, dashed) and the Gauss curvature there is negative. Lean proves the closed forms of Pelavas–Neary–Lake (cited as definitions) on ' +
      'the rungs: the pole curvature 4(D − 4)/((D − 1)D²) (<code>horizonPoleCurvature_rung</code>), the embedding bound a/M ≤ √3/2 as D ≥ 4 ' +
      '(<code>embeds_rung_iff</code>), so that the prime 2 alone fails it (<code>embeds_prime_iff</code>), and the area (<code>horizonArea_eq</code>). ' +
      'The browser derives the curvature and the embedding from the metric numerically and compares.'
  });
})();
