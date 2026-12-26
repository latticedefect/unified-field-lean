(() => {
  // ---- a Kneser step of a plane lattice, and the isometry of L′ ⊕ U onto L ⊕ U (RH.D16Rung, Rank18.lean) ----
  const LATS = {
    'ℤ², Q = a² + b²': {G: [[2, 0], [0, 2]], emb: ([a, b]) => [a, b], primes: [5, 13, 17, 29, 37, 41, 53, 61]},
    'A₂, Q = a² + ab + b²': {G: [[2, 1], [1, 2]], emb: ([a, b]) => [a + b / 2, b * Math.sqrt(3) / 2], primes: [7, 13, 19, 31, 37, 43, 61, 67]}};
  const md = (a, m) => ((a % m) + m) % m;
  const inv = (a, m) => { for (let x = 1; x < m; x++) if (md(a * x, m) === 1) return x; return 0; };
  const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
  function step(G, p) {
    const B = (x, y) => x[0] * (G[0][0] * y[0] + G[0][1] * y[1]) + x[1] * (G[1][0] * y[0] + G[1][1] * y[1]);
    const Q = x => B(x, x) / 2;
    let v = null;                                    // the shortest primitive v with Q(v) ≡ 0 (mod p²)
    for (let r = 1; r <= p && !v; r++) for (let a = -r; a <= r && !v; a++) for (const b of [-r, r]) for (const [x, y] of [[a, b], [b, a]])
      if (!v && md(Q([x, y]), p * p) === 0 && (md(x, p) || md(y, p))) v = [x, y];
    const Gv = [G[0][0] * v[0] + G[0][1] * v[1], G[1][0] * v[0] + G[1][1] * v[1]], i = md(Gv[0], p) ? 0 : 1, c = inv(md(Gv[i], p), p);
    const y = i === 0 ? [c, 0] : [0, c], t = (B(y, v) - 1) / p, z = B(v, v) / (2 * p * p);
    // M = {x ∈ L : B(x, v) ∈ pℤ}: basis e_j − (Gv_j/Gv_i mod p) e_i and p e_i
    const j = 1 - i, cj = md(Gv[j] * inv(md(Gv[i], p), p), p), m1 = [0, 0], m2 = [0, 0];
    m1[j] = 1; m1[i] = -cj; m2[i] = p;
    return {B, Q, v, y, t, z, m1, m2};
  }
  // exact rationals (BigInt numerator, denominator) for V ⊕ U = ℚ² × ℚ × ℚ
  const bgcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  const fr = (n, d = 1n) => { if (d < 0n) { n = -n; d = -d; } const g = bgcd(n, d) || 1n; return [n / g, d / g]; };
  const Z = k => fr(BigInt(k));
  const add = (x, y) => fr(x[0] * y[1] + y[0] * x[1], x[1] * y[1]), sub = (x, y) => fr(x[0] * y[1] - y[0] * x[1], x[1] * y[1]);
  const mul = (x, y) => fr(x[0] * y[0], x[1] * y[1]), dv = (x, y) => fr(x[0] * y[1], x[1] * y[0]), half = x => dv(x, Z(2));
  const isZ = x => x[1] === 1n, eq = (x, y) => x[0] === y[0] && x[1] === y[1], num = x => Number(x[0]) / Number(x[1]);
  const Bq = G => (x, y) => { let s = Z(0); for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) s = add(s, mul(x[i], mul(Z(G[i][j]), y[j]))); return s; };
  const vadd = (x, y) => [add(x[0], y[0]), add(x[1], y[1])], vsc = (c, x) => [mul(c, x[0]), mul(c, x[1])], vneg = x => vsc(Z(-1), x);
  // the three moves on V ⊕ U, as in Rank18.lean
  const shearE = (B, w) => ([x, a, b]) => [vadd(x, vsc(b, w)), sub(sub(a, B(x, w)), mul(b, half(B(w, w)))), b];
  const shearF = (B, u) => ([x, a, b]) => [vadd(x, vsc(a, u)), a, sub(sub(b, B(x, u)), mul(a, half(B(u, u))))];
  const boostU = c => ([x, a, b]) => [x, dv(a, c), mul(c, b)];
  const formU = B => (X, Y) => add(B(X[0], Y[0]), add(mul(X[1], Y[2]), mul(X[2], Y[1])));

  LIVE.add('10.19', {
    title: 'A Kneser step L → L′ at p, and the one isometry shearE(v/p) ∘ boostU(p) ∘ shearF(y) of L′ ⊕ U onto L ⊕ U',
    formula: 'v ∈ L with B(v, v) = 2p²z, y ∈ L with B(y, v) = 1 + pt;  L′ = {x ∈ L : B(x, v) ∈ pℤ} + ℤ·v/p;  on V ⊕ U, form B(x, x′) + ab′ + ba′:  ' +
      'shearF(y)(x, a, b) = (x + ay, a, b − B(x, y) − aB(y, y)/2), boostU(p)(x, a, b) = (x, a/p, pb), shearE(w)(x, a, b) = (x + bw, a − B(x, w) − bB(w, w)/2, b)',
    controls: [{k: 'i', label: 'the i-th split prime', min: 1, max: 8, step: 1, value: 1}, {k: 'L', label: 'lattice L', options: Object.keys(LATS), value: 'ℤ², Q = a² + b²'}],
    lean: ['RH.D16Rung.map_nbrIso', 'RH.D16Rung.map_nbrIsoInv', 'RH.D16Rung.nbrIso', 'RH.D16Rung.nbrIsoInv', 'RH.D16Rung.nbrIso_apply',
      'RH.D16Rung.formU_nbrIso', 'RH.D16Rung.shearE', 'RH.D16Rung.shearF', 'RH.D16Rung.boostU', 'RH.D16Rung.formU', 'RH.D16Rung.boostU_lorentz',
      'RH.AbsoluteShtuka.kneserM'],
    draw(v) {
      const lat = LATS[v.L], G = lat.G, p = lat.primes[v.i - 1], S = step(G, p), {B, Q, y} = S, w = [S.v[0] / p, S.v[1] / p];
      const Bx = Bq(G), pq = Z(p), vq = S.v.map(Z), yq = y.map(Z), wq = vq.map(c => dv(c, pq));
      const iso = X => shearE(Bx, wq)(boostU(pq)(shearF(Bx, yq)(X)));                                  // nbrIso
      const isoInv = X => shearF(Bx, vneg(yq))(boostU(dv(Z(1), pq))(shearE(Bx, vneg(wq))(X)));           // nbrIsoInv
      const closed = ([x, a, b]) => { const c = sub(sub(b, Bx(x, yq)), mul(a, half(Bx(yq, yq))));          // nbrIso_apply
        return [vadd(vadd(x, vsc(a, yq)), vsc(c, vq)), dv(sub(sub(sub(a, Bx(x, vq)), mul(a, Bx(yq, vq))), mul(c, half(Bx(vq, vq)))), pq), mul(pq, c)]; };
      const V0 = [Z(0), Z(0)], gens = [[S.m1.map(Z), Z(0), Z(0)], [S.m2.map(Z), Z(0), Z(0)], [wq, Z(0), Z(0)], [V0, Z(1), Z(0)], [V0, Z(0), Z(1)]];
      const inLU = X => isZ(X[0][0]) && isZ(X[0][1]) && isZ(X[1]) && isZ(X[2]);
      const inL1 = x => { for (let k = 0; k < p; k++) { const n = vadd(x, vsc(Z(-k), wq)); if (isZ(n[0]) && isZ(n[1]) && isZ(dv(Bx(n, vq), pq))) return true; } return false; };
      const inL1U = X => inL1(X[0]) && isZ(X[1]) && isZ(X[2]);
      const same = (X, Y) => eq(X[0][0], Y[0][0]) && eq(X[0][1], Y[0][1]) && eq(X[1], Y[1]) && eq(X[2], Y[2]);
      const F = formU(Bx), img = gens.map(iso), basisLU = [[[Z(1), Z(0)], Z(0), Z(0)], [[Z(0), Z(1)], Z(0), Z(0)], [V0, Z(1), Z(0)], [V0, Z(0), Z(1)]];
      const c1 = img.every(inLU), c2 = basisLU.map(isoInv).every(inL1U);
      const c3 = gens.every((X, k) => same(isoInv(img[k]), X) && same(closed(X), img[k]));
      let c4 = true; for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) if (!eq(F(img[a], img[b]), F(gens[a], gens[b]))) c4 = false;
      const Qq = x => half(Bx(x, x));
      const c5 = gens.slice(0, 3).every(g => isZ(Qq(g[0]))) && [0, 1].every(k => isZ(Bx(gens[k][0], wq))) && Math.abs(S.m1[0] * S.m2[1] - S.m1[1] * S.m2[0]) === p;
      // a basis of L′ (Hermite form of p·L′ ⊂ ℤ²), and its Gram matrix
      const cols = [[S.m1[0] * p, S.m1[1] * p], [S.m2[0] * p, S.m2[1] * p], [S.v[0], S.v[1]]];
      // column operations on the first coordinate, then the second
      while (cols.filter(c => c[0] !== 0).length > 1) { cols.sort((a, b) => Math.abs(b[0]) - Math.abs(a[0])); const [A, Bc] = [cols[0], cols.find((c, k) => k > 0 && c[0] !== 0)]; const q = Math.trunc(A[0] / Bc[0]); A[0] -= q * Bc[0]; A[1] -= q * Bc[1]; }
      const lead = cols.find(c => c[0] !== 0), rest = cols.filter(c => c !== lead).map(c => c[1]), g2 = rest.reduce((a, b) => gcd(a, b), 0);
      // the basis (lead, (0, g2)) of p·L′, reduced (Lagrange–Gauss) in exact integers; Gram(L′) = B(cᵢ, cⱼ)/p²
      let u1 = [lead[0], md(lead[1], g2)], u2 = [0, g2];
      for (let it = 0; it < 100; it++) {
        if (B(u1, u1) > B(u2, u2)) [u1, u2] = [u2, u1];
        const mu = Math.round(B(u1, u2) / B(u1, u1));
        if (mu === 0) break;
        u2 = [u2[0] - mu * u1[0], u2[1] - mu * u1[1]];
      }
      const g11 = B(u1, u1), g12 = B(u1, u2), g22 = B(u2, u2), P4 = p ** 4;
      const detOK = g11 * g22 - g12 * g12 === (G[0][0] * G[1][1] - G[0][1] * G[1][0]) * P4 && [g11, g12, g22].every(x => x % (p * p) === 0);
      const Gram = [[g11 / (p * p), g12 / (p * p)], [g12 / (p * p), g22 / (p * p)]], b1 = [u1[0] / p, u1[1] / p], b2 = [u2[0] / p, u2[1] / p];
      // the picture: L (grey), L′ (red rings), the vector v/p
      const E = lat.emb, R = 3.4, P = plot(-R * 2, R * 2, -R, R, '', '', {h: 330});
      let dots = '';
      for (let a = -12; a <= 12; a++) for (let b = -12; b <= 12; b++) { const [X, Y] = E([a, b]); if (Math.abs(X) <= 2 * R && Math.abs(Y) <= R)
        dots += `<circle cx="${P.X(X)}" cy="${P.Y(Y)}" r="2.6" fill="var(--muted)"/>`; }
      for (let k = 0; k < p; k++) { const s = [k * w[0], k * w[1]], fl = [Math.floor(s[0]), Math.floor(s[1])], fr = [s[0] - fl[0], s[1] - fl[1]];
        for (let a = -12; a <= 12; a++) for (let b = -12; b <= 12; b++) {
          const n = [a - fl[0], b - fl[1]];
          if (md(B(n, S.v), p) !== 0) continue;
          const [X, Y] = E([a + fr[0], b + fr[1]]);
          if (Math.abs(X) <= 2 * R && Math.abs(Y) <= R) dots += `<circle cx="${P.X(X)}" cy="${P.Y(Y)}" r="5" fill="none" stroke="var(--hi)" stroke-width="1.6"/>`;
        } }
      const [wx, wy] = E(w);
      P.raw(dots).line([[0, 0], [wx, wy]], CA, 2.5).dot(wx, wy, CA, 4).text(wx, wy, 'v/p', 'start', 6, -4);
      return {svg: P.svg('A lattice and its Kneser neighbour'), rows: [
        ['p', String(p)], ['v, Q(v) = p²z', `(${S.v.join(', ')}), ${Q(S.v)} = ${p}²·${S.z}`], ['y, B(y, v) = 1 + pt', `(${y.join(', ')}), ${B(y, S.v)} = 1 + ${p}·${S.t}`],
        ['reduced basis of L′ (in L’s coordinates)', `(${b1.map(x => fmt(x, 3)).join(', ')}), (${b2.map(x => fmt(x, 3)).join(', ')})`],
        ['its Gram matrix, det', `[[${Gram[0].join(', ')}], [${Gram[1].join(', ')}]], ${Gram[0][0] * Gram[1][1] - Gram[0][1] ** 2}`],
        ['nbrIso(v/p, 0, 0), exact', `((${img[2][0].map(x => fmt(num(x), 0)).join(', ')}), ${fmt(num(img[2][1]), 0)}, ${fmt(num(img[2][2]), 0)})`],
        ['rapidity of the boost, log p', fmt(Math.log(p), 6)]],
        check: [c1 && c2 && c3 && c4 && c5 && detOK, 'nbrIso sends the five generators of L′ ⊕ U into L ⊕ U and nbrIsoInv sends the basis of L ⊕ U into L′ ⊕ U (so the map is onto); ' +
          'nbrIsoInv ∘ nbrIso = id and the composition equals the closed form nbrIso_apply on the generators; the form B(x, x′) + ab′ + ba′ is kept on all 25 pairs; ' +
          `[L : M] = p, L′ is even and integral, and det Gram(L′) = det Gram(L)`]};
    },
    note: 'Grey: the lattice L. Red rings: its Kneser neighbour L′ at a split prime p, the index-p sublattice M = {B(x, v) ∈ pℤ} with v/p ' +
      'added (the orange arrow). L′ is another copy of the same lattice, turned. Lean proves, for every even lattice, every p ≠ 0 and every ' +
      'such v, y, that shearE(v/p) ∘ boostU(p) ∘ shearF(y) carries L′ ⊕ U onto L ⊕ U, with its inverse the other way (<code>map_nbrIso</code>, ' +
      '<code>map_nbrIsoInv</code>), and that the middle factor is the Lorentz boost of rapidity log p of the plane U (<code>boostU_lorentz</code>). ' +
      'The browser finds v and y, builds M and L′, applies the three moves to generators and checks membership, the inverse, the closed form ' +
      '<code>nbrIso_apply</code> and the form. Over ℤ² the split primes are p ≡ 1 (mod 4), the primes where ' +
      '<code>GaussianShtuka</code> has its leg; over A₂ they are p ≡ 1 (mod 3).'
  });
})();
