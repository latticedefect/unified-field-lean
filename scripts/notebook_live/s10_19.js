(() => {
  // ---- a Kneser step of a plane lattice, and the isometry of L′ ⊕ U onto L ⊕ U (RH.D16Rung, Rank18.lean) ----
  const LATS = {
    'ℤ², Q = a² + b²': {G: [[2, 0], [0, 2]], emb: ([a, b]) => [a, b], primes: [5, 13, 17, 29, 37, 41, 53, 61]},
    'A₂, Q = a² + ab + b²': {G: [[2, 1], [1, 2]], emb: ([a, b]) => [a + b / 2, b * Math.sqrt(3) / 2], primes: [7, 13, 19, 31, 37, 43, 61, 67]}};
  const md = (a, m) => ((a % m) + m) % m;
  const inv = (a, m) => { for (let x = 1; x < m; x++) if (md(a * x, m) === 1) return x; return 0; };
  const isInt = x => Math.abs(x - Math.round(x)) < 1e-9;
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
  // the three moves on V ⊕ U, as in Rank18.lean
  const shearE = (B, w) => ([x, a, b]) => [[x[0] + b * w[0], x[1] + b * w[1]], a - B(x, w) - b * (B(w, w) / 2), b];
  const shearF = (B, u) => ([x, a, b]) => [[x[0] + a * u[0], x[1] + a * u[1]], a, b - B(x, u) - a * (B(u, u) / 2)];
  const boostU = c => ([x, a, b]) => [x, a / c, c * b];
  const formU = B => (X, Y) => B(X[0], Y[0]) + (X[1] * Y[2] + X[2] * Y[1]);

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
      const iso = X => shearE(B, w)(boostU(p)(shearF(B, y)(X)));
      const isoInv = X => shearF(B, [-y[0], -y[1]])(boostU(1 / p)(shearE(B, [-w[0], -w[1]])(X)));
      const closed = ([x, a, b]) => { const c = b - B(x, y) - a * (B(y, y) / 2);                        // nbrIso_apply
        return [[x[0] + a * y[0] + c * S.v[0], x[1] + a * y[1] + c * S.v[1]], (a - B(x, S.v) - a * B(y, S.v) - c * (B(S.v, S.v) / 2)) / p, p * c]; };
      const gens = [[S.m1, 0, 0], [S.m2, 0, 0], [w, 0, 0], [[0, 0], 1, 0], [[0, 0], 0, 1]];               // generators of L′ ⊕ U
      const inLU = X => isInt(X[0][0]) && isInt(X[0][1]) && isInt(X[1]) && isInt(X[2]);
      const inL1 = x => { for (let k = 0; k < p; k++) { const n = [x[0] - k * w[0], x[1] - k * w[1]]; if (isInt(n[0]) && isInt(n[1]) && isInt(B(n, S.v) / p)) return true; } return false; };
      const inL1U = X => inL1(X[0]) && isInt(X[1]) && isInt(X[2]);
      const same = (X, Y) => Math.abs(X[0][0] - Y[0][0]) + Math.abs(X[0][1] - Y[0][1]) + Math.abs(X[1] - Y[1]) + Math.abs(X[2] - Y[2]) < 1e-9;
      const F = formU(B), img = gens.map(iso);
      const c1 = img.every(inLU), c2 = [[[1, 0], 0, 0], [[0, 1], 0, 0], [[0, 0], 1, 0], [[0, 0], 0, 1]].map(isoInv).every(inL1U);
      const c3 = gens.every((X, k) => same(isoInv(img[k]), X) && same(closed(X), img[k]));
      let c4 = true; for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) if (Math.abs(F(img[a], img[b]) - F(gens[a], gens[b])) > 1e-9) c4 = false;
      const c5 = [S.m1, S.m2, w].every(g => isInt(Q(g))) && isInt(B(S.m1, w)) && isInt(B(S.m2, w)) && Math.abs(S.m1[0] * S.m2[1] - S.m1[1] * S.m2[0]) === p;
      // a basis of L′ (Hermite form of p·L′ ⊂ ℤ²), and its Gram matrix
      const cols = [[S.m1[0] * p, S.m1[1] * p], [S.m2[0] * p, S.m2[1] * p], [S.v[0], S.v[1]]];
      // column operations on the first coordinate, then the second
      while (cols.filter(c => c[0] !== 0).length > 1) { cols.sort((a, b) => Math.abs(b[0]) - Math.abs(a[0])); const [A, Bc] = [cols[0], cols.find((c, k) => k > 0 && c[0] !== 0)]; const q = Math.trunc(A[0] / Bc[0]); A[0] -= q * Bc[0]; A[1] -= q * Bc[1]; }
      const lead = cols.find(c => c[0] !== 0), rest = cols.filter(c => c !== lead).map(c => c[1]), g2 = rest.reduce((a, b) => gcd(a, b), 0);
      const b1 = [lead[0] / p, lead[1] / p], b2 = [0, g2 / p], Gram = [[B(b1, b1), B(b1, b2)], [B(b2, b1), B(b2, b2)]];
      const detOK = Math.abs(Gram[0][0] * Gram[1][1] - Gram[0][1] * Gram[1][0] - (G[0][0] * G[1][1] - G[0][1] * G[1][0])) < 1e-9;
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
        ['basis of L′ (in L’s coordinates)', `(${b1.map(x => fmt(x, 3)).join(', ')}), (${b2.map(x => fmt(x, 3)).join(', ')})`],
        ['Gram matrix of L′, det', `[[${Gram[0].map(x => fmt(x, 0)).join(', ')}], [${Gram[1].map(x => fmt(x, 0)).join(', ')}]], ${fmt(Gram[0][0] * Gram[1][1] - Gram[0][1] ** 2, 0)}`],
        ['nbrIso(v/p, 0, 0)', `((${img[2][0].map(x => fmt(x, 3)).join(', ')}), ${fmt(img[2][1], 3)}, ${fmt(img[2][2], 3)})`],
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
