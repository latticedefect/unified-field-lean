(() => {
  // 10.30 The extended quadratic-residue codes at 167, 191, 199 (RH.GoldenCodes).
  // qrShift p k: bits (y² + k) mod p for 0 < y < p, and the bit p = ∞; the generators are the first (p + 1)/2 shifts.
  // swapP p: ∞ ↦ 0, 0 ↦ ∞, x ↦ −x^{p−2} mod p (= −1/x). QRFacts: span of the generators = span of all p shifts, doubly even,
  // words meet evenly, the swap maps the code to itself; selfDual: a word is in the code exactly when it meets every word evenly.
  const W = 7;                                     // 32-bit words per vector (p + 1 ≤ 200 bits)
  const vec = () => new Uint32Array(W);
  const setb = (v, i) => { v[i >> 5] |= 1 << (i & 31); };
  const getb = (v, i) => (v[i >> 5] >>> (i & 31)) & 1;
  const pop = v => { let c = 0; for (let w = 0; w < W; w++) { let x = v[w]; while (x) { x &= x - 1; c++; } } return c; };
  const and = (a, b) => { const c = vec(); for (let w = 0; w < W; w++) c[w] = a[w] & b[w]; return c; };
  const qrShift = (p, k) => { const v = vec(); for (let y = 1; y < p; y++) setb(v, (y * y + k) % p); setb(v, p); return v; };
  const powmod = (b, e, m) => { let r = 1, x = b % m; while (e > 0) { if (e & 1) r = r * x % m; x = x * x % m; e >>= 1; } return r; };
  const swapP = (p, x) => x === p ? 0 : x === 0 ? p : (p - powmod(x, p - 2, p)) % p;
  // rank over F₂ of a list of vectors (bits 0 … n − 1)
  function rank(vs, n) {
    const rows = vs.map(v => Uint32Array.from(v)); let r = 0;
    for (let c = 0; c < n && r < rows.length; c++) {
      let piv = -1; for (let i = r; i < rows.length; i++) if (getb(rows[i], c)) { piv = i; break; }
      if (piv < 0) continue; [rows[r], rows[piv]] = [rows[piv], rows[r]];
      for (let i = 0; i < rows.length; i++) if (i !== r && getb(rows[i], c)) for (let w = 0; w < W; w++) rows[i][w] ^= rows[r][w];
      r++;
    }
    return r;
  }
  const memo = {};
  function facts(p) {
    if (memo[p]) return memo[p];
    const n = p + 1, k = (p + 1) / 2, shifts = []; for (let j = 0; j < p; j++) shifts.push(qrShift(p, j));
    const G = shifts.slice(0, k), wts = G.map(pop);
    let meets = true; for (let i = 0; i < k && meets; i++) for (let j = i + 1; j < k; j++) if (pop(and(G[i], G[j])) % 2) { meets = false; break; }
    const rG = rank(G, n), rAll = rank(shifts, n);
    const sw = G.map(g => { const v = vec(); for (let x = 0; x <= p; x++) if (getb(g, x)) setb(v, swapP(p, x)); return v; });
    const rSw = rank(G.concat(sw), n);
    let inv = true; for (let x = 0; x <= p; x++) { if (swapP(p, swapP(p, x)) !== x) inv = false; if (x > 0 && x < p && x * swapP(p, x) % p !== p - 1) inv = false; }
    return memo[p] = {n, k, shifts, G, wts, meets, rG, rAll, rSw, inv};
  }

  LIVE.add('10.30', {
    title: 'The quadratic-residue codes at 167, 191, 199: doubly even, self-dual, kept by x ↦ −1/x',
    formula: 'shift k = {(y² + k) mod p : 0 < y < p} ∪ {∞};  generators: shifts k = 0, …, (p − 1)/2;  ' +
      'checked: every generator weight ≡ 0 (mod 4), every two generators meet in an even number of places, rank over F₂ of all p shifts = (p + 1)/2, ' +
      'rank unchanged when the images under x ↦ −x^{p−2} are added;  the odd sheet is even exactly when (p + 1)/8 is odd',
    controls: [{k: 'p', label: 'prime p', options: [167, 191, 199], value: 167}, {k: 'k', label: 'shift k', min: 0, max: 166, step: 1, value: 0}],
    lean: ['RH.GoldenCodes.qrShift', 'RH.GoldenCodes.swapP', 'RH.GoldenCodes.QRFacts', 'RH.GoldenCodes.qr_facts', 'RH.GoldenCodes.code167',
      'RH.GoldenCodes.selfDual167', 'RH.GoldenCodes.selfDual191', 'RH.GoldenCodes.selfDual199', 'RH.GoldenCodes.sheets167', 'RH.GoldenCodes.sheets191', 'RH.GoldenCodes.sheets199'],
    draw(v) {
      const p = v.p, F = facts(p), k = v.k % p, sh = F.shifts[k], sh0 = F.shifts[0];
      const ok = F.wts.every(w => w % 4 === 0) && F.meets && F.rG === F.k && F.rAll === F.k && F.rSw === F.k && F.inv;
      // the projective line on a circle: residues of shift k filled, chords x — swap(x)
      const S = 640, H = 360, cx = 200, cy = 180, R = 150, ang = x => -Math.PI / 2 + 2 * Math.PI * x / (p + 1);
      const pt = x => [cx + R * Math.cos(ang(x)), cy + R * Math.sin(ang(x))];
      let g = '';
      for (let x = 0; x <= p; x++) { const y = swapP(p, x); if (x < y) { const [a, b] = pt(x), [c, d] = pt(y); g += `<line x1="${a.toFixed(1)}" y1="${b.toFixed(1)}" x2="${c.toFixed(1)}" y2="${d.toFixed(1)}" stroke="var(--grid)" stroke-width="0.8"/>`; } }
      for (let x = 0; x <= p; x++) { const [a, b] = pt(x), on = getb(sh, x); g += `<circle cx="${a.toFixed(1)}" cy="${b.toFixed(1)}" r="${on ? 3.2 : 1.6}" fill="${on ? (getb(sh0, x) ? C2 : C1) : CM}"/>`; }
      const [ia, ib] = pt(p), [za, zb] = pt(0);
      g += `<text class="k" x="${ia + 6}" y="${ib - 4}">∞</text><text class="k" x="${za + 6}" y="${zb + 12}">0</text>`;
      const m8 = (p + 1) / 8, meet = pop(and(sh, sh0));
      const txt = [`p = ${p}, length ${p + 1} = 8·${m8}`, `shift ${k}: weight ${pop(sh)} (≡ ${pop(sh) % 4} mod 4)`, `meets shift 0 in ${meet} places`,
        `generator weights mod 4: ${[...new Set(F.wts.map(w => w % 4))].join(', ')}`, `rank of all ${p} shifts: ${F.rAll} = (p + 1)/2`,
        `rank with the swapped generators: ${F.rSw}`, `odd sheet even: ${m8 % 2 ? 'yes' : 'no'} (${m8} is ${m8 % 2 ? 'odd' : 'even'})`];
      txt.forEach((t, i) => { g += `<text class="k" x="380" y="${60 + 30 * i}">${t}</text>`; });
      const svg = `<svg viewBox="0 0 ${S} ${H}" role="img" aria-label="Quadratic-residue code on the projective line">${g}</svg>`;
      const rows = [['generators', `${F.k} shifts of length ${F.n}`], ['shift k ∩ shift 0', String(meet)], ['x·swap(x) ≡ −1 for 0 < x < p', F.inv ? 'yes, and swap∘swap = id' : 'no'],
        ['m = (p + 1)/8, sheetB even', `${m8}, ${m8 % 2 ? 'even (sheets' + p + ')' : 'not even (sheets191)'}`]];
      return {svg, rows,
        check: [ok, `QRFacts ${p} (code${p}, selfDual${p}): the ${F.k} generators have weights ≡ 0 mod 4 and meet pairwise evenly, so the span is doubly even and self-orthogonal; all ${p} shifts span a space of rank ${F.rAll} = (p + 1)/2, so the code is the span of the generators and, being self-orthogonal of half the length, self-dual; ` +
          `the images of the generators under x ↦ −1/x add nothing (rank ${F.rSw}); the swap is an involution with x·swap(x) ≡ −1`]};
    },
    note: 'The circle is the projective line over F_p, the points 0, …, p − 1 and ∞; the chords join x to −1/x. The filled points are the shift k of the nonzero squares, with ∞; red marks the places it shares with shift 0. ' +
      'The browser builds all p shifts as bit vectors and checks by row reduction over F₂ that they span a space of dimension (p + 1)/2, that every generator has weight divisible by 4 and every two generators meet evenly, and that x ↦ −1/x maps the code into itself. ' +
      'Lean proves the same facts by kernel certificates at exactly these three primes (RH.GoldenCodes.code167, selfDual167, … ); with RH.TwoSheets the odd sheet is even at 167 and 199, where (p + 1)/8 = 21, 25 is odd, and not at 191.'
  });
})();
