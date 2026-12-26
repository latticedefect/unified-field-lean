(() => {
  // 10.32 E8 is four colour lattices A₂ glued by the tetracode (RH.ColourGlue, Tetracode.lean, TetracodeRoots.lean).
  // E8 roots in doubled coordinates: y ∈ ℤ⁸, all yᵢ ≡ y₀ (mod 2), Σyᵢ ≡ 0 (mod 4), Σyᵢ² = 8 (RH.GluedGenus.InE8Dbl, e8RootsDbl).
  // slot i y = Σ_k y_k (r_{i0,k} − r_{i1,k}) mod 3, pairing y i = (y·r_{i0}/4, y·r_{i1}/4), states a = {(0,0)} | 3 | 3̄.
  const ROOT = [
    [[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 2, -2, 0, 0, 0], [0, 0, 0, 0, 2, -2, 0, 0]],
    [[-1, -1, -1, -1, -1, -1, 1, 1], [0, 0, 0, 0, 0, 0, -2, -2]],
    [[-1, -1, -1, 1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, -2, 2]]];
  const m3 = x => ((x % 3) + 3) % 3, dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  const roots = [];
  (function gen() {
    const y = new Array(8);
    const rec = (i, vals) => { if (i === 8) { const n = y.reduce((s, x) => s + x * x, 0), sum = y.reduce((s, x) => s + x, 0);
      if (n === 8 && ((sum % 4) + 4) % 4 === 0) roots.push(y.slice()); return; } for (const a of vals) { y[i] = a; rec(i + 1, vals); } };
    rec(0, [-2, 0, 2]); rec(0, [-1, 1]);
  })();
  const slot = (i, y) => m3(dot(y, ROOT[i][0].map((x, k) => x - ROOT[i][1][k])));
  const pairing = (y, i) => [dot(y, ROOT[i][0]) / 4, dot(y, ROOT[i][1]) / 4];
  const STATES = {0: [[0, 0]], 1: [[1, 0], [-1, 1], [0, -1]], 2: [[-1, 0], [1, -1], [0, 1]]};
  const quad = ([a, b]) => a * a + a * b + b * b;
  const word = (a, b) => [a, b, m3(a + b), m3(a + 2 * b)];
  const WORDS = []; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) WORDS.push(word(a, b));
  const names = WORDS.map(w => w.join(''));
  const inTetra = w => w[2] === m3(w[0] + w[1]) && w[3] === m3(w[0] + 2 * w[1]);
  // weights of A₂ in the plane: pairing (d0, d1) with the simple roots → point d0·ω₁ + d1·ω₂ (fundamental weights)
  const w1 = [1, 0], w2 = [0.5, Math.sqrt(3) / 2], toXY = ([d0, d1]) => [d0 * w1[0] + d1 * w2[0], d0 * w1[1] + d1 * w2[1]];
  const A2 = [[2, -1], [-1, 2], [1, 1], [-2, 1], [1, -2], [-1, -1]];     // the six roots of A₂ in fundamental-weight coordinates

  LIVE.add('10.32', {
    title: 'The 240 roots of E8 are colour states: 24 with no charge and 27 for each nonzero word of the tetracode',
    formula: 'roots y ∈ ℤ⁸ (doubled): all yᵢ ≡ y₀ (mod 2), Σyᵢ ≡ 0 (mod 4), Σyᵢ² = 8;  charge in slot i: Σ_k y_k (α_{i,k} − β_{i,k}) mod 3 for the simple roots α_i, β_i of the i-th A₂;  ' +
      'tetracode: (a, b, a + b, a + 2b) over ℤ/3;  state in slot i: (y·α_i/4, y·β_i/4);  3·Σy² = 8·Σ_i (d₀² + d₀d₁ + d₁²)',
    controls: [{k: 'w', label: 'tetracode word', options: names, value: '1120'}, {k: 'r', label: 'root of the word', min: 0, max: 26, step: 1, value: 0}],
    lean: ['RH.ColourGlue.tetracode', 'RH.ColourGlue.colourRoot', 'RH.ColourGlue.slot', 'RH.ColourGlue.pairing', 'RH.ColourGlue.states', 'RH.ColourGlue.roots_states',
      'RH.ColourGlue.card_rootsOf', 'RH.ColourGlue.card_rootsOf_zero', 'RH.ColourGlue.norm_pairing', 'RH.ColourGlue.tetracode_dual', 'RH.GluedGenus.InE8Dbl'],
    draw(v) {
      const w = v.w.split('').map(Number), mine = roots.filter(y => [0, 1, 2, 3].every(i => slot(i, y) === w[i]));
      let ok = roots.length === 240 && inTetra(w);
      // every root's charges are a word; the counts per word
      const byWord = {}; roots.forEach(y => { const c = [0, 1, 2, 3].map(i => slot(i, y)); if (!inTetra(c)) ok = false; byWord[c.join('')] = (byWord[c.join('')] || 0) + 1; });
      WORDS.forEach(u => { const c = byWord[u.join('')] || 0; if (c !== (u.every(x => x === 0) ? 24 : 27)) ok = false; });
      // the pairing is a bijection onto the product of the states (nonzero words), and the norm splits
      const isZero = w.every(x => x === 0), seen = new Set();
      mine.forEach(y => { const d = [0, 1, 2, 3].map(i => pairing(y, i));
        if (3 * y.reduce((s, x) => s + x * x, 0) !== 8 * d.reduce((s, z) => s + quad(z), 0)) ok = false;
        if (!isZero) { d.forEach((z, i) => { if (!STATES[w[i]].some(s => s[0] === z[0] && s[1] === z[1])) ok = false; }); seen.add(d.join(';')); } });
      if (!isZero && seen.size !== 27) ok = false;
      // self-duality of the tetracode, by running over all 81 vectors
      for (let u = 0; u < 81; u++) { const x = [u % 3, (u / 3 | 0) % 3, (u / 9 | 0) % 3, (u / 27 | 0) % 3];
        if (inTetra(x) !== WORDS.every(t => m3(dot(t, x)) === 0)) ok = false; }
      const y = mine[v.r % mine.length], d = [0, 1, 2, 3].map(i => pairing(y, i));
      // four hexagon panels
      let g = '';
      const S = 62;
      for (let i = 0; i < 4; i++) {
        const ox = 90 + 155 * i, oy = 150, P = z => [ox + S * z[0], oy - S * z[1]];
        A2.forEach(r => { const [x1, y1] = P(toXY(r)); g += `<line x1="${ox}" y1="${oy}" x2="${x1.toFixed(1)}" y2="${y1.toFixed(1)}" stroke="var(--grid)"/><circle cx="${x1.toFixed(1)}" cy="${y1.toFixed(1)}" r="2.2" fill="${CM}"/>`; });
        [0, 1, 2].forEach(a => STATES[a].forEach(s => { const [x1, y1] = P(toXY(s)); g += `<circle cx="${x1.toFixed(1)}" cy="${y1.toFixed(1)}" r="${a === w[i] ? 6 : 3}" fill="${a === w[i] ? C1 : 'none'}" stroke="${C1}" stroke-width="1"/>`; }));
        if (isZero) { /* the 24 roots of no charge are the roots of the four A₂ */ }
        else { const [x1, y1] = P(toXY(d[i])); g += `<circle cx="${x1.toFixed(1)}" cy="${y1.toFixed(1)}" r="9" fill="none" stroke="${C2}" stroke-width="2.5"/>`; }
        g += `<text class="k" x="${ox}" y="${oy + 105}" text-anchor="middle">slot ${i + 1}: ${['1', '3', '3̄'][w[i]]}</text>`;
      }
      g += `<text class="k" x="20" y="22">word ${v.w}: ${mine.length} roots${isZero ? ' (the roots of the four A₂, outside the fluxes)' : ' = 3 · 3 · 3 · 1 states'}</text>`;
      g += `<text class="k" x="20" y="285">root ${v.r % mine.length}: y = (${y.join(', ')})  (doubled coordinates)</text>`;
      const svg = `<svg viewBox="0 0 640 300" role="img" aria-label="Colour states of the E8 roots of a tetracode word">${g}</svg>`;
      const rows = [['roots of E8 enumerated', String(roots.length)], ['roots with charges ' + v.w, String(mine.length)],
        ['the 9 words', WORDS.map(u => `${u.join('')}: ${byWord[u.join('')] || 0}`).join(', ')],
        ['states of the shown root', d.map(z => '(' + z.join(', ') + ')').join(' ')], ['240 =', '4·6 + 8·27']];
      return {svg, rows,
        check: [ok, `roots_states, card_rootsOf, card_rootsOf_zero: of the 240 roots enumerated, each has a tetracode word of charges, the zero word has 24 and each of the 8 others 27; ` +
          `for the word ${v.w} the pairing ${isZero ? 'gives norm 0 slots' : 'is a bijection onto the 27 choices of one state per slot'}; norm_pairing: 3Σy² = 8Σ quad at every root of the word; tetracode_dual: a vector of (ℤ/3)⁴ is a word exactly when it is orthogonal to all 9 words`]};
    },
    note: 'Each hexagon is one of the four copies of the root lattice A₂ of SU(3) inside E8: grey are its six roots, open circles the three weights of 3 and of 3̄ and the origin. ' +
      'For the chosen word of the tetracode the filled circles are the flux it puts in each slot, and the red ring is where the chosen root sits: one state in each slot, 3 · 3 · 3 = 27 roots for a word with three nonzero letters. ' +
      'The browser enumerates the 240 roots in doubled coordinates and sorts them by their charges. Lean proves the bijection for every nonzero word (RH.ColourGlue.roots_states) and the counts 24 and 27, so the 240 roots are 4·6 + 8·27 colour states.'
  });
})();
