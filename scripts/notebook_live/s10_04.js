(() => {
  // RH.ColourGlue.colourRoot: the simple roots of four orthogonal A₂ in E8, doubled coordinates
  const colourRoot = [
    [[2, -2, 0, 0, 0, 0, 0, 0], [0, 2, -2, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 2, -2, 0, 0, 0], [0, 0, 0, 0, 2, -2, 0, 0]],
    [[-1, -1, -1, -1, -1, -1, 1, 1], [0, 0, 0, 0, 0, 0, -2, -2]],
    [[-1, -1, -1, 1, 1, 1, 1, -1], [0, 0, 0, 0, 0, 0, -2, 2]]];
  const m3 = x => ((x % 3) + 3) % 3, dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  // the 240 roots: doubled vectors with all coordinates of one parity, sum ≡ 0 mod 4, norm 8
  const roots = [];
  (function () {
    const y = new Array(8);
    const rec = (i, R, s, par) => {
      if (i === 8) { if (R === 8 && ((s % 4) + 4) % 4 === 0) roots.push(y.slice()); return; }
      for (let a = -2; a <= 2; a++) { if (((a % 2) + 2) % 2 !== par || R + a * a > 8) continue; y[i] = a; rec(i + 1, R + a * a, s + a, par); }
    };
    rec(0, 0, 0, 0); rec(0, 0, 0, 1);
  })();
  const slot = (i, v) => m3(dot(v, colourRoot[i][0].map((x, k) => x - colourRoot[i][1][k])));
  const pairing = (v, i) => [dot(v, colourRoot[i][0]) / 4, dot(v, colourRoot[i][1]) / 4];
  const states = a => a === 0 ? [[0, 0]] : a === 1 ? [[1, 0], [-1, 1], [0, -1]] : [[-1, 0], [1, -1], [0, 1]];
  const quad = z => z[0] * z[0] + z[0] * z[1] + z[1] * z[1];
  const word = (a, b) => [a, b, m3(a + b), m3(a + 2 * b)];
  const words = []; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) words.push(word(a, b));
  const wname = w => '(' + w.join(', ') + ')';
  const opts = words.map(wname);

  LIVE.add('10.4', {
    title: 'E8 is four colours glued by the tetracode: 240 = 4·6 + 8·27',
    formula: 'doubled coordinates y = 2x; charges Qᵢ(y) = y·(αᵢ − βᵢ) mod 3 for the doubled simple roots (αᵢ, βᵢ) of the four A₂ in colourRoot;  ' +
      'tetracode words (a, b, a + b, a + 2b);  for a word w ≠ 0 the roots with charges w, read by their pairings (y·αᵢ/4, y·βᵢ/4), against ∏ᵢ states(wᵢ)',
    controls: [{k: 'w', label: 'tetracode word', options: opts, value: '(1, 0, 1, 1)'},
      {k: 'j', label: 'root of that word', min: 0, max: 26, step: 1, value: 0}],
    lean: ['RH.ColourGlue.colourRoot', 'RH.ColourGlue.slot', 'RH.ColourGlue.tetracode', 'RH.ColourGlue.slots_mem',
      'RH.ColourGlue.states', 'RH.ColourGlue.roots_states', 'RH.ColourGlue.card_rootsOf', 'RH.ColourGlue.card_rootsOf_zero',
      'RH.ColourGlue.norm_pairing'],
    draw(v) {
      const w = words[opts.indexOf(v.w)], zero = w.every(x => x === 0);
      // every root's charge vector is a word; count the roots of each word
      const count = {}; let allWords = true, normOK = true;
      for (const x of roots) {
        const q = [0, 1, 2, 3].map(i => slot(i, x)), k = wname(q);
        if (!(q[2] === m3(q[0] + q[1]) && q[3] === m3(q[0] + 2 * q[1]))) allWords = false;
        count[k] = (count[k] || 0) + 1;
        const z = [0, 1, 2, 3].map(i => pairing(x, i));
        if (3 * dot(x, x) !== 8 * z.reduce((s, p) => s + quad(p), 0)) normOK = false;
      }
      const okCounts = words.every(u => (count[wname(u)] || 0) === (u.every(x => x === 0) ? 24 : 27)) && roots.length === 240;
      const mine = roots.filter(x => [0, 1, 2, 3].every(i => slot(i, x) === w[i]));
      // roots_states: the map root ↦ (pairings) is one-to-one onto ∏ states(wᵢ)
      let okStates = true;
      if (!zero) {
        const seen = new Set();
        for (const x of mine) {
          const z = [0, 1, 2, 3].map(i => pairing(x, i));
          if (!z.every((p, i) => states(w[i]).some(t => t[0] === p[0] && t[1] === p[1]))) okStates = false;
          seen.add(JSON.stringify(z));
        }
        okStates = okStates && seen.size === mine.length && mine.length === states(w[0]).length * states(w[1]).length * states(w[2]).length * states(w[3]).length;
      }
      const x = mine[v.j % mine.length], zx = [0, 1, 2, 3].map(i => pairing(x, i));
      // the picture: four A₂ weight diagrams, the selected root's state in each slot, and the 9 words with their counts
      const W = 640, H = 300, cx = [90, 240, 390, 540], cy = 120, sc = 34;
      const wt = (p, q) => [p * 1 + q * 0.5, -q * Math.sqrt(3) / 2];   // weight p·ω₁ + q·ω₂ in the plane
      let g = '';
      for (let i = 0; i < 4; i++) {
        const lab = w[i] === 0 ? '1' : w[i] === 1 ? '3' : '3̄';
        g += `<text x="${cx[i]}" y="26" text-anchor="middle" class="k">colour ${i + 1}: charge ${w[i]} · flux ${lab}</text>`;
        const pts = [[0, 0], [1, 0], [-1, 1], [0, -1], [-1, 0], [1, -1], [0, 1]];
        for (const p of pts) { const [a, b] = wt(p[0], p[1]); g += `<circle cx="${cx[i] + sc * a}" cy="${cy + sc * b}" r="3" fill="var(--muted)" opacity="0.5"/>`; }
        for (const p of states(w[i])) { const [a, b] = wt(p[0], p[1]); g += `<circle cx="${cx[i] + sc * a}" cy="${cy + sc * b}" r="6" fill="none" stroke="${C1}" stroke-width="2"/>`; }
        const [a, b] = wt(zx[i][0], zx[i][1]); g += `<circle cx="${cx[i] + sc * a}" cy="${cy + sc * b}" r="5" fill="${C2}"/>`;
      }
      const bx = 60, by = 280, bw = 56;
      words.forEach((u, k) => {
        const c = count[wname(u)] || 0, h = c * 2.2, sel = wname(u) === v.w;
        g += `<rect x="${bx + k * bw}" y="${by - h}" width="${bw - 10}" height="${h}" fill="${sel ? CA : C1}" opacity="${sel ? 0.85 : 0.4}"/>` +
          `<text x="${bx + k * bw + (bw - 10) / 2}" y="${by - h - 4}" text-anchor="middle" class="k">${c}</text>` +
          `<text x="${bx + k * bw + (bw - 10) / 2}" y="${by + 13}" text-anchor="middle" class="k">${u.join('')}</text>`;
      });
      const svg = `<svg viewBox="0 0 ${W} ${H + 18}" role="img" aria-label="tetracode glue of E8">${g}</svg>`;
      const half = y => '(' + y.map(a => (a / 2).toString().replace('-', '−')).join(', ') + ')';
      return {svg, rows: [['roots with this word', mine.length], ['the root x', half(x)],
        ['its pairings (x·α/4, x·β/4) in the four slots', zx.map(p => '(' + p.join(',') + ')').join(' ').replace(/-/g, '−')],
        ['Σ quad(pairing) = 3|y|²/8 (y = 2x)', zx.reduce((s, p) => s + quad(p), 0)], ['240 = 4·6 + 8·27', `${count['(0, 0, 0, 0)']} + 8·27`]],
        check: [allWords && okCounts && normOK && okStates, `slots_mem: the four charges of every one of the 240 roots form a tetracode word; card_rootsOf: 27 roots for each of the 8 words ≠ 0, ` +
          `card_rootsOf_zero: 24 for 0; norm_pairing: 3|x|² = 8 Σ quad on every root` + (zero ? '' : `; roots_states for ${v.w}: the ${mine.length} roots go one to one onto the ${mine.length} choices of a state in each slot`)]};
    },
    note: 'Each hexagon is the weight diagram of one of the four copies of A₂ (the colour group SU(3)) inside E8; the circled weights are the ' +
      'states of the flux 1, 3 or 3̄ that the word puts in that slot, and the red dot is where the chosen root sits. The bars are the ' +
      'number of roots with each of the nine tetracode words (charges written as four digits). All of it is enumerated from the 240 roots ' +
      'in the browser. Lean proves that the charges of every vector of E8 form a word of the tetracode (RH.ColourGlue.slots_mem), and that ' +
      'for each non-zero word the roots are exactly the choices of one state per slot, 27 of them (roots_states, card_rootsOf).'
  });
})();
