(() => {
  LIVE.add('10.59', {
    title: 'A column of links in one colour: the floor grows with its length',
    formula: 'cost of turning a column of n links ≤ 4n + 2 plaquettes (not 6n);  drop ≥ m²n²/((4n + 2)(2n + 1 + 1/β));  m ≥ 1 − 8/√β;  n = 1: m²/(18 + 6/β);  n → ∞: m²/8',
    controls: [{k: 'lb', label: 'log₁₀ β', min: 2.0, max: 4, step: 0.01, value: 2.41}, {k: 'n', label: 'column length n', min: 1, max: 60, step: 1, value: 8}],
    lean: ['RH.SharedLink.col_cost', 'RH.SharedLink.column_fraction', 'RH.SharedLink.columnDrop_ge', 'RH.SharedLink.columnDrop_uniform', 'RH.SharedLink.linkDrop_ge_sq', 'RH.SharedLink.meanPlaquette_ge'],
    draw(v) {
      const beta = 10 ** v.lb, m = Math.max(0, 1 - 8 / Math.sqrt(beta)), f = n => m * m * n * n / ((4 * n + 2) * (2 * n + 1 + 1 / beta));
      const ns = Array.from({length: 60}, (_, i) => i + 1), P = plot(0, 61, 0, m * m / 8 * 1.12 + 1e-9, 'column length n', 'floor of the column\'s drop');
      P.line(ns.map(n => [n, f(n)]), C1, 2.5).line([[0, m * m / 8], [61, m * m / 8]], CM, 1, '4 4').text(61, m * m / 8, 'm²/8', 'end', -4, -5)
       .line([[0, 1 / 73], [61, 1 / 73]], CM, 1, '2 3').text(61, 1 / 73, '1/73', 'end', -4, 12).dot(v.n, f(v.n), C2, 5);
      const incr = ns.every((n, i) => i === 0 || f(n) >= f(n - 1) - 1e-15), one = Math.abs(f(1) - m * m / (18 + 6 / beta)) < 1e-15;
      const ok = incr && one && (beta < 256 || f(v.n) >= 1 / 73) && f(v.n) <= m * m / 8;
      return {svg: P.svg('Floor of a column\'s drop'), rows: [['β, m at least', `${fmt(beta, 2)}, ${fmt(m, 5)}`],
        ['cost of turning the column', `${4 * v.n + 2} plaquettes, against ${6 * v.n} for its links one by one`],
        ['floor at n', `${fmt(f(v.n), 6)}; at n = 1 ${fmt(f(1), 6)} = m²/(18 + 6/β)`], ['the limit m²/8', fmt(m * m / 8, 6)]],
        check: [ok, 'the floor rises with n, equals DropSquare\'s one-link floor at n = 1 (linkDrop_ge_sq), stays below m²/8, and from β = 256 is at least 1/73 (columnDrop_uniform)']};
    },
    note: 'Turn n links one above the other together, carrying one colour along the line from the first to the rest. Along one line there is only one way to carry a colour, so the frames agree exactly, the plaquettes between the column\'s links cost nothing, and the column costs 4n + 2 plaquettes instead of 6n. Its drop is then at least m²n²/((4n + 2)(2n + 1 + 1/β)), which grows with the length from the one-link floor toward m²/8, for every β and every lattice size. In a sheet or a cube the ways to carry a colour go round loops, and the frames disagree by the flux through them: what stands between this and a gap at every scale is the field strength itself (computed: about 1.6/β per plane; not proved). The curves use m ≥ 1 − 8/√β.'
  });

  // the tetracode {w₂ = w₀ + w₁, w₃ = w₀ + 2w₁} and the ternary Golay code by its six free letters, as in Lean
  const md = x => ((x % 3) + 3) % 3;
  const tetra = []; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) tetra.push([a, b, md(a + b), md(a + 2 * b)]);
  const golay = c => [c[0], c[1], c[2], c[3], c[4], c[5], md(c[1] + c[2] + c[3] + c[4] + c[5]), md(c[0] + c[2] + 2 * c[3] + 2 * c[4] + c[5]), md(c[0] + c[1] + c[3] + 2 * c[4] + 2 * c[5]),
    md(c[0] + 2 * c[1] + c[2] + c[4] + 2 * c[5]), md(c[0] + 2 * c[1] + 2 * c[2] + c[3] + c[5]), md(c[0] + c[1] + 2 * c[2] + 2 * c[3] + c[4])];
  const gw = []; for (let k = 0; k < 729; k++) { const c = []; let x = k; for (let i = 0; i < 6; i++) { c.push(x % 3); x = Math.floor(x / 3); } gw.push(golay(c)); }
  const wt = w => w.filter(x => x).length;

  LIVE.add('10.59', {
    title: 'The distance of a code is the gap of its colours, and the tetracode heals every single fault',
    formula: 'a state: a place in each crystal; its colours must be a word of the code;  size ≥ number of coloured crystals ≥ the code\'s distance;  tetracode: every word in (ℤ/3)⁴ is at most one fault from exactly one codeword',
    controls: [{k: 'code', label: 'code', options: ['tetracode (4 crystals)', 'ternary Golay (12 crystals)'], value: 'tetracode (4 crystals)'}, {k: 'v', label: 'a word to repair', min: 0, max: 80, step: 1, value: 41}],
    lean: ['RH.ColourGlue.tetracode', 'RH.ColourStack.golay', 'RH.ColourStack.gap_is_distance', 'RH.ColourStack.golay_weights', 'RH.ColourStack.golay_gap', 'RH.ColourStack.tetracode_perfect', 'RH.ColourStack.heals'],
    draw(v) {
      const tet = v.code.startsWith('tetra'), words = tet ? tetra : gw, n = tet ? 4 : 12, dist = {};
      words.forEach(w => { const k = wt(w); dist[k] = (dist[k] || 0) + 1; });
      const ks = Object.keys(dist).map(Number).sort((a, b) => a - b), d = Math.min(...ks.filter(k => k > 0));
      let svg = `<svg viewBox="0 0 640 200" role="img" aria-label="Weights of the code">`; const mx = Math.max(...Object.values(dist));
      ks.forEach((k, i) => { const h = 130 * Math.log(1 + dist[k]) / Math.log(1 + mx), x = 70 + i * 120;
        svg += `<rect x="${x}" y="${160 - h}" width="60" height="${h}" rx="3" fill="${k ? 'var(--matter)' : 'var(--muted)'}"/><text class="k" x="${x + 30}" y="${154 - h}" text-anchor="middle">${dist[k]}</text><text x="${x + 30}" y="178" text-anchor="middle">weight ${k}</text>`; });
      svg += `<text class="k" x="12" y="18">${words.length} words; the lightest coloured state has size ${d}, the code's distance</text></svg>`;
      // repair: the slider is a word of (ℤ/3)⁴
      const u = []; let x = v.v; for (let i = 0; i < 4; i++) { u.push(x % 3); x = Math.floor(x / 3); }
      const near = tetra.filter(w => wt(w.map((y, i) => md(u[i] - y))) <= 1);
      let allPerfect = true; for (let k = 0; k < 81; k++) { const z = []; let y = k; for (let i = 0; i < 4; i++) { z.push(y % 3); y = Math.floor(y / 3); } if (tetra.filter(w => wt(w.map((t, i) => md(z[i] - t))) <= 1).length !== 1) allPerfect = false; }
      const golayOk = dist[0] === 1 && dist[6] === 264 && dist[9] === 440 && dist[12] === 24;
      const ok = tet ? (d === 3 && allPerfect && near.length === 1) : (golayOk && d === 6 && 264 * 729 + 66 * 36 === 194832 && 196560 - 24 * 72 === 194832);
      return {svg, rows: [['weights', ks.map(k => `${k}: ${dist[k]}`).join(', ')], ['distance = the gap of the coloured states', String(d)],
        ['a word of (ℤ/3)⁴ to repair', `${u.join('')} → the codeword ${near.map(w => w.join('')).join(', ')} (one fault at most)`],
        ...(tet ? [] : [['264 · 3⁶ + 66 · 36', `${264 * 729 + 66 * 36} = 196560 − 24 · 72`]])],
        check: [ok, tet ? 'the tetracode has distance 3 (tetracode_gap) and each of the 81 words of (ℤ/3)⁴ is at most one fault from exactly one codeword (tetracode_perfect)'
                        : 'the ternary Golay code has 1, 264, 440, 24 words of weights 0, 6, 9, 12 (golay_weights), so every coloured state has size at least 6 (golay_gap)']};
    },
    note: 'Glue n close-packed crystals and let a code over ℤ/3 say which colours may appear together. A state\'s size is at least the number of its coloured crystals, so the code\'s distance is the gap of its coloured states (gap_is_distance): 3 for the tetracode, as light as a step in a layer, the coloured roots of E₈; 6 for the ternary Golay code. And a code heals faults: with distance d, up to t faulty crystals with 2t < d are repaired, and the tetracode is perfect, every word one fault from exactly one codeword. Conway and Sloane\'s construction of lattices from ternary codes, known; new in the tree is the reading with colours and faults. Not a mass gap of a field: here colour labels a lattice and size is a length.'
  });
})();
