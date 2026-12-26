(() => {
  // ---------- the three colours of a layer: quad(u, v) = u² + uv + v², tint = u − v mod 3, heat = e^{−(2π/3) y quad}
  const md3 = n => ((n % 3) + 3) % 3;
  const share = (a, y) => { let s = 0; for (let u = -14; u <= 14; u++) for (let v = -14; v <= 14; v++) if (md3(u - v) === a) s += Math.exp(-(2 * Math.PI / 3) * y * (u * u + u * v + v * v)); return s; };
  const COL = ['var(--muted)', 'var(--matter)', 'var(--hi)'];

  LIVE.add('10.61', {
    title: 'At a hole\'s complex time the flip is the Fourier transform of the three colours: cold confines, heat frees',
    formula: 'share_a(y) = Σ over the places v of colour a in a layer of e^{−πy|v|²};  share₀(1/y) = (y/√3)(share₀ + 2 share₁),  share₁(1/y) = (y/√3)(share₀ − share₁);  at y = 1: share₁/share₀ = (√3 − 1)/2',
    controls: [{k: 'ly', label: 'log₁₀ y', min: -1, max: 1, step: 0.01, value: 0}],
    lean: ['RH.ColourStack.share', 'RH.ColourStack.flip_zero', 'RH.ColourStack.flip_one', 'RH.ColourStack.balanced_share', 'RH.ColourStack.cold_confines', 'RH.ColourStack.hot_frees', 'RH.ColourStack.tetracode_flip'],
    draw(v) {
      const y = 10 ** v.ly, s = [0, 1, 2].map(a => share(a, y)), t = [0, 1, 2].map(a => share(a, 1 / y));
      const f0 = y / Math.sqrt(3) * (s[0] + 2 * s[1]), f1 = y / Math.sqrt(3) * (s[0] - s[1]);
      const W = 640, H = 300, cx = 170, cy = 150, R = 24; let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Colour shares of a layer">`;
      for (let u = -6; u <= 6; u++) for (let w = -6; w <= 6; w++) { const x = cx + R * (u + w / 2), yy = cy - R * 0.866 * w; if (Math.hypot(x - cx, yy - cy) > 140) continue;
        const q = u * u + u * w + w * w, wt = Math.exp(-(2 * Math.PI / 3) * y * q), r = 1.5 + 10.5 * wt ** 0.3;
        svg += `<circle cx="${x.toFixed(1)}" cy="${yy.toFixed(1)}" r="${r.toFixed(2)}" fill="${COL[md3(u - w)]}" fill-opacity="${(0.3 + 0.65 * wt ** 0.3).toFixed(2)}"/>`; }
      svg += `<text class="k" x="${cx}" y="18" text-anchor="middle">one layer, places weighted by e^{−πy|v|²}</text>`;
      const X0 = 350, X1 = 620, Y0 = 250, Y1 = 40, X = l => X0 + (X1 - X0) * (l + 1) / 2, Yr = r => Y0 - (Y0 - Y1) * r;
      svg += `<line x1="${X0}" y1="${Y0}" x2="${X1}" y2="${Y0}" stroke="var(--grid)"/><line x1="${X0}" y1="${Y1}" x2="${X1}" y2="${Y1}" stroke="var(--grid)" stroke-dasharray="3 3"/>`;
      let d = ''; for (let i = 0; i <= 120; i++) { const l = -1 + i / 60, yy = 10 ** l, r = share(1, yy) / share(0, yy); d += (i ? 'L' : 'M') + X(l).toFixed(1) + ' ' + Yr(r).toFixed(1); }
      svg += `<path d="${d}" fill="none" stroke="var(--matter)" stroke-width="2.5"/><line x1="${X(0)}" y1="${Y0}" x2="${X(0)}" y2="${Y1}" stroke="var(--muted)" stroke-dasharray="4 4"/>`;
      svg += `<circle cx="${X(v.ly)}" cy="${Yr(s[1] / s[0])}" r="5.5" fill="var(--hi)" stroke="var(--panel)" stroke-width="2"/>`;
      svg += `<text x="${X0}" y="${Y0 + 16}">y = 0.1, hot</text><text x="${X1}" y="${Y0 + 16}" text-anchor="end">y = 10, cold</text><text x="${X(0) + 4}" y="${Y1 + 14}">y = 1: the corner i</text>` +
        `<text x="${X0}" y="${Y1 - 6}">share₁/share₀ = 1: the three colours alike</text><text class="k" x="${X1}" y="${Yr(s[1] / s[0]) - 10}" text-anchor="end">${fmt(s[1] / s[0], 4)}</text></svg>`;
      const ok = Math.abs(t[0] - f0) < 1e-10 * t[0] && Math.abs(t[1] - f1) < 1e-10 * t[0] && Math.abs(s[1] - s[2]) < 1e-12 && Math.abs(share(1, 1) / share(0, 1) - (Math.sqrt(3) - 1) / 2) < 1e-12;
      return {svg, rows: [['shares of no colour, a colour, its anticolour', `${fmt(s[0], 6)}, ${fmt(s[1], 6)}, ${fmt(s[2], 6)}`],
        ['share₀(1/y): summed, and by the flip', `${fmt(t[0], 9)}, ${fmt(f0, 9)}`], ['share₁(1/y): summed, and by the flip', `${fmt(t[1], 9)}, ${fmt(f1, 9)}`],
        ['share₁/share₀ at y = 1', `${fmt(share(1, 1) / share(0, 1), 9)} = (√3 − 1)/2`]],
        check: [ok, 'the shares at 1/y are the Fourier transform of ℤ/3 applied to the shares at y (flip_zero, flip_one), a colour and its anticolour share alike, and at y = 1 the ratio is (√3 − 1)/2 (balanced_share)']};
    },
    note: 'A layer of the close-packed crystal has its places in three colours. Weight each place by e^{−πy|v|²}, with y a height on the modular axis, as the time of a hole is. The flip y ↦ 1/y, which exchanges a hole\'s spin and its gap, acts on the three colour shares by the Fourier transform of ℤ/3 (Poisson summation, proved from Mathlib\'s). Far up in time, y large, colour is frozen out and the colourless places carry the weight; far down the three colours are alike; the corner i is the balance point, where a colour has (√3 − 1)/2 of the share of no colour. The tetracode and the Golay code keep their form under the flip. This is the theta function of A₂ and MacWilliams\'s identity, known; it is not the deconfinement of quarks.'
  });

  // ---------- E₈: its roots, a Coxeter plane, and the hole as four crystals
  const roots = []; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const si of [1, -1]) for (const sj of [1, -1]) { const r = Array(8).fill(0); r[i] = si; r[j] = sj; roots.push(r); }
  for (let m = 0; m < 256; m++) { let neg = 0; const r = []; for (let i = 0; i < 8; i++) { const s = (m >> i) & 1 ? -0.5 : 0.5; if (s < 0) neg++; r.push(s); } if (neg % 2 === 0) roots.push(r); }
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0), refl = (r, w) => { const c = 2 * dot(w, r) / dot(r, r); return w.map((x, i) => x - c * r[i]); };
  const simple = [[0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5], [1, 1, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1, 1, 0]];
  const cox = w => { let u = w.slice(); for (let k = 7; k >= 0; k--) u = refl(simple[k], u); return u; };
  let Pv = Array(8).fill(0), Qv = Array(8).fill(0); { let w = [1, 0.3, 0.7, 0.1, 0.9, 0.2, 0.5, 0.4]; for (let k = 0; k < 30; k++) { for (let i = 0; i < 8; i++) { Pv[i] += Math.cos(2 * Math.PI * k / 30) * w[i]; Qv[i] += Math.sin(2 * Math.PI * k / 30) * w[i]; } w = cox(w); } }
  { const n = Math.sqrt(dot(Pv, Pv)); Pv = Pv.map(x => x / n); const q = Qv.map((x, i) => x - dot(Qv, Pv) * Pv[i]); const m = Math.sqrt(dot(q, q)); Qv = q.map(x => x / m); }
  const proj = roots.map(r => [dot(r, Pv), dot(r, Qv)]), ringR = [...new Set(proj.map(p => Math.hypot(...p).toFixed(3)))].map(Number).sort((a, b) => a - b);
  const th = y => { const q = Math.exp(-Math.PI * y); let t2 = 0, t3 = 1, t4 = 1; for (let n = 0; n < 60; n++) { t2 += 2 * q ** ((n + 0.5) ** 2); if (n) { t3 += 2 * q ** (n * n); t4 += 2 * (n % 2 ? -1 : 1) * q ** (n * n); } } return [t2, t3, t4]; };

  LIVE.add('10.61', {
    title: 'Every hole is four coloured crystals, and four crystals glued by the tetracode are E₈',
    formula: 'four crystals: Σ_{words w of the tetracode} ∏ share_{w_i}(y) = share₀⁴ + 8 share₀ share₁³ = θ_{E₈}(iy) = ½(θ₂⁸ + θ₃⁸ + θ₄⁸);  for the hole of time y: M⁴ − M²a² + a⁴ = agm(D, M)⁴ · θ_{E₈}(iy)',
    controls: [{k: 'k', label: 'a/M', min: 0.05, max: 0.98, step: 0.005, value: 0.6}],
    lean: ['RH.ColourStack.glue_bijOn', 'RH.ColourStack.crystals_are_E8', 'RH.ColourStack.hole_is_four_crystals', 'RH.ColourStack.every_hole_is_four_crystals', 'RH.ColourStack.universe_is_four_crystals', 'RH.HoleComplexTime.time_formula'],
    draw(v) {
      const M = 1, a = v.k, D = Math.sqrt(1 - a * a), y = agmOf(D, M) / agmOf(a, M), s0 = share(0, y), s1 = share(1, y), four = s0 ** 4 + 8 * s0 * s1 ** 3;
      const [t2, t3, t4] = th(y), jac = 0.5 * (t2 ** 8 + t3 ** 8 + t4 ** 8); let ser = 1; for (let n = 1; n < 60; n++) { let sg = 0; for (let d = 1; d <= n; d++) if (n % d === 0) sg += d ** 3; ser += 240 * sg * Math.exp(-2 * Math.PI * n * y); }
      const quart = M ** 4 - M * M * a * a + a ** 4, rhs = agmOf(D, M) ** 4 * four;
      const W = 640, H = 340, cx = 190, cy = 170, S = 145 / ringR[ringR.length - 1]; let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The roots of E8 in a Coxeter plane">`;
      ringR.forEach(r => { svg += `<circle cx="${cx}" cy="${cy}" r="${(r * S).toFixed(1)}" fill="none" stroke="var(--grid)" stroke-width="0.8"/>`; });
      const tw = 0.5 + 0.5 * Math.tanh(1.5 * Math.log(y));   // the rings turn as the hole's time runs
      proj.forEach(p => { const r = Math.hypot(...p), ring = ringR.findIndex(x => Math.abs(x - r) < 2e-3), ang = Math.atan2(p[1], p[0]) + (ring % 2 ? 1 : -1) * 0.25 * tw;
        svg += `<circle cx="${(cx + S * r * Math.cos(ang)).toFixed(1)}" cy="${(cy + S * r * Math.sin(ang)).toFixed(1)}" r="3.1" fill="${ring % 2 ? 'var(--matter)' : 'var(--hi)'}" fill-opacity="${0.55 + 0.05 * ring}"/>`; });
      svg += `<text class="k" x="${cx}" y="16" text-anchor="middle">the 240 roots of E₈ in its Coxeter plane: 8 rings of 30</text>`;
      const X0 = 380, X1 = 625, Y0 = 290, Y1 = 50, X = l => X0 + (X1 - X0) * (l + 0.6) / 1.4, Yt = t => Y0 - (Y0 - Y1) * Math.log(t) / Math.log(30);
      svg += `<line x1="${X0}" y1="${Y0}" x2="${X1}" y2="${Y0}" stroke="var(--grid)"/>`; let dd = '';
      for (let i = 0; i <= 140; i++) { const l = -0.6 + 1.4 * i / 140, yy = 10 ** l, a_ = share(0, yy), b_ = share(1, yy), f = a_ ** 4 + 8 * a_ * b_ ** 3; dd += (i ? 'L' : 'M') + X(l).toFixed(1) + ' ' + Math.max(Y1, Yt(f)).toFixed(1); }
      svg += `<path d="${dd}" fill="none" stroke="var(--photon)" stroke-width="2.5"/><circle cx="${X(Math.log10(y))}" cy="${Yt(four)}" r="5.5" fill="var(--hi)" stroke="var(--panel)" stroke-width="2"/>` +
        `<text x="${X0}" y="${Y0 + 16}">θ_{E₈}(iy) against log y (log scale)</text><text class="k" x="${X(Math.log10(y)) + 8}" y="${Yt(four) - 8}">the hole: y = ${fmt(y, 3)}</text></svg>`;
      const ok = Math.abs(four - jac) < 1e-9 * four && Math.abs(four - ser) < 1e-9 * four && Math.abs(quart - rhs) < 1e-10;
      return {svg, rows: [['the hole\'s time y = agm(D, M)/agm(a, M)', fmt(y, 6)], ['four crystals: share₀⁴ + 8 share₀ share₁³', fmt(four, 10)],
        ['½(θ₂⁸ + θ₃⁸ + θ₄⁸), and 1 + 240 Σ σ₃(n) e^{−2πny}', `${fmt(jac, 10)}, ${fmt(ser, 10)}`], ['M⁴ − M²a² + a⁴, against agm(D, M)⁴ θ_{E₈}', `${fmt(quart, 10)}, ${fmt(rhs, 10)}`]],
        check: [ok, 'the four glued crystals give the theta function of E₈ (crystals_are_E8), equal to the shell count 240σ₃(n), and for the hole of time y the mass–spin quartic is the fourth power of its size times it (hole_is_four_crystals)']};
    },
    note: 'E₈ is four close-packed crystals whose colours are glued by the tetracode: its vectors are, one for one, their states (glue_bijOn), so the sum over states of the four crystals is the theta function of E₈. For a spinning hole of time y, M⁴ − M²a² + a⁴ is that theta function times the fourth power of the hole\'s size, Gauss\'s mean of M and √(M² − a²): every hole is four coloured crystals. The same number is the height of the stacking peak of a closed universe (universe_is_four_crystals), so the ABC of the universe\'s faces and the ABC of the crystal have one number. The picture is E₈\'s roots projected on a Coxeter plane, eight rings of thirty, turned with the hole\'s time; the identities are known (E₄ from the tetracode), new is that they are a statement about a hole.'
  });

  // ---------- disjoint drops add
  LIVE.add('10.61', {
    title: 'Links that share no plaquette add their drops: the floor of a column grows without bound',
    formula: 'drop(S) = Σ_{l ∈ S} drop(l) for links no two of which share a plaquette;  every link in a carried colour frame: drop ≥ m²/(18 + 6/β);  column of n: ≥ ⌈n/2⌉ m²/(18 + 6/β), against the common turn m²n²/((4n + 2)(2n + 1 + 1/β)) → m²/8',
    controls: [{k: 'lb', label: 'log₁₀ β', min: 2.0, max: 4, step: 0.01, value: 2.41}, {k: 'n', label: 'column length n', min: 1, max: 40, step: 1, value: 12}],
    lean: ['RH.SharedLink.drops_add', 'RH.SharedLink.framed_link_ge', 'RH.SharedLink.columnDrop_grows', 'RH.SharedLink.columnDrop_grows_uniform', 'RH.SharedLink.columnDrop_ge', 'RH.SharedLink.meanPlaquette_ge'],
    draw(v) {
      const beta = 10 ** v.lb, m = Math.max(0, 1 - 8 / Math.sqrt(beta)), one = m * m / (18 + 6 / beta), add = n => Math.ceil(n / 2) * one, common = n => m * m * n * n / ((4 * n + 2) * (2 * n + 1 + 1 / beta));
      const ns = Array.from({length: 40}, (_, i) => i + 1);
      const P = plot(0, 41, 0, Math.max(add(40) * 1.1, m * m / 8 * 1.2) + 1e-9, 'column length n', 'floor of the column\'s drop');
      P.line(ns.map(n => [n, add(n)]), C1, 2.5).line(ns.map(n => [n, common(n)]), C2, 2).line([[0, m * m / 8], [41, m * m / 8]], CM, 1, '4 4').text(41, m * m / 8, 'm²/8: one common turn levels off', 'end', -4, -6)
       .dot(v.n, add(v.n), C1, 5).text(41, add(40), 'every second link, added', 'end', -6, -8);
      let raw = ''; for (let j = 0; j < v.n; j++) raw += `<rect x="${(P.X(j + 1) - 3).toFixed(1)}" y="${(P.Y(0) - 14).toFixed(1)}" width="6" height="10" rx="2" fill="${j % 2 === 0 ? 'var(--matter)' : 'var(--grid)'}"/>`;
      P.raw(raw);
      const ok = ns.every((n, i) => i === 0 || add(n) >= add(n - 1)) && (beta < 256 || add(v.n) >= Math.ceil(v.n / 2) / 73) && add(40) > m * m / 8;
      return {svg: P.svg('Adding drops along a column'), rows: [['β, m at least', `${fmt(beta, 2)}, ${fmt(m, 5)}`], ['one link in its frame', fmt(one, 6)],
        [`column of ${v.n}: added floor, common-turn floor`, `${fmt(add(v.n), 5)}, ${fmt(common(v.n), 5)}`], ['the file\'s computation on 6⁴ and 8⁴', 'about 0.32 n at weak coupling (not proved)']],
        check: [ok, 'the added floor ⌈n/2⌉m²/(18 + 6/β) rises with n past the common turn\'s ceiling m²/8, and from β = 256 it is at least ⌈n/2⌉/73 (columnDrop_grows, columnDrop_grows_uniform)']};
    },
    note: 'Average two links that share no plaquette: held apart by the others, they do not feel each other, and the drop of the pair is exactly the sum of the two drops (drops_add). In a colour frame that the other links carry, each link\'s drop is at least m²/(18 + 6/β), so a column of n links drops at least ⌈n/2⌉ times that: every second link. One common turn of the column levels off at m²/8; added link by link the floor grows without bound, at every coupling and on every lattice size. All of this is one step from the finest links: the coarse links left after it do share what was averaged, so the drop at the next spacing is open, and no gap follows.'
  });

  // ---------- the index of a bench is the number of times its ray crosses the axis
  function jacobiEig(A) { const n = A.length, a = A.map(r => r.slice());
    for (let sweep = 0; sweep < 60; sweep++) { let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] ** 2; if (off < 1e-22) break;
      for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) { if (Math.abs(a[p][q]) < 1e-300) continue; const tt = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(tt || 1) / (Math.abs(tt) + Math.sqrt(tt * tt + 1)), c = 1 / Math.sqrt(t * t + 1), s = t * c;
        for (let k = 0; k < n; k++) { const akp = a[k][p], akq = a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq; }
        for (let k = 0; k < n; k++) { const apk = a[p][k], aqk = a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk; } } }
    return a.map((r, i) => r[i]).sort((x, y) => x - y); }

  LIVE.add('10.61', {
    title: 'The index of every bench is the number of times its ray crosses the axis',
    formula: 'lens powers c_k;  ray heights y₀ = 0, y₁ = 1, y_{j+2} = c_j y_{j+1} − y_j;  chain form Σ_{j<K}(c_j x_j² − 2x_j x_{j+1});  negative squares = sign changes of y₁, …, y_{K+1};  adding s: the index falls to 0',
    controls: [{k: 'K', label: 'lenses K', min: 3, max: 24, step: 1, value: 14}, {k: 'c', label: 'mean power c', min: -0.5, max: 2.6, step: 0.01, value: 1.4},
               {k: 'spread', label: 'spread of powers', min: 0, max: 1.5, step: 0.01, value: 0.4}, {k: 's', label: 'shift s', min: 0, max: 4, step: 0.01, value: 0}],
    lean: ['RH.LensSturm.solR', 'RH.LensSturm.bench_sol', 'RH.LensSturm.chain_ldl', 'RH.LensSturm.chain_index', 'RH.LensSturm.shift_antitone', 'RH.LensSturm.lap_index_moves', 'RH.LensLaps.chainForm'],
    draw(v) {
      const K = v.K; let seed = 4242; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
      const c = Array.from({length: K}, () => v.c + v.spread * (2 * rnd() - 1) + v.s), y = [0, 1]; for (let j = 0; j < K; j++) y.push(c[j] * y[j + 1] - y[j]);
      const hs = y.slice(1, K + 2); let changes = 0; for (let j = 0; j + 1 < hs.length; j++) if (hs[j] * hs[j + 1] < 0) changes++;
      const A = Array.from({length: K}, (_, i) => Array.from({length: K}, (_, j) => i === j ? c[i] : Math.abs(i - j) === 1 ? -1 : 0)), ev = jacobiEig(A), neg = ev.filter(x => x < 0).length;
      const zero = hs.some(x => Math.abs(x) < 1e-9);
      const W = 640, H = 330, X0 = 40, X1 = 600, Yc = 120, sc = 80 / Math.max(1, ...hs.map(Math.abs)); let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="A bench of lenses and its ray">`;
      svg += `<line x1="${X0 - 20}" y1="${Yc}" x2="${X1 + 20}" y2="${Yc}" stroke="var(--grid)"/>`;
      const X = j => X0 + (X1 - X0) * j / (K + 1);
      c.forEach((p, j) => { const h = 18 + 14 * Math.min(2.5, Math.abs(p)); svg += `<ellipse cx="${X(j + 1)}" cy="${Yc}" rx="${(2.5 + 2 * Math.min(2.5, Math.abs(p))).toFixed(1)}" ry="${h.toFixed(1)}" fill="${p > 0 ? 'var(--photon)' : 'var(--hi)'}" fill-opacity="0.16" stroke="${p > 0 ? 'var(--photon)' : 'var(--hi)'}" stroke-opacity="0.6"/>`; });
      let d = ''; y.slice(0, K + 2).forEach((h, j) => { d += (j ? 'L' : 'M') + X(j).toFixed(1) + ' ' + (Yc - sc * h).toFixed(1); });
      svg += `<path d="${d}" fill="none" stroke="var(--matter)" stroke-width="2.5"/>`;
      for (let j = 0; j + 1 < hs.length; j++) if (hs[j] * hs[j + 1] < 0) { const t = hs[j] / (hs[j] - hs[j + 1]), xx = X(j + 1) + t * (X(j + 2) - X(j + 1)); svg += `<circle cx="${xx.toFixed(1)}" cy="${Yc}" r="5" fill="var(--hi)" stroke="var(--panel)" stroke-width="2"/>`; }
      svg += `<text class="k" x="${X0}" y="20">the ray through ${K} lenses crosses the axis ${changes} time${changes === 1 ? '' : 's'} (red dots)</text>`;
      const L0 = 60, L1 = 600, Ly = 275, lo = Math.min(-1, ev[0]) - 0.2, hi = Math.max(1, ev[ev.length - 1]) + 0.2, E = x => L0 + (L1 - L0) * (x - lo) / (hi - lo);
      svg += `<line x1="${L0}" y1="${Ly}" x2="${L1}" y2="${Ly}" stroke="var(--grid)"/><line x1="${E(0)}" y1="${Ly - 12}" x2="${E(0)}" y2="${Ly + 12}" stroke="var(--muted)"/><text x="${E(0)}" y="${Ly + 26}" text-anchor="middle">0</text>`;
      ev.forEach(x => { svg += `<circle cx="${E(x).toFixed(1)}" cy="${Ly}" r="4.5" fill="${x < 0 ? 'var(--hi)' : 'var(--photon)'}" fill-opacity="0.85"/>`; });
      svg += `<text class="k" x="${L0}" y="${Ly - 18}">the chain's eigenvalues, by Jacobi rotations: ${neg} negative</text></svg>`;
      const det = ev.reduce((p, x) => p * x, 1);
      return {svg, rows: [['lens powers (with the shift s)', c.map(p => fmt(p, 2)).join(', ')], ['ray heights y₁ … y_{K+1}', hs.map(h => fmt(h, 2)).join(', ')],
        ['sign changes of the heights', String(changes)], ['negative eigenvalues of the chain', String(neg)], ['determinant = y_{K+1}', `${fmt(hs[hs.length - 1], 5)}, against the product of eigenvalues ${fmt(det, 5)}`]],
        check: [zero || (neg === changes && Math.abs(det - hs[hs.length - 1]) < 1e-6 * Math.max(1, Math.abs(hs[hs.length - 1]))),
                zero ? 'a height is 0 here: the count needs the heights off the axis (chain_index\'s hypothesis), so it is not tested at this point' : 'the number of negative eigenvalues, found by Jacobi rotations, is the number of sign changes of the ray\'s heights (chain_index), and the determinant is the last height (Gel\'fand and Yaglom)']};
    },
    note: 'A chain of thin lenses carries a ray whose heights obey y_{j+2} = c_j y_{j+1} − y_j, and its quadratic form has exactly as many negative squares as there are places where the ray crosses the axis: Jacobi and Sturm\'s count, the discrete Morse index theorem, in optics the Gouy phase. Each focus is one negative direction. Raise the shift s: every lens grows stronger in the form, the index can only fall (shift_antitone), and on the row of a triangulation taken m times around it falls from m to 0 (lap_index_moves). The eigenvalues are computed here independently by Jacobi rotations; the count is Lean\'s.'
  });

  // ---------- Kerr's curvature across the meridian
  LIVE.add('10.61', {
    title: 'Kerr\'s curvature across the meridian: 48 Re Ψ₂², the ring, the horizons and the ergosurface',
    formula: 'K = R_{abcd}R^{abcd} = 48 Re Ψ₂²,  Ψ₂ = −M/(r − ia cos θ)³ = 48M²(r⁶ − 15r⁴a²cos²θ + 15r²a⁴cos⁴θ − a⁶cos⁶θ)/(r² + a²cos²θ)⁶;  drawn at x = √(r² + a²) sin θ, z = r cos θ',
    controls: [{k: 'a', label: 'spin a/M', min: 0, max: 1.3, step: 0.005, value: 0.8}],
    lean: ['RH.ColeyProblems.weyl_sq_re', 'RH.ColeyProblems.kerr_kretschmann_weyl', 'RH.ColeyProblems.kretschmann_invariant', 'RH.ColeyProblems.penrose_kerr_komar', 'RH.ColeyProblems.kerr_censorship', 'RH.HoleComplexTime.weyl'],
    draw(v) {
      const M = 1, a = v.a, K = (r, c) => 48 * M * M * (r ** 6 - 15 * r ** 4 * a * a * c * c + 15 * r * r * a ** 4 * c ** 4 - a ** 6 * c ** 6) / (r * r + a * a * c * c) ** 6;
      const Kc = (r, c) => { const z = [r, -a * c], z3 = [z[0] ** 3 - 3 * z[0] * z[1] ** 2, 3 * z[0] ** 2 * z[1] - z[1] ** 3], d = z3[0] ** 2 + z3[1] ** 2, psi = [-M * z3[0] / d, M * z3[1] / d]; return 48 * (psi[0] ** 2 - psi[1] ** 2); };
      const W = 640, H = 330, N = 84, ext = 3.2, cx = 230, cz = 165, S = 150 / ext; let svg = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Kretschmann scalar of Kerr">`;
      const cell = 2 * ext / N * S; let worst = 0;
      const pal = t => { const u = Math.max(-1, Math.min(1, t)), mid = [150, 155, 162], neg = [37, 125, 224], pos = [244, 114, 48], e = u < 0 ? neg : pos, w = Math.abs(u);
        return `rgb(${Math.round(mid[0] + (e[0] - mid[0]) * w)},${Math.round(mid[1] + (e[1] - mid[1]) * w)},${Math.round(mid[2] + (e[2] - mid[2]) * w)})`; };
      for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) { const x = -ext + (i + 0.5) * 2 * ext / N, z = ext - (j + 0.5) * 2 * ext / N, X = Math.abs(x);
        const b = X * X + z * z - a * a, r = Math.sqrt((b + Math.sqrt(b * b + 4 * a * a * z * z)) / 2), c = r > 1e-9 ? z / r : 0;
        if (r < 0.12 && Math.abs(c) < 0.2) continue;
        const k = K(r, c); worst = Math.max(worst, Math.abs(k - Kc(r, c)) / Math.max(1, Math.abs(k)));
        svg += `<rect x="${(cx + x * S - cell / 2).toFixed(1)}" y="${(cz - z * S - cell / 2).toFixed(1)}" width="${(cell + 0.6).toFixed(1)}" height="${(cell + 0.6).toFixed(1)}" fill="${pal(Math.sign(k) * Math.log10(1 + Math.abs(k)) / 2.2)}"/>`; }
      const curve = rr => { let d = ''; for (let t = 0; t <= 120; t++) { const th_ = Math.PI * t / 120, R = typeof rr === 'function' ? rr(th_) : rr, x = Math.sqrt(R * R + a * a) * Math.sin(th_), z = R * Math.cos(th_); d += (t ? 'L' : 'M') + (cx + x * S).toFixed(1) + ' ' + (cz - z * S).toFixed(1); }
        for (let t = 120; t >= 0; t--) { const th_ = Math.PI * t / 120, R = typeof rr === 'function' ? rr(th_) : rr, x = -Math.sqrt(R * R + a * a) * Math.sin(th_), z = R * Math.cos(th_); d += 'L' + (cx + x * S).toFixed(1) + ' ' + (cz - z * S).toFixed(1); } return d; };
      const hor = a <= M, D = hor ? Math.sqrt(M * M - a * a) : 0, rp = M + D, rm = M - D;
      if (hor) { svg += `<path d="${curve(rp)}" fill="none" stroke="var(--ink)" stroke-width="2"/><path d="${curve(rm)}" fill="none" stroke="var(--ink)" stroke-width="1.2" stroke-dasharray="4 3"/>`;
        svg += `<path d="${curve(t => M + Math.sqrt(Math.max(0, M * M - a * a * Math.cos(t) ** 2)))}" fill="none" stroke="var(--photon)" stroke-width="1.6" stroke-dasharray="6 3"/>`; }
      svg += `<line x1="${cx - a * S}" y1="${cz}" x2="${cx + a * S}" y2="${cz}" stroke="var(--ink)" stroke-width="3"/>`;
      const A = hor ? 4 * Math.PI * (rp * rp + a * a) : NaN;
      svg += `<text class="k" x="420" y="40">${hor ? 'outer horizon (solid), inner (dashed)' : 'no horizon: the ring is naked'}</text>${hor ? '<text class="k" x="420" y="60">ergosurface: dashed, green</text>' : ''}<text class="k" x="420" y="80">ring singularity r = 0, θ = π/2: black bar</text>` +
        `<text x="420" y="110">orange: K &gt; 0, blue: K &lt; 0</text><text x="420" y="128">(sign · log₁₀(1 + |K|))</text></svg>`;
      const pen = hor ? (8 * Math.PI * M * M <= A + 1e-12 && A <= 16 * Math.PI * M * M + 1e-12 && (a > 0 || Math.abs(A - 16 * Math.PI) < 1e-12)) : true;
      return {svg, rows: [['spin a/M', fmt(a, 3)], ['horizons r±', hor ? `${fmt(rp, 4)}, ${fmt(rm, 4)}` : 'none: a > M'], ['area A against 8πM² and 16πM²', hor ? `${fmt(A, 4)} in [${fmt(8 * Math.PI, 4)}, ${fmt(16 * Math.PI, 4)}]` : '—'],
        ['K from the polynomial against 48 Re Ψ₂² computed in ℂ', `agree to ${worst.toExponential(1)} (relative) on the grid`]],
        check: [worst < 1e-9 && pen, 'the Kretschmann polynomial equals 48 Re Ψ₂² at every grid point (weyl_sq_re, kerr_kretschmann_weyl), and with horizons the area lies between 8πM² and 16πM², at the top only without spin (penrose_kerr_komar); past a = M there is no horizon (kerr_censorship)']};
    },
    note: 'Kerr\'s metric carries its own curvature invariant: the Kretschmann scalar R_{abcd}R^{abcd}, unchanged by every change of coordinates, is 48 Re Ψ₂² with Newman and Penrose\'s Weyl scalar. The picture is the meridian, in coordinates where the ring singularity is the black bar: the curvature changes sign near the ring, and the horizons and the ergosurface sit outside it. Move the spin past a = M: the horizons merge and vanish, and the ring is left naked, which is where censorship on Kerr stops (kerr_censorship). The area of the outer horizon lies between 8πM² and 16πM², the Penrose inequality on Kerr with the mass as the Komar integral (10.60).'
  });

  // ---------- the Gauss map relaxes to its measure
  LIVE.add('10.61', {
    title: 'The Gauss map forgets where it started: Lebesgue measure relaxes to Gauss\'s at the rate (5/6)ⁿ',
    formula: 'T(x) = frac(1/x);  the density of Tⁿ from Lebesgue measure: ρ_{n+1}(x) = Σ_k ρ_n(1/(k + x))/(k + x)²;  |Lebesgue(T⁻ⁿ[0, t]) − log₂(1 + t)| ≤ (5/6)ⁿ log 2',
    controls: [{k: 'n', label: 'steps n', min: 0, max: 12, step: 1, value: 2}],
    lean: ['RH.BilliardBound.gaussMap', 'RH.BilliardBound.gaussMeasure', 'RH.GravityLaw.GaussErgodic.gauss_kuzmin', 'RH.GravityLaw.GaussErgodic.gauss_ergodic', 'RH.ColeyProblems.bs2B_gauss', 'RH.ColeyProblems.bs3_mixmaster'],
    draw(v) {
      const G = 400, xs = Array.from({length: G + 1}, (_, i) => i / G); let rho = xs.map(() => 1);
      const interp = (f, x) => { const u = x * G, i = Math.min(G - 1, Math.floor(u)), t = u - i; return f[i] * (1 - t) + f[i + 1] * t; };
      const step = f => xs.map(x => { let s = 0; for (let k = 1; k <= 3000; k++) s += interp(f, 1 / (k + x)) / (k + x) ** 2; return s + interp(f, 0) / (3000.5 + x); });
      const hist = [rho]; for (let n = 0; n < v.n; n++) { rho = step(rho); hist.push(rho); }
      const gauss = x => 1 / ((1 + x) * Math.LN2);
      const P = plot(0, 1, 0, 1.8, 'x', 'density of Tⁿ from Lebesgue measure');
      hist.forEach((f, n) => { if (n < hist.length - 1) P.line(xs.map((x, i) => [x, f[i]]), CM, 1, '2 3'); });
      P.line(xs.map(x => [x, gauss(x)]), C3, 2, '6 3').line(xs.map((x, i) => [x, rho[i]]), C1, 2.5).text(0.02, gauss(0.02), 'Gauss: 1/((1 + x) log 2)', 'start', 6, -8);
      let F = 0, worst = 0; for (let i = 1; i <= G; i++) { F += (rho[i - 1] + rho[i]) / (2 * G); worst = Math.max(worst, Math.abs(F - Math.log2(1 + xs[i]))); }
      const bound = (5 / 6) ** v.n * Math.LN2;
      return {svg: P.svg('Relaxation of the Gauss map'), rows: [['steps n', String(v.n)], ['largest gap |F_n(t) − log₂(1 + t)|', worst.toExponential(3)], ['the bound (5/6)ⁿ log 2', bound.toExponential(3)],
        ['total mass of the density', fmt(F, 6)]],
        check: [worst <= bound + 2e-4 && Math.abs(F - 1) < 2e-3, 'the law of Tⁿ from Lebesgue measure is within (5/6)ⁿ log 2 of Gauss\'s measure on every interval [0, t] (gauss_kuzmin; computed by the transfer operator on 400 points)']};
    },
    note: 'The Gauss map x ↦ frac(1/x) runs the Kasner epochs of a universe approaching its singularity (10.8\'s billiard). Started from Lebesgue measure, the law of its n-th step is the density drawn in blue, the earlier steps grey; it relaxes to Gauss\'s density 1/((1 + x) log 2), dashed, within (5/6)ⁿ log 2 on every set: Simon\'s BS2(B), approach to equilibrium, on this class (bs2B_gauss, 10.60). With the ergodic billiard and the Gauss–Kuzmin statistics of the eras it is BS3 on the Mixmaster class. The densities are computed here by the transfer operator.'
  });
})();
