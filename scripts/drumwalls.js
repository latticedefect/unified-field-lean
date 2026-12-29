// Panel 7 of unfold.html: drums and walls on the 144 pairs of contacts (RH.DrumWalls, Vendor/Whole/Dec29/DrumWalls/DrumWalls.lean).
// Everything is computed here from the definitions: the twelve contacts, the cube's 48 moves, the ten characters, the dimensions by the trace,
// the walls by the fibre sums, and the pattern of a kind made from one ripple.
(() => {
  const pic = document.getElementById('dwpic'); if (!pic) return;
  const C = [];
  for (let z = 0; z < 3; z++) for (const a of [1, -1]) for (const b of [1, -1]) { const v = [0, 0, 0]; v[(z + 1) % 3] = a; v[(z + 2) % 3] = b; C.push(v); }
  const key = v => v.join(','), IDX = new Map(C.map((v, i) => [key(v), i]));
  const PERMS = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]];
  const G = [];
  for (const p of PERMS) for (let m = 0; m < 8; m++) G.push({ p, s: [m & 1 ? -1 : 1, m & 2 ? -1 : 1, m & 4 ? -1 : 1] });
  const move = (g, v) => [0, 1, 2].map(i => g.s[i] * v[g.p[i]]);
  const A = G.map(g => C.map(v => IDX.get(key(move(g, v)))));
  const opp = C.map(v => IDX.get(key(v.map(x => -x))));
  const prodS = g => g.s[0] * g.s[1] * g.s[2];
  const psign = g => (g.p[1] - g.p[0]) * (g.p[2] - g.p[0]) * (g.p[2] - g.p[1]) / 2;
  const tr = g => [0, 1, 2].reduce((t, i) => t + (g.p[i] === i ? g.s[i] : 0), 0);
  const fx = g => [0, 1, 2].filter(i => g.p[i] === i).length - 1;
  const ps = (a, b, g) => (a ? prodS(g) : 1) * (b ? psign(g) : 1);
  const KINDS = [
    ['no sign', 'A₁g', 1, g => 1], ['sign of the swaps x ↔ y', 'A₂g', 1, g => ps(0, 1, g)], ['sign of the mirrors z → −z', 'A₂u', 1, g => ps(1, 0, g)],
    ['both signs: handedness', 'A₁u', 1, g => ps(1, 1, g)], ['two-fold, even', 'E_g', 2, fx], ['two-fold, odd', 'E_u', 2, g => fx(g) * ps(1, 1, g)],
    ['three-fold', 'T₂g', 3, g => tr(g) * ps(1, 0, g)], ['three-fold, turning', 'T₁g', 3, g => tr(g) * ps(1, 1, g)], ['three-fold: space itself', 'T₁u', 3, tr],
    ['three-fold', 'T₂u', 3, g => tr(g) * ps(0, 1, g)]];
  const fix = A.map(a => a.filter((j, i) => j === i).length);
  const dims = KINDS.map(([, , d, ch]) => d * G.reduce((t, g, i) => t + ch(g) * fix[i] * fix[i], 0) / 48);
  const fibre = (ch, c, c2) => G.reduce((t, g, i) => t + (A[i][c] === c2 ? ch(g) : 0), 0);
  const pinned = KINDS.map(([, , , ch]) => C.every((_, c) => C.every((__, c2) => fibre(ch, c, c2) === 0)));
  // the pattern of a kind made from the ripple (c0 -> b), read from c0: F(y) = sum of chi(g) over the moves with g c0 = c0 and g y = b
  const c0 = IDX.get('1,1,0');
  const pattern = (ch, b) => C.map((_, y) => G.reduce((t, g, i) => t + (A[i][c0] === c0 && A[i][y] === b ? ch(g) : 0), 0));
  // screen: an orthographic view
  const vdir = [0.62, 0.38, 0.69], nv = Math.hypot(...vdir), w0 = vdir.map(x => x / nv);
  let u = [w0[1], -w0[0], 0]; const nu = Math.hypot(...u); u = u.map(x => x / nu);
  const up = [w0[1] * u[2] - w0[2] * u[1], w0[2] * u[0] - w0[0] * u[2], w0[0] * u[1] - w0[1] * u[0]];
  const W = 380, H = 320, S = 105;
  const scr = v => [W / 2 + S * (v[0] * u[0] + v[1] * u[1] + v[2] * u[2]), H / 2 - S * (v[0] * up[0] + v[1] * up[1] + v[2] * up[2]), v[0] * w0[0] + v[1] * w0[1] + v[2] * w0[2]];
  const P = C.map(scr);
  const EDGES = [];
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) { const d = C[i].reduce((t, x, k) => t + (x - C[j][k]) ** 2, 0); if (d === 2) EDGES.push([i, j]); }
  const ksel = document.getElementById('dwk'), bsel = document.getElementById('dwb');
  KINDS.forEach(([n, l, d], k) => { const o = document.createElement('option'); o.value = k; o.textContent = `${l}: ${n} (${dims[k]})`; ksel.appendChild(o); });
  C.forEach((v, j) => { const o = document.createElement('option'); o.value = j; o.textContent = `(${v.join(', ')})` + (j === c0 ? ' back' : j === opp[c0] ? ' straight' : ''); bsel.appendChild(o); });
  ksel.value = 1;
  const firstGood = k => { for (let b = 0; b < 12; b++) if (pattern(KINDS[k][3], b).some(x => x !== 0)) return b; return 0; };
  bsel.value = firstGood(1);
  const fmt = x => (x > 0 ? '+' : '') + x;
  function draw(){
    const k = +ksel.value, b = +bsel.value, F = pattern(KINDS[k][3], b), m = Math.max(1, ...F.map(Math.abs));
    let s = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the twelve contacts and the pattern on them">`;
    for (const [i, j] of EDGES) s += `<line x1="${P[i][0].toFixed(1)}" y1="${P[i][1].toFixed(1)}" x2="${P[j][0].toFixed(1)}" y2="${P[j][1].toFixed(1)}" stroke="var(--line)" stroke-width="1.2"/>`;
    s += `<circle cx="${W / 2}" cy="${H / 2}" r="3" fill="var(--muted)"/>`;
    const order = C.map((_, i) => i).sort((i, j) => P[i][2] - P[j][2]);
    for (const i of order) {
      const [x, y] = P[i], f = F[i], r = 6 + 10 * Math.abs(f) / m;
      if (f === 0) s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="7" fill="var(--panel)" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="2 2"/>`;
      else s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${r.toFixed(1)}" fill="${f > 0 ? 'var(--accent)' : 'var(--open)'}" fill-opacity="0.85" stroke="var(--panel)" stroke-width="2"/>`;
      if (f !== 0) s += `<text x="${x.toFixed(1)}" y="${(y + 4).toFixed(1)}" text-anchor="middle" font-size="11" fill="#fff" font-family="var(--mono)">${fmt(f)}</text>`;
      const tag = i === c0 ? 'back' : i === opp[c0] ? 'straight' : '';
      if (tag) s += `<text x="${(x + 14).toFixed(1)}" y="${(y - 12).toFixed(1)}" font-size="12" fill="var(--ink)">${tag}</text>`;
    }
    s += `<text x="8" y="${H - 8}" font-size="11" fill="var(--muted)">in at (1, 1, 0); hollow = a node, zero</text></svg>`;
    pic.innerHTML = s;
    const [n, l, d] = KINDS[k], zero = F.every(x => x === 0);
    document.getElementById('dwfacts').innerHTML = `<div class="kv"><span>kind</span><b>${l}: ${n}</b><span>fold</span><b>${d}</b>` +
      `<span>dimension</span><b>${dims[k]} of 144</b><span>at the walls</span><b>${pinned[k] ? 'pinned in every pattern' : 'reaches the wall'}</b>` +
      `<span>standing wave</span><b>${d === 1 ? 'yes: every move sends it to ± itself' : 'no: the moves carry it into other patterns'}</b>` +
      `<span>this pattern</span><b>${zero ? 'the ripple has no part of this kind; choose another way out' : `back ${fmt(F[c0])}, straight through ${fmt(F[opp[c0]])}`}</b></div>`;
  }
  ksel.onchange = () => { const k = +ksel.value; if (pattern(KINDS[k][3], +bsel.value).every(x => x === 0)) bsel.value = firstGood(k); draw(); };
  bsel.onchange = draw;
  draw();
  // the ledger of the ten kinds
  let t = '<table class="cd"><tr><th>kind</th><th>fold</th><th>dimension</th><th>at the walls</th><th>standing</th></tr>';
  KINDS.forEach(([n, l, d], k) => { t += `<tr><td style="text-align:left">${l}: ${n}</td><td>${d}</td><td>${dims[k]}</td><td>${pinned[k] ? 'pinned' : 'reaches'}</td><td>${d === 1 ? 'yes' : ''}</td></tr>`; });
  const sum = f => KINDS.reduce((x, kk, k) => x + (f(kk, k) ? dims[k] : 0), 0);
  t += `<tr><th style="text-align:left">pinned</th><th></th><th>${sum((kk, k) => pinned[k])}</th><th></th><th>${sum((kk, k) => pinned[k] && kk[2] === 1)}</th></tr>`;
  t += `<tr><th style="text-align:left">reach the wall</th><th></th><th>${sum((kk, k) => !pinned[k])}</th><th></th><th>${sum((kk, k) => !pinned[k] && kk[2] === 1)}</th></tr></table>`;
  document.getElementById('dwtab').innerHTML = t;
  // 144 squares, one per dimension, by kind
  const cols = 12, sq = 22; let gx = `<svg viewBox="0 0 ${cols * sq} ${12 * sq}" width="100%" role="img" aria-label="144 squares, one for each dimension, by kind">`;
  let n = 0; const order = [1, 2, 3, 5, 7, 0, 4, 6, 8, 9];
  for (const k of order) for (let i = 0; i < dims[k]; i++, n++) {
    const x = (n % cols) * sq, y = Math.floor(n / cols) * sq, st = KINDS[k][2] === 1;
    const fill = pinned[k] ? (st ? 'var(--open)' : 'var(--live)') : (st ? 'var(--accent)' : 'var(--soft)');
    gx += `<rect x="${x + 1}" y="${y + 1}" width="${sq - 2}" height="${sq - 2}" rx="3" fill="${fill}"><title>${KINDS[k][1]}: ${pinned[k] ? 'pinned' : 'reaches the wall'}${st ? ', standing' : ''}</title></rect>`;
  }
  document.getElementById('dwgrid').innerHTML = gx + '</svg>';
  // light and mass: the level-167 equation 1/alpha = 137 + 1/240 + Tr[B (beta - B)^-1], split into the photon's term 3/(beta - 3) and the mass modes' (RH.LightMass)
  const lmTab = document.getElementById('dwlight');
  if (lmTab && typeof D !== 'undefined' && D.levels) {
    const lv = D.levels.find(l => l.q === 167);
    if (lv) {
      const n = lv.n, B = lv.B;
      const steps = beta => { // trace of B (beta I - B)^-1, by Gauss-Jordan
        const M = B.map((r, i) => r.map((x, j) => (i === j ? beta : 0) - x).concat(r.map((_, j) => (i === j ? 1 : 0))));
        for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
          [M[c], M[p]] = [M[p], M[c]]; const d = M[c][c]; for (let j = 0; j < 2 * n; j++) M[c][j] /= d;
          for (let r = 0; r < n; r++) if (r !== c) { const f = M[r][c]; if (f) for (let j = 0; j < 2 * n; j++) M[r][j] -= f * M[c][j]; } }
        let t = 0; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) t += B[i][j] * M[j][n + i]; return t; };
      let beta = 137; for (let k = 0; k < 60; k++) beta = 137 + 1 / 240 + steps(beta);
      const light = 3 / (beta - 3), mass = steps(beta) - light, bm = 137.035999177, need = bm - 137 - 1 / 240 - 3 / (bm - 3), massM = steps(bm) - 3 / (bm - 3);
      const ex = beta - 137, pc = x => (100 * x / ex).toFixed(1) + ' %';
      lmTab.innerHTML = '<table class="cd"><tr><th></th><th>share of 1/α</th><th>of the excess over 137</th></tr>' +
        `<tr><td style="text-align:left">whole channels</td><td>137</td><td></td></tr>` +
        `<tr><td style="text-align:left">the photon hands on, 3/(β − 3)</td><td>${light.toFixed(7)}</td><td>${pc(light)}</td></tr>` +
        `<tr><td style="text-align:left">the 14 mass modes hand on</td><td>${mass.toFixed(7)}</td><td>${pc(mass)}</td></tr>` +
        `<tr><td style="text-align:left">the vacuum's 1/240, put in</td><td>${(1 / 240).toFixed(7)}</td><td>${pc(1 / 240)}</td></tr>` +
        `<tr><th style="text-align:left">the coupling</th><th>${beta.toFixed(7)}</th><th></th></tr>` +
        `<tr><td style="text-align:left">measured (CODATA 2022)</td><td>${bm.toFixed(7)}</td><td></td></tr></table>` +
        `<div class="kv" style="margin-top:8px"><span>to meet it</span><b>the mass modes on ${(100 * need / massM).toFixed(2)} % of the time, photon and 1/240 kept</b></div>`;
    }
  }
  // up the shells: the sites of the close packing within n steps (RH.PlaneJoins.inCuboct), what the 24 turns leave in place (Burnside: the mean number of fixed points)
  const shTab = document.getElementById('dwshells');
  if (shTab) {
    const inC = (n, v) => (v[0] + v[1] + v[2]) % 2 === 0 && v.every(x => Math.abs(x) <= n) && Math.abs(v[0]) + Math.abs(v[1]) + Math.abs(v[2]) <= 2 * n;
    const pts = n => { const L = []; for (let x = -n; x <= n; x++) for (let y = -n; y <= n; y++) for (let z = -n; z <= n; z++) if (inC(n, [x, y, z])) L.push([x, y, z]); return L; };
    const det = g => prodS(g) * psign(g), ROT = G.filter(g => det(g) === 1);
    const same = (u, v) => u[0] === v[0] && u[1] === v[1] && u[2] === v[2];
    const fixOf = (L, g) => L.filter(v => same(move(g, v), v)).length;
    const meanFix = (L, sq) => ROT.reduce((t, g) => t + (sq ? fixOf(L, g) ** 2 : fixOf(L, g)), 0) / 24;
    let rows = '<table class="cd"><tr><th></th><th>points</th><th>patterns the shears leave</th><th>pair patterns</th><th>pair patterns the shears leave</th></tr>';
    for (let n = 1; n <= 3; n++) {
      const sh = pts(n).filter(v => !inC(n - 1, v));
      rows += `<tr><td>shell ${n}</td><td>${sh.length}</td><td>${meanFix(sh, false)}</td><td>${sh.length ** 2}</td><td>${meanFix(sh, true)}</td></tr>`;
    }
    for (let n = 1; n <= 3; n++) { const b = pts(n); const f = meanFix(b, false); rows += `<tr><td>within ${n} step${n > 1 ? 's' : ''}</td><td>${b.length}</td><td>${f} (moved ${b.length - f})</td><td></td><td></td></tr>`; }
    const B3 = pts(3), C1 = pts(1).filter(v => !inC(0, v));
    const ok = ROT.every(g => fixOf(B3, g) === fixOf(C1, g) ** 2 + 3), cen = G.find(g => g.p[0] === 0 && g.p[1] === 1 && g.s.every(x => x === -1));
    shTab.innerHTML = rows + '</table>' + `<div class="kv" style="margin-top:8px"><span>every turn</span><b>sites kept among the 147 = pairs of contacts kept + 3: ${ok ? 'yes, all 24' : 'no'}</b>` +
      `<span>the move through the centre</span><b>keeps ${fixOf(B3, cen)} site, ${fixOf(C1, cen) ** 2} pairs: the mirrors break it</b></div>`;
  }
})();
