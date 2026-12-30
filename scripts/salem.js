// "From E₈ to E₁₀: the turn becomes a stretch" on unfold.html (RH.LehmerMahler, Vendor/Whole/Dec29/LehmerMahler/).
// Everything is computed here from the definition (x − 1)E_n(x) = x^(n−2)(x³ − x − 1) + x³ + x² − 1 (RH.LehmerMahler.En_mul): the
// coefficients, the roots (Durand–Kerner), how many lie on the unit circle, and the Mahler measure, the product of max(1, |root|).
(() => {
  if (!$('lmroots')) return;
  const NAME = {3: 'A₂ × A₁', 4: 'A₄', 5: 'D₅', 9: 'the affine E₈', 10: 'the star T(2, 3, 7)'};
  const SUB = n => String(n).split('').map(d => '₀₁₂₃₄₅₆₇₈₉'[+d]).join('');
  // coefficients of E_n, highest degree first: divide x^(n+1) − x^(n−1) − x^(n−2) + x³ + x² − 1 by x − 1
  const coeffs = n => { const c = Array(n + 2).fill(0), add = (d, v) => { c[n + 1 - d] += v; };
    add(n + 1, 1); add(n - 1, -1); add(n - 2, -1); add(3, 1); add(2, 1); add(0, -1);
    const q = []; let acc = 0; for (let i = 0; i < c.length - 1; i++) { acc += c[i]; q.push(acc); } return q; };
  // complex arithmetic on pairs
  const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
  const div = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const ev = (c, z) => c.reduce((s, a) => { const t = mul(s, z); return [t[0] + a, t[1]]; }, [0, 0]);
  const roots = c => { const d = c.length - 1; let z = Array.from({length: d}, (_, k) => [0.9 * Math.cos(2 * Math.PI * k / d + 0.4), 0.9 * Math.sin(2 * Math.PI * k / d + 0.4)]);
    for (let it = 0; it < 3000; it++) { let mv = 0; z = z.map((zi, i) => { let den = [1, 0]; z.forEach((zj, j) => { if (j !== i) den = mul(den, sub(zi, zj)); });
      const st = div(ev(c, zi), den); mv = Math.max(mv, Math.hypot(st[0], st[1])); return sub(zi, st); }); if (mv < 1e-15) break; }
    return z; };
  const ON = 1e-5; // a root counts as on the circle when its modulus is within this of 1 (the double root 1 of E₉ converges to about 1e−8)
  const DATA = {}; for (let n = 3; n <= 30; n++) { const c = coeffs(n), z = roots(c), m = z.map(w => Math.hypot(w[0], w[1]));
    DATA[n] = {c, z, m, M: m.reduce((s, r) => s * Math.max(1, r), 1), off: m.filter(r => Math.abs(r - 1) > ON).length}; }
  const LAM = DATA[10].M, PLASTIC = (() => { let x = 1.3; for (let i = 0; i < 60; i++) x -= (x * x * x - x - 1) / (3 * x * x - 1); return x; })();
  const poly = c => c.map((a, i) => [a, c.length - 1 - i]).filter(([a]) => a).map(([a, d], k) => `${a < 0 ? (k ? ' − ' : '−') : (k ? ' + ' : '')}${Math.abs(a) === 1 && d ? '' : Math.abs(a)}${d ? 'x' : ''}${d > 1 ? String(d).split('').map(e => '⁰¹²³⁴⁵⁶⁷⁸⁹'[+e]).join('') : ''}`).join('');
  const ST = {n: 10};
  function drawRoots() { const n = ST.n, Dn = DATA[n], W = 420, H = 420, R = 120, cx = W / 2, cy = H / 2, sc = v => v * R;
    let s = `<g class="ax"><line x1="14" y1="${cy}" x2="${W - 14}" y2="${cy}"/><line x1="${cx}" y1="14" x2="${cx}" y2="${H - 14}"/></g>`;
    s += `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--muted)" stroke-width="1.4"/><text x="${cx + R * 0.72}" y="${cy - R * 0.72 - 6}" font-size="11.5" fill="var(--muted)">|x| = 1</text>`;
    s += `<circle cx="${cx}" cy="${cy}" r="${sc(PLASTIC)}" fill="none" stroke="var(--muted)" stroke-dasharray="3 4" stroke-width="1"/>`;
    Dn.z.forEach((w, i) => { const r = Dn.m[i], on = Math.abs(r - 1) <= ON, x = cx + sc(w[0]), y = cy - sc(w[1]);
      const tip = `x = ${w[0].toFixed(5)} ${w[1] < 0 ? '−' : '+'} ${Math.abs(w[1]).toFixed(5)}i<br>|x| = ${r.toFixed(6)}${on ? ', on the circle' : r > 1 ? ', outside: the stretch' : ', inside: the shrink'}`;
      s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${on ? 5 : 7}" fill="${on ? 'var(--accent)' : 'var(--open)'}" stroke="var(--panel)" stroke-width="2" data-tip="${tip}"/>`; });
    const big = Dn.z.map((w, i) => [w, Dn.m[i]]).filter(([w, r]) => r > 1 + ON);
    big.forEach(([w, r]) => { s += `<text x="${(cx + sc(w[0]) + 10).toFixed(1)}" y="${(cy - sc(w[1]) - 10).toFixed(1)}" font-size="12.5" fill="var(--ink)">${r.toFixed(5)}</text>`; });
    $('lmroots').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the ${n} roots of E${SUB(n)} in the complex plane, with the unit circle">${s}</svg>`;
    $('lmrcap').textContent = `The ${n} roots of E${SUB(n)}${NAME[n] ? ' (' + NAME[n] + ')' : ''}. Dashed: |x| = ${PLASTIC.toFixed(4)}, the real root of x³ = x + 1`;
    const kind = n <= 8 ? 'every root a root of unity: the element turns, and has finite order' : n === 9 ? 'every root on the circle, 1 twice: the element shears, of infinite order' : 'two roots off the circle, λₙ and 1/λₙ: the element stretches one direction and shrinks another';
    $('lmfacts').innerHTML = `<div class="kv"><span>E${SUB(n)}(x)</span><b>${poly(Dn.c)}</b><span>on the circle</span><b>${n - Dn.off} of ${n}</b><span>the element</span><b>${kind}</b>`
      + `<span>Mahler measure</span><b>${Dn.M.toFixed(8)}${n === 10 ? ' = λ, Lehmer’s number' : n > 10 ? ` ≥ λ = ${LAM.toFixed(8)}` : ''}</b></div>`;
    $('lmroots').dataset.off = Dn.off; $('lmroots').dataset.m = Dn.M; }
  function drawMeasure() { const W = 520, H = 300, m = {l: 54, r: 18, t: 16, b: 44}, X0 = 2.5, X1 = 30.5, Y0 = 0.95, Y1 = 1.36,
    fx = v => m.l + (v - X0) / (X1 - X0) * (W - m.l - m.r), fy = v => H - m.b - (v - Y0) / (Y1 - Y0) * (H - m.t - m.b);
    let s = '<g class="ax">'; [1, 1.1, 1.2, 1.3].forEach(y => { s += `<line x1="${m.l}" y1="${fy(y)}" x2="${W - m.r}" y2="${fy(y)}"/><text x="${m.l - 8}" y="${fy(y) + 4}" text-anchor="end">${y.toFixed(1)}</text>`; });
    for (let n = 4; n <= 30; n += 2) s += `<text x="${fx(n)}" y="${H - m.b + 16}" text-anchor="middle">${n}</text>`;
    s += `<text class="lab" x="${(m.l + W - m.r) / 2}" y="${H - 6}" text-anchor="middle">n, the diagram Eₙ</text><text class="lab" transform="translate(13,${(m.t + H - m.b) / 2}) rotate(-90)" text-anchor="middle">Mahler measure of Eₙ</text></g>`;
    s += `<line x1="${m.l}" y1="${fy(LAM)}" x2="${W - m.r}" y2="${fy(LAM)}" stroke="var(--open)" stroke-dasharray="5 4"/><text x="${W - m.r - 4}" y="${fy(LAM) + 15}" text-anchor="end" font-size="12" fill="var(--ink)">λ = ${LAM.toFixed(5)}</text>`;
    s += `<line x1="${m.l}" y1="${fy(PLASTIC)}" x2="${W - m.r}" y2="${fy(PLASTIC)}" stroke="var(--muted)" stroke-dasharray="2 4"/><text x="${m.l + 6}" y="${fy(PLASTIC) - 6}" text-anchor="start" font-size="12" fill="var(--muted)">x³ = x + 1: ${PLASTIC.toFixed(5)}, the limit</text>`;
    for (let n = 3; n <= 30; n++) { const M = DATA[n].M, sel = n === ST.n;
      s += `<circle cx="${fx(n).toFixed(1)}" cy="${fy(M).toFixed(1)}" r="${sel ? 7 : 4.5}" fill="${M > 1 + 1e-9 ? 'var(--open)' : 'var(--accent)'}" fill-opacity="${sel ? 1 : .75}" stroke="${sel ? 'var(--ink)' : 'var(--panel)'}" stroke-width="2" data-tip="E${SUB(n)}${NAME[n] ? ' (' + NAME[n] + ')' : ''}<br>Mahler measure ${M.toFixed(8)}"/>`; }
    $('lmmeas').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the Mahler measure of E_n for n from 3 to 30: 1 up to E9, Lehmer's number at E10, then rising towards the real root of x cubed = x + 1">${s}</svg>`;
    $('lmmeas').dataset.ok = [3, 4, 5, 6, 7, 8, 9].every(n => Math.abs(DATA[n].M - 1) < 1e-6) && [...Array(21).keys()].map(k => k + 10).every(n => DATA[n].M >= LAM - 1e-9 && DATA[n].off === 2); }
  const draw = () => { $('lmnv').textContent = ST.n; drawRoots(); drawMeasure(); };
  $('lmn').addEventListener('input', e => { ST.n = +e.target.value; draw(); });
  document.querySelectorAll('[data-lm]').forEach(b => b.addEventListener('click', () => { ST.n = +b.dataset.lm; $('lmn').value = ST.n; draw(); }));
  draw();
})();
