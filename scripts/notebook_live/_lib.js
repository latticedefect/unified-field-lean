// scripts/notebook_live/_lib.js: the drawing and number helpers of the notebook, shared by its graphics and its live cells.
// Pure: no DOM, so `node scripts/notebook_live/_test.js` runs every live cell outside the browser.
const f3 = x => (Math.abs(x) < 5e-13 ? 0 : x).toFixed(3).replace('-', '−');
function plot(x0, x1, y0, y1, xl, yl, o = {}) {
  const W = 640, H = o.h || 320, L = 52, R = 16, T = 14, B = 36, X = x => L + (W - L - R) * (x - x0) / (x1 - x0), Y = y => T + (H - T - B) * (y1 - y) / (y1 - y0);
  const id = 'clip' + (plot.n = (plot.n || 0) + 1);
  let s = `<clipPath id="${id}"><rect x="${L}" y="${T}" width="${W - L - R}" height="${H - T - B}"/></clipPath>`;
  const step = (a, b) => { const r = (b - a) / 6, p = 10 ** Math.floor(Math.log10(r)); return [1, 2, 5, 10].map(k => k * p).find(k => k >= r); };
  const tick = v => String(+v.toFixed(6)).replace('-', '−');
  const sx = step(x0, x1), sy = step(y0, y1);
  for (let k = Math.ceil(x0 / sx - 1e-9); k * sx <= x1 + 1e-9; k++) s += `<line x1="${X(k * sx)}" x2="${X(k * sx)}" y1="${T}" y2="${H - B}" stroke="var(--grid)"/><text x="${X(k * sx)}" y="${H - B + 14}" text-anchor="middle">${tick(k * sx)}</text>`;
  for (let k = Math.ceil(y0 / sy - 1e-9); k * sy <= y1 + 1e-9; k++) s += `<line x1="${L}" x2="${W - R}" y1="${Y(k * sy)}" y2="${Y(k * sy)}" stroke="var(--grid)"/><text x="${L - 6}" y="${Y(k * sy) + 4}" text-anchor="end">${tick(k * sy)}</text>`;
  s += `<text x="${(L + W - R) / 2}" y="${H - 4}" text-anchor="middle" class="k">${xl}</text><text x="${L}" y="10" class="k">${yl}</text>`;
  const P = {X, Y,
    line(pts, c, w = 2, d = '') { let p = '', pen = false; pts.forEach(q => { if (!q || !isFinite(q[1])) { pen = false; return; } p += (pen ? 'L' : 'M') + X(q[0]).toFixed(1) + ' ' + Math.max(-9999, Math.min(9999, Y(q[1]))).toFixed(1); pen = true; });
      s += `<path clip-path="url(#${id})" d="${p}" fill="none" stroke="${c}" stroke-width="${w}" stroke-dasharray="${d}"/>`; return P; },
    dot(x, y, c, r = 4) { s += `<circle clip-path="url(#${id})" cx="${X(x)}" cy="${Y(y)}" r="${r}" fill="${c}"/>`; return P; },
    text(x, y, t, a = 'start', dx = 0, dy = 0) { s += `<text class="k" x="${X(x) + dx}" y="${Y(y) + dy}" text-anchor="${a}">${t}</text>`; return P; },
    raw(h) { s += `<g clip-path="url(#${id})">${h}</g>`; return P; },
    svg: name => `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${name}">${s}</svg>`};
  return P;
}
const range = (a, b, n) => Array.from({length: n + 1}, (_, i) => a + (b - a) * i / n);

const fmt = (x, d = 4) => !isFinite(x) ? String(x) : (Math.abs(x) < 0.5 * 10 ** -d ? 0 : x).toFixed(d).replace('-', '−');
const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const primesTo = n => { const r = []; for (let k = 2; k <= n; k++) if (isPrime(k)) r.push(k); return r; };
const fibs = n => { const f = [0, 1]; for (let k = 2; k <= n; k++) f.push(f[k - 1] + f[k - 2]); return f; };
const agmOf = (x, y) => { for (let i = 0; i < 60; i++) { const m = (x + y) / 2; y = Math.sqrt(x * y); x = m; } return x; };
// Simpson's rule on [a, b] with n (even) intervals
function simpson(f, a, b, n = 2000) { const h = (b - a) / n; let s = f(a) + f(b); for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + i * h); return s * h / 3; }
// one classical Runge-Kutta step for y' = F(t, y), y an array
function rk4(F, t, y, h) { const k1 = F(t, y), k2 = F(t + h / 2, y.map((v, i) => v + h / 2 * k1[i])), k3 = F(t + h / 2, y.map((v, i) => v + h / 2 * k2[i])), k4 = F(t + h, y.map((v, i) => v + h * k3[i]));
  return y.map((v, i) => v + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i])); }
// the series colours of the notebook
const C1 = 'var(--matter)', C2 = 'var(--hi)', C3 = 'var(--photon)', CA = 'var(--accent)', CM = 'var(--muted)';
