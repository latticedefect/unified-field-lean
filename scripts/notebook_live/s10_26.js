(() => {
  // points of y² = x³ + Ax + B over 𝔽_p and 𝔽_{p²} (with the point at infinity), by brute force
  const countFp = (p, A, B) => { let n = 1; for (let x = 0; x < p; x++) { const f = ((x * x % p) * x + A * x + B) % p; for (let y = 0; y < p; y++) if (y * y % p === f) n++; } return n; };
  function countFp2(p, A, B) {
    let r = 2; while (true) { let sq = false; for (let y = 1; y < p; y++) if (y * y % p === r % p) sq = true; if (!sq) break; r++; }   // a non-square: 𝔽_{p²} = 𝔽_p(√r)
    const md = x => ((x % p) + p) % p, mul = (a, b) => [md(a[0] * b[0] + r * a[1] * b[1]), md(a[0] * b[1] + a[1] * b[0])];
    const pw = (a, e) => { let s = [1, 0], b = a; while (e > 0) { if (e & 1) s = mul(s, b); b = mul(b, b); e >>= 1; } return s; };
    let n = 1; const e = (p * p - 1) / 2;
    for (let u = 0; u < p; u++) for (let v = 0; v < p; v++) { const x = [u, v], x3 = mul(mul(x, x), x), f = [md(x3[0] + A * u + B), md(x3[1] + A * v)];
      if (f[0] === 0 && f[1] === 0) { n += 1; continue; } const c = pw(f, e); n += (c[0] === 1 && c[1] === 0) ? 2 : 0; }
    return n;
  }

  LIVE.add('10.26', {
    title: 'Von Koch over a curve: the lcm of the divisors keeps to √qⁿ because Frobenius is on the light cone',
    formula: 'N(m) = #E(𝔽_{p^m}) = p^m + 1 − (α^m + β^m), αβ = p;  error(n) = Σ_{m≤n} N(m) − Σ_{m≤n}(p^m + 1) = −Σ_{m≤n}(α^m + β^m);  |error(n)| ≤ C √pⁿ  ⇔  |α| = |β| = √p',
    controls: [{k: 'p', label: 'prime p', options: [3, 5, 7, 11, 13], value: 7}, {k: 'A', label: 'A', min: 0, max: 12, step: 1, value: 1}, {k: 'B', label: 'B', min: 0, max: 12, step: 1, value: 3},
               {k: 'n', label: 'up to degree n', min: 4, max: 40, step: 1, value: 24}],
    lean: ['RH.FFVonKoch.Lefschetz', 'RH.FFVonKoch.LcmBound', 'RH.FFVonKoch.lcmError_eq_ladder', 'RH.FFVonKoch.lcmBound_iff_lightCone', 'RH.FFAllCurves.lightCone'],
    draw(v) {
      const p = v.p; let A = v.A % p, B = v.B % p;
      while ((4 * A ** 3 + 27 * B * B) % p === 0) B = (B + 1) % p;   // keep the cubic nonsingular
      const N1 = countFp(p, A, B), a = p + 1 - N1, disc = a * a - 4 * p, al = [a / 2, Math.sqrt(-disc) / 2];   // α, β = (a ± i√(4p − a²))/2
      const N2 = countFp2(p, A, B), lef2 = p * p + 1 - (a * a - 2 * p);
      // rung(m) = α^m + β^m = 2 Re α^m, by the recursion r_m = a r_{m−1} − p r_{m−2}
      const rung = [2, a]; for (let m = 2; m <= v.n; m++) rung.push(a * rung[m - 1] - p * rung[m - 2]);
      let err = 0; const pts = [], off = []; let e2 = 0; const big = p ** 0.75;   // a hypothetical pair off the cone: α' = p^{3/4}, β' = p^{1/4}
      for (let m = 1; m <= v.n; m++) { err -= rung[m]; pts.push([m, err / p ** (m / 2)]); e2 -= big ** m + (p / big) ** m; off.push([m, e2 / p ** (m / 2)]); }
      const C = 2 * Math.sqrt(p) / (Math.sqrt(p) - 1), lim = Math.max(C, ...pts.map(q => Math.abs(q[1]))) * 1.15;
      const P = plot(0, v.n + 1, -lim, lim, 'degree n', 'lcm error / √pⁿ');
      P.line([[0, C], [v.n + 1, C]], CM, 1, '4 4').line([[0, -C], [v.n + 1, -C]], CM, 1, '4 4').line(pts, C1, 2).line(off.filter(q => Math.abs(q[1]) < lim * 3), C2, 1.5, '5 3');
      pts.forEach(q => P.dot(q[0], q[1], C1, 2.5));
      const ok = disc <= 0 && Math.abs(Math.hypot(...al) - Math.sqrt(p)) < 1e-9 && N2 === lef2 && pts.every(q => Math.abs(q[1]) <= C + 1e-9);
      return {svg: P.svg('Error of the lcm of divisors'), rows: [['the curve', `y² = x³ + ${A}x + ${B} over 𝔽_${p}`], ['#E(𝔽_p), a = p + 1 − #E', `${N1}, ${a}`],
        ['|α| = |β|, √p', `${fmt(Math.hypot(...al), 9)}, ${fmt(Math.sqrt(p), 9)}: on the light cone`], ['#E(𝔽_{p²}) counted, against p² + 1 − (a² − 2p)', `${N2}, ${lef2}`],
        ['bound C = 2√p/(√p − 1)', `${fmt(C, 4)}; dashed red: a pair off the cone, α = p^{3/4}, which runs away`]],
        check: [ok, 'the Frobenius pair is on the light cone, |α| = √p (lightCone: Hasse, for every curve); Lefschetz holds at m = 2 against a brute-force count over 𝔽_{p²}; and the lcm error stays within C√pⁿ at every degree drawn (lcmBound_iff_lightCone)']};
    },
    note: 'Von Koch\'s form of the Riemann hypothesis says that a prime-counting error grows like the square root. Over a curve the analogue is exact: the lcm of the effective divisors of degree up to n has degree Σ_{m≤n} #C(𝔽_{q^m}), and its error stays within a constant times √qⁿ exactly when every Frobenius pair is on the light cone |α| = |β| = √q (lcmBound_iff_lightCone), which holds for every curve over every finite field (lightCone, from the two Bombieri bounds). The blue points stay in the band; a pair off the cone, drawn dashed, would run away. The point counts are by brute force; the Frobenius pair is read from the count over 𝔽_p and checked at 𝔽_{p²}.'
  });
})();
