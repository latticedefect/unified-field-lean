(() => {
  // ---- the photon count is the number of isotropic lines of the hyperbolic space (RH.ShtukaFamily) ----
  const photonCount = (n, p) => { let s = 0n; const P = BigInt(p); for (let j = 0; j < n - 1; j++) s += P ** BigInt(j); return s + P ** BigInt(n / 2 - 1); };
  function isotropicCount(h, p) {                   // #{(x, y) ∈ F_p^h × F_p^h : x · y = 0}, by enumerating every pair
    const M = p ** h, V = new Int32Array(M * 4);
    for (let i = 0; i < M; i++) { let t = i; for (let j = 0; j < h; j++) { V[4 * i + j] = t % p; t = (t / p) | 0; } }
    let c = 0;
    for (let i = 0; i < M; i++) {
      const a0 = V[4 * i], a1 = V[4 * i + 1], a2 = V[4 * i + 2], a3 = V[4 * i + 3];
      for (let k = 0; k < 4 * M; k += 4) if ((a0 * V[k] + a1 * V[k + 1] + a2 * V[k + 2] + a3 * V[k + 3]) % p === 0) c++;
    }
    return c;
  }

  LIVE.add('10.17', {
    title: 'The shtuka’s photon count is the number of isotropic lines of the hyperbolic space over F_p',
    formula: 'photonCount(n, p) = 1 + p + ⋯ + p^{n−2} + p^{n/2−1};  #{(x, y) ∈ F_p^{n/2} × F_p^{n/2} : x · y = 0} − 1 = (p − 1)·photonCount(n, p);  ' +
      'R_n = ⊕_{j<n−1} εʲ ⊕ ε^{n/2−1} has those Frobenius traces',
    controls: [{k: 'n', label: 'dimension n', min: 2, max: 8, step: 2, value: 4}, {k: 'p', label: 'p', options: [2, 3, 5, 7], value: 3}],
    lean: ['RH.ShtukaFamily.photonCount', 'RH.ShtukaFamily.photonCount_isotropic', 'RH.ShtukaFamily.isotropic_count',
      'RH.ShtukaFamily.hasGaloisRep_photon', 'RH.ShtukaFamily.photonExps'],
    draw(v) {
      const n = v.n, p = v.p, h = n / 2, W = isotropicCount(h, p), pc = photonCount(n, p), lines = (W - 1) / (p - 1);
      const ok = BigInt(W - 1) === BigInt(p - 1) * pc;
      const P = plot(1, 17, 0, 18, 'dimension n', 'log₁₀ of the count');
      let bars = '';
      for (let m = 2; m <= 16; m += 2) {
        const y = Math.log10(Number(photonCount(m, p))), x0 = P.X(m - 0.6), x1 = P.X(m + 0.6);
        bars += `<rect x="${x0}" y="${P.Y(y)}" width="${x1 - x0}" height="${P.Y(0) - P.Y(y)}" fill="${m === n ? CA : C1}" opacity="${m === n ? 0.9 : 0.4}"/>`;
      }
      P.raw(bars).dot(n, Math.log10(lines), 'var(--hi)', 6).text(n, Math.log10(lines), 'counted', 'start', 8, -6);
      P.text(16, Math.log10(Number(photonCount(16, p))), 'rank 16: ' + photonCount(16, p), 'end', -2, -8);
      const exps = []; for (let j = 0; j < n - 1; j++) exps.push(j); exps.push(n / 2 - 1); exps.sort((a, b) => a - b);
      return {svg: P.svg('Photon counts by dimension'), rows: [
        ['isotropic vectors (x, y), counted over all ' + (p ** n) + ' pairs', String(W)], ['isotropic lines (count − 1)/(p − 1)', String(lines)],
        ['photonCount(n, p)', String(pc)], ['exponents j of R_n = ⊕ εʲ (one doubled)', exps.join(', ')],
        ['photonCount(8k, p) for k = 1, 2, 3', [8, 16, 24].map(m => String(photonCount(m, p))).join(', ')]],
        check: [ok, `#{x · y = 0} − 1 = ${W - 1} = (p − 1)·photonCount(${n}, ${p}) = ${BigInt(p - 1) * pc}`]};
    },
    note: 'A shtuka of rank 8k (Lean: <code>Shtuka</code>) has, at every prime p, photonCount(8k, p) Kneser neighbours per class. The count is ' +
      'the number of isotropic lines of the hyperbolic quadratic space x · y over F_p (<code>photonCount_isotropic</code>, from ' +
      '<code>isotropic_count</code> over any finite field), and the same numbers are the Frobenius traces of R_n = ⊕ εʲ ⊕ ε^{n/2−1} ' +
      '(<code>hasGaloisRep_photon</code>, no hypothesis). The browser enumerates every pair (x, y) for n ≤ 8; the bars for larger n are the formula.'
  });

  // ---- 691 in every rank-16 gap, from reciprocity (RH.ShtukaMassLaw) ----
  const NT = 400;
  let TAU = null;
  function taus() {                                  // τ(n), n ≤ NT, from q ∏(1 − qⁿ)²⁴ = q (Σ_k (−1)^k (2k + 1) q^{k(k+1)/2})⁸
    if (TAU) return TAU;
    const S = [];
    for (let k = 0; k * (k + 1) / 2 < NT; k++) S.push([k * (k + 1) / 2, BigInt((k % 2 ? -1 : 1) * (2 * k + 1))]);
    let c = Array(NT).fill(0n); c[0] = 1n;
    for (let r = 0; r < 8; r++) { const d = Array(NT).fill(0n);
      for (let i = 0; i < NT; i++) if (c[i]) for (const [e, a] of S) { if (i + e >= NT) break; d[i + e] += c[i] * a; }
      c = d; }
    TAU = [0n].concat(c);                            // TAU[n] = τ(n)
    return TAU;
  }
  const PR = primesTo(NT);
  const aut16 = [2n * 696729600n ** 2n, 2n ** 15n * Array.from({length: 16}, (_, i) => BigInt(i + 1)).reduce((a, b) => a * b, 1n)];
  const rank16Matter = (t, p) => { let s = t * (1n + p + p * p + p ** 3n); for (let j = 0n; j < 7n; j++) s += p ** (j + 4n); return s + p ** 7n; };

  LIVE.add('10.17', {
    title: 'The rank-16 gluing of E₈ ⊕ E₈ and D₁₆⁺ at p: reciprocity puts 691 in the gap, and the gap is Ramanujan’s 1 + p¹¹ − τ(p)',
    formula: 'N = photonCount(16, p), matter = τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷, gap = N − matter = (1 + p)(1 + p²)(1 + p¹¹ − τ(p));  ' +
      'reciprocal gluing B = [[N − b, b], [c, N − c]] with b·|Aut D₁₆⁺| = c·|Aut E₈²|, b + c = gap: b = 405·gap/691, c = 286·gap/691',
    controls: [{k: 'i', label: 'the i-th prime', min: 1, max: PR.length, step: 1, value: 1}],
    lean: ['RH.ShtukaMassLaw.rank16_ramanujan', 'RH.ShtukaMassLaw.rank16_mass_law', 'RH.ShtukaMassLaw.aut16', 'RH.ShtukaMassLaw.aut16_weights',
      'RH.ShtukaMassLaw.N16_sub_lam16', 'RH.ShtukaMassLaw.rank16_two', 'RH.Rank24Ladder.rank16Matter', 'RH.ShtukaFamily.photonCount'],
    draw(v) {
      const T = taus(), p = PR[v.i - 1], P = BigInt(p), t = T[p], N = photonCount(16, p), matter = rank16Matter(t, P), gap = N - matter;
      const ram = 1n + P ** 11n - t, ok1 = gap === (1n + P) * (1n + P * P) * ram, ok2 = gap % 691n === 0n && ram % 691n === 0n;
      const b = 405n * gap / 691n, c = 286n * gap / 691n, ok3 = b + c === gap && b * aut16[1] === c * aut16[0] && (N - b) + b === N && c + (N - c) === N;
      const ok4 = p !== 2 || (b === 18225n && c === 12870n), del = Math.abs(Number(t)) <= 2 * p ** 5.5;
      const bgcd = (x, y) => { while (y) [x, y] = [y, x % y]; return x; }, g = bgcd(aut16[0], aut16[1]);
      const Pl = plot(0, NT, -1.1, 1.1, 'prime p', 'τ(p)/(2p^{11/2})');
      PR.forEach(r => Pl.dot(r, Number(T[r]) / (2 * r ** 5.5), r === p ? 'var(--hi)' : C1, r === p ? 6 : 2.6));
      Pl.line([[0, 1], [NT, 1]], CM, 1, '4 4').line([[0, -1], [NT, -1]], CM, 1, '4 4').line([[0, 0], [NT, 0]], 'var(--grid)', 1);
      return {svg: Pl.svg('Deligne angles of tau'), rows: [
        ['p, τ(p)', p + ', ' + t], ['N = photonCount(16, p)', String(N)], ['gap = N − matter', String(gap)],
        ['1 + p¹¹ − τ(p)', String(ram)], ['(1 + p¹¹ − τ(p))/691', String(ram / 691n)],
        ['b = 405·gap/691, c = 286·gap/691', b + ', ' + c], ['|Aut E₈²| : |Aut D₁₆⁺| = 405 : 286', (aut16[0] / g) + ' : ' + (aut16[1] / g)]],
        check: [ok1 && ok2 && ok3 && ok4 && del && aut16[0] / g === 405n && aut16[1] / g === 286n, `gap = (1 + p)(1 + p²)(1 + p¹¹ − τ(p)) exactly; 691 divides the gap and 1 + p¹¹ − τ(p); ` +
          `B has integer entries, row sums N and b·|Aut D| = c·|Aut E|` + (p === 2 ? '; at p = 2, b = 18225, c = 12870 (rank16_two)' : '') +
          `; |τ(p)| ≤ 2p^{11/2}`]};
    },
    note: 'The rank-16 genus has two classes, E₈ ⊕ E₈ and D₁₆⁺, and its Kneser gluing at p is a 2 × 2 integer matrix with row sums ' +
      'N = photonCount(16, p). Lean proves that reciprocity b·|Aut D| = c·|Aut E| alone forces 691 = 405 + 286, the numerator of the mass, to ' +
      'divide the cusp gap b + c (<code>rank16_mass_law</code>), and that if the matter eigenvalue is the Δ block (Chenevier–Lannes, cited) then ' +
      '691 divides 1 + p¹¹ − τ(p) (<code>rank16_ramanujan</code>). Here τ(p) is computed from q∏(1 − qⁿ)²⁴ in BigInt, the gluing matrix is ' +
      'built from it, and its integrality is checked; the dots are τ(p)/(2p^{11/2}) for p < 400, all inside Deligne’s bound.'
  });
})();
