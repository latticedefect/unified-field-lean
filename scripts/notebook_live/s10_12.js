(() => {
  // complex numbers as [re, im]
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cabs = a => Math.hypot(a[0], a[1]);
  const K = 40;

  LIVE.add('10.12', {
    title: 'Inside the light cone λ² ≤ 4p the covers grow at the rate ½; outside, at the rate of the larger root',
    formula: 'α + β = λ, αβ = p, λ = 2√p·c;  layerSum(k) = Σ_{j=0}^{k} αʲβ^{k−j} for k ≤ 40;  log₁₀(|layerSum(k)|/p^{k/2}) against log₁₀(k + 1);  ' +
      'outside: rate log|x|/log p of the larger root and the boost (log|x|/log p − ½)·log p',
    controls: [{k: 'p', label: 'prime p', options: [2, 3, 5, 7, 11], value: 5}, {k: 'c', label: 'λ/(2√p)', min: -1.5, max: 1.5, step: 0.005, value: 0.9}],
    lean: ['RH.PrimeLayer.layerSum', 'RH.PrimeLayer.norm_roots', 'RH.PrimeLayer.norm_layerSum_le', 'RH.PrimeLayer.outside_rate',
      'RH.PrimeLayer.cone_iff_rate', 'RH.PrimeLayer.boost', 'RH.PrimeLayer.outside_boost'],
    draw(v) {
      const p = +v.p, lam = 2 * Math.sqrt(p) * v.c, disc = lam * lam - 4 * p, sp = Math.sqrt(p);
      const inC = disc <= 1e-12 * p;
      const al = inC ? [lam / 2, Math.sqrt(Math.max(0, -disc)) / 2] : [(lam + Math.sign(lam || 1) * Math.sqrt(disc)) / 2, 0];
      const be = inC ? [lam / 2, -Math.sqrt(Math.max(0, -disc)) / 2] : [p / al[0], 0];
      const ls = [];
      for (let k = 0; k <= K; k++) {                       // Σ αʲ β^{k−j}, term by term
        let s = [0, 0], aj = [1, 0];
        const bp = [[1, 0]]; for (let i = 1; i <= k; i++) bp.push(cm(bp[i - 1], be));
        for (let j = 0; j <= k; j++) { const t = cm(aj, bp[k - j]); s = [s[0] + t[0], s[1] + t[1]]; aj = cm(aj, al); }
        ls.push(cabs(s));
      }
      const inside = inC;
      let ok, rate = null, b = null;
      if (inside) {
        ok = Math.abs(cabs(al) - sp) < 1e-9 && Math.abs(cabs(be) - sp) < 1e-9 && ls.every((x, k) => x <= (k + 1) * sp ** k * (1 + 1e-9));
      } else {
        const x = Math.abs(al[0]) >= Math.abs(be[0]) ? al[0] : be[0], y = p / x;
        rate = Math.log(Math.abs(x)) / Math.log(p); b = (rate - 0.5) * Math.log(p);
        ok = rate > 0.5 && Math.abs(Math.log(Math.abs(y)) / Math.log(p) - (1 - rate)) < 1e-12 &&
          ls.every((s, k) => Math.abs(x) ** k <= s * (1 + 1e-12)) && b > 0 && ls.every((s, k) => Math.exp(k * b) <= Math.exp(-k * Math.log(p) / 2) * s * (1 + 1e-12));
      }
      const yv = ls.map((s, k) => Math.log10(s / sp ** k)), top = Math.max(2, ...yv.filter(isFinite)) + 0.3;
      const P = plot(0, K, -2.5, top, 'k (covers of degree pᵏ)', 'log₁₀(|layerSum(k)| / p^(k/2)), and the bound log₁₀(k + 1) inside the cone (dashed)');
      P.line(range(0, K, K).map(k => [k, Math.log10(k + 1)]), CM, 1.5, '6 4');
      P.line(yv.map((y, k) => [k, isFinite(y) ? y : -2.5]), inside ? C1 : C2, 2.5);
      yv.forEach((y, k) => P.dot(k, isFinite(y) ? y : -2.5, inside ? C1 : C2, 2.5));
      const cs = z => fmt(z[0], 4) + (Math.abs(z[1]) < 1e-12 ? '' : (z[1] < 0 ? ' − ' : ' + ') + fmt(Math.abs(z[1]), 4) + 'i');
      return {svg: P.svg('covers inside and outside the light cone'), rows: [
        ['λ, λ² − 4p', fmt(lam, 4) + ', ' + fmt(disc, 4)], ['roots α, β', cs(al) + ',  ' + cs(be)], ['|α|, |β|, √p', fmt(cabs(al), 5) + ', ' + fmt(cabs(be), 5) + ', ' + fmt(sp, 5)],
        ['where', inside ? 'inside the cone: rate ½' : 'outside the cone'], ['rate log|x|/log p', rate === null ? '½' : fmt(rate, 5)], ['boost', b === null ? '0' : fmt(b, 5)]],
        check: [ok, inside ? `norm_roots and norm_layerSum_le at p = ${p}, λ = ${fmt(lam, 4)}: |α| = |β| = √p and |layerSum(k)| ≤ (k + 1)p^{k/2} for every k ≤ ${K}`
          : `outside_rate and outside_boost at p = ${p}, λ = ${fmt(lam, 4)}: the larger root has rate ${fmt(rate, 4)} > ½, the other 1 − that, |x|ᵏ ≤ |layerSum(k)| and e^{k·boost} ≤ e^{−k log p/2}|layerSum(k)| for every k ≤ ${K}`]};
    },
    note: 'The sum of a wave over the covers of degree pᵏ of a universe is the wave times layerSum(k), a sum of products of the two roots of ' +
      'X² − λX + p. Divided by p^{k/2} (the decay of the wave in area time) it stays under k + 1 exactly when λ² ≤ 4p, the light cone; just ' +
      'outside it grows exponentially, at the rate of the larger root. Computed here term by term; Lean proves the bound inside, the growth ' +
      'outside, and the equivalence with the rate ½ (RH.PrimeLayer.cone_iff_rate). That the waves\' λ_p lie inside the cone is the ' +
      'statement RamanujanPetersson, which the tree reduces to this balance and, as the file says, does not prove.'
  });

  // ---- the kernels of all the rungs are one Kuramoto orbit ----
  const PI = Math.PI, D0 = 14, KC = 1;
  const rungAt = t => 2 + (D0 - 2) * Math.exp(-KC * t);                    // RH.PrimeLayer.rungAt
  const shrink = D => 1 / Math.sqrt(D - 1);                                 // RH.PrimeLayer.shrink_eq
  const poissonK = (r, th) => (1 - r * r) / (1 - 2 * r * Math.cos(th) + r * r);
  const NQ = 256, trap = f => { let s = 0; for (let i = 0; i < NQ; i++) s += f(2 * PI * i / NQ); return s * 2 * PI / NQ; };
  const drift = (r, th) => KC * (1 / (2 * PI)) * trap(ph => Math.sin(ph - th) * poissonK(r, ph));   // RH.PrimeLayer.drift, by quadrature
  const phiInv = 2 / (1 + Math.sqrt(5));

  LIVE.add('10.12', {
    title: "The layers of the primes are one orbit of Kuramoto's equation",
    formula: 'ρ_t(θ) = P_r(θ) = (1 − r²)/(1 − 2r cos θ + r²), r = 1/√(D(t) − 1), D(t) = 2 + (D₀ − 2)e^{−Kt}, D₀ = 14, K = 1;  ' +
      'v(θ) = K·(1/2π)∫₀^{2π} sin(φ − θ) ρ_t(φ) dφ;  ∂ₜρ against −∂_θ(ρ v) on 32 phases',
    controls: [{k: 't', label: 'time t', min: 0, max: 3, step: 0.01, value: 0.7}],
    lean: ['RH.PrimeLayer.rungAt', 'RH.PrimeLayer.shrink', 'RH.PrimeLayer.shrink_eq', 'RH.Hammer.WeilCohnElkies.poissonK', 'RH.PrimeLayer.drift',
      'RH.PrimeLayer.Kuramoto', 'RH.PrimeLayer.orbit_kuramoto', 'RH.PrimeLayer.one_orbit', 'RH.PrimeLayer.order_parameter', 'RH.PrimeLayer.prime_box_iff'],
    draw(v) {
      const t = v.t, D = rungAt(t), r = shrink(D), ht = 1e-5, hth = 1e-4;
      const rho = (tt, th) => poissonK(shrink(rungAt(tt)), th);
      let worst = 0, scale = 0;
      for (let i = 0; i < 32; i++) {
        const th = -PI + 2 * PI * (i + 0.5) / 32;
        const dt = (rho(t + ht, th) - rho(t - ht, th)) / (2 * ht);
        const flux = th2 => rho(t, th2) * drift(r, th2);
        const dth = (flux(th + hth) - flux(th - hth)) / (2 * hth);
        worst = Math.max(worst, Math.abs(dt + dth)); scale = Math.max(scale, Math.abs(dt));
      }
      const mass = trap(ph => poissonK(r, ph)) / (2 * PI), ordp = trap(ph => Math.cos(ph) * poissonK(r, ph)) / (2 * PI);
      const primes = [2, 3, 5, 7, 11, 13], tp = primes.map(p => Math.log((D0 - 2) / (p - 1)) / KC);
      const okOrbit = primes.every((p, i) => Math.abs(rungAt(tp[i]) - (p + 1)) < 1e-12);
      const okBox = primes.every(p => (shrink(p + 1) <= phiInv) === (p !== 2));
      const ok = worst <= 1e-5 * Math.max(1, scale) && Math.abs(mass - 1) < 1e-10 && Math.abs(ordp - r) < 1e-10 && okOrbit && okBox;
      const P = plot(-PI, PI, -1.2, 6.4, 'phase θ', 'ρ_t(θ) (red), the kernels at the primes\' rungs (grey), the velocity v(θ) (dashed)');
      const th = range(-PI, PI, 240);
      primes.forEach((p, i) => P.line(th.map(x => [x, poissonK(shrink(p + 1), x)]), CM, 1).text(0, poissonK(shrink(p + 1), 0), String(p), 'start', 4, -2));
      P.line(th.map(x => [x, poissonK(r, x)]), C2, 3).line(th.map(x => [x, drift(r, x)]), C1, 1.8, '6 4').line([[-PI, 0], [PI, 0]], CM, 0.8);
      const near = primes.reduce((a, p, i) => (Math.abs(tp[i] - t) < Math.abs(tp[a] - t) ? i : a), 0);
      return {svg: P.svg('Kuramoto orbit of the prime kernels'), rows: [
        ['rung D(t)', fmt(D, 5)], ['radius r = shrink D = 1/√(D − 1)', fmt(r, 6)], ['order parameter (1/2π)∫cos θ ρ', fmt(ordp, 10)],
        ['inside the φ box (r ≤ 1/φ = 0.618)', String(r <= phiInv)], ['times of the primes log(12/(p − 1))', primes.map((p, i) => p + ': ' + fmt(tp[i], 3)).join(', ')],
        ['nearest prime layer', primes[near]], ['largest |∂ₜρ + ∂_θ(ρv)| over 32 phases', worst.toExponential(2)]],
        check: [ok, `orbit_kuramoto at t = ${t}: ∂ₜρ + ∂_θ(ρ v) is at most ${worst.toExponential(1)} on 32 phases (finite differences, v by quadrature); order_parameter: mass 1 and mean cos θ = r; ` +
          'one_orbit: the orbit passes the rung p + 1 of each prime p ≤ 13 at t = log(12/(p − 1)); prime_box_iff: r ≤ 1/φ at every one of these primes but 2']};
    },
    note: 'A prime p has the kernel of Poisson of radius 1/√p: read as a density of phases, its synchrony (order parameter) is that radius. ' +
      'Kuramoto\'s equation for identical oscillators moves a Poisson kernel to a Poisson kernel; the one started at the rung of 13 passes the ' +
      'rungs of 11, 7, 5, 3, 2 in turn (grey) and synchronises as t grows. The flow and the velocity are computed here numerically. Lean ' +
      'proves that these kernels solve the equation (RH.PrimeLayer.orbit_kuramoto) and that all rungs above 2 lie on one orbit (one_orbit). ' +
      'That the phases are physical oscillators is a reading, as the file says.'
  });
})();
