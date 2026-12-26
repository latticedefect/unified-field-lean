(() => {
  LIVE.add('10.62', {
    title: 'A true spike: every point but one goes to v, that one keeps 2 − v',
    formula: 'P = vτ + log(1 + u) − log N,  u = e^{−2vτ},  k = e^{−2(1−v)τ}(1 + u)²,  N = 4v²θ² + k;  P_τ = v − 2vu/(1 + u) + k(2(1 − v) + 4vu/(1 + u))/N  →  2 − v at θ = 0, v elsewhere',
    controls: [{k: 'v', label: 'Kasner velocity v', min: 0.1, max: 0.9, step: 0.01, value: 0.5}, {k: 'tau', label: 'time τ toward the singularity', min: 1, max: 30, step: 0.5, value: 8}],
    lean: ['RH.ColeyProblems.spike_velocity', 'RH.ColeyProblems.spikeVel_discontinuous', 'RH.ColeyProblems.spike_true', 'RH.ColeyProblems.spike_profile',
           'RH.ColeyProblems.spike_not_uniform', 'RH.ColeyProblems.periodic_spike'],
    draw(p) {
      const v = p.v, Ptau = (t, th) => { const u = Math.exp(-2 * v * t), k = Math.exp(-2 * (1 - v) * t) * (1 + u) ** 2, N = 4 * v * v * th * th + k;
        return v - 2 * v * u / (1 + u) + k * (2 * (1 - v) + 4 * v * u / (1 + u)) / N; };
      const P = plot(-1, 1, 0, 2.05, 'position θ on the circle', 'velocity P_τ');
      P.line([[-1, v], [1, v]], CM, 1, '4 4').line([[-1, 2 - v], [1, 2 - v]], CM, 1, '4 4');
      [0.25, 0.5, 1].forEach((f, j) => { const t = Math.max(1, p.tau * f); P.line(range(-1, 1, 800).map(th => [th, Ptau(t, th)]), [C3, C2, C1][j], j === 2 ? 2.5 : 1.5); });
      P.text(-0.98, v, 'v: every other point', 'start', 0, -6).text(-0.98, 2 - v, '2 − v: the spike', 'start', 0, -6);
      const width = Math.exp(-(1 - v) * p.tau), at0 = Ptau(p.tau, 0), off = Ptau(p.tau, 0.5);
      // the profile along θ = c·e^{−(1−v)τ}, against spike_profile's limit v + 2(1 − v)/(1 + 4v²c²)
      const c = 1, prof = Ptau(p.tau, c * width), lim = v + 2 * (1 - v) / (1 + 4 * v * v * c * c);
      const ok = Math.abs(Ptau(400, 0.5) - v) < 1e-6 && Math.abs(Ptau(400, 0) - (2 - v)) < 1e-6 && at0 > off;
      return {svg: P.svg('Velocity of the spike across the circle'), rows: [
        ['velocity at the spike θ = 0', `${fmt(at0, 5)}   (limit 2 − v = ${fmt(2 - v, 3)})`],
        ['velocity at θ = 0.5', `${fmt(off, 5)}   (limit v = ${fmt(v, 3)})`],
        ['width of the spike e^{−(1−v)τ}', `${fmt(width, 6)}; the light cone e^{−τ} = ${fmt(Math.exp(-p.tau), 6)}`],
        ['along θ = e^{−(1−v)τ}', `${fmt(prof, 5)} against the profile limit ${fmt(lim, 5)}`]],
        check: [ok, 'P_τ tends to 2 − v at θ = 0 and to v elsewhere (spike_velocity); at τ = 400 both limits hold to 10⁻⁶, and at every τ the spike point is faster than its neighbour']};
    },
    note: 'Coley\'s P15. From Kasner, exchange the two cycles of the torus, apply the Gowdy-to-Ernst transformation (this is Taub\'s bounce, which sends a velocity w to 2 − w), exchange again, transform again: the result solves Einstein\'s vacuum equations, and its velocity tends to v at every point but θ = 0, where it keeps 2 − v, the value from before the bounce (spike_velocity). The jump is in the hyperbolic speed, which no isometry of the target can remove, so the spike is true, not a choice of coordinates (spike_true). Three curves: τ/4, τ/2 and τ (thick); the spike narrows like e^{−(1−v)τ}, more slowly than the light cone (spike_profile), and the convergence is never uniform near it (spike_not_uniform). On the circle the same construction gives a T³ Gowdy universe with a discontinuous velocity (periodic_spike). Computed here from the closed form, not a receipt.'
  });
})();
