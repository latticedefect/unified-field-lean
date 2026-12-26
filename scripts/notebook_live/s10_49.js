(() => {
  // 10.49 item 3: energy moves at the speed of light, by the table's geometry. The bond of the lattice wave map is d(z, w)²:
  // cc(z, w) = 1 + |z − w|²/(2 Im z Im w), sqd = arcosh(cc)²   (RH.GravityLaw.RootIILimit.cc, sqd; sqd_coe: it is d(z, w)²);
  // Im z ∂ₓ sqd = 2ρ(cc)(x − u)/v, Im z ∂_y sqd = 2ρ(cc)(y/v − cc), ρ(c) = arcosh c/√(c² − 1)   (grad_fst_x, grad_fst_y, rho);
  // eikonal: (Im z ∂ₓ sqd)² + (Im z ∂_y sqd)² = (2 d(z, w))².
  const acosh = c => Math.log(c + Math.sqrt(Math.max(0, c * c - 1)));
  const cc = (x, y, u, w) => 1 + ((x - u) ** 2 + (y - w) ** 2) / (2 * y * w);
  const sqd = (x, y, u, w) => acosh(cc(x, y, u, w)) ** 2;
  const rho = c => c - 1 < 1e-14 ? 1 : acosh(c) / Math.sqrt(c * c - 1);
  const WS = {'i': [0, 1], '1 + 2i': [1, 2], '−1.5 + 0.5i': [-1.5, 0.5]};
  LIVE.add('10.49', {
    title: 'The gradient of the squared hyperbolic distance has length twice the distance',
    formula: 'cosh d = 1 + |z − w|²/(2 Im z Im w), sqd = d²;  y∂ₓsqd = 2ρ(x − u)/v, y∂_y sqd = 2ρ(y/v − cosh d), ρ = d/sinh d;  test (y∂ₓsqd)² + (y∂_y sqd)² = (2d)², and both components against central differences of sqd',
    controls: [{k: 'x', label: 'Re z', min: -3, max: 3, step: 0.05, value: 1.2}, {k: 'y', label: 'Im z', min: 0.1, max: 4, step: 0.05, value: 2.2},
      {k: 'w', label: 'w', options: Object.keys(WS), value: 'i'}],
    lean: ['RH.GravityLaw.RootIILimit.eikonal', 'RH.GravityLaw.RootIILimit.sqd', 'RH.GravityLaw.RootIILimit.cc', 'RH.GravityLaw.RootIILimit.rho',
      'RH.GravityLaw.RootIILimit.grad_fst_x', 'RH.GravityLaw.RootIILimit.grad_fst_y', 'RH.GravityLaw.RootIILimit.sqd_coe'],
    draw(v) {
      const x = v.x, y = v.y, [u, w] = WS[v.w], c = cc(x, y, u, w), d = acosh(c), r = rho(c);
      const gx = 2 * r * (x - u) / w, gy = 2 * r * (y / w - c), lhs = gx * gx + gy * gy, rhs = (2 * d) ** 2;
      const h = 1e-5, fx = y * (sqd(x + h, y, u, w) - sqd(x - h, y, u, w)) / (2 * h), fy = y * (sqd(x, y + h, u, w) - sqd(x, y - h, u, w)) / (2 * h);
      const scale = Math.max(1, Math.abs(gx), Math.abs(gy));
      const ok = Math.abs(lhs - rhs) <= 1e-9 * Math.max(1, rhs) && Math.abs(fx - gx) <= 1e-5 * scale && Math.abs(fy - gy) <= 1e-5 * scale;
      const P = plot(-3.2, 3.2, 0, 4.2, 'Re', 'Im', {h: 450});
      P.line([[-3.2, 0], [3.2, 0]], CM, 1.5);
      for (let R = 0.5; R <= 3; R += 0.5) { const cy = w * Math.cosh(R), rr = w * Math.sinh(R); P.line(range(0, 2 * Math.PI, 160).map(t => [u + rr * Math.cos(t), cy + rr * Math.sin(t)]), CM, 1, '3 3'); }
      // the geodesic through w and z: a half circle centred on the real axis, or a vertical line
      if (Math.abs(x - u) > 1e-9) { const c0 = ((x * x + y * y) - (u * u + w * w)) / (2 * (x - u)), R0 = Math.hypot(x - c0, y);
        P.line(range(0, Math.PI, 200).map(t => [c0 + R0 * Math.cos(t), R0 * Math.sin(t)]), C3, 1.5); }
      else P.line([[u, 0], [u, 4.2]], C3, 1.5);
      const g = Math.hypot(gx, gy), L = 0.45 * y;            // the gradient's direction, drawn with a length proportional to Im z (hyperbolic unit)
      if (g > 1e-12) { const ex = gx / g, ey = gy / g, X1 = x + L * ex, Y1 = y + L * ey;
        P.line([[x, y], [X1, Y1]], C2, 3).line([[X1, Y1], [X1 - 0.12 * y * (ex - 0.5 * ey), Y1 - 0.12 * y * (ey + 0.5 * ex)]], C2, 3).line([[X1, Y1], [X1 - 0.12 * y * (ex + 0.5 * ey), Y1 - 0.12 * y * (ey - 0.5 * ex)]], C2, 3); }
      P.dot(u, w, C1, 5).text(u, w, 'w', 'start', 7, 4).dot(x, y, C2, 5).text(x, y, 'z', 'end', -7, -6);
      return {
        svg: P.svg('Hyperbolic circles about w and the gradient of the squared distance at z'),
        rows: [['d(z, w)', fmt(d, 6)], ['y∂ₓ sqd: formula, central difference', `${fmt(gx, 7)}, ${fmt(fx, 7)}`], ['y∂_y sqd: formula, central difference', `${fmt(gy, 7)}, ${fmt(fy, 7)}`],
          ['(y∂ₓ sqd)² + (y∂_y sqd)²', fmt(lhs, 9)], ['(2d)²', fmt(rhs, 9)]],
        check: [ok, `eikonal at z = ${fmt(x, 2)} + ${fmt(y, 2)}i, w = ${v.w}: (y∂ₓsqd)² + (y∂_y sqd)² = ${fmt(lhs, 9)} = (2d)² = ${fmt(rhs, 9)}; ` +
          `grad_fst_x, grad_fst_y: the closed forms agree with central differences of sqd to 1e−5`]
      };
    },
    note: 'Dashed: the hyperbolic circles of radius ½, 1, …, 3 about w; orange: the geodesic through w and z; red: the direction of the hyperbolic gradient of d(z, w)² at z, which lies along the geodesic. ' +
      'Its hyperbolic length is 2d at every z, the eikonal equation; at z = w both sides are 0. Proved in Lean: <code>eikonal</code>, with the two components <code>grad_fst_x</code>, <code>grad_fst_y</code> and the C¹ property on the diagonal. ' +
      'Computed here: the formulas, the central differences and the picture. The file says what it is: the first-variation formula of a distance with infinite injectivity radius, nothing arithmetic; ' +
      'in the joins record it is the bound on the energy current of the table, and the passage from energy to commutators is not there.'
  });
})();
