import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One prime's dilations fix the boundary term

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XIX ("Nonlinear Poisson summation
and transfer on automorphic forms"), §2, proof of Proposition 2.2.

There the boundary evaluation `E(c) = e₀(f_c)` at the rational point `0` is left free by the transformation law
`S(c) + E(c) = c⁻¹(S(1/c) + E(1/c))`; at `c = 1` the law says nothing about `E(1)`. Two further facts fix it. The rational
dilations `t ↦ p^{−k} t` at one prime `p` make `k ↦ E(c p^k)` affine on `ℤ`, because second differences of the dilated
tests vanish as germs at `0`. And the difference `D(c) = E(c) − A − log c` with Koshliakov's law satisfies
`D(x) = x⁻¹ D(1/x)`. Then `D = 0`, which is the value `E(c) = A + log c` of `Scattering.lean`.

**What is proved here** (no hypothesis beyond the two displayed): **`boundary_unique`**. If `D : ℝ → ℝ` is affine along
every orbit `k ↦ c p^k` of one prime `p > 1`, and `D(x) = x⁻¹ D(x⁻¹)` for `x > 0`, then `D(x) = 0` for every `x > 0`.
Proof: along the orbit of `x`, `a + bk = (x p^k)⁻¹(a' − b'k) → 0`, so `b = 0` and `a = 0`.

**What it teaches.** The functional equation alone cannot pin a boundary term: at the fixed point `c = 1` it is empty.
What pins it is the action of the rational points, one prime's dilations, on the germ at the boundary. This is the
mechanism of XIX's Theorem 1.1 (a separate evaluation at each rational boundary point) in its smallest case.

**What is not proved here.** That the dilations act affinely on XIX's `E` (their second-difference argument on adelic
germs) and Koshliakov's formula. Both enter only as the two hypotheses.
-/

set_option autoImplicit false

namespace RH.BoundaryPoisson

open Filter Topology

theorem tendsto_orbit_zero {p : ℝ} (hp : 1 < p) (x a' b' : ℝ) :
    Tendsto (fun k : ℕ => x⁻¹ * (a' * (p ^ k)⁻¹ - b' * ((k : ℝ) / p ^ k))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (p ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)
  have h2 : Tendsto (fun k : ℕ => (k : ℝ) / p ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hp
  have := ((h1.const_mul a').sub (h2.const_mul b')).const_mul x⁻¹
  simpa using this

/-- **Affine along one prime's orbits and `D(x) = x⁻¹ D(1/x)` force `D = 0`.** -/
theorem boundary_unique (D : ℝ → ℝ) {p : ℝ} (hp : 1 < p)
    (haff : ∀ c : ℝ, 0 < c → ∃ a b : ℝ, ∀ k : ℤ, D (c * p ^ k) = a + b * k)
    (hfe : ∀ x : ℝ, 0 < x → D x = x⁻¹ * D x⁻¹) : ∀ x : ℝ, 0 < x → D x = 0 := by
  intro x hx
  have hp0 : 0 < p := by linarith
  obtain ⟨a, b, hab⟩ := haff x hx
  obtain ⟨a', b', hab'⟩ := haff x⁻¹ (inv_pos.2 hx)
  have key : ∀ k : ℕ, a + b * k = x⁻¹ * (a' * (p ^ k)⁻¹ - b' * ((k : ℝ) / p ^ k)) := by
    intro k
    have hpk : 0 < p ^ k := pow_pos hp0 k
    have e1 := hab (k : ℤ)
    rw [zpow_natCast] at e1
    have e2 := hfe (x * p ^ k) (mul_pos hx hpk)
    have e3 := hab' (-(k : ℤ))
    rw [zpow_neg, zpow_natCast] at e3
    rw [mul_inv, e3] at e2
    have hpk' : p ^ k ≠ 0 := hpk.ne'
    calc a + b * k = D (x * p ^ k) := by rw [e1]; push_cast; ring
      _ = x⁻¹ * (a' * (p ^ k)⁻¹ - b' * ((k : ℝ) / p ^ k)) := by
        rw [e2]; push_cast; field_simp; ring
  have hg : Tendsto (fun k : ℕ => a + b * k) atTop (𝓝 0) := by
    simp_rw [key]; exact tendsto_orbit_zero hp x a' b'
  have hb : b = 0 := by
    have hd : Tendsto (fun k : ℕ => (a + b * ((k + 1 : ℕ) : ℝ)) - (a + b * k)) atTop (𝓝 (0 - 0)) :=
      (hg.comp (tendsto_add_atTop_nat 1)).sub hg
    have : (fun k : ℕ => (a + b * ((k + 1 : ℕ) : ℝ)) - (a + b * k)) = fun _ => b := by
      funext k; push_cast; ring
    rw [this, sub_zero] at hd
    exact tendsto_nhds_unique tendsto_const_nhds hd
  have ha : a = 0 := by
    have : (fun k : ℕ => a + b * k) = fun _ => a := by funext k; rw [hb]; ring
    rw [this] at hg
    exact tendsto_nhds_unique tendsto_const_nhds hg
  have := hab 0
  simpa [ha, hb] using this

end RH.BoundaryPoisson

#print axioms RH.BoundaryPoisson.boundary_unique
