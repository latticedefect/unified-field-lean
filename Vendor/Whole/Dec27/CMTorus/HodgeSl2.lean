import Vendor.Whole.Dec27.CMTorus.HodgeDer

/-!
# Off the corners a Hodge class of `Eⁿ` is `sl₂`-invariant

Let `τ ∉ ℝ` be a shape that is not CM. A Hodge class `x` of `Eⁿ_τ` is rational and killed by the complex structure
`K = Re τ · H + E − |τ|² F` (`der_K_Hpq`). Its images `u = Hx`, `v = Ex`, `w = Fx` are rational (`Ho_ratH`, …) and
`Re τ · u + v − |τ|² w = 0`. Not CM means `Re τ` and `|τ|²` are not both rational (`isCM_of_rat`). Then:

* `Re τ` rational: `|τ|²` is not, so `w = 0` and `v = −Re τ · u` (`prim2`); `[H, F] = 2F` and `[F, E] = H` give `u = 0`.
* `Re τ` irrational and `|τ|² = q₀ + q₁ Re τ` with `q₀, q₁` rational: `v = q₀ w`, `u = q₁ w` (`prim2`), and the three
  brackets give `(4q₀ + q₁²) w = 0`. The factor is not `0` because `|τ|² − (Re τ)² = (Im τ)² > 0`.
* otherwise `1, Re τ, |τ|²` are `ℚ`-independent and `u = v = w = 0` (`prim3`).

So `Ex = Fx = Hx = 0` (`sl2_kills`): off the corners every Hodge class is `sl₂`-invariant. At a corner the argument
fails, as it must: there `S_{ij}` is a Hodge class that `E` does not kill.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable {n : ℕ}

/-- **Rational trace and norm make a shape CM.** -/
theorem isCM_of_rat {τ : ℂ} {qa qd : ℚ} (ha : (qa : ℝ) = τ.re) (hd : (qd : ℝ) = Complex.normSq τ) :
    RH.CMTorus.HodgeLocus.IsCM τ := by
  have key : τ ^ 2 - 2 * (qa : ℂ) * τ + (qd : ℂ) = 0 := by
    have e1 : (qa : ℂ) = (τ.re : ℂ) := by rw [← ha]; push_cast; rfl
    have e2 : (qd : ℂ) = (Complex.normSq τ : ℂ) := by rw [← hd]; push_cast; rfl
    rw [e1, e2]
    apply Complex.ext <;> simp [sq, Complex.normSq_apply] <;> ring
  refine ⟨qa.den * qd.den, -2 * qa.num * qd.den, qd.num * qa.den, by positivity, ?_⟩
  have hqa : (qa : ℂ) * qa.den = qa.num := by exact_mod_cast Rat.mul_den_eq_num qa
  have hqd : (qd : ℂ) * qd.den = qd.num := by exact_mod_cast Rat.mul_den_eq_num qd
  push_cast
  linear_combination ((qa.den : ℂ) * qd.den) * key + 2 * (qd.den : ℂ) * τ * hqa - (qa.den : ℂ) * hqd

theorem coords_zero {k : ℕ} {x : Λ n} (hxk : x ∈ ⋀[ℂ]^k (M n))
    (h : ∀ s, ((bas n).exteriorPower k).repr ⟨x, hxk⟩ s = 0) : x = 0 := by
  have : (⟨x, hxk⟩ : ⋀[ℂ]^k (M n)) = 0 :=
    ((bas n).exteriorPower k).ext_elem fun s => by rw [h s, map_zero]; rfl
  exact congrArg Subtype.val this

/-- **`y + θz = 0` with `y, z` rational and `θ` irrational forces `y = z = 0`.** -/
theorem prim2 {k : ℕ} {y z : Λ n} (hy : y ∈ RatH n k) (hz : z ∈ RatH n k) {θ : ℝ} (hθ : ∀ q : ℚ, (q : ℝ) ≠ θ)
    (h : y + (θ : ℂ) • z = 0) : y = 0 ∧ z = 0 := by
  obtain ⟨hyk, cy⟩ := ratH_le_ratCoord n k hy
  obtain ⟨hzk, cz⟩ := ratH_le_ratCoord n k hz
  have hsum : (⟨y, hyk⟩ : ⋀[ℂ]^k (M n)) + (θ : ℂ) • ⟨z, hzk⟩ = 0 := Subtype.ext h
  have hc : ∀ s, ((bas n).exteriorPower k).repr ⟨y, hyk⟩ s = 0 ∧
      ((bas n).exteriorPower k).repr ⟨z, hzk⟩ s = 0 := by
    intro s
    obtain ⟨qy, hqy⟩ := cy s
    obtain ⟨qz, hqz⟩ := cz s
    have e := congrArg (fun w => ((bas n).exteriorPower k).repr w s) hsum
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hqy, hqz, smul_eq_mul, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at e
    have e' : (qy : ℝ) + θ * qz = 0 := by
      have := congrArg Complex.re e
      simpa using this
    by_cases hz0 : qz = 0
    · subst hz0
      simp only [Rat.cast_zero, mul_zero, add_zero, Rat.cast_eq_zero] at e'
      subst e'
      rw [hqy, hqz]
      simp
    · exfalso
      apply hθ (-qy / qz)
      have : (qz : ℝ) ≠ 0 := by exact_mod_cast hz0
      push_cast
      field_simp
      linarith
  exact ⟨coords_zero hyk fun s => (hc s).1, coords_zero hzk fun s => (hc s).2⟩

/-- **`v + a u − d w = 0` with `u, v, w` rational and `1, a, d` independent over `ℚ` forces `u = v = w = 0`.** -/
theorem prim3 {k : ℕ} {u v w : Λ n} (hu : u ∈ RatH n k) (hv : v ∈ RatH n k) (hw : w ∈ RatH n k) {a d : ℝ}
    (ha : ∀ q : ℚ, (q : ℝ) ≠ a) (hd : ∀ q₀ q₁ : ℚ, (q₀ : ℝ) + q₁ * a ≠ d)
    (h : (a : ℂ) • u + v - (d : ℂ) • w = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  obtain ⟨huk, cu⟩ := ratH_le_ratCoord n k hu
  obtain ⟨hvk, cv⟩ := ratH_le_ratCoord n k hv
  obtain ⟨hwk, cw⟩ := ratH_le_ratCoord n k hw
  have hsum : (a : ℂ) • (⟨u, huk⟩ : ⋀[ℂ]^k (M n)) + ⟨v, hvk⟩ - (d : ℂ) • ⟨w, hwk⟩ = 0 := Subtype.ext h
  have hc : ∀ s, ((bas n).exteriorPower k).repr ⟨u, huk⟩ s = 0 ∧ ((bas n).exteriorPower k).repr ⟨v, hvk⟩ s = 0 ∧
      ((bas n).exteriorPower k).repr ⟨w, hwk⟩ s = 0 := by
    intro s
    obtain ⟨qu, hqu⟩ := cu s
    obtain ⟨qv, hqv⟩ := cv s
    obtain ⟨qw, hqw⟩ := cw s
    have e := congrArg (fun z => ((bas n).exteriorPower k).repr z s) hsum
    simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, hqu, hqv, hqw,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at e
    have e' : a * qu + qv - d * qw = 0 := by
      have := congrArg Complex.re e
      simpa using this
    have hw0 : qw = 0 := by
      by_contra hw0
      have : (qw : ℝ) ≠ 0 := by exact_mod_cast hw0
      apply hd (qv / qw) (qu / qw)
      push_cast
      field_simp
      linarith
    subst hw0
    have hu0 : qu = 0 := by
      by_contra hu0
      have : (qu : ℝ) ≠ 0 := by exact_mod_cast hu0
      apply ha (-qv / qu)
      push_cast
      field_simp
      simp at e'
      linarith
    subst hu0
    simp at e'
    rw [hqu, hqv, hqw, e']
    simp
  exact ⟨coords_zero huk fun s => (hc s).1, coords_zero hvk fun s => (hc s).2.1, coords_zero hwk fun s => (hc s).2.2⟩

/-- **Off the corners every Hodge class of `Eⁿ` is killed by `sl₂`.** -/
theorem sl2_kills {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : ¬ RH.CMTorus.HodgeLocus.IsCM τ) {p : ℕ} {x : Λ n}
    (hx : x ∈ Hdg n τ p) : Fo n x = 0 ∧ Ho n x = 0 ∧ Eo n x = 0 := by
  have hK := der_K_Hpq τ p hx.2
  rw [der_K] at hK
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply] at hK
  set a := τ.re with ha_def
  set d := Complex.normSq τ with hd_def
  have hu := Ho_ratH (2 * p) hx.1
  have hv := Eo_ratH (2 * p) hx.1
  have hw := Fo_ratH (2 * p) hx.1
  have B1 := Fo_Eo x
  have B2 := Ho_Eo x
  have B3 := Ho_Fo x
  have hd0 : d ≠ 0 := by
    rw [hd_def, Ne, Complex.normSq_eq_zero]
    intro h0
    apply hτ
    rw [h0, Complex.zero_im]
  have hpos : 0 < d - a ^ 2 := by
    rw [hd_def, ha_def, Complex.normSq_apply]
    have : 0 < τ.im ^ 2 := by positivity
    nlinarith
  by_cases hA : ∃ qa : ℚ, (qa : ℝ) = a
  · obtain ⟨qa, hqa⟩ := hA
    have hD : ∀ q : ℚ, (q : ℝ) ≠ -d := fun q hq =>
      hcm (isCM_of_rat (qd := -q) hqa (by rw [← hd_def]; push_cast; linarith))
    have hy : Eo n x + qa • Ho n x ∈ RatH n (2 * p) := add_mem hv (Submodule.smul_mem _ _ hu)
    have hrel : (Eo n x + qa • Ho n x) + ((-d : ℝ) : ℂ) • Fo n x = 0 := by
      rw [← Rat.cast_smul_eq_qsmul ℂ, show ((qa : ℚ) : ℂ) = (a : ℂ) by rw [← hqa]; push_cast; rfl]
      push_cast
      linear_combination (norm := module) hK
    obtain ⟨h1, h2⟩ := prim2 hy hw hD hrel
    rw [h2, map_zero, smul_zero, sub_eq_zero] at B3
    rw [h2, map_zero, sub_zero] at B1
    have hv' : Eo n x = -(a : ℂ) • Ho n x := by
      rw [← Rat.cast_smul_eq_qsmul ℂ, show ((qa : ℚ) : ℂ) = (a : ℂ) by rw [← hqa]; push_cast; rfl] at h1
      linear_combination (norm := module) h1
    rw [hv', map_smul, ← B3, smul_zero] at B1
    have hu0 : Ho n x = 0 := B1.symm
    refine ⟨h2, hu0, ?_⟩
    rw [hv', hu0, smul_zero]
  · have hA' : ∀ q : ℚ, (q : ℝ) ≠ a := fun q hq => hA ⟨q, hq⟩
    by_cases hdep : ∃ q₀ q₁ : ℚ, (q₀ : ℝ) + q₁ * a = d
    · obtain ⟨q₀, q₁, hq⟩ := hdep
      have hy : Eo n x - q₀ • Fo n x ∈ RatH n (2 * p) := sub_mem hv (Submodule.smul_mem _ _ hw)
      have hz : Ho n x - q₁ • Fo n x ∈ RatH n (2 * p) := sub_mem hu (Submodule.smul_mem _ _ hw)
      have hrel : (Eo n x - q₀ • Fo n x) + (a : ℂ) • (Ho n x - q₁ • Fo n x) = 0 := by
        rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ]
        have hdc : (d : ℂ) = (q₀ : ℂ) + (q₁ : ℂ) * (a : ℂ) := by rw [← hq]; push_cast; ring
        rw [hdc] at hK
        linear_combination (norm := module) hK
      obtain ⟨h1, h2⟩ := prim2 hy hz hA' hrel
      have hv' : Eo n x = (q₀ : ℂ) • Fo n x := by
        rw [← Rat.cast_smul_eq_qsmul ℂ] at h1
        exact sub_eq_zero.1 h1
      have hu' : Ho n x = (q₁ : ℂ) • Fo n x := by
        rw [← Rat.cast_smul_eq_qsmul ℂ] at h2
        exact sub_eq_zero.1 h2
      simp only [hv', hu', map_smul] at B1 B2 B3
      have hfac : ((4 * q₀ + q₁ ^ 2 : ℚ) : ℂ) • Fo n x = 0 := by
        push_cast
        linear_combination (norm := module) -(q₀ : ℂ) • B3 - (q₁ : ℂ) • B1 + B2
      have hne : (4 * q₀ + q₁ ^ 2 : ℚ) ≠ 0 := by
        intro h0
        have h0' : (4 * q₀ + q₁ ^ 2 : ℝ) = 0 := by exact_mod_cast h0
        rw [← hq] at hpos
        nlinarith [sq_nonneg (a - q₁ / 2)]
      have hw0 : Fo n x = 0 := by
        rcases smul_eq_zero.1 hfac with h | h
        · exact absurd (by exact_mod_cast h) hne
        · exact h
      refine ⟨hw0, ?_, ?_⟩
      · rw [hu', hw0, smul_zero]
      · rw [hv', hw0, smul_zero]
    · have hD : ∀ q₀ q₁ : ℚ, (q₀ : ℝ) + q₁ * a ≠ d := fun q₀ q₁ h => hdep ⟨q₀, q₁, h⟩
      obtain ⟨h1, h2, h3⟩ := prim3 hu hv hw hA' hD hK
      exact ⟨h3, h1, h2⟩

end RH.CMTorus.HodgeRing
