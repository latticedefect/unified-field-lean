import Vendor.Whole.Dec24.GravityLaw.Horizon.AreaLaw

/-!
# The first law leaves a spinning hole one entropy: a quarter of the area

**In plain words.** Suppose a hole has an entropy of some kind, a function of its mass and spin and nothing else, and that heat is counted with it at the hole's own temperature `κ₊/2π`. Then it is a quarter of the area and a
fixed number. If in addition a hole twice as large has four times the entropy, the fixed number is zero.

* `subExtremal_preconnected`: every hole that is not cold can be reached from every other.
* **`entropy_forced`**: `dS = (2π/κ₊)(dM − Ω₊ dJ)` on the holes that are not cold, iff `S = A/4 + C`.
* **`entropy_quarter`**: with the scaling `S(cM, c²J) = c² S(M, J)` of one single `c > 1`, `S = A/4`.

`first_law` is the derivative of the area; this is the converse. Used by name: `first_law`, `area_spin`, `subExtremal_isOpen` (`Horizon/AreaLaw.lean`). The temperature `κ₊/2π` is put in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeadJoins

open Set Real RH.GravityLaw RH.GravityLaw.Horizon RH.KerrComplexTime RH.FabricEntropy

open scoped Topology

theorem subExtremal_preconnected : IsPreconnected subExtremal := by
  have h1 : IsPreconnected (Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) := isPreconnected_Ioi.prod isPreconnected_Ioo
  have h2 : subExtremal = (fun p : ℝ × ℝ => (p.1, p.2 * p.1 ^ 2)) '' (Ioi (0 : ℝ) ×ˢ Ioo (-1 : ℝ) 1) := by
    ext x
    constructor
    · rintro ⟨h, h'⟩
      have h3 : 0 < x.1 ^ 2 := pow_pos h 2
      have h4 := abs_lt.1 h'
      refine ⟨(x.1, x.2 / x.1 ^ 2), ⟨h, ?_, ?_⟩, Prod.ext rfl (div_mul_cancel₀ _ h3.ne')⟩
      · show -1 < x.2 / x.1 ^ 2
        rw [lt_div_iff₀ h3]; linarith
      · show x.2 / x.1 ^ 2 < 1
        rw [div_lt_one h3]; exact h4.2
    · rintro ⟨p, ⟨h, h3, h4⟩, rfl⟩
      have h : 0 < p.1 := h
      refine ⟨h, ?_⟩
      show |p.2 * p.1 ^ 2| < p.1 ^ 2
      rw [abs_mul, abs_of_pos (pow_pos h 2)]
      exact mul_lt_of_lt_one_left (pow_pos h 2) (abs_lt.2 ⟨h3, h4⟩)
  rw [h2]
  exact h1.image _ (by fun_prop)

/-- The change of the entropy that the first law asks for at the temperature `κ₊/2π`. -/
def heatForm (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (2 * π / kp x.1 (spin x)) • (ContinuousLinearMap.fst ℝ ℝ ℝ - omp x.1 (spin x) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem area_heat {x : ℝ × ℝ} (hx : x ∈ subExtremal) : HasFDerivAt (fun y : ℝ × ℝ => area y.1 (spin y) / 4) (heatForm x) x := by
  have h := (first_law hx).const_mul (1 / 4 : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · show area y.1 (spin y) / 4 = 1 / 4 * area y.1 (spin y)
    ring
  · ext <;> (simp [heatForm]; ring)

/-- **The first law fixes the entropy of a spinning hole up to one number.** -/
theorem entropy_forced (S : ℝ × ℝ → ℝ) :
    (∀ x ∈ subExtremal, HasFDerivAt S (heatForm x) x) ↔ ∃ C : ℝ, ∀ x ∈ subExtremal, S x = area x.1 (spin x) / 4 + C := by
  constructor
  · intro h
    have hd : ∀ x ∈ subExtremal, HasFDerivAt (fun y => S y - area y.1 (spin y) / 4) (0 : ℝ × ℝ →L[ℝ] ℝ) x := fun x hx => by
      have := (h x hx).sub (area_heat hx)
      rwa [sub_self] at this
    obtain ⟨C, hC⟩ := subExtremal_isOpen.exists_is_const_of_fderiv_eq_zero subExtremal_preconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => (hd x hx).fderiv
    exact ⟨C, fun x hx => by have := hC x hx; linarith⟩
  · rintro ⟨C, hC⟩ x hx
    refine ((area_heat hx).add_const C).congr_of_eventuallyEq ?_
    filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy using hC y hy

/-- **And with the scaling of an area it is a quarter of the area.** -/
theorem entropy_quarter {S : ℝ × ℝ → ℝ} (h : ∀ x ∈ subExtremal, HasFDerivAt S (heatForm x) x) {c : ℝ} (hc : 1 < c)
    (hs : ∀ x ∈ subExtremal, S (c * x.1, c ^ 2 * x.2) = c ^ 2 * S x) : ∀ x ∈ subExtremal, S x = area x.1 (spin x) / 4 := by
  obtain ⟨C, hC⟩ := (entropy_forced S).1 h
  intro x hx
  have c0 : 0 < c := by linarith
  have hy : ((c * x.1, c ^ 2 * x.2) : ℝ × ℝ) ∈ subExtremal := by
    refine ⟨mul_pos c0 hx.1, ?_⟩
    show |c ^ 2 * x.2| < (c * x.1) ^ 2
    rw [abs_mul, abs_of_pos (pow_pos c0 2), mul_pow]
    exact mul_lt_mul_of_pos_left hx.2 (pow_pos c0 2)
  have h1 := hs x hx
  rw [hC x hx, hC _ hy, area_spin hx, area_spin hy] at h1
  have e : √((c * x.1) ^ 4 - (c ^ 2 * x.2) ^ 2) = c ^ 2 * √(x.1 ^ 4 - x.2 ^ 2) := by
    rw [show (c * x.1) ^ 4 - (c ^ 2 * x.2) ^ 2 = (c ^ 2) ^ 2 * (x.1 ^ 4 - x.2 ^ 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]
  simp only [e] at h1
  have h2 : (c ^ 2 - 1) * C = 0 := by linear_combination -h1
  have h3 : c ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hC x hx, (mul_eq_zero.1 h2).resolve_left h3, add_zero]

end RH.LeadJoins

#print axioms RH.LeadJoins.entropy_forced
#print axioms RH.LeadJoins.entropy_quarter
