import Vendor.Whole.Jan01.OneConstant.Split
import Vendor.Whole.Dec31.GaugeUniverse.Coupled

/-!
# What light leaves free in a closed universe: nothing

`Split.lean` for the tree's universes `a² (−dη² + γ_K)`, `K` the curvature of space. Here the scale factor is only `C²`.

* **`universe_curvature`**: in every universe with radiation, at every time and place, `R = 4Λ`.
* **`filled_iff`**: a scale factor is that of a universe with radiation exactly when its scalar curvature, `6 (a″ + K a)/a³`, is one number; that number is `4Λ`. **`radiation_read`**: and then the amount of radiation is `3 (a′² + K a²) − (R/4) a⁴`.
* **`gauge_curvature`**: with an `SU(2)` field as the only source, `R = 4Λ`.
* **`field_iff`**: near a time `t₀` a closed universe is held up by an `SU(2)` field with the constant `Λ` exactly when its curvature is `4Λ` near `t₀` and `Λ a⁴ ≤ 3 (a′² + a²)` at `t₀`. Both are conditions on the metric only.

**What it says.** Given the shape of a closed universe and that it is filled with light, or with an `SU(2)` field, both `Λ` and the amount of light are read from the shape. With dust the curvature alone does not give `Λ`: dust has a trace.

Used by name: `scalarCurvature_flrw`, `isUniverse_iff`, `constraint_conserved`, `isGaugeUniverse_iff`, `every_universe_has_a_field`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneConstant

open Set RH.GravityLaw RH.GravityLaw.Friedmann RH.GaugeUniverse

variable {a : ℝ → ℝ} {I : Set ℝ} {K Λ κ G ρ₀ : ℝ}

/-- At a point of the universe the curvature is `4Λ` exactly when the second equation of Friedmann holds at its time. -/
theorem curvature_iff (h : IsScale a I) {p : Coord 4} (hp : p ∈ slab I K) : scalarCurvature (flrw a K) p = 4 * Λ ↔ SecondOrder Λ K a (p 0) := by
  have ha := h.ne_zero _ hp.1
  rw [scalarCurvature_flrw (h.at hp.1) ha hp.2, div_eq_iff (pow_ne_zero 3 ha), SecondOrder]
  constructor <;> intro e <;> linarith

/-- **In every universe with radiation `R = 4Λ`.** -/
theorem universe_curvature (h : IsUniverse Λ K G ρ₀ a I) {p : Coord 4} (hp : p ∈ slab I K) : scalarCurvature (flrw a K) p = 4 * Λ :=
  (curvature_iff h.scale hp).2 ((isUniverse_iff.1 h).2 _ hp.1).2

/-- **The amount of radiation is read from the shape.** -/
theorem radiation_read (h : IsUniverse Λ K G ρ₀ a I) {p : Coord 4} (hp : p ∈ slab I K) :
    8 * Real.pi * G * ρ₀ = 3 * (deriv a (p 0) ^ 2 + K * a (p 0) ^ 2) - scalarCurvature (flrw a K) p / 4 * a (p 0) ^ 4 := by
  have c := ((isUniverse_iff.1 h).2 _ hp.1).1
  rw [Constraint] at c
  rw [universe_curvature h hp, c]; ring

/-- **Which universes light can fill**: those whose scalar curvature is one number, and the number is `4Λ`. -/
theorem filled_iff (h : IsScale a I) (hc : IsPreconnected I) (hκ : κ ≠ 0) (Λ : ℝ) :
    (∃ ρ₀, EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K)) ↔ ∀ p ∈ slab I K, scalarCurvature (flrw a K) p = 4 * Λ := by
  constructor
  · rintro ⟨ρ₀, hE⟩ p hp
    exact (curvature_iff h hp).2 (((einstein_iff h K Λ κ ρ₀).1 hE) _ hp.1).2
  · intro hR
    have h2 : ∀ t ∈ I, SecondOrder Λ K a t := fun t ht => by simpa using (curvature_iff h (slab_origin ht K)).1 (hR _ (slab_origin ht K))
    rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨0, fun p hp => absurd hp.1 (notMem_empty _)⟩
    · have h0 : Constraint Λ K (κ * ((3 * deriv a t₀ ^ 2 - Λ * a t₀ ^ 4 + 3 * K * a t₀ ^ 2) / κ)) a t₀ := by
        rw [mul_div_cancel₀ _ hκ, Constraint]; ring
      exact ⟨_, (einstein_iff h K Λ κ _).2 fun t ht => ⟨constraint_conserved h hc h2 ht₀ h0 t ht, h2 t ht⟩⟩

/-- **With an `SU(2)` field as the only source `R = 4Λ`.** -/
theorem gauge_curvature {e : ℝ} {φ : ℝ → ℝ} (h : IsGaugeUniverse Λ κ e a φ I) {p : Coord 4} (hp : p ∈ slab I 1) : scalarCurvature (flrw a 1) p = 4 * Λ :=
  (curvature_iff h.scale hp).2 ((isGaugeUniverse_iff.1 h).2.2 _ hp.1).2.2

/-- **Which closed universes an `SU(2)` field can hold up near a time `t₀`**: those with `R = 4Λ` near `t₀` and `Λ a⁴ ≤ 3 (a′² + a²)` at `t₀`. -/
theorem field_iff {e : ℝ} (h : IsScale a I) (hG : 0 < G) (he : e ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∃ φ : ℝ → ℝ, ∃ ε > 0, IsGaugeUniverse Λ (8 * Real.pi * G) e a φ (Ioo (t₀ - ε) (t₀ + ε))) ↔
      (∃ ε > 0, ∀ p ∈ slab (Ioo (t₀ - ε) (t₀ + ε)) 1, scalarCurvature (flrw a 1) p = 4 * Λ) ∧ Λ * a t₀ ^ 4 ≤ 3 * (deriv a t₀ ^ 2 + a t₀ ^ 2) := by
  have hp := Real.pi_pos
  constructor
  · rintro ⟨φ, ε, hε, hu⟩
    have c := ((isGaugeUniverse_iff.1 hu).2.2 t₀ ⟨by linarith, by linarith⟩).2.1
    have hE : 0 ≤ energy φ t₀ := by unfold energy; positivity
    have hr : 0 ≤ 8 * Real.pi * G * (3 / (2 * e ^ 2) * energy φ t₀) := by positivity
    rw [Constraint] at c
    exact ⟨⟨ε, hε, fun p hp => gauge_curvature hu hp⟩, by rw [c]; linarith⟩
  · rintro ⟨⟨ε, hε, hR⟩, hle⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 h.isOpen t₀ ht₀
    rw [Real.ball_eq_Ioo] at hsub
    have m1 := min_le_left ε δ
    have m2 := min_le_right ε δ
    have m0 := lt_min hε hδ
    have hs : IsScale a (Ioo (t₀ - min ε δ) (t₀ + min ε δ)) := h.mono isOpen_Ioo ((Ioo_subset_Ioo (by linarith) (by linarith)).trans hsub)
    have ht : t₀ ∈ Ioo (t₀ - min ε δ) (t₀ + min ε δ) := ⟨by linarith, by linarith⟩
    obtain ⟨ρ₀, hE⟩ := (filled_iff (K := 1) hs isPreconnected_Ioo (κ := 8 * Real.pi * G) (by positivity) Λ).2 fun p hp => hR p ⟨Ioo_subset_Ioo (by linarith) (by linarith) hp.1, hp.2⟩
    have hu : IsUniverse Λ 1 G ρ₀ a _ := ⟨hs, hE⟩
    have c := ((isUniverse_iff.1 hu).2 t₀ ht).1
    rw [Constraint] at c
    have hr : 0 ≤ 8 * Real.pi * G * ρ₀ := by linarith
    exact every_universe_has_a_field hu (nonneg_of_mul_nonneg_right hr (by positivity)) he ht

end RH.OneConstant

#print axioms RH.OneConstant.universe_curvature
#print axioms RH.OneConstant.radiation_read
#print axioms RH.OneConstant.filled_iff
#print axioms RH.OneConstant.gauge_curvature
#print axioms RH.OneConstant.field_iff
