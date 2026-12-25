import Vendor.Whole.Dec24.GravityLaw.KerrInterior
import Vendor.Whole.Dec24.GravityLaw.HoleLattice
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Null
import Vendor.Whole.Dec14.KerrCFT.KerrCFT

/-!
# The bulk time of the hole and its two chiralities

Tom, 2026-12-24: "holographic with a bulk time direction that makes them chiral". In the area-time chart of the hole's interior
(`KerrInterior.lean`) the time `τ` runs to the horizon at `τ → ∞`. The pieces were in the tree: the two null derivatives
`Dp = ∂_τ + e^(−τ) ∂_θ`, `Dm = ∂_τ − e^(−τ) ∂_θ` (`Gowdy/Null.lean`), the left and right temperatures `tL`, `tR` of the hole
(`RH.KerrCFT`, 2026-12-14, with `edge_temps`: at the Ramanujan edge the right temperature is `0`), and "no wave's hole has two
horizons" (`RH.GravityLaw.HoleLattice.rp_iff_no_two_horizons`).

* **`Dp_al`, `Dm_be`**: the chart's two angles are the two null coordinates: `θ − u` is constant along `Dp` and `θ + u` along
  `Dm` (`Dm_al`, `Dp_be`: their derivatives along the other direction).
* `null_cos`, `area_null`, `conjugate_null`: `k cos(θ − u) = Z + e^(−τ)`, `k cos(θ + u) = Z − e^(−τ)`; the area is
  `(k/2)(cos(θ − u) − cos(θ + u))` and `Z` is `(k/2)(cos(θ − u) + cos(θ + u))`.
* **`right_temperature`, `left_temperature`**: `k = 2π a T_R` and `M = 2π a T_L`; the half-width `k` of the wedge is `D M a` of
  `RH.KerrComplexTime` (`k_eq_D`).
* **`wedge_nonempty_iff`**: the wedge of bulk time is non-empty exactly when `k > 0`.
* **`bulk_time_iff_two_horizons`**: for the hole `M = λ/4`, `a = √q/2` of an eigenvalue: there is a wedge of bulk time exactly
  when `λ² > 4q`, exactly when the hole has two horizons (`RH.HeckeHoles.hole_two_horizons_iff`).
* `edge_no_bulk_time`: at the Ramanujan edge `λ = 2√q`, where `T_R = 0`, there is none.
* **`rp_iff_no_bulk_time`**: `RamanujanPetersson` holds exactly when no wave's hole has a wedge of bulk time.

What is not here: a boundary theory at `τ → ∞`, and a join of these two null directions to the wave's two conjugate weights
`1 ± i Im s` (`RH.Glue.wave_infinity`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.KerrChiral

open Real RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior RH.BilliardBound
  RH.GravityLaw.WaveRamanujan RH.HeckeHoles

variable {M a k : ℝ} {q : Coord 2}

/-! ## 1. The two null coordinates -/

/-- **`θ − u` is constant along `Dp`.** -/
theorem Dp_al (hk : 0 < k) (hq : q ∈ wedge k) : Dp (al k) q = 0 := by
  unfold Dp
  rw [partial_al hk hq 0, partial_al hk hq 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **`θ + u` is constant along `Dm`.** -/
theorem Dm_be (hk : 0 < k) (hq : q ∈ wedge k) : Dm (be k) q = 0 := by
  unfold Dm
  rw [partial_be hk hq 0, partial_be hk hq 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem Dm_al (hk : 0 < k) (hq : q ∈ wedge k) : Dm (al k) q = 2 * exp (-q 0) / (k * sin (al k q)) := by
  obtain ⟨hsa, -, -, -, -, -, -⟩ := trig hk hq
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  unfold Dm
  rw [partial_al hk hq 0, partial_al hk hq 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

theorem Dp_be (hk : 0 < k) (hq : q ∈ wedge k) : Dp (be k) q = -(2 * exp (-q 0) / (k * sin (be k q))) := by
  obtain ⟨-, hsb, -, -, -, -, -⟩ := trig hk hq
  have hk0 := hk.ne'
  have hb0 := hsb.ne'
  unfold Dp
  rw [partial_be hk hq 0, partial_be hk hq 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- `k cos(θ − u) = Z + e^(−τ)` and `k cos(θ + u) = Z − e^(−τ)`. -/
theorem null_cos (hk : 0 < k) (hq : q ∈ wedge k) :
    k * cos (al k q) = q 1 + exp (-q 0) ∧ k * cos (be k q) = q 1 - exp (-q 0) := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  have hcA : cos (al k q) = Af k q := cos_arccos (by linarith) hA.le
  have hcB : cos (be k q) = Bf k q := cos_arccos hB.le (by linarith)
  rw [hcA, hcB]
  unfold Af Bf
  exact ⟨mul_div_cancel₀ _ hk.ne', mul_div_cancel₀ _ hk.ne'⟩

/-- The area of the torus is the difference of a function of each null coordinate. -/
theorem area_null (hk : 0 < k) (hq : q ∈ wedge k) : exp (-q 0) = k / 2 * (cos (al k q) - cos (be k q)) := by
  obtain ⟨h1, h2⟩ := null_cos hk hq
  linear_combination (-(1 : ℝ) / 2) * h1 + (1 / 2) * h2

/-- The conjugate `Z` of the area is their sum. -/
theorem conjugate_null (hk : 0 < k) (hq : q ∈ wedge k) : q 1 = k / 2 * (cos (al k q) + cos (be k q)) := by
  obtain ⟨h1, h2⟩ := null_cos hk hq
  linear_combination (-(1 : ℝ) / 2) * h1 - (1 / 2) * h2

/-! ## 2. The width of the wedge is the right temperature -/

theorem k_eq_D (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : k = RH.KerrComplexTime.D M a := by
  unfold RH.KerrComplexTime.D
  rw [← hkM, Real.sqrt_sq hk.le]

/-- **`k = 2π a T_R`**: the half-width of the wedge of bulk time is the right temperature of the hole. -/
theorem right_temperature (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    2 * π * a * RH.KerrCFT.tR M a = k := by
  rw [k_eq_D hk hkM]
  unfold RH.KerrCFT.tR RH.KerrComplexTime.rp RH.KerrComplexTime.rm
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-- **`M = 2π a T_L`**: the mass is the left temperature. -/
theorem left_temperature (M : ℝ) (ha : a ≠ 0) : 2 * π * a * RH.KerrCFT.tL M a = M := by
  unfold RH.KerrCFT.tL RH.KerrComplexTime.rp RH.KerrComplexTime.rm
  have hπ := Real.pi_ne_zero
  field_simp
  ring

/-! ## 3. Bulk time exists exactly when the hole has two horizons -/

/-- **There is a wedge of bulk time exactly when `k > 0`.** -/
theorem wedge_nonempty_iff (k : ℝ) : (wedge k).Nonempty ↔ 0 < k := by
  constructor
  · rintro ⟨q, h1, h2⟩
    have hR : 0 < exp (-q 0) := exp_pos _
    linarith
  · intro hk
    refine ⟨![-log (k / 2), 0], ?_, ?_⟩
    · show -k < (0 : ℝ) - exp (-(-log (k / 2)))
      rw [neg_neg, exp_log (by linarith)]
      linarith
    · show (0 : ℝ) + exp (-(-log (k / 2))) < k
      rw [neg_neg, exp_log (by linarith)]
      linarith

/-- **For the hole of an eigenvalue, bulk time exists exactly when it has two horizons**: for `M = λ/4`, `a = √q/2` the wedge
is non-empty exactly when `λ² > 4q`. -/
theorem bulk_time_iff {q' : ℝ} (hq : 0 < q') (lam : ℝ) :
    (wedge (RH.KerrComplexTime.D (lam / 4) (√q' / 2))).Nonempty ↔ 4 * q' < lam ^ 2 := by
  rw [wedge_nonempty_iff, RH.KerrCFT.hole_D hq]
  constructor
  · intro h
    have h1 : 0 < √(lam ^ 2 - 4 * q') := by linarith
    have := Real.sqrt_pos.1 h1
    linarith
  · intro h
    have := Real.sqrt_pos.2 (by linarith : 0 < lam ^ 2 - 4 * q')
    linarith

theorem bulk_time_iff_two_horizons {q' : ℝ} (hq : 0 < q') (lam : ℝ) :
    (wedge (RH.KerrComplexTime.D (lam / 4) (√q' / 2))).Nonempty ↔
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (lam / 4) (√q' / 2) r₁ = 0 ∧ kerrDelta (lam / 4) (√q' / 2) r₂ = 0 := by
  rw [bulk_time_iff hq, hole_two_horizons_iff hq.le]

/-- At the Ramanujan edge `λ = 2√q`, where the right temperature is `0` (`RH.KerrCFT.edge_temps`), there is no bulk time. -/
theorem edge_no_bulk_time {q' : ℝ} (hq : 0 < q') : wedge (RH.KerrComplexTime.D (2 * √q' / 4) (√q' / 2)) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, bulk_time_iff hq]
  have hss : √q' ^ 2 = q' := Real.sq_sqrt hq.le
  have : (2 * √q') ^ 2 = 4 * q' := by rw [mul_pow, hss]; ring
  linarith

/-- **Ramanujan–Petersson holds exactly when no wave's hole has a wedge of bulk time.** -/
theorem rp_iff_no_bulk_time : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      wedge (RH.KerrComplexTime.D ((lam p).re / 4) (√(p : ℝ) / 2)) = ∅ := by
  constructor
  · intro hRP ψ s lam h p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [← Set.not_nonempty_iff_eq_empty, bulk_time_iff hp0]
    exact not_lt.2 (hRP ψ s lam h p hp)
  · intro H ψ s lam h p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h1 := H ψ s lam h p hp
    rw [← Set.not_nonempty_iff_eq_empty, bulk_time_iff hp0] at h1
    exact not_lt.1 h1

end RH.GravityLaw.KerrChiral
