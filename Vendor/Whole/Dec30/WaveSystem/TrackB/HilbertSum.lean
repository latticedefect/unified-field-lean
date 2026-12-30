import Vendor.Whole.Dec30.WaveSystem.TrackB.HalfLine

/-!
# Wave system, Track B, module 4: the countable exponential model, one line per rate

Plan: `dag/plans/2026-12-30_wave_system.md`, layer L4, stage 1.

## Hits used

* `RH.Paths.Scattering.LaxPhillips`, `K`, `Z`, `IsEigen` (`Definitions/Def_RH_Triangle_Scattering.lean`).
* Module `Abstract`: `ExpSystem`, `toLP`, `isEigen_iff_of_orthogonal`, `Z_e_of_orthogonal`, `mem_Dp`.
* Module `HalfLine`: `DmL2`, `transl_mem_DmL2`, `mem_DmL2_orth_iff`, `expL2`, `expL2_ne_zero`, `expL2_mem_orth`, `shift_expL2`.
* `Vendor/Whole/Dec27/SyntheticRR/GenericHP.lean`: the pattern of `gFlow` (a coordinatewise isometry of `ℓ²` and its
  `norm_map'` through `lp.norm_eq_tsum_rpow`), followed here with `L²(ℝ)` coordinates in place of `ℂ`.
* Mathlib: `lp.inner_single_left`, `lp.inner_single_right`, `lp.inner_eq_tsum`, `memℓp_norm_iff`.

## The model

`H = ℓ²(ι, L²(ℝ))`, the Hilbert sum of one line per index, with the translations acting on every line (`hsTransl`), the
incoming space `Dm = ⊕ Dm_line` (`DmHS`), and the profile `e_i = e_{μ_i}` placed on line `i` (`lp.single`). Profiles on
different lines are orthogonal, so the abstract theorem's minimality is free:
* **`hsLP_isEigen_iff`**: for any family `μ : ι → ℂ` with `Re μ_i < 0`, `IsEigen ν ↔ ∃ i, ν = μ i`;
* **`hsLP_Z`**: `Z(t) e_i = e^{μ_i t} e_i` for `t ≥ 0`;
* `hsLP_mem_Dm`, **`hsLP_mem_Dp`**: on every line, `Dm` is the functions vanishing on `(0, ∞)`, `Dp` the functions vanishing on
  `(−∞, 0)` and orthogonal to that line's profile.

**What it teaches.** Any countable set of points in the left half-plane is the full eigenvalue set of a Lax–Phillips system built
from translations alone: spectral data of this kind carries no constraint beyond `Re μ < 0`. The content of a Lax–Phillips
theorem is therefore in identifying a given geometric system (the automorphic wave equation on the space of lattices) with
such a model, which is what the plan's layers L1–L3 and L5 do.

## What is not here

The identification of this model with the automorphic wave group on `SL₂(ℤ)\ℍ` (plan, layers L2c, L3, L5). The model's lines
are independent channels; the modular surface has one cusp, one channel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackB

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*}

/-- `ℓ²(ι, L²(ℝ))`: one copy of the line for each index. -/
abbrev HS (ι : Type*) : Type _ := lp (fun _ : ι => L2R) 2

theorem memℓp_transl (t : ℝ) (F : HS ι) : Memℓp (fun i => transl t (F i)) 2 := by
  have h := lp.memℓp F
  rw [← memℓp_norm_iff] at h ⊢
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- Translation on every line, as a linear isometry of `ℓ²(ι, L²(ℝ))`. -/
def hsTranslIso (t : ℝ) : HS ι →ₗᵢ[ℂ] HS ι where
  toFun F := ⟨fun i => transl t (F i), memℓp_transl t F⟩
  map_add' F G := by
    apply lp.ext; funext i
    show transl t ((F + G : HS ι) i) = transl t (F i) + transl t (G i)
    rw [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c F := by
    apply lp.ext; funext i
    show transl t ((c • F : HS ι) i) = c • transl t (F i)
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul]
  norm_map' F := by
    have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    refine tsum_congr fun i => ?_
    show ‖transl t (F i)‖ ^ _ = _
    rw [LinearIsometryEquiv.norm_map]

theorem hsTranslIso_apply (t : ℝ) (F : HS ι) (i : ι) : hsTranslIso t F i = transl t (F i) := rfl

theorem hsTranslIso_add (t s : ℝ) (F : HS ι) : hsTranslIso (t + s) F = hsTranslIso t (hsTranslIso s F) := by
  apply lp.ext; funext i
  simp only [hsTranslIso_apply, transl_add]

theorem hsTranslIso_zero (F : HS ι) : hsTranslIso 0 F = F := by
  apply lp.ext; funext i
  simp only [hsTranslIso_apply, transl_zero]

/-- **The translation group on `ℓ²(ι, L²(ℝ))`**, acting on every line. -/
def hsTransl (t : ℝ) : HS ι ≃ₗᵢ[ℂ] HS ι :=
  LinearIsometryEquiv.ofSurjective (hsTranslIso t) fun F =>
    ⟨hsTranslIso (-t) F, by rw [← hsTranslIso_add, add_neg_cancel, hsTranslIso_zero]⟩

theorem hsTransl_apply (t : ℝ) (F : HS ι) (i : ι) : hsTransl t F i = transl t (F i) := rfl

/-- **The incoming subspace**: on every line, the functions vanishing on `(0, ∞)`. -/
def DmHS : Submodule ℂ (HS ι) where
  carrier := {F | ∀ i, F i ∈ DmL2}
  add_mem' {F G} hF hG i := by
    show (F + G : HS ι) i ∈ DmL2
    rw [lp.coeFn_add, Pi.add_apply]
    exact DmL2.add_mem (hF i) (hG i)
  zero_mem' i := by
    show (0 : HS ι) i ∈ DmL2
    rw [lp.coeFn_zero, Pi.zero_apply]
    exact DmL2.zero_mem
  smul_mem' c F hF i := by
    show (c • F : HS ι) i ∈ DmL2
    rw [lp.coeFn_smul, Pi.smul_apply]
    exact DmL2.smul_mem c (hF i)

theorem mem_DmHS {F : HS ι} : F ∈ (DmHS : Submodule ℂ (HS ι)) ↔ ∀ i, F i ∈ DmL2 := Iff.rfl

/-- `Dmᗮ` is, line by line, `DmL2ᗮ`. -/
theorem mem_DmHS_orth_iff {F : HS ι} : F ∈ (DmHS : Submodule ℂ (HS ι))ᗮ ↔ ∀ i, F i ∈ DmL2ᗮ := by
  classical
  constructor
  · intro hF i
    rw [Submodule.mem_orthogonal]
    intro g hg
    have hs : lp.single 2 i g ∈ (DmHS : Submodule ℂ (HS ι)) := by
      intro j
      rw [lp.single_apply]
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact hg
      · rw [Pi.single_eq_of_ne hj]; exact DmL2.zero_mem
    have := Submodule.inner_right_of_mem_orthogonal hs hF
    rwa [lp.inner_single_left] at this
  · intro hF
    rw [Submodule.mem_orthogonal]
    intro d hd
    rw [lp.inner_eq_tsum]
    have : ∀ i, ⟪d i, F i⟫_ℂ = 0 := fun i => Submodule.inner_right_of_mem_orthogonal (hd i) (hF i)
    simp [this]

variable (μ : ι → ℂ) (hμ : ∀ i, (μ i).re < 0)

open Classical in
/-- The profile `e_{μ_i}` on line `i`. -/
def hsProfile (i : ι) : HS ι := lp.single 2 i (expL2 (μ i) (hμ i))

open Classical in
theorem hsProfile_inner_left (i : ι) (F : HS ι) : ⟪hsProfile μ hμ i, F⟫_ℂ = ⟪expL2 (μ i) (hμ i), F i⟫_ℂ :=
  lp.inner_single_left i _ F

open Classical in
theorem hsProfile_orth (i j : ι) (hij : i ≠ j) : ⟪hsProfile μ hμ i, hsProfile μ hμ j⟫_ℂ = 0 := by
  rw [hsProfile_inner_left, hsProfile, lp.single_apply, Pi.single_eq_of_ne hij, inner_zero_right]

open Classical in
theorem hsProfile_ne_zero (i : ι) : hsProfile μ hμ i ≠ 0 := by
  intro h
  have := congrArg (fun F : HS ι => F i) h
  simp only [hsProfile, lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply] at this
  exact expL2_ne_zero (hμ i) this

open Classical in
theorem hsProfile_shift (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    hsTransl (-t) (hsProfile μ hμ i) - Complex.exp (conj (μ i) * t) • hsProfile μ hμ i ∈
      (DmHS : Submodule ℂ (HS ι)) := by
  intro j
  rw [lp.coeFn_sub, Pi.sub_apply, hsTransl_apply, lp.coeFn_smul, Pi.smul_apply, hsProfile, lp.single_apply]
  by_cases hj : j = i
  · subst hj; rw [Pi.single_eq_same]; exact shift_expL2 (hμ j) ht
  · rw [Pi.single_eq_of_ne hj, map_zero, smul_zero, sub_zero]; exact DmL2.zero_mem

/-- **Exponential scattering data on `ℓ²(ι, L²(ℝ))`**, one profile per line. -/
def hsSystem : ExpSystem (HS ι) ι where
  U := hsTransl
  U_zero F := hsTranslIso_zero F
  U_add t s F := hsTranslIso_add t s F
  Dm := DmHS
  incoming t ht F hF i := transl_mem_DmL2 ht (hF i)
  e := hsProfile μ hμ
  μ := μ
  e_orth i := by
    rw [mem_DmHS_orth_iff]
    intro j
    classical
    rw [hsProfile, lp.single_apply]
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]; exact expL2_mem_orth (hμ j)
    · rw [Pi.single_eq_of_ne hj]; exact Submodule.zero_mem _
  shift i _ ht := hsProfile_shift μ hμ i ht

/-- **The countable exponential Lax–Phillips system.** -/
def hsLP : RH.Paths.Scattering.LaxPhillips (HS ι) := (hsSystem μ hμ).toLP

theorem hsLP_U (t : ℝ) (F : HS ι) (i : ι) : (hsLP μ hμ).U t F i = transl t (F i) := rfl

/-- On every line, `Dm` is the functions vanishing on `(0, ∞)`. -/
theorem hsLP_mem_Dm {F : HS ι} :
    F ∈ (hsLP μ hμ).Dm ↔ ∀ i, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → (F i : ℝ → ℂ) x = 0 := Iff.rfl

/-- On every line, `Dp` is the functions vanishing on `(−∞, 0)` and orthogonal to that line's profile. -/
theorem hsLP_mem_Dp {F : HS ι} :
    F ∈ (hsLP μ hμ).Dp ↔
      ∀ i, (∀ᵐ x ∂(volume : Measure ℝ), x < 0 → (F i : ℝ → ℂ) x = 0) ∧ ⟪expL2 (μ i) (hμ i), F i⟫_ℂ = 0 := by
  show F ∈ (hsSystem μ hμ).Dp ↔ _
  rw [(hsSystem μ hμ).mem_Dp]
  show F ∈ (DmHS : Submodule ℂ (HS ι))ᗮ ∧ (∀ i, ⟪hsProfile μ hμ i, F⟫_ℂ = 0) ↔ _
  simp only [mem_DmHS_orth_iff, mem_DmL2_orth_iff, hsProfile_inner_left]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- **The eigenvalues are exactly the rates.** -/
theorem hsLP_isEigen_iff (ν : ℂ) : (hsLP μ hμ).IsEigen ν ↔ ∃ i, ν = μ i :=
  (hsSystem μ hμ).isEigen_iff_of_orthogonal (hsProfile_ne_zero μ hμ) (hsProfile_orth μ hμ) ν

/-- **`Z(t) e_i = e^{μ_i t} e_i`** for `t ≥ 0`. -/
theorem hsLP_Z (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    (hsLP μ hμ).Z t (hsProfile μ hμ i) = Complex.exp (μ i * t) • hsProfile μ hμ i :=
  (hsSystem μ hμ).Z_e_of_orthogonal (hsProfile_orth μ hμ) i ht

theorem hsLP_profile_mem_K (i : ι) : hsProfile μ hμ i ∈ (hsLP μ hμ).K := (hsSystem μ hμ).e_mem_K i

end RH.WaveSystem.TrackB
