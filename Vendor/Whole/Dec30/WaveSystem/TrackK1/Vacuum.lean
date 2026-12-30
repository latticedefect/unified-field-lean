import Vendor.Whole.Dec30.WaveSystem.TrackK1.Spectral

/-!
# Wave system, Track K1, module 4b: one vacuum mode, seen from every cell

## Hits used

* Module 4: `BR`, `spec`, `P`, `Q`, `Q_mul_P`, **`B_diag`**, **`spec_eigen`**, `BR_const`, **`const_of_vac`**,
  **`spec_dichotomy`**, `wt`, `wt_eq`, `wt_nonneg`, `wt_sum`.
* `Dec14/GapSurvival/GapSurvival.lean`: `eigen_three_photon` and `energies_167` (at `167`: the `3`-eigenspace is the photon line,
  and an eigenbasis has one vacuum); here for every family with `q ≥ 2`.
* Module 2: **`CellData`**.

## This module

* **`vac_exists`**: some index carries `q + 1` (the constants are an eigenvector); **`vac_unique`**: only one (`q ≥ 2`,
  Ramanujan).
* **`wt_vac_pos`**: the vacuum's weight at every cell is positive (its eigenvector is a nonzero constant).
* **`cellData F hR hq c`**: the spectral data of the cell `c`, with `i₀ = vac F c`.

What it teaches: the vacuum is seen from every cell, so its pole in the echo can never be hidden by the choice of the opened
cell; this is the general form of `Cert167.Dop_one_ne_zero`, which needed a certificate at one cell of one level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Finset

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- **Some mode is the vacuum.** -/
theorem vac_exists (c : ι) : ∃ i, spec F i = F.q + 1 := by
  set a := Q F *ᵥ (fun _ => (1 : ℝ)) with ha
  have hPa : P F *ᵥ a = fun _ => 1 := by rw [ha, mulVec_mulVec, mul_eq_one_comm.1 (Q_mul_P F), one_mulVec]
  have h2 : Q F *ᵥ ((P F * diagonal (spec F) * Q F) *ᵥ fun _ => (1 : ℝ)) =
      Q F *ᵥ (((F.q : ℝ) + 1) • fun _ => (1 : ℝ)) := by rw [← B_diag, BR_const]
  have e : Q F * (P F * diagonal (spec F) * Q F) = diagonal (spec F) * Q F := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q_mul_P, Matrix.one_mul]
  rw [mulVec_mulVec, mulVec_smul, e, ← mulVec_mulVec, ← ha] at h2
  have ha0 : a ≠ 0 := fun h0 => by
    have := congrFun hPa c
    rw [h0, mulVec_zero] at this
    exact zero_ne_one this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  refine ⟨i, ?_⟩
  have := congrFun h2 i
  simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact mul_right_cancel₀ hi this

/-- **Only one mode is the vacuum.** -/
theorem vac_unique (hR : F.Ramanujan) (hq : 2 ≤ F.q) {i j : ι} (hi : spec F i = F.q + 1)
    (hj : spec F j = F.q + 1) : i = j := by
  by_contra hij
  obtain ⟨-, hev_i⟩ := spec_eigen F i
  obtain ⟨hne_j, hev_j⟩ := spec_eigen F j
  rw [hi] at hev_i
  rw [hj] at hev_j
  obtain ⟨α, hα⟩ := const_of_vac F hR hq hev_i
  obtain ⟨β, hβ⟩ := const_of_vac F hR hq hev_j
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hne_j (by rw [hβ]; rfl)
  have hcomb : P F *ᵥ (β • Pi.single i (1 : ℝ) - α • Pi.single j 1) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, hα, hβ]
    funext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have h2 : β • Pi.single i (1 : ℝ) - α • Pi.single j 1 = 0 := by
    have := congrArg (fun v => Q F *ᵥ v) hcomb
    simpa [mulVec_mulVec, Q_mul_P] using this
  have := congrFun h2 i
  simp [Pi.single_apply, hij] at this
  exact hβ0 this

/-- The vacuum's index. -/
def vac (c : ι) : ι := (vac_exists F c).choose

theorem spec_vac (c : ι) : spec F (vac F c) = F.q + 1 := (vac_exists F c).choose_spec

/-- **The vacuum is seen from every cell**: its weight is positive. -/
theorem wt_vac_pos (hR : F.Ramanujan) (hq : 2 ≤ F.q) (c : ι) : 0 < wt F c (vac F c) := by
  obtain ⟨hne, hev⟩ := spec_eigen F (vac F c)
  rw [spec_vac] at hev
  obtain ⟨α, hα⟩ := const_of_vac F hR hq hev
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hne (by rw [hα]; rfl)
  have hP : P F c (vac F c) = α := by
    have := congrFun hα c
    rwa [mulVec_single_one, Matrix.col_apply] at this
  have hU : U F c (vac F c) ≠ 0 := fun h0 => by
    have : P F c (vac F c) = 0 := by simp only [P, diagonal_mul, h0, mul_zero]
    exact hα0 (hP ▸ this)
  rw [wt_eq]
  positivity

/-- **The spectral data of the cell `c`.** -/
def cellData (hR : F.Ramanujan) (hq : 2 ≤ F.q) (c : ι) : CellData ι where
  q := F.q
  lam := spec F
  w := wt F c
  i₀ := vac F c
  one_lt := by
    have : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
    linarith
  w_nonneg := wt_nonneg F c
  w_sum := wt_sum F c
  vac := spec_vac F c
  w_vac := wt_vac_pos F hR hq c
  ram := fun i hi => (spec_dichotomy F hR i).resolve_left fun h => hi (vac_unique F hR hq h (spec_vac F c))

end Family

end RH.WaveSystem.TrackK1
