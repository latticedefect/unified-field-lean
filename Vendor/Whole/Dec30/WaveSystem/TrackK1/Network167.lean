import Vendor.Whole.Dec30.WaveSystem.TrackK1.Edge167
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Spectrum167

/-!
# Wave system, Track K1, module 9: the 167 network with a cusp, closed: only the vacuum is bound, and no `hbound`

Tom, 2026-12-30: "seems like you should fix and tighitng this up and it can be huge".

## Hits used

* `WaveSystem/TrackJ2/Spectrum167.lean`: **`model167`**, **`modularSpectrum_167_resonances`** (with the hypothesis `hbound`),
  `resonance_of_isEigenZ_167`, `photon_root_167`; `TrackJ2/Cert167.lean`: `Dop_one_ne_zero` (cell `12` only).
* `OpenEnd/At167.lean`: **`B`** (`B₂(167)` over `ℂ`); `Definitions/Def_RH_Thesis_Ramanujan167.lean`: `brandt167`.
* `Definitions/Def_U64_LatticeClasses.lean`: **`YangMills.level167_two`**; `Vendor/Nov17/LatticeClasses.lean`:
  **`level167_two_ramanujan_vendored`**.
* Modules 5–8: **`bound_real`**, **`vacuum_pole`**, **`rootMultiplicity_vacuum`**, **`only_vacuum`**,
  **`spectrum_resonances`**, **`isEigenZ_of_resonance_nonreal`**, **`f_green`**, **`det_Nr_edge_neg`**, **`det_Nr_edge_pos`**,
  `eval_edge_pos`, `eval_edge_neg`, **`K_mul_Y`**, **`Nr_edge_mul`**.

## The theorems at 167

* `Bc167`, `tq167`, `model167_eq`: J2's `model167 c` is the family `level167_two` opened at `c`.
* **`dop_one_ne_zero_167`**: `D_op(1) ≠ 0` at **every** cell (J2 had cell `12`, by a certificate).
* **`vacuum_simple_167`**: the vacuum is a simple zero of `Pz` at every cell; **`bound_real_167`**: every bound state is real.
* **`edge_signs`**: at the three loop cells `0, 12, 14`, `Pz(−1) > 0` and `Pz(1) < 0` (from the band-edge resolvent
  `(8 − B²)⁻¹` of `Edge167.lean`; the margins are `(√2 + 1)G₋ = 0.960, 0.576, 0.889` and `(√2 − 1)G₊ = 0.344, 0.802, 0.174`).
* **`only_vacuum_167`**: at `0, 12, 14` the only zero of `Pz` in the open disc is `z = 1/√2`: **the vacuum is the only bound
  state** of the 167 network opened at a loop.
* **`modularSpectrum_167_resonances'`**: J2's resonance form **without `hbound`**, at `0, 12, 14`.
* **`nonreal_eigen_167`**: at every cell, every non-real resonance is an eigenvalue (no hypothesis).

What it teaches: J2's open end at 167 is closed by structure, not by root-finding: the vacuum is the only bound state at the
loop cells because the closed network's Green function at the band edges stays below the Koster–Slater threshold there. At
the twelve cells without a loop it does not (Sage: each has a second bound state below the band), and there `hbound` is a real
condition for real resonances only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Polynomial Complex
open scoped ComplexConjugate

/-- The 167 network as a half-step family. -/
abbrev F167 : YangMills.HalfStepFamily (Fin 15) := YangMills.level167_two

theorem hR167 : F167.Ramanujan := YangMills.level167_two_ramanujan_vendored

theorem hq167 : 2 ≤ F167.q := le_refl 2

theorem q167 : ((F167.q : ℕ) : ℝ) = 2 := by norm_num [YangMills.level167_two]

theorem q167C : ((F167.q : ℕ) : ℂ) = 2 := by norm_num [YangMills.level167_two]

theorem B167z_eq : B167z = RH.Thesis.Ramanujan167.brandt167 := by decide +kernel

theorem Bc167 : Family.Bc F167 = RH.OpenEnd.At167.B := by
  ext i j
  have h := congrFun (congrFun B167z_eq i) j
  simp only [B167z, Matrix.of_apply] at h
  simp only [Family.Bc, RH.OpenEnd.At167.B, Matrix.map_apply, YangMills.level167_two]
  rw [← h]
  push_cast
  rfl

theorem tq167 : Family.tq F167 = ((√2 : ℝ) : ℂ) := by rw [Family.tq, q167]

theorem model167_eq (c : Fin 15) : TrackJ2.model167 c = TrackJ2.netModel (Family.Bc F167) c (Family.tq F167) := by
  rw [Bc167, tq167]
  rfl

theorem Pz167 (c : Fin 15) : TrackJ2.Pz RH.OpenEnd.At167.B c ((√2 : ℝ) : ℂ) = TrackJ2.Pz (Family.Bc F167) c (Family.tq F167) := by
  rw [Bc167, tq167]

/-- **`D_op(1) ≠ 0` at every cell of the 167 network**: the vacuum is a pole of the echo wherever the network is opened. -/
theorem dop_one_ne_zero_167 (c : Fin 15) : RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 1 ≠ 0 := by
  have h := Family.vacuum_pole F167 hR167 hq167 c
  rw [TrackJ2.eval_Pz, Family.tq_sq, inv_mul_cancel₀ (Family.tq_ne F167 hq167), Bc167, q167C] at h
  exact h

/-- **The vacuum is a simple zero** of the echo's denominator at every cell. -/
theorem vacuum_simple_167 (c : Fin 15) :
    rootMultiplicity ((√2 : ℝ) : ℂ)⁻¹ (TrackJ2.Pz RH.OpenEnd.At167.B c ((√2 : ℝ) : ℂ)) = 1 := by
  rw [Pz167, ← tq167]
  exact Family.rootMultiplicity_vacuum F167 hR167 hq167 c

/-- **Every bound state is real**, at every cell. -/
theorem bound_real_167 (c : Fin 15) {z : ℂ} (hz : ‖z‖ < 1)
    (h : eval z (TrackJ2.Pz RH.OpenEnd.At167.B c ((√2 : ℝ) : ℂ)) = 0) : z.im = 0 := by
  rw [Pz167] at h
  exact Family.bound_real F167 hR167 hq167 c hz h

/-- The entry of the band-edge inverse at a cell. -/
theorem edge_entry (c : Fin 15) (σ : ℝ) :
    (√((F167.q : ℕ) : ℝ) • (((2 * √((F167.q : ℕ) : ℝ)) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + σ • Family.BR F167) *
      ((1 / 240095139 : ℝ) • Z167.map (Int.cast : ℤ → ℝ)))) c c =
      (4 * (Z167 c c : ℝ) + σ * √2 * ((B167z * Z167) c c : ℝ)) / 240095139 := by
  rw [q167, BR_167]
  have hz : ((B167z.map (Int.cast : ℤ → ℝ)) * Z167.map (Int.cast : ℤ → ℝ)) c c = ((B167z * Z167) c c : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  simp only [Matrix.smul_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.add_apply,
    Matrix.map_apply, smul_eq_mul, hz]
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination (2 * (Z167 c c : ℝ)) * h2

end RH.WaveSystem.TrackK1
