import Vendor.Whole.Dec30.WaveSystem.TrackK1.Network167

/-!
# Wave system, Track K1, module 10: at the three loop cells of 167 the vacuum is the only bound state; `hbound` removed

## Hits used

* Module 9: `F167`, `hR167`, `hq167`, `q167`, `q167C`, **`Bc167`**, **`tq167`**, **`model167_eq`**, `Pz167`, **`edge_entry`**.
* Module 8: **`K_mul_Y`** (the certificate `(8 − B²)Z = 240095139`), **`Nr_edge_mul`**, `Z167`, `B167z`.
* Module 6: **`f_green`**, **`det_Nr_edge_neg`**, **`det_Nr_edge_pos`**, `eval_edge_pos`, `eval_edge_neg`.
* Module 7: **`only_vacuum`**, **`spectrum_resonances`**, **`isEigenZ_of_resonance_nonreal`**.
* `WaveSystem/TrackJ2/Spectrum167.lean`: **`model167`**, `modularSpectrum_167_resonances` (whose `hbound` is removed here).

## This module

* `edge_signs`: from the cell's entries `Z_cc`, `(BZ)_cc`, the two Koster–Slater conditions give `Pz(−1) > 0` and `Pz(1) < 0`.
* **`loop_edge_signs`**: at `c = 0, 12, 14`.
* **`only_vacuum_167`**: at `c = 0, 12, 14`, every zero of `Pz` in the open disc is `z = 1/√2`.
* **`modularSpectrum_167_resonances'`**: at `c = 0, 12, 14`, for `λ ≠ 0`,
  `IsEigenZ λ ↔ ∃ u, D_op(u) = 0 ∧ 1/√2 < |u| ∧ λ = conj(1/(√2 u))`, with no `hbound`.
* **`nonreal_eigen_167`**: at every cell, every non-real resonance is an eigenvalue.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Polynomial Complex
open scoped ComplexConjugate

/-- The band-edge inverse at 167. -/
def Minv167 (σ : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  √((F167.q : ℕ) : ℝ) • (((2 * √((F167.q : ℕ) : ℝ)) • (1 : Matrix (Fin 15) (Fin 15) ℝ) + σ • Family.BR F167) *
    ((1 / 240095139 : ℝ) • Z167.map (Int.cast : ℤ → ℝ)))

theorem Nr_Minv {σ : ℝ} (hσ : σ * σ = 1) : Family.Nr F167 (σ / √((F167.q : ℕ) : ℝ)) * Minv167 σ = 1 :=
  Family.Nr_edge_mul F167 (by rw [q167]; norm_num) hσ _ K_mul_Y

theorem sqrt2_bounds : 0 < √(2 : ℝ) ∧ √(2 : ℝ) < 3 / 2 ∧ √(2 : ℝ) ^ 2 = 2 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(2 : ℝ) := by positivity
  exact ⟨h0, by nlinarith, h2⟩

/-- **The edge signs from the cell's entries of the certificate.** -/
theorem edge_signs (c : Fin 15) (z b : ℤ) (hz : Z167 c c = z) (hb : (B167z * Z167) c c = b)
    (hp : 0 < 2 * ((240095139 : ℝ) + b - 4 * z) + (4 * z - 2 * b) * √2)
    (hm : 0 < 2 * ((240095139 : ℝ) + b - 4 * z) - (4 * z - 2 * b) * √2) :
    0 < (eval (-1 : ℂ) (TrackJ2.Pz (Family.Bc F167) c (Family.tq F167))).re ∧
      (eval (1 : ℂ) (TrackJ2.Pz (Family.Bc F167) c (Family.tq F167))).re < 0 := by
  obtain ⟨ha0, -, ha2⟩ := sqrt2_bounds
  have hinv : 1 / √(2 : ℝ) = √2 / 2 := by
    rw [div_eq_div_iff ha0.ne' two_ne_zero]
    nlinarith
  have hp1 := Nr_Minv (σ := 1) (by norm_num)
  have hm1 := Nr_Minv (σ := -1) (by norm_num)
  rw [neg_div] at hm1
  have hdp := Matrix.det_ne_zero_of_right_inverse hp1
  have hdm := Matrix.det_ne_zero_of_right_inverse hm1
  constructor
  · rw [Family.eval_edge_neg F167 hR167 hq167, Family.cd_q, Family.f_green F167 hR167 hq167 c hdm,
      Matrix.inv_eq_right_inv hm1]
    refine mul_pos (Family.det_Nr_edge_pos F167 hR167 hq167 c hdm) ?_
    rw [Minv167, edge_entry, hz, hb, q167, hinv]
    have key : 1 + (-(√2 / 2) - 2 * (-(√2 / 2)) ^ 2) * ((4 * (z : ℝ) + -1 * √2 * b) / 240095139) =
        (2 * ((240095139 : ℝ) + b - 4 * z) - (4 * z - 2 * b) * √2) / (2 * 240095139) := by
      field_simp
      linear_combination ((b : ℝ) - 4 * z + √2 * b) * ha2
    rw [key]
    positivity
  · rw [Family.eval_edge_pos F167 hR167 hq167, Family.cd_q, Family.f_green F167 hR167 hq167 c hdp,
      Matrix.inv_eq_right_inv hp1]
    refine mul_neg_of_neg_of_pos (Family.det_Nr_edge_neg F167 hR167 hq167 c hdp) ?_
    rw [Minv167, edge_entry, hz, hb, q167, hinv]
    have key : 1 + (√2 / 2 - 2 * (√2 / 2) ^ 2) * ((4 * (z : ℝ) + 1 * √2 * b) / 240095139) =
        (2 * ((240095139 : ℝ) + b - 4 * z) + (4 * z - 2 * b) * √2) / (2 * 240095139) := by
      field_simp
      linear_combination ((b : ℝ) - 4 * z - √2 * b) * ha2
    rw [key]
    positivity

/-- **The edge signs at the three loop cells.** -/
theorem loop_edge_signs (c : Fin 15) (hc : c = 0 ∨ c = 12 ∨ c = 14) :
    0 < (eval (-1 : ℂ) (TrackJ2.Pz (Family.Bc F167) c (Family.tq F167))).re ∧
      (eval (1 : ℂ) (TrackJ2.Pz (Family.Bc F167) c (Family.tq F167))).re < 0 := by
  obtain ⟨ha0, ha1, -⟩ := sqrt2_bounds
  rcases hc with rfl | rfl | rfl
  · exact edge_signs 0 52150975 52048393 (by decide +kernel) (by decide +kernel) (by push_cast; nlinarith)
      (by push_cast; nlinarith)
  · exact edge_signs 12 92271853 203705138 (by decide +kernel) (by decide +kernel) (by push_cast; nlinarith)
      (by push_cast; nlinarith)
  · exact edge_signs 14 33499255 6311704 (by decide +kernel) (by decide +kernel) (by push_cast; nlinarith)
      (by push_cast; nlinarith)

/-- **At the loop cells the vacuum is the only bound state of the 167 network with a cusp.** -/
theorem only_vacuum_167 (c : Fin 15) (hc : c = 0 ∨ c = 12 ∨ c = 14) {z : ℂ} (hz : ‖z‖ < 1)
    (h : eval z (TrackJ2.Pz RH.OpenEnd.At167.B c ((√2 : ℝ) : ℂ)) = 0) : z = ((√2 : ℝ) : ℂ)⁻¹ := by
  rw [Pz167] at h
  obtain ⟨h1, h2⟩ := loop_edge_signs c hc
  have := Family.only_vacuum F167 hR167 hq167 c h1 h2 hz h
  rwa [tq167] at this

/-- **J2's resonance form without `hbound`**, at the three loop cells. -/
theorem modularSpectrum_167_resonances' (c : Fin 15) (hc : c = 0 ∨ c = 12 ∨ c = 14) {lam : ℂ} (h0 : lam ≠ 0) :
    (TrackJ2.model167 c).IsEigenZ lam ↔
      ∃ u : ℂ, RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 u = 0 ∧ 1 / √2 < ‖u‖ ∧
        lam = conj (1 / (((√2 : ℝ) : ℂ) * u)) := by
  obtain ⟨h1, h2⟩ := loop_edge_signs c hc
  rw [model167_eq, Family.spectrum_resonances F167 hR167 hq167 c h1 h2 h0, Bc167, tq167, q167C, q167]

/-- **Every non-real resonance is an eigenvalue**, at every cell of the 167 network. -/
theorem nonreal_eigen_167 (c : Fin 15) {u : ℂ} (hu : RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 u = 0)
    (hout : 1 / √2 < ‖u‖) (him : (1 / (((√2 : ℝ) : ℂ) * u)).im ≠ 0) :
    (TrackJ2.model167 c).IsEigenZ (conj (1 / (((√2 : ℝ) : ℂ) * u))) := by
  rw [model167_eq, ← tq167]
  rw [← tq167] at him
  rw [← Bc167, ← q167C] at hu
  rw [← q167] at hout
  exact Family.isEigenZ_of_resonance_nonreal F167 hR167 hq167 c hu hout him

end RH.WaveSystem.TrackK1
