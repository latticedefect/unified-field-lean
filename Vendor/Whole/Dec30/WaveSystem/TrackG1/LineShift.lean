import Vendor.Whole.Dec30.WaveSystem.TrackG1.PhiFar
import Vendor.Whole.Dec30.WaveSystem.TrackG1.Decay

/-!
# Wave system, layer L5, Track G1, module 4: the line `Re s = ½` moves to `Re s = +∞`

**Tree hits used by name** (found-table in module 1).
* **`RH.WaveSystem.TrackD2.contour`** (`TrackD2/Contour.lean`): for `σ > 1`,
  `∫ φ(σ+it) ĥ_h(σ+it) conj ĥ_g(σ−it) dt = 2π (3/π) ĥ_h(1) conj ĥ_g(1) + ∫ φ(½+it) ĥ_h(½+it) conj ĥ_g(½−it) dt`
  (the residue theorem on `[½, σ] × [−T, T]`, `T → ∞`, with the pole of `φ` at `1`); `TrackD2.hhat_conjP`.
* Module 2: **`norm_phi_le_far`** (`‖φ‖ ≤ Cfar` on `Re s ≥ 3/2`). Module 3: **`norm_hhat_le_decay`**,
  `norm_hhat_le_of_ge`.
* Mathlib: `integrable_inv_one_add_sq`, `integral_univ_inv_one_add_sq`, `ge_of_tendsto`, `Real.tendsto_exp_atBot`.

**Here.**
* `conj_hhat_conjP`: `conj ĥ_{conjP g}(z) = ĥ_g(conj z)`, so D2's `conj ĥ_g(σ − it)` with `g ↦ conjP g` is the holomorphic
  `ĥ_g(σ + it)`.
* **`line_eq_line`**: for `σ > 1`, `∫ φ ĥ_h ĥ_g` on `Re s = σ` equals `2π(3/π)ĥ_h(1)ĥ_g(1)` plus the same on `Re s = ½`.
* **`norm_line_le`**: if `k_h = 0` on `(−∞, ε)` and `k_g = 0` on `(−∞, 0)`, then on `Re s = σ ≥ 2`
  `‖∫ φ ĥ_h ĥ_g‖ ≤ Cfar · ∫‖k_h′ − k_h″‖ · ∫‖k_g‖ · π · e^{−εσ}`.
* **`line_eq_zero`**: with `ε > 0` and `ĥ_g(1) = 0`: `∫ φ(½+it) ĥ_h(½+it) ĥ_g(½+it) dt = 0`. The only residue is at
  `s = 1`, it is `(3/π) ĥ_h(1) ĥ_g(1) = 0`, and the line at `+∞` contributes nothing.

**What is not here.** The translation of `⟪f, scat g⟫` into this integral (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG1

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Real
open RH.WaveSystem (Profile hhat)
open RH.Paths.Scattering (phi)

theorem conj_hhat_conjP (g : Profile) (z : ℂ) : conj (hhat (TrackD2.conjP g) z) = hhat g (conj z) := by
  rw [TrackD2.hhat_conjP, Complex.conj_conj]

theorem conj_line (c t : ℝ) : conj ((c : ℂ) - t * I) = (c : ℂ) + t * I := by
  simp [map_sub, Complex.conj_ofReal]

theorem conj_line_half (t : ℝ) : conj ((1 / 2 : ℂ) - t * I) = 1 / 2 + t * I := by
  have h := conj_line (1 / 2) t
  push_cast at h
  exact h

/-- **The line moves**: for `σ > 1`,
`∫ φ ĥ_h ĥ_g (σ + it) dt = 2π(3/π) ĥ_h(1) ĥ_g(1) + ∫ φ ĥ_h ĥ_g (½ + it) dt`. -/
theorem line_eq_line (h g : Profile) {σ : ℝ} (hσ : 1 < σ) :
    ∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * hhat g ((σ : ℂ) + t * I) =
      2 * π * (3 / π * hhat h 1 * hhat g 1) +
        ∫ t : ℝ, phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * hhat g (1 / 2 + t * I) := by
  have hc := TrackD2.contour (TrackD2.conjP g) h hσ
  simp_rw [conj_hhat_conjP, conj_line, conj_line_half, map_one] at hc
  exact hc

/-- **The far line is small**: on `Re s = σ ≥ 2`, `‖∫ φ ĥ_h ĥ_g‖ ≤ Cfar · L_h · G_g · π · e^{−εσ}`. -/
theorem norm_line_le (h g : Profile) {ε : ℝ} (hh : ∀ u, h.k u ≠ 0 → ε ≤ u) (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u)
    {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * hhat g ((σ : ℂ) + t * I)‖ ≤
      Cfar * (∫ u, ‖h.lap.k u‖) * (∫ u, ‖g.k u‖) * Real.exp (-(ε * σ)) * π := by
  set Lh : ℝ := ∫ u, ‖h.lap.k u‖ with hLh
  set Gg : ℝ := ∫ u, ‖g.k u‖ with hGg
  have hLh0 : 0 ≤ Lh := integral_nonneg fun _ => norm_nonneg _
  have hGg0 : 0 ≤ Gg := integral_nonneg fun _ => norm_nonneg _
  set K : ℝ := Cfar * Lh * Gg * Real.exp (-(ε * σ)) with hK
  have hK0 : 0 ≤ K := by have := Cfar_nonneg; positivity
  have hbound : ∀ t : ℝ, ‖phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * hhat g ((σ : ℂ) + t * I)‖ ≤
      K * (1 + t ^ 2)⁻¹ := by
    intro t
    have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    have h1 := norm_phi_le_far (s := (σ : ℂ) + t * I) (by rw [hre]; linarith)
    have h2 := norm_hhat_le_decay hh (s := (σ : ℂ) + t * I) (by rw [hre]; exact hσ)
    have h3 := norm_hhat_le_of_ge hg (s := (σ : ℂ) + t * I) (by rw [hre]; linarith)
    rw [hre, him] at h2
    rw [hre, zero_mul, neg_zero, Real.exp_zero, one_mul] at h3
    rw [norm_mul, norm_mul]
    have ht : 0 < 1 + t ^ 2 := by positivity
    calc ‖phi ((σ : ℂ) + t * I)‖ * ‖hhat h ((σ : ℂ) + t * I)‖ * ‖hhat g ((σ : ℂ) + t * I)‖
        ≤ Cfar * (Real.exp (-(ε * σ)) * Lh / (1 + t ^ 2)) * Gg := by
          refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) Cfar_nonneg) h3 (norm_nonneg _)
            (mul_nonneg Cfar_nonneg (by positivity))
      _ = K * (1 + t ^ 2)⁻¹ := by rw [hK]; field_simp
  calc ‖∫ t : ℝ, phi ((σ : ℂ) + t * I) * hhat h ((σ : ℂ) + t * I) * hhat g ((σ : ℂ) + t * I)‖
      ≤ ∫ t : ℝ, K * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K) (Eventually.of_forall hbound)
    _ = K * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

/-- **The integral on the critical line vanishes** when the residue at `s = 1` does: for `k_h = 0` on `(−∞, ε)`, `ε > 0`,
`k_g = 0` on `(−∞, 0)`, and `ĥ_g(1) = 0`, `∫ φ(½+it) ĥ_h(½+it) ĥ_g(½+it) dt = 0`. -/
theorem line_eq_zero (h g : Profile) {ε : ℝ} (hε : 0 < ε) (hh : ∀ u, h.k u ≠ 0 → ε ≤ u)
    (hg : ∀ u, g.k u ≠ 0 → 0 ≤ u) (h1 : hhat g 1 = 0) :
    ∫ t : ℝ, phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * hhat g (1 / 2 + t * I) = 0 := by
  set L := ∫ t : ℝ, phi (1 / 2 + t * I) * hhat h (1 / 2 + t * I) * hhat g (1 / 2 + t * I) with hL
  set C : ℝ := Cfar * (∫ u, ‖h.lap.k u‖) * (∫ u, ‖g.k u‖) with hC
  have hle : ∀ σ : ℝ, 2 ≤ σ → ‖L‖ ≤ C * π * Real.exp (-(ε * σ)) := by
    intro σ hσ
    have he := line_eq_line h g (by linarith : (1 : ℝ) < σ)
    rw [h1, mul_zero, mul_zero, zero_add] at he
    rw [hL, ← he]
    calc _ ≤ Cfar * (∫ u, ‖h.lap.k u‖) * (∫ u, ‖g.k u‖) * Real.exp (-(ε * σ)) * π := norm_line_le h g hh hg hσ
      _ = C * π * Real.exp (-(ε * σ)) := by rw [hC]; ring
  have htend : Tendsto (fun σ : ℝ => C * π * Real.exp (-(ε * σ))) atTop (𝓝 0) := by
    have he : Tendsto (fun σ : ℝ => Real.exp (-(ε * σ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hε))
    simpa using he.const_mul (C * π)
  have h0 : ‖L‖ ≤ 0 := ge_of_tendsto htend (eventually_ge_atTop 2 |>.mono fun σ hσ => hle σ hσ)
  exact norm_le_zero_iff.mp h0

end RH.WaveSystem.TrackG1
