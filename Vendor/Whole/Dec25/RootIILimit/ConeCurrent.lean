import Vendor.Whole.Dec25.RootIILimit.ConeBond
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Continuum

/-!
# The energy current of the lattice Hamiltonian is bounded by the energy density, with no cut

`h_j = −y_j²Δ_j + (ε/2)(d(z_{j−1}, z_j)² + d(z_j, z_{j+1})²)` is the energy of the lattice Hamiltonian of the Gowdy metrics at the point `j`: `locE` its form, `hv` its action on the core, `inner_hv`.

* `sum_locE`: the local energies add to the tree's `energyN`.
* **`current_le`**: on `N ≥ 3` points, for every function `F` of the core, `|⟪F, i[h_j, h_{j+1}] F⟫| ≤ 2√ε ⟪F, (h_j + h_{j+1}) F⟫`. The constant does not depend on the number of points, nor on any bound of the
  distance, and there is no term of lower order. In the units of the Gowdy lattice `rate · 2√ε = N e^{−t}` steps per unit of time, `N = (n+1)/L` steps per unit of length: the speed `e^{−t}` of the metric. (Summed over the sites as stated, this inequality gives twice that speed, each `h_j` being counted for two bonds; the exact cone comes from the sharper estimate inside `current_sum_le` and `gowdy_energy_le`.)
* `lap_commute`, `bond_commute`: the Laplacians of different points commute, and so do the bonds, as forms on the core.
* **`zero_point`**: every state has an energy at least `4π² ‖u‖²` at **every** point. So the energy density of a state is never small in an arc, whatever happened in another arc: the inequality for the energy bounds how
  fast energy moves, but no weight makes the energy of a state outside a cone tend to `0`, unlike in the classical lattice (`waveMap_causal`).

Used by name: `bond_current`, `bond_far`, `bv`, `inner_couple`, `kin` (`ConeBond.lean`), `green_core`, `lv`, `cv` (`ManyPoints/Geometry.lean`), `lv_waveC`, `waveBasis` (`ManyPoints/WaveProducts.lean`), `norm_bound`,
`energyN` (`ManyPoints/Coupled.lean`). New: the statements above. Nothing arithmetic is used beyond the shape of the table (`zero_point`, and the bounds of `ConeBond.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. What commutes -/

theorem im_inner_swap (x y : HN N) : (⟪x, y⟫_ℂ).im = -(⟪y, x⟫_ℂ).im := by rw [← inner_conj_symm, Complex.conj_im]

theorem inner_lv_self (F : Core N) (i : Fin N) : ⟪cv none F, lv i F⟫_ℂ = ((kin (toQ F) i : ℝ) : ℂ) := by
  rw [green_core, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, kin, toQ_apply, toQ_apply]
  push_cast; rfl

/-- **The Laplacians of the points commute**, as forms on the core. -/
theorem lap_commute (F : Core N) (i k : Fin N) : (⟪lv i F, lv k F⟫_ℂ).im = 0 := by
  obtain ⟨T⟩ := exists_waveSystem
  have h1 : ∀ (i : Fin N) (J : Fin N → _), ⟪T.waveBasis N J, lv i F⟫_ℂ = (T.ev (J i) : ℂ) * ⟪T.waveBasis N J, cv none F⟫_ℂ := fun i J => by
    have a := green_core i (T.waveC J) F
    have b := green_core i F (T.waveC J)
    rw [T.cv_waveC] at a
    rw [T.lv_waveC, inner_smul_right] at b
    rw [a, ← inner_conj_symm, ← inner_conj_symm (cv (some (i, false)) (T.waveC J)), ← map_add, ← b, map_mul, Complex.conj_ofReal, inner_conj_symm]
  have h2 := (T.waveBasis N).hasSum_inner_mul_inner (lv i F) (lv k F)
  have h3 : ∀ J, (⟪lv i F, T.waveBasis N J⟫_ℂ * ⟪T.waveBasis N J, lv k F⟫_ℂ).im = 0 := fun J => by
    rw [← inner_conj_symm, h1, h1, map_mul, Complex.conj_ofReal,
      show (T.ev (J i) : ℂ) * conj ⟪T.waveBasis N J, cv none F⟫_ℂ * ((T.ev (J k) : ℂ) * ⟪T.waveBasis N J, cv none F⟫_ℂ) =
        (T.ev (J i) : ℂ) * (T.ev (J k) : ℂ) * (conj ⟪T.waveBasis N J, cv none F⟫_ℂ * ⟪T.waveBasis N J, cv none F⟫_ℂ) by ring, Complex.conj_mul']
    norm_cast
  have h4 := Complex.hasSum_im h2
  simp only [h3] at h4
  exact h4.unique hasSum_zero

/-- **The bonds commute.** -/
theorem bond_commute (F : Core N) (j k : Fin N) : (⟪bv F j, bv F k⟫_ℂ).im = 0 := by
  have h : ⟪bv F j, bv F k⟫_ℂ = ((∫ z, gap j z ^ 2 * gap k z ^ 2 * ‖F.1 (cz z)‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [bv_ae F j, bv_ae F k] with z a b
    rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [h, Complex.ofReal_im]

theorem bond_self (F : Core N) (j : Fin N) : ⟪cv none F, bv F j⟫_ℂ = ((‖couple j (toQ F)‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_couple F (toQ F) j
  rw [inner_self_eq_norm_sq_to_K] at h
  rw [show cv none F = embN N (toQ F) from rfl, ← h]
  push_cast; rfl

/-! ## 2. The energy at a point -/

/-- **The energy at the point `j`**: its kinetic energy and half of its two bonds. -/
def locE (ε : ℝ) (u : QN N) (j : Fin N) : ℝ := kin u j + ε / 2 * (‖couple ((finRotate N).symm j) u‖ ^ 2 + ‖couple j u‖ ^ 2)

/-- The operator `h_j` on the core. -/
def hv (ε : ℝ) (F : Core N) (j : Fin N) : HN N := lv j F + ((ε / 2 : ℝ) : ℂ) • (bv F ((finRotate N).symm j) + bv F j)

/-- `⟪F, h_j F⟫` is the energy at the point `j`. -/
theorem inner_hv (ε : ℝ) (F : Core N) (j : Fin N) : ⟪cv none F, hv ε F j⟫_ℂ = ((locE ε (toQ F) j : ℝ) : ℂ) := by
  rw [hv, inner_add_right, inner_smul_right, inner_add_right, inner_lv_self, bond_self, bond_self, locE]
  push_cast; ring

/-- **The local energies add to the energy of the lattice.** -/
theorem sum_locE (ε : ℝ) (u : QN N) : ∑ j, locE ε u j = energyN N ε u := by
  have h1 : energyN N ε u = ∑ i, kin u i + ε * ∑ j, ‖couple j u‖ ^ 2 := by
    rw [← re_inner_formM, re_inner_pert, norm_QN', inner_coupOp_sum, Complex.re_sum]
    have h2 : ∀ j, (⟪couple j u, couple j u⟫_ℂ).re = ‖couple j u‖ ^ 2 := fun j => inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [h2, kin]
    ring
  have h3 : ∑ j, ‖couple ((finRotate N).symm j) u‖ ^ 2 = ∑ j, ‖couple j u‖ ^ 2 := Equiv.sum_comp (finRotate N).symm fun j => ‖couple j u‖ ^ 2
  rw [h1]
  simp only [locE]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h3]
  ring

theorem rot_ne {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) : finRotate (n + 1) j ≠ j := fun h => by
  rcases eq_or_ne j (Fin.last n) with e | e
  · subst e
    rw [finRotate_last] at h
    have := congrArg Fin.val h
    simp at this; omega
  · have := congrArg Fin.val h
    rw [coe_finRotate_of_ne_last e] at this
    omega

theorem rot_rot_ne {n : ℕ} (hn : 2 ≤ n) (j : Fin (n + 1)) : finRotate (n + 1) (finRotate (n + 1) j) ≠ j := fun h => by
  have h1 := congrArg Fin.val h
  rcases eq_or_ne j (Fin.last n) with e | e
  · subst e
    rw [finRotate_last] at h1
    have e2 : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by have := congrArg Fin.val h; simp at this; omega
    rw [coe_finRotate_of_ne_last e2] at h1
    simp at h1; omega
  · have h2 := coe_finRotate_of_ne_last e
    rcases eq_or_ne (finRotate (n + 1) j) (Fin.last n) with e' | e'
    · rw [e', finRotate_last] at h1
      rw [e'] at h2
      simp at h1 h2; omega
    · rw [coe_finRotate_of_ne_last e', h2] at h1
      omega

/-- **The energy current is bounded by the energy density, with no bound on the coupling.** On `n + 1 ≥ 3` points, for every function of the core,
`|⟪F, i[h_j, h_{j+1}] F⟫| = |2 Im ⟪h_j F, h_{j+1} F⟫| ≤ 2√ε (E_j + E_{j+1})`. -/
theorem current_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (F : Core (n + 1)) (j : Fin (n + 1)) :
    ‖Complex.I * (⟪hv ε F j, hv ε F (finRotate (n + 1) j)⟫_ℂ - ⟪hv ε F (finRotate (n + 1) j), hv ε F j⟫_ℂ)‖ ≤
      2 * √ε * (locE ε (toQ F) j + locE ε (toQ F) (finRotate (n + 1) j)) := by
  set ρ := finRotate (n + 1) with hρ
  have hN := rot_ne (n := n) (by omega)
  have hNN := rot_rot_ne hn
  set x := hv ε F j with hx
  set y := hv ε F (ρ j) with hy
  have e0 : Complex.I * (⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ) = ((-2 * (⟪x, y⟫_ℂ).im : ℝ) : ℂ) := by
    rw [← inner_conj_symm y x]
    generalize ⟪x, y⟫_ℂ = w
    apply Complex.ext
    · simp; ring
    · simp
  rw [e0, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
  have hsy : ρ.symm (ρ j) = j := ρ.symm_apply_apply j
  have hne : ρ.symm j ≠ ρ j := fun h => hNN j (by rw [← hρ, ← h, ρ.apply_symm_apply])
  have h1 : (⟪x, y⟫_ℂ).im = ε / 2 * (-(⟪bv F j, lv j F⟫_ℂ).im + (⟪bv F j, lv (ρ j) F⟫_ℂ).im) := by
    rw [hx, hy, hv, hv, ← hρ, hsy]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.add_im, Complex.im_ofReal_mul, lap_commute, bond_commute]
    rw [im_inner_swap (lv j F) (bv F j), im_inner_swap (lv j F) (bv F (ρ j)), bond_far F hN (hN j).symm (hNN j).symm,
      bond_far F hN (j := ρ.symm j) (i := ρ j) hne.symm (by rw [← hρ, ρ.apply_symm_apply]; exact hN j)]
    ring
  have k1 := bond_current F hN (j := j) (i := j) (Or.inl rfl)
  have k2 := bond_current F hN (j := j) (i := ρ j) (Or.inr rfl)
  set D := ‖couple j (toQ F)‖ with hD
  set P := √(kin (toQ F) j) with hP
  set P' := √(kin (toQ F) (ρ j)) with hP'
  have p1 : P ^ 2 = kin (toQ F) j := Real.sq_sqrt (kin_nonneg _ _)
  have p2 : P' ^ 2 = kin (toQ F) (ρ j) := Real.sq_sqrt (kin_nonneg _ _)
  have h2 : |(⟪x, y⟫_ℂ).im| ≤ ε / 2 * (2 * D * P + 2 * D * P') := by
    rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
    rw [abs_neg]; exact add_le_add k1 k2
  have hs : √ε ^ 2 = ε := Real.sq_sqrt hε
  have hs0 := Real.sqrt_nonneg ε
  have h3 : ε * (2 * D * P + 2 * D * P') ≤ √ε * (2 * ε * D ^ 2 + P ^ 2 + P' ^ 2) := by
    have : √ε * (2 * ε * D ^ 2 + P ^ 2 + P' ^ 2) - ε * (2 * D * P + 2 * D * P') = √ε * ((√ε * D - P) ^ 2 + (√ε * D - P') ^ 2) := by
      linear_combination (2 * D * P + 2 * D * P' - 2 * √ε * D ^ 2) * hs
    have h4 : 0 ≤ √ε * ((√ε * D - P) ^ 2 + (√ε * D - P') ^ 2) := by positivity
    linarith
  have h5 : 2 * ε * D ^ 2 + P ^ 2 + P' ^ 2 ≤ 2 * (locE ε (toQ F) j + locE ε (toQ F) (ρ j)) := by
    rw [locE, locE, ← hρ, hsy, ← hD, ← p1, ← p2]
    have a1 : 0 ≤ ε / 2 * ‖couple (ρ.symm j) (toQ F)‖ ^ 2 := by positivity
    have a2 : 0 ≤ ε / 2 * ‖couple (ρ j) (toQ F)‖ ^ 2 := by positivity
    nlinarith [sq_nonneg P, sq_nonneg P']
  calc 2 * |(⟪x, y⟫_ℂ).im| ≤ ε * (2 * D * P + 2 * D * P') := by linarith
    _ ≤ √ε * (2 * ε * D ^ 2 + P ^ 2 + P' ^ 2) := h3
    _ ≤ √ε * (2 * (locE ε (toQ F) j + locE ε (toQ F) (ρ j))) := mul_le_mul_of_nonneg_left h5 hs0
    _ = _ := by ring

/-! ## 3. The energy of the lowest state -/

/-- **Every state has energy at least `4π²` at every point**, at every coupling: the wave of a point cannot be flat on the table. -/
theorem zero_point {ε : ℝ} (hε : 0 ≤ ε) (u : QN N) (j : Fin N) : 4 * π ^ 2 * ‖embN N u‖ ^ 2 ≤ locE ε u j := by
  have h1 := norm_bound N u j
  have h2 : 0 ≤ ε / 2 * (‖couple ((finRotate N).symm j) u‖ ^ 2 + ‖couple j u‖ ^ 2) := by positivity
  have h3 := sq_nonneg ‖(u : GS N) (some (j, false))‖
  rw [locE, kin]
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.sum_locE
#print axioms RH.GravityLaw.RootIILimit.lap_commute
#print axioms RH.GravityLaw.RootIILimit.current_le
#print axioms RH.GravityLaw.RootIILimit.zero_point
