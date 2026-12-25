import Vendor.Whole.Dec25.RootIILimit.ConeGrad
import Vendor.Whole.Dec25.RootIILimit.CausalLocal
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GreenTwo

/-!
# The commutator of a bond with a Laplacian, with no bound on the bond

The lattice Hamiltonian of the Gowdy metrics is `∑_i (−y_i²Δ_i) + ε ∑_j d(z_j, z_{j+1})²` with the value `0` on the walls of the table. For a function `F` of the core:

* `bv j F = d(z_j, z_{j+1})² F` and `gv j F = d(z_j, z_{j+1}) F` are square-integrable (`gv_eq`: the second is the tree's `couple j`), and so is `d³ F`, with a bound by the energy
  (`cube_le`): on the table `d⁶ ≤ 2880 (y² + y'²)` (`gap_six_le`).
* **`bond_current`**: `|Im ⟪d² F, −y_i²Δ_i F⟫| ≤ 2 ‖d F‖ ‖∇_i F‖` for the two points `i = j, j + 1` of the bond, and `bond_far`: it is `0` for the other points. The constant `2` is that of the eikonal
  identity `|∇ d²| = 2d` (`ConeGrad.lean`); `d` is not bounded on the table and no bound of it enters. There is no term of lower order.
* On the walls: the integration by parts is `green_two_core`, for functions that vanish there; the bond does not vanish there and does not have to.

The bond is first replaced by `d²/(1 + δ d²)`, for which the product with `F` is in the form domain, and then `δ → 0`; `bond_reg`: the error is at most `54 √δ` times the energy norm.

Used by name: `sqd`, `eikonal`, `eikonal_snd`, `contDiffOn_sqd` (`ConeGrad.lean`), `mulOp` (`CausalLocal.lean`), `green_two_core`, `IsForm` (`ManyPoints/GreenTwo.lean`), `Dx_eq`, `Dy_eq`, `mass_core`, `cv`, `lv`,
`toQ` (`ManyPoints/Geometry.lean`), `gap`, `couple` (`ManyPoints/Coupling.lean`), `memLp_height`, `dist_sq_le_im` (`ManyPoints/Coupled.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction ENNReal Real

variable {N : ℕ}

/-! ## 1. The bond as a function of complex coordinates -/

/-- The bond `d(z_j, z_{j+1})²` as a function of the complex coordinates. -/
def sB (j : Fin N) (ζ : Fin N → ℂ) : ℝ := sqd (ζ j, ζ (finRotate N j))

theorem sB_cz (j : Fin N) (z : Fin N → ℍ) : sB j (cz z) = gap j z ^ 2 := sqd_coe _ _

theorem sB_nonneg (j : Fin N) (ζ : Fin N → ℂ) : 0 ≤ sB j ζ := sq_nonneg _

/-- The pair of the coordinates of the bond. -/
def prL (j : Fin N) : (Fin N → ℂ) →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) j).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) (finRotate N j))

theorem contDiffOn_sB (j : Fin N) : ContDiffOn ℝ 1 (sB j) (upN N) :=
  contDiffOn_sqd.comp (prL j).contDiff.contDiffOn fun _ hζ => ⟨hζ j, hζ _⟩

theorem differentiableAt_up {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin N → ℂ) → E} (hf : ContDiffOn ℝ 1 f (upN N)) (z : Fin N → ℍ) : HasFDerivAt f (fderiv ℝ f (cz z)) (cz z) :=
  ((hf.differentiableOn one_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt

/-- The derivative of the bond along `v` at the point `i`, times the height. -/
def dB (j i : Fin N) (v : ℂ) (z : Fin N → ℍ) : ℝ := (z i).im * fderiv ℝ (sB j) (cz z) (Pi.single i v)

theorem continuous_dB (j i : Fin N) (v : ℂ) : Continuous (dB j i v) := by
  have h1 : Continuous fun z : Fin N → ℍ => fderiv ℝ (sB j) (cz z) :=
    ((contDiffOn_sB j).continuousOn_fderiv_of_isOpen isOpen_upN le_rfl).comp_continuous continuous_cz cz_mem
  exact (continuous_im.comp (continuous_apply i)).mul (h1.clm_apply continuous_const)

theorem fderiv_sB (j : Fin N) (z : Fin N → ℍ) (w : Fin N → ℂ) :
    fderiv ℝ (sB j) (cz z) w = fderiv ℝ sqd ((z j : ℂ), (z (finRotate N j) : ℂ)) (w j, w (finRotate N j)) := by
  have h1 : HasFDerivAt sqd (fderiv ℝ sqd (prL j (cz z))) (prL j (cz z)) := (hasFDerivAt_sqd (coe_mem_upp (z j) (z (finRotate N j)))).differentiableAt.hasFDerivAt
  have h2 := (h1.comp (cz z) (prL j).hasFDerivAt).fderiv
  have h3 : fderiv ℝ (sB j) (cz z) = _ := h2
  rw [h3]
  rfl

/-- **A bond does not depend on the other points.** -/
theorem dB_far {j i : Fin N} (h1 : i ≠ j) (h2 : i ≠ finRotate N j) (v : ℂ) (z : Fin N → ℍ) : dB j i v z = 0 := by
  rw [dB, fderiv_sB, Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm, ← Prod.zero_eq_mk, map_zero, mul_zero]

/-- **The gradient of a bond in either of its points has length `2 d`.** -/
theorem dB_near {j i : Fin N} (hj : finRotate N j ≠ j) (h : i = j ∨ i = finRotate N j) (z : Fin N → ℍ) :
    dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 = (2 * gap j z) ^ 2 := by
  rcases h with rfl | rfl
  · rw [dB, dB, fderiv_sB, fderiv_sB, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    exact eikonal _ _
  · rw [dB, dB, fderiv_sB, fderiv_sB, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hj.symm]
    exact eikonal_snd _ _

/-! ## 2. Powers of the bond times a function of the core -/

/-- On the table `d(z, w)⁶ ≤ 2880 (Im z² + Im w²)`. -/
theorem dist_six_le {z w : ℍ} (hz : z ∈ tile) (hw : w ∈ tile) : dist z w ^ 6 ≤ 2880 * (z.im ^ 2 + w.im ^ 2) := by
  have hh : ∀ {z : ℍ}, z ∈ tile → 17 / 20 < z.im ∧ 0 < z.re ∧ z.re < 1 / 2 := fun {z} hz => by
    obtain ⟨h1, h2, h3⟩ := hz
    rw [Complex.normSq_apply] at h3
    have h3 : 1 < z.re * z.re + z.im * z.im := h3
    have := z.im_pos
    exact ⟨by nlinarith, h1, h2⟩
  obtain ⟨a1, a2, a3⟩ := hh hz
  obtain ⟨b1, b2, b3⟩ := hh hw
  have h1 := Real.pow_div_factorial_le_exp (dist z w) dist_nonneg 6
  have h2 : Real.exp (dist z w) ≤ 2 * Real.cosh (dist z w) := by rw [Real.cosh_eq]; have := Real.exp_pos (-dist z w); linarith
  have h3 : Real.cosh (dist z w) ≤ 2 * (z.im ^ 2 + w.im ^ 2) := by
    have hp : 289 / 200 < 2 * z.im * w.im := by nlinarith
    rw [cosh_dist', div_le_iff₀ (by linarith)]
    have h4 : (z.re - w.re) ^ 2 ≤ 1 / 4 := by nlinarith
    have h5 : 289 / 200 < z.im ^ 2 + w.im ^ 2 := by nlinarith
    nlinarith
  have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6, div_le_iff₀ (by norm_num)] at h1
  linarith

theorem gap_six_le {z : Fin N → ℍ} (hz : ∀ i, z i ∈ tile) (j : Fin N) : gap j z ^ 3 ≤ 54 * ((z j).im + (z (finRotate N j)).im) := by
  have h1 := dist_six_le (hz j) (hz (finRotate N j))
  have h2 := (z j).im_pos
  have h3 := (z (finRotate N j)).im_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  have h4 : (gap j z ^ 3) ^ 2 = dist (z j) (z (finRotate N j)) ^ 6 := by rw [gap]; ring
  rw [h4]
  nlinarith [mul_pos h2 h3, sq_nonneg (z j).im, sq_nonneg (z (finRotate N j)).im]

section core

variable (F : Core N)

/-- The height at the point `k` times `F`. -/
def hgt (k : Fin N) : HN N := (memLp_height N F.2 k).toLp _

theorem hgt_ae (k : Fin N) : (hgt F k : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (((z k).im : ℝ) : ℂ) * F.1 (cz z) := (memLp_height N F.2 k).coeFn_toLp

theorem norm_hgt_le (k : Fin N) : ‖hgt F k‖ ≤ ‖toQ F‖ := by
  have h1 := mass_core F.2 k
  have e1 : ‖hgt F k‖ₑ ^ 2 = ∫⁻ z, (ENNReal.ofReal (z k).im * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N := by
    rw [enorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [hgt_ae F k] with z hz
    rw [hz, enorm_mul]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (z k).im_pos.le]
  have e2 : ‖cv (some (k, true)) F‖ₑ ^ 2 = ∫⁻ z, ‖Dx k F.1 z‖ₑ ^ 2 ∂muN N := enorm_sq_cv _ F
  rw [← e1, ← e2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 := sum_dx_le (toQ F)
  have h4 := Finset.single_le_sum (f := fun i => ‖(toQ F : GS N) (some (i, true))‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k)
  simp only [toQ_apply] at h3 h4
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [Real.pi_gt_three, sq_nonneg ‖hgt F k‖, sq_nonneg ‖embN N (toQ F)‖, mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * π ^ 2 by nlinarith [Real.pi_gt_three]) (sq_nonneg ‖hgt F k‖)]

theorem continuous_core : Continuous fun z : Fin N → ℍ => F.1 (cz z) := continuous_F (IsCore.c1 F.2)

theorem memLp_cube (j : Fin N) : MemLp (fun z => ((gap j z ^ 3 : ℝ) : ℂ) * F.1 (cz z)) 2 (muN N) := by
  refine MemLp.of_le_mul (c := 54) ((memLp_height N F.2 j).add (memLp_height N F.2 (finRotate N j)))
    ((Complex.continuous_ofReal.comp ((continuous_gap j).pow 3)).mul (continuous_core F)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_tile N] with z hz
  have h1 := gap_six_le hz j
  have h2 := (z j).im_pos
  have h3 := (z (finRotate N j)).im_pos
  rw [Pi.add_apply, ← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (gap_nonneg j z) 3),
    Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **The cube of the distance times a function of the core is bounded by the energy norm.** -/
theorem cube_le (j : Fin N) : ‖(memLp_cube F j).toLp _‖ ≤ 108 * ‖toQ F‖ := by
  have h1 : ‖(memLp_cube F j).toLp _‖ ≤ 54 * ‖hgt F j + hgt F (finRotate N j)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ae_mem_tile N, (memLp_cube F j).coeFn_toLp, Lp.coeFn_add (hgt F j) (hgt F (finRotate N j)), hgt_ae F j, hgt_ae F (finRotate N j)] with z hz a b c d
    have h1 := gap_six_le hz j
    have h2 := (z j).im_pos
    have h3 := (z (finRotate N j)).im_pos
    rw [a, b, Pi.add_apply, c, d, ← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (gap_nonneg j z) 3),
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h2 := norm_add_le (hgt F j) (hgt F (finRotate N j))
  have h3 := norm_hgt_le F j
  have h4 := norm_hgt_le F (finRotate N j)
  linarith

theorem memLp_bond (j : Fin N) : MemLp (fun z => ((gap j z ^ 2 : ℝ) : ℂ) * F.1 (cz z)) 2 (muN N) := by
  refine MemLp.of_le ((IsCore.mem F.2).norm.add (memLp_cube F j).norm)
    ((Complex.continuous_ofReal.comp ((continuous_gap j).pow 2)).mul (continuous_core F)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h0 := gap_nonneg j z
  rw [Pi.add_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h0 2), Real.norm_of_nonneg (pow_nonneg h0 3),
    Real.norm_of_nonneg (by positivity), ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg h0 (sq_nonneg (gap j z - 1)), sq_nonneg (gap j z - 1)]) (norm_nonneg _)

/-- **`d(z_j, z_{j+1})² F`.** -/
def bv (j : Fin N) : HN N := (memLp_bond F j).toLp _

theorem bv_ae (j : Fin N) : (bv F j : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((gap j z ^ 2 : ℝ) : ℂ) * F.1 (cz z) := (memLp_bond F j).coeFn_toLp

/-- `d(z_j, z_{j+1}) F` is the tree's `couple`. -/
theorem gv_ae (j : Fin N) : (couple j (toQ F) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((gap j z : ℝ) : ℂ) * F.1 (cz z) := by
  filter_upwards [couple_ae (toQ F) j, cv_ae none F] with z a b
  have b : embN N (toQ F) z = F.1 (cz z) := b
  rw [a, b]

/-- **The form of the bond is the product with `bv`.** -/
theorem inner_couple (v : QN N) (j : Fin N) : ⟪couple j v, couple j (toQ F)⟫_ℂ = ⟪embN N v, bv F j⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [couple_ae v j, gv_ae F j, bv_ae F j] with z a b c
  rw [a, b, c, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-! ## 3. The bond made bounded -/

/-- `d²/(1 + δ d²)`. -/
def wR (δ : ℝ) (j : Fin N) (z : Fin N → ℍ) : ℝ := gap j z ^ 2 / (1 + δ * gap j z ^ 2)

/-- `d²/(1 + δ d²)` as a bounded function, `δ > 0`. -/
def wB {δ : ℝ} (hδ : 0 < δ) (j : Fin N) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ((wR δ j z : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (((continuous_gap j).pow 2).div (continuous_const.add (continuous_const.mul ((continuous_gap j).pow 2))) fun z => by positivity)) (1 / δ) fun z => by
      rw [Complex.norm_real, wR, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hδ]
      nlinarith

theorem wB_apply {δ : ℝ} (hδ : 0 < δ) (j : Fin N) (z : Fin N → ℍ) : wB hδ j z = ((wR δ j z : ℝ) : ℂ) := rfl

/-- **The error of the bounded bond is small, uniformly on bounded sets of the form domain.** -/
theorem bond_reg {δ : ℝ} (hδ : 0 < δ) (j : Fin N) : ‖bv F j - mulOp (wB hδ j) (cv none F)‖ ≤ 54 * √δ * ‖toQ F‖ := by
  have h1 : ‖bv F j - mulOp (wB hδ j) (cv none F)‖ ≤ √δ / 2 * ‖(memLp_cube F j).toLp _‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_cube F j).coeFn_toLp, Lp.coeFn_sub (bv F j) (mulOp (wB hδ j) (cv none F)), bv_ae F j, mulOp_ae (wB hδ j) (cv none F), cv_ae none F] with z a b c d e
    have h0 := gap_nonneg j z
    have hs : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have hs0 := Real.sqrt_nonneg δ
    have e : cv none F z = F.1 (cz z) := e
    rw [a, b, Pi.sub_apply, c, d, e, wB_apply, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg h0 3), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have e2 : gap j z ^ 2 - wR δ j z = δ * gap j z ^ 4 / (1 + δ * gap j z ^ 2) := by
      rw [wR]; field_simp; ring
    rw [e2, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ √δ * gap j z ^ 3 * (1 - √δ * gap j z) ^ 2 := by positivity
    have h3 : √δ / 2 * gap j z ^ 3 * (1 + δ * gap j z ^ 2) - δ * gap j z ^ 4 = √δ * gap j z ^ 3 * (1 - √δ * gap j z) ^ 2 / 2 := by
      linear_combination (gap j z ^ 4 - √δ * gap j z ^ 5 / 2) * hs
    linarith
  have h2 := cube_le F j
  have h3 := Real.sqrt_nonneg δ
  nlinarith

/-- The product with the bounded bond, as a function of the complex coordinates. -/
def regF (δ : ℝ) (j : Fin N) (ζ : Fin N → ℂ) : ℂ := ((sB j ζ / (1 + δ * sB j ζ) : ℝ) : ℂ) * F.1 ζ

theorem contDiffOn_reg {δ : ℝ} (hδ : 0 < δ) (j : Fin N) : ContDiffOn ℝ 1 (fun ζ => sB j ζ / (1 + δ * sB j ζ)) (upN N) :=
  (contDiffOn_sB j).div (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_sB j))) fun ζ _ => by have := sB_nonneg j ζ; positivity

theorem contDiffOn_regF {δ : ℝ} (hδ : 0 < δ) (j : Fin N) : ContDiffOn ℝ 1 (regF F δ j) (upN N) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_reg hδ j)).mul (IsCore.c1 F.2)

/-- The gradient of the product. -/
theorem fderiv_regF {δ : ℝ} (hδ : 0 < δ) (j i : Fin N) (v : ℂ) (z : Fin N → ℍ) : ((z i).im : ℂ) * fderiv ℝ (regF F δ j) (cz z) (Pi.single i v) =
    ((wR δ j z : ℝ) : ℂ) * (((z i).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single i v)) + ((dB j i v z / (1 + δ * gap j z ^ 2) ^ 2 : ℝ) : ℂ) * F.1 (cz z) := by
  have h0 : (1 + δ * sB j (cz z)) ≠ 0 := by have := sB_nonneg j (cz z); positivity
  have h1 := differentiableAt_up (contDiffOn_sB j) z
  have hq : HasDerivAt (fun x : ℝ => x / (1 + δ * x)) (1 / (1 + δ * sB j (cz z)) ^ 2) (sB j (cz z)) := by
    refine ((hasDerivAt_id (sB j (cz z))).div (((hasDerivAt_id (sB j (cz z))).const_mul δ).const_add 1) h0).congr_deriv ?_
    simp only [id]
    congr 1
    ring
  have h2 := hq.comp_hasFDerivAt (cz z) h1
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp (cz z) h2).mul (differentiableAt_up (IsCore.c1 F.2) z)
  have h4 : fderiv ℝ (regF F δ j) (cz z) = _ := h3.fderiv
  rw [h4]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply, dB, wR, sB_cz]
  push_cast
  ring

theorem abs_dB_le {j i : Fin N} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * gap j z) ^ 2) (z : Fin N → ℍ) :
    |dB j i 1 z| ≤ 2 * c * gap j z ∧ |dB j i Complex.I z| ≤ 2 * c * gap j z := by
  have h0 := gap_nonneg j z
  have := hG z
  constructor <;> exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (dB j i 1 z), sq_nonneg (dB j i Complex.I z)]) (by positivity)

theorem exists_dB_bound (hN : ∀ j : Fin N, finRotate N j ≠ j) (j i : Fin N) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ (i ≠ j → i ≠ finRotate N j → c = 0) ∧
    ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * gap j z) ^ 2 := by
  by_cases h : i = j ∨ i = finRotate N j
  · exact ⟨1, zero_le_one, le_rfl, fun h1 h2 => absurd h (by tauto), fun z => by rw [dB_near (hN j) h, mul_one]⟩
  · push Not at h
    exact ⟨0, le_rfl, zero_le_one, fun _ _ => rfl, fun z => by rw [dB_far h.1 h.2, dB_far h.1 h.2]; simp⟩

/-- **The product with the bounded bond is in the form domain**: it vanishes on the walls because `F` does. -/
theorem isForm_regF (hN : ∀ j : Fin N, finRotate N j ≠ j) {δ : ℝ} (hδ : 0 < δ) (j : Fin N) : IsForm (regF F δ j) := by
  have hc := contDiffOn_regF F hδ j
  have hw : ∀ z, |wR δ j z| ≤ 1 / δ := fun z => by have := (wB hδ j).norm_coe_le_norm z; exact (by
    rw [abs_of_nonneg (by rw [wR]; positivity), wR, div_le_div_iff₀ (by positivity) hδ]; nlinarith)
  -- one component of the gradient
  have hD : ∀ (i : Fin N) (v : ℂ), (v = 1 ∨ v = Complex.I) → MemLp (fun z : Fin N → ℍ => ((z i).im : ℂ) * fderiv ℝ F.1 (cz z) (Pi.single i v)) 2 (muN N) →
      MemLp (fun z : Fin N → ℍ => ((z i).im : ℂ) * fderiv ℝ (regF F δ j) (cz z) (Pi.single i v)) 2 (muN N) := fun i v hv hm => by
    obtain ⟨c, hc0, hc1, -, hG⟩ := exists_dB_bound hN j i
    have m1 : MemLp (fun z => ((gap j z : ℝ) : ℂ) * F.1 (cz z)) 2 (muN N) := (Lp.memLp (couple j (toQ F))).ae_eq (gv_ae F j)
    refine MemLp.of_le ((hm.norm.const_mul (1 / δ)).add (m1.norm.const_mul 2)) (continuous_fderiv hc i v).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h0 := gap_nonneg j z
    have h1 : |dB j i v z| ≤ 2 * gap j z := by
      have := abs_dB_le hc0 hG z
      have h2 : 2 * c * gap j z ≤ 2 * gap j z := by nlinarith
      rcases hv with rfl | rfl
      · exact this.1.trans h2
      · exact this.2.trans h2
    have h2 : |dB j i v z / (1 + δ * gap j z ^ 2) ^ 2| ≤ 2 * gap j z := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + δ * gap j z ^ 2) ^ 2)]
      refine (div_le_self (abs_nonneg _) ?_).trans h1
      exact one_le_pow₀ (by nlinarith [mul_nonneg hδ.le (sq_nonneg (gap j z))])
    rw [fderiv_regF F hδ]
    refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
    simp only [Pi.add_apply]
    rw [norm_mul _ (F.1 (cz z)), norm_mul (((wR δ j z : ℝ) : ℂ)), norm_mul _ (F.1 (cz z)), Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg h0, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (hw z) (norm_nonneg _)) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine ⟨hc, fun i z hz x y h1 h2 h3 h4 h5 => ?_, fun k => ?_⟩
  · show _ * sl F.1 (cz z) i _ = 0
    rw [IsCore.walls F.2 i z hz x y h1 h2 h3 h4 h5, mul_zero]
  · rcases k with _ | ⟨i, _ | _⟩
    · refine (Lp.memLp (mulOp (wB hδ j) (cv none F))).ae_eq ?_
      filter_upwards [mulOp_ae (wB hδ j) (cv none F), cv_ae none F] with z a b
      rw [a, b, wB_apply, wR]
      show _ = _ * F.1 (cz z)
      rw [sB_cz]; rfl
    · show MemLp (Dy i (regF F δ j)) 2 (muN N)
      rw [funext (Dy_eq hc i)]
      refine hD i _ (Or.inr rfl) ?_
      have := IsCore.memy F.2 i
      rwa [funext (Dy_eq (IsCore.c1 F.2) i)] at this
    · show MemLp (Dx i (regF F δ j)) 2 (muN N)
      rw [funext (Dx_eq hc i)]
      refine hD i _ (Or.inl rfl) ?_
      have := IsCore.memx F.2 i
      rwa [funext (Dx_eq (IsCore.c1 F.2) i)] at this

/-! ## 4. The current -/

/-- `‖∇_i u‖²`. -/
def kin (u : QN N) (i : Fin N) : ℝ := ‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2

theorem kin_nonneg (u : QN N) (i : Fin N) : 0 ≤ kin u i := by unfold kin; positivity

/-- A number below `λ D² + P²/λ` for all `λ > 0` is below `2 D P`. -/
theorem le_two_mul_of_forall {x D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (h : ∀ lam : ℝ, 0 < lam → x ≤ lam * D ^ 2 + P ^ 2 / lam) : x ≤ 2 * D * P := by
  have h1 : ∀ η : ℝ, 0 < η → x ≤ 2 * (D + η) * (P + η) := fun η hη => by
    have a : 0 < D + η := by linarith
    have b : 0 < P + η := by linarith
    refine (h ((P + η) / (D + η)) (by positivity)).trans ?_
    have c1 : (P + η) / (D + η) * D ^ 2 ≤ (P + η) / (D + η) * (D + η) ^ 2 := by gcongr; linarith
    have c2 : P ^ 2 / ((P + η) / (D + η)) ≤ (P + η) ^ 2 / ((P + η) / (D + η)) := by gcongr; linarith
    have e1 : (P + η) / (D + η) * (D + η) ^ 2 = (D + η) * (P + η) := by field_simp
    have e2 : (P + η) ^ 2 / ((P + η) / (D + η)) = (D + η) * (P + η) := by field_simp
    linarith
  have h2 : Tendsto (fun η : ℝ => 2 * (D + η) * (P + η)) (𝓝[>] 0) (𝓝 (2 * (D + 0) * (P + 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  rw [add_zero, add_zero] at h2
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with η hη using h1 η hη)

/-- The norm of a vector as an integral. -/
theorem norm_sq_int {A : HN N} {f : (Fin N → ℍ) → ℂ} (h : (A : (Fin N → ℍ) → ℂ) =ᵐ[muN N] f) : ‖A‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂muN N ∧ Integrable (fun z => ‖f z‖ ^ 2) (muN N) := by
  have hm : MemLp f 2 (muN N) := (Lp.memLp A).ae_eq h
  refine ⟨?_, hm.integrable_norm_pow two_ne_zero⟩
  have h1 : (⟪A, A⟫_ℂ).re = ‖A‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) A
  have h2 : ⟪A, A⟫_ℂ = ((∫ z, ‖f z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [hz, RCLike.inner_apply, Complex.mul_conj']
    push_cast; rfl
  rw [← h1, h2, Complex.ofReal_re]

/-- The current of the bounded bond. -/
theorem reg_current (hN : ∀ j : Fin N, finRotate N j ≠ j) {δ : ℝ} (hδ : 0 < δ) {j i : Fin N} {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * gap j z) ^ 2) :
    |(⟪mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ).im| ≤ 2 * (c * ‖couple j (toQ F)‖) * √(kin (toQ F) i) := by
  have hf := isForm_regF F hN hδ j
  have e0 : (hf.memc none).toLp _ = mulOp (wB hδ j) (cv none F) := by
    refine Lp.ext ?_
    filter_upwards [(hf.memc none).coeFn_toLp, mulOp_ae (wB hδ j) (cv none F), cv_ae none F] with z a b d
    rw [a, b, d, wB_apply, wR]
    show _ * F.1 (cz z) = _
    rw [sB_cz]; rfl
  rw [← e0, green_two_core i hf F]
  set X := fun z : Fin N → ℍ => Dx i F.1 z with hX
  set Y := fun z : Fin N → ℍ => Dy i F.1 z with hY
  set f := fun z : Fin N → ℍ => F.1 (cz z) with hfd
  have ex : ∀ z, Dx i (regF F δ j) z = ((wR δ j z : ℝ) : ℂ) * X z + ((dB j i 1 z / (1 + δ * gap j z ^ 2) ^ 2 : ℝ) : ℂ) * f z := fun z => by
    rw [Dx_eq hf.smooth, fderiv_regF F hδ, hX]; beta_reduce; rw [Dx_eq (IsCore.c1 F.2)]
  have ey : ∀ z, Dy i (regF F δ j) z = ((wR δ j z : ℝ) : ℂ) * Y z + ((dB j i Complex.I z / (1 + δ * gap j z ^ 2) ^ 2 : ℝ) : ℂ) * f z := fun z => by
    rw [Dy_eq hf.smooth, fderiv_regF F hδ, hY]; beta_reduce; rw [Dy_eq (IsCore.c1 F.2)]
  have ix : Integrable (fun z => conj (Dx i (regF F δ j) z) * X z) (muN N) := (hf.memc (some (i, true))).star.integrable_mul (IsCore.memx F.2 i)
  have iy : Integrable (fun z => conj (Dy i (regF F δ j) z) * Y z) (muN N) := (hf.memc (some (i, false))).star.integrable_mul (IsCore.memy F.2 i)
  have a1 : ⟪(hf.memc (some (i, true))).toLp _, cv (some (i, true)) F⟫_ℂ = ∫ z, conj (Dx i (regF F δ j) z) * X z ∂muN N := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hf.memc (some (i, true))).coeFn_toLp, cv_ae (some (i, true)) F] with z a b
    rw [a, b, RCLike.inner_apply, mul_comm]; rfl
  have a2 : ⟪(hf.memc (some (i, false))).toLp _, cv (some (i, false)) F⟫_ℂ = ∫ z, conj (Dy i (regF F δ j) z) * Y z ∂muN N := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hf.memc (some (i, false))).coeFn_toLp, cv_ae (some (i, false)) F] with z a b
    rw [a, b, RCLike.inner_apply, mul_comm]; rfl
  rw [a1, a2, ← integral_add ix iy]
  obtain ⟨n1, j1⟩ := norm_sq_int (gv_ae F j)
  obtain ⟨n2, j2⟩ := norm_sq_int (cv_ae (some (i, true)) F)
  obtain ⟨n3, j3⟩ := norm_sq_int (cv_ae (some (i, false)) F)
  have hk : √(kin (toQ F) i) ^ 2 = ∫ z, ‖X z‖ ^ 2 ∂muN N + ∫ z, ‖Y z‖ ^ 2 ∂muN N := by
    rw [Real.sq_sqrt (kin_nonneg _ _), kin, toQ_apply, toQ_apply, n2, n3]; rfl
  refine le_two_mul_of_forall (mul_nonneg hc (norm_nonneg _)) (Real.sqrt_nonneg _) fun lam hlam => ?_
  have him : (∫ z, (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z) ∂muN N).im =
      ∫ z, (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z).im ∂muN N := (integral_im (ix.add iy)).symm
  rw [him]
  refine (abs_integral_le_integral_abs).trans ?_
  have hR : lam * (c * ‖couple j (toQ F)‖) ^ 2 + √(kin (toQ F) i) ^ 2 / lam =
      ∫ z, (lam * c ^ 2 * ‖((gap j z : ℝ) : ℂ) * f z‖ ^ 2 + (‖X z‖ ^ 2 + ‖Y z‖ ^ 2) / lam) ∂muN N := by
    have k1 : Integrable (fun z => ‖X z‖ ^ 2 + ‖Y z‖ ^ 2) (muN N) := j2.add j3
    have k2 : ∫ z, (‖X z‖ ^ 2 + ‖Y z‖ ^ 2) ∂muN N = ∫ z, ‖X z‖ ^ 2 ∂muN N + ∫ z, ‖Y z‖ ^ 2 ∂muN N := integral_add j2 j3
    rw [integral_add (j1.const_mul _) (k1.div_const _), integral_const_mul, integral_div, k2, hk, mul_pow, n1]
    ring
  rw [hR]
  refine integral_mono (ix.add iy).im.abs ((j1.const_mul _).add ((j2.add j3).div_const _)) fun z => ?_
  beta_reduce
  -- the pointwise bound
  set m := (1 + δ * gap j z ^ 2) ^ 2 with hm
  have hm1 : 1 ≤ m := one_le_pow₀ (by nlinarith [mul_nonneg hδ.le (sq_nonneg (gap j z))])
  have h0 := gap_nonneg j z
  have r1 : (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z).im =
      dB j i 1 z / m * (conj (f z) * X z).im + dB j i Complex.I z / m * (conj (f z) * Y z).im := by
    rw [ex, ey]
    have q : ∀ (w : ℂ), (conj w * w).im = 0 := fun w => by rw [Complex.conj_mul']; norm_cast
    simp only [map_add, map_mul, Complex.conj_ofReal, add_mul, mul_assoc, Complex.add_im, Complex.im_ofReal_mul, q]
    ring
  rw [r1]
  have r2 : |dB j i 1 z / m * (conj (f z) * X z).im + dB j i Complex.I z / m * (conj (f z) * Y z).im| ≤ (2 * c * gap j z) * (‖f z‖ * √(‖X z‖ ^ 2 + ‖Y z‖ ^ 2)) := by
    have hs := Real.sq_sqrt (show 0 ≤ ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 by positivity)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have b1 : (conj (f z) * X z).im ^ 2 ≤ ‖f z‖ ^ 2 * ‖X z‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs, ← RCLike.norm_conj (f z), ← norm_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    have b2 : (conj (f z) * Y z).im ^ 2 ≤ ‖f z‖ ^ 2 * ‖Y z‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs, ← RCLike.norm_conj (f z), ← norm_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    set p := (conj (f z) * X z).im
    set r := (conj (f z) * Y z).im
    have b3 : (dB j i 1 z / m) ^ 2 + (dB j i Complex.I z / m) ^ 2 ≤ (2 * c * gap j z) ^ 2 := by
      rw [div_pow, div_pow, ← add_div]
      exact (div_le_self (by positivity) (one_le_pow₀ hm1)).trans (hG z)
    calc _ ≤ ((dB j i 1 z / m) ^ 2 + (dB j i Complex.I z / m) ^ 2) * (p ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (dB j i 1 z / m * r - dB j i Complex.I z / m * p)]
      _ ≤ (2 * c * gap j z) ^ 2 * (‖f z‖ ^ 2 * (‖X z‖ ^ 2 + ‖Y z‖ ^ 2)) := mul_le_mul b3 (by linarith) (by positivity) (by positivity)
      _ = _ := by nth_rewrite 1 [← hs]; ring
  refine r2.trans ?_
  have hs := Real.sq_sqrt (show 0 ≤ ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 by positivity)
  set s := √(‖X z‖ ^ 2 + ‖Y z‖ ^ 2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, ← hs]
  have h9 : lam * c ^ 2 * (gap j z * ‖f z‖) ^ 2 + s ^ 2 / lam - 2 * c * gap j z * (‖f z‖ * s) = (lam * (c * gap j z * ‖f z‖) - s) ^ 2 / lam := by
    field_simp; ring
  have h10 : 0 ≤ (lam * (c * gap j z * ‖f z‖) - s) ^ 2 / lam := by positivity
  linarith

/-- The current of the bond itself. -/
theorem current_aux (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * gap j z) ^ 2) :
    |(⟪bv F j, lv i F⟫_ℂ).im| ≤ 2 * (c * ‖couple j (toQ F)‖) * √(kin (toQ F) i) := by
  have h1 : ∀ δ : ℝ, 0 < δ → |(⟪bv F j, lv i F⟫_ℂ).im| ≤ 2 * (c * ‖couple j (toQ F)‖) * √(kin (toQ F) i) + 54 * √δ * ‖toQ F‖ * ‖lv i F‖ := fun δ hδ => by
    have e : ⟪bv F j, lv i F⟫_ℂ = ⟪mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ + ⟪bv F j - mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ := by rw [← inner_add_left, add_sub_cancel]
    rw [e, Complex.add_im]
    refine (abs_add_le _ _).trans (add_le_add (reg_current F hN hδ hc hG) ?_)
    exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (bond_reg F hδ j) (norm_nonneg _)))
  have h2 : Tendsto (fun δ : ℝ => 2 * (c * ‖couple j (toQ F)‖) * √(kin (toQ F) i) + 54 * √δ * ‖toQ F‖ * ‖lv i F‖) (𝓝[>] 0)
      (𝓝 (2 * (c * ‖couple j (toQ F)‖) * √(kin (toQ F) i) + 54 * √0 * ‖toQ F‖ * ‖lv i F‖)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  rw [Real.sqrt_zero, mul_zero, zero_mul, zero_mul, add_zero] at h2
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h1 δ hδ)

/-- **The commutator of a bond with the Laplacian of one of its points is at most `2 ‖d F‖ ‖∇F‖`**, for every function of the core, with no bound on the bond. -/
theorem bond_current (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} (h : i = j ∨ i = finRotate N j) :
    |(⟪bv F j, lv i F⟫_ℂ).im| ≤ 2 * ‖couple j (toQ F)‖ * √(kin (toQ F) i) := by
  have := current_aux F hN (j := j) (i := i) zero_le_one fun z => by rw [dB_near (hN j) h, mul_one]
  rwa [one_mul] at this

/-- **A bond commutes with the Laplacians of the other points.** -/
theorem bond_far (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} (h1 : i ≠ j) (h2 : i ≠ finRotate N j) : (⟪bv F j, lv i F⟫_ℂ).im = 0 := by
  have := current_aux F hN (j := j) (i := i) le_rfl fun z => by rw [dB_far h1 h2, dB_far h1 h2]; simp
  simpa using this

end core

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.cube_le
#print axioms RH.GravityLaw.RootIILimit.bond_reg
#print axioms RH.GravityLaw.RootIILimit.bond_current
#print axioms RH.GravityLaw.RootIILimit.bond_far
