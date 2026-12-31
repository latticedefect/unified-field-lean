import Vendor.Whole.Dec25.RootIILimit.SeedGap
import Vendor.Whole.Dec25.CircleBox.SpaceWeight
import Vendor.Whole.Dec24.GravityLaw.UnfoldedLattice

/-!
# Tools for the stiff ring: cutting a state at one point, taking it off the walls, and moving it with one affine map

The states are those of `n + 1` points of the modular table tied in a ring (`ManyPoints/`), `enN` is the energy above the lowest one.

* **`cut_ops`**: for a function `a` of one point with slopes at most `C`, multiplication by `cos a(z_i)` and by `sin a(z_i)` are bounded operators of the form domain, and
  `enN (cos · u) + enN (sin · u) ≤ enN u + 2 C² ‖u‖²` at every coupling. **`cut_all`**: the product of the cosines over a set of points costs `2 C² ‖u‖²` for each point.
* `fr a b`: the affine map `ζ ↦ aζ + b`. `exists_cut`, `fr_slope`: an angle that is `0` near `i` and `π/2` off a small disc, with the same slopes in every frame. `height_slope`, `side_slope`:
  `arctan (log y − μ)` and `arctan ((x − p)/y)` have slopes at most `1`. **`cut_small`**: `sin²` of the cut in the frame of `(μ, p)` is at most `102401` times the sum of their `sin²`.
* `isCore_of_off`: a `C²` function that vanishes off a compact set and on the walls is in the core. `exists_shrink`, `exists_shrinkC`: a `C²` map that is `0` near `0`, does not increase distances
  and moves nothing by more than a small number. **`off_walls`**: with it a function of the core in a disc becomes one with compact support inside the open table, no component of the gradient grows.
* **`moved`**: a function with compact support in the table, moved by one affine map at every point to another place of the table, has the same norm and the same energy at every coupling.

**Triviality check.** `cut_ops` is `exp_form` read on `cos` and `sin` with the parallelogram law; the coupling drops out because `cos² + sin² = 1`. `moved` is the invariance of the hyperbolic
metric under `ζ ↦ aζ + b`; its content is that the walls do not notice, because the function has compact support before and after.

Used by name: `exp_form`, `coup_phase` (`RootIILimit/TimesPhase.lean`), `enN_eq`, `enN_nonneg` (`TimesEnergy.lean`), `phaseU` (`Root/Circle.lean`), `phaseOp_ae` (`ManyPoints/Lattice.lean`),
`isCore_of_compact`, `memLp_of_compact`, `lapAt_zero_of_notMem`, `fderiv_zero_of_notMem`, `isOpen_tc` (`Bumps.lean`), `comp_comp_le` (`Modulus.lean`), `Dx_eq`, `Dy_eq`, `cv_ae` (`Geometry.lean`),
`core_wall`, `restrict_pi`, `allTile_eq_pi` (`UnfoldedLattice.lean`), `closure_tile` (`WallCrossing.lean`), `norm_sq_eq_integral` (`CircleBox/SpaceWeight.lean`); Mathlib's invariant measure of the
half plane, `isometry_pos_mul`, `isometry_real_vadd`. New: the statements above.

**What is not here.** Nothing about the gap: that is `StiffLattice.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `WallCrossing.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.StiffLattice

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit
open RH.GravityLaw.UnfoldedLattice (volN allTile allTile_eq_pi restrict_pi core_wall)
open RH.GravityLaw.WallCrossing (closure_tile)
open RH.GravityLaw.CircleBox (norm_sq_eq_integral)

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 1. The energy above the lowest one, as a quadratic form -/

theorem form_smul {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (M : Q →L[ℂ] Q) (c : ℂ) (q : Q) :
    (⟪c • q, M (c • q)⟫_ℂ).re = ‖c‖ ^ 2 * (⟪q, M q⟫_ℂ).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem form_par {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (M : Q →L[ℂ] Q) (x y : Q) :
    (⟪x + y, M (x + y)⟫_ℂ).re + (⟪x - y, M (x - y)⟫_ℂ).re = 2 * (⟪x, M x⟫_ℂ).re + 2 * (⟪y, M y⟫_ℂ).re := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

theorem continuous_form {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (M : Q →L[ℂ] Q) : Continuous fun q => (⟪q, M q⟫_ℂ).re :=
  Complex.continuous_re.comp (continuous_id.inner M.continuous)

theorem enN_smul (ε : ℝ) (c : ℂ) (q : QN (n + 1)) : enN T n ε (c • q) = ‖c‖ ^ 2 * enN T n ε q := by
  have h1 : (⟪c • q, formM (n + 1) ε (c • q)⟫_ℂ).re = ‖c‖ ^ 2 * (⟪q, formM (n + 1) ε q⟫_ℂ).re := form_smul _ c q
  have h2 : ‖embN (n + 1) (c • q)‖ = ‖c‖ * ‖embN (n + 1) q‖ := by rw [map_smul, norm_smul]
  rw [enN_eq, enN_eq, h1, h2]
  ring

/-- The parallelogram law of the energy above the lowest one. -/
theorem enN_par (ε : ℝ) (x y : QN (n + 1)) : enN T n ε (x + y) + enN T n ε (x - y) = 2 * enN T n ε x + 2 * enN T n ε y := by
  have h := parallelogram_law_with_norm ℂ (embN (n + 1) x) (embN (n + 1) y)
  have h2 := form_par (formM (n + 1) ε) x y
  have h3 : embN (n + 1) (x + y) = embN (n + 1) x + embN (n + 1) y := map_add _ _ _
  have h4 : embN (n + 1) (x - y) = embN (n + 1) x - embN (n + 1) y := map_sub _ _ _
  rw [enN_eq, enN_eq, enN_eq, enN_eq, h3, h4]
  linear_combination h2 - (1 + lamN T (n + 1) 0 ε) * h

theorem continuous_enN (ε : ℝ) : Continuous (enN T n ε) := by
  rw [show enN T n ε = fun q => _ from funext (enN_eq T n ε)]
  exact (continuous_form _).sub (continuous_const.mul ((embN (n + 1)).continuous.norm.pow 2))

/-! ## 2. The cosine and the sine of a function of one point -/

section cut

variable {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
include ha hC

/-- **Multiplication by `cos a(z_i)` and by `sin a(z_i)` on the form domain**: together they cost at most the square of the gradient, at every coupling. -/
theorem cut_ops (i : Fin (n + 1)) : ∃ Cs Sn : QN (n + 1) →L[ℂ] QN (n + 1),
    (∀ u, (embN (n + 1) (Cs u) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ((Real.cos (a (z i)) : ℝ) : ℂ) * embN (n + 1) u z) ∧
    (∀ u, (embN (n + 1) (Sn u) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ((Real.sin (a (z i)) : ℝ) : ℂ) * embN (n + 1) u z) ∧
    ∀ ε u, enN T n ε (Cs u) + enN T n ε (Sn u) ≤ enN T n ε u + 2 * C ^ 2 * ‖embN (n + 1) u‖ ^ 2 := by
  let s : C(Fin (n + 1) → ℍ, ℝ) := ⟨fun z => a (z i), ha.continuousOn.comp_continuous (continuous_coe.comp (continuous_apply i)) fun z => (z i).im_pos⟩
  have hsum : ∑ k, (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k ^ 2 = 1 := by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; norm_num) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_pow]
  obtain ⟨m, m', hm, hm', h⟩ := exp_form T ha hC (Pi.single i 1) s (ae_of_all _ fun z => by
    show a (z i) = ∑ k, (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k * a (cz z k)
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_mul]
    rfl)
  rw [hsum, mul_one] at h
  have hE : ∀ ε u, enN T n ε (m u) + enN T n ε (m' u) ≤ 2 * enN T n ε u + 2 * (2 * C ^ 2) * ‖embN (n + 1) u‖ ^ 2 := fun ε u => by
    have e1 : ‖embN (n + 1) (m u)‖ = ‖embN (n + 1) u‖ := by rw [hm]; exact (phaseU s).norm_map _
    have e2 : ‖embN (n + 1) (m' u)‖ = ‖embN (n + 1) u‖ := by rw [hm']; exact (phaseU s).symm.norm_map _
    rw [enN_eq, enN_eq, enN_eq, e1, e2, re_inner_pert, re_inner_pert, re_inner_pert, coup_phase s (hm u), coup_phase (-s) (hm' u)]
    linarith [h u]
  have hpt : ∀ u, ∀ᵐ z ∂muN (n + 1), embN (n + 1) (m u) z = Complex.exp ((a (z i) : ℂ) * Complex.I) * embN (n + 1) u z ∧
      embN (n + 1) (m' u) z = Complex.exp (-(a (z i) : ℂ) * Complex.I) * embN (n + 1) u z := fun u => by
    rw [hm, hm']
    filter_upwards [phaseOp_ae s (embN (n + 1) u), phaseOp_ae (-s) (embN (n + 1) u)] with z h1 h2
    refine ⟨h1, h2.trans ?_⟩
    rw [ContinuousMap.neg_apply]
    push_cast
    rfl
  refine ⟨(1 / 2 : ℂ) • (m + m'), (-Complex.I / 2) • (m - m'), fun u => ?_, fun u => ?_, fun ε u => ?_⟩
  · have e : embN (n + 1) (((1 / 2 : ℂ) • (m + m')) u) = (1 / 2 : ℂ) • (embN (n + 1) (m u) + embN (n + 1) (m' u)) := by
      rw [smul_apply, add_apply, map_smul, map_add]
    rw [e]
    filter_upwards [hpt u, Lp.coeFn_smul (1 / 2 : ℂ) (embN (n + 1) (m u) + embN (n + 1) (m' u)), Lp.coeFn_add (embN (n + 1) (m u)) (embN (n + 1) (m' u))]
      with z h1 h2 h3
    rw [h2, Pi.smul_apply, h3, Pi.add_apply, h1.1, h1.2, Complex.ofReal_cos, Complex.cos, smul_eq_mul]
    ring
  · have e : embN (n + 1) (((-Complex.I / 2) • (m - m')) u) = (-Complex.I / 2) • (embN (n + 1) (m u) - embN (n + 1) (m' u)) := by
      rw [smul_apply, sub_apply, map_smul, map_sub]
    rw [e]
    filter_upwards [hpt u, Lp.coeFn_smul (-Complex.I / 2) (embN (n + 1) (m u) - embN (n + 1) (m' u)), Lp.coeFn_sub (embN (n + 1) (m u)) (embN (n + 1) (m' u))]
      with z h1 h2 h3
    rw [h2, Pi.smul_apply, h3, Pi.sub_apply, h1.1, h1.2, Complex.ofReal_sin, Complex.sin, smul_eq_mul]
    ring
  · rw [smul_apply, smul_apply, add_apply, sub_apply, enN_smul, enN_smul]
    have k1 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    have k2 : ‖(-Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 4 := by rw [norm_div, norm_neg, Complex.norm_I]; norm_num
    rw [k1, k2]
    linarith [enN_par T n ε (m u) (m' u), hE ε u]

/-- **The product of the cosines over a set of points.** -/
theorem cut_all (s : Finset (Fin (n + 1))) : ∃ M : QN (n + 1) →L[ℂ] QN (n + 1),
    (∀ u, (embN (n + 1) (M u) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => ((∏ i ∈ s, Real.cos (a (z i)) : ℝ) : ℂ) * embN (n + 1) u z) ∧
    ∀ ε, 0 ≤ ε → ∀ u, enN T n ε (M u) ≤ enN T n ε u + s.card * (2 * C ^ 2) * ‖embN (n + 1) u‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ContinuousLinearMap.id ℂ _, fun u => ae_of_all _ fun z => by simp, fun ε _ u => by simp⟩
  | insert i s hi ih =>
    obtain ⟨M, h1, h2⟩ := ih
    obtain ⟨Cs, Sn, k1, -, k3⟩ := cut_ops T n ha hC i
    refine ⟨Cs ∘L M, fun u => ?_, fun ε hε u => ?_⟩
    · filter_upwards [h1 u, k1 (M u)] with z a1 a2
      rw [ContinuousLinearMap.comp_apply, a2, a1, Finset.prod_insert hi]
      push_cast
      ring
    · have a1 := k3 ε (M u)
      have a2 := enN_nonneg T n hε (Sn (M u))
      have a3 := h2 ε hε u
      have a4 : ‖embN (n + 1) (M u)‖ ≤ ‖embN (n + 1) u‖ := Lp.norm_le_norm_of_ae_le (by
        filter_upwards [h1 u] with z hz
        rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _))
      have a5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a4 2) (show 0 ≤ 2 * C ^ 2 by positivity)
      rw [ContinuousLinearMap.comp_apply, Finset.card_insert_of_notMem hi]
      push_cast
      linarith

end cut

/-! ## 3. The cut in the frame `ζ ↦ a ζ + b` -/

/-- The affine map `ζ ↦ a ζ + b`. -/
def fr (a b : ℝ) (ζ : ℂ) : ℂ := (a : ℂ) * ζ + b

theorem fr_im (a b : ℝ) (ζ : ℂ) : (fr a b ζ).im = a * ζ.im := by simp [fr]

theorem fr_re (a b : ℝ) (ζ : ℂ) : (fr a b ζ).re = a * ζ.re + b := by simp [fr]

theorem contDiff_fr (a b : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (fr a b) := (contDiff_const.mul contDiff_id).add contDiff_const

theorem hasFDerivAt_fr (a b : ℝ) (ζ : ℂ) : HasFDerivAt (fr a b) (a • ContinuousLinearMap.id ℝ ℂ) ζ := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul a).add_const (b : ℂ))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show (a : ℂ) * w + b = a • w + b
  rw [Complex.real_smul]

/-- **The cut**: an angle that is `0` near `i` and `π/2` off a small disc around it, with bounded slopes. -/
theorem exists_cut : ∃ (θ : ℂ → ℝ) (C : ℝ), ContDiff ℝ 2 θ ∧ (∀ ζ, ‖ζ - Complex.I‖ ≤ 1 / 64 → θ ζ = 0) ∧
    (∀ ζ, 1 / 32 ≤ ‖ζ - Complex.I‖ → θ ζ = π / 2) ∧ ∀ ζ v, ‖v‖ = 1 → |ζ.im * fderiv ℝ θ ζ v| ≤ C := by
  obtain ⟨β, cβ, sβ, b1, b0⟩ : ∃ β : ℂ → ℝ, ContDiff ℝ 2 β ∧ HasCompactSupport β ∧ (∀ ζ, ‖ζ - Complex.I‖ ≤ 1 / 64 → β ζ = 1) ∧
      ∀ ζ, 1 / 32 ≤ ‖ζ - Complex.I‖ → β ζ = 0 := by
    let β : ContDiffBump (Complex.I : ℂ) := ⟨1 / 64, 1 / 32, by norm_num, by norm_num⟩
    exact ⟨β, β.contDiff, β.hasCompactSupport, fun ζ h => β.one_of_mem_closedBall (by rw [mem_closedBall_iff_norm]; exact h),
      fun ζ h => β.zero_of_le_dist (by rw [dist_eq_norm]; exact h)⟩
  have cg : ContDiff ℝ 2 fun ζ => π / 2 * β ζ := contDiff_const.mul cβ
  have sg : HasCompactSupport fun ζ => π / 2 * β ζ := sβ.mul_left (f := fun _ => π / 2)
  have hs : HasCompactSupport fun ζ => ζ.im • fderiv ℝ (fun ζ => π / 2 * β ζ) ζ := (sg.fderiv ℝ).smul_left (f := fun ζ : ℂ => ζ.im)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (Complex.continuous_im.smul (cg.continuous_fderiv (by norm_num)))
  refine ⟨fun ζ => π / 2 - π / 2 * β ζ, C, contDiff_const.sub cg, fun ζ h => ?_, fun ζ h => ?_, fun ζ v hv => ?_⟩
  · simp only [b1 ζ h, mul_one, sub_self]
  · simp only [b0 ζ h, mul_zero, sub_zero]
  · have h1 := (ζ.im • fderiv ℝ (fun ζ => π / 2 * β ζ) ζ).le_opNorm v
    rw [hv, mul_one] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (hC ζ))
    rw [fderiv_const_sub, neg_apply, mul_neg, abs_neg]
    rfl

/-- The slopes of the cut are the same in every frame. -/
theorem fr_slope {θ : ℂ → ℝ} (hθ : ContDiff ℝ 2 θ) {C : ℝ} (hC : ∀ ζ v, ‖v‖ = 1 → |ζ.im * fderiv ℝ θ ζ v| ≤ C) (a b : ℝ) (z : ℍ) {v : ℂ}
    (hv : ‖v‖ = 1) : |z.im * fderiv ℝ (fun ζ => θ (fr a b ζ)) z v| ≤ C := by
  have h1 : HasFDerivAt θ (fderiv ℝ θ (fr a b z)) (fr a b z) := (hθ.differentiable (by norm_num) _).hasFDerivAt
  have h2 : fderiv ℝ (fun ζ => θ (fr a b ζ)) z = _ := (h1.comp (z : ℂ) (hasFDerivAt_fr a b z)).fderiv
  refine le_trans (le_of_eq ?_) (hC (fr a b z) v hv)
  rw [h2, fr_im]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  congr 1
  show z.im * (a * _) = a * z.im * _
  ring

/-- The height seen from `e^μ` has slopes at most `1`. -/
theorem height_slope (μ : ℝ) : ContDiffOn ℝ 1 (fun ζ : ℂ => Real.arctan (Real.log ζ.im - μ)) upper ∧
    ∀ z : ℍ, |z.im * fderiv ℝ (fun ζ : ℂ => Real.arctan (Real.log ζ.im - μ)) z 1| ≤ 1 ∧
      |z.im * fderiv ℝ (fun ζ : ℂ => Real.arctan (Real.log ζ.im - μ)) z Complex.I| ≤ 1 := by
  refine ⟨Real.contDiff_arctan.comp_contDiffOn ((Complex.imCLM.contDiff.contDiffOn.log fun ζ hζ => (ne_of_gt hζ)).sub contDiffOn_const), fun z => ?_⟩
  have hz := z.im_pos
  have h1 : HasFDerivAt (fun ζ : ℂ => ζ.im) Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have h2 : fderiv ℝ (fun ζ : ℂ => Real.arctan (Real.log ζ.im - μ)) z = _ := ((h1.log hz.ne').sub_const μ).arctan.fderiv
  have h3 : 0 < 1 + (Real.log (z : ℂ).im - μ) ^ 2 := by positivity
  rw [h2]
  simp only [smul_apply, Complex.imCLM_apply, Complex.one_im, Complex.I_im, smul_eq_mul, mul_zero, abs_zero, mul_one, zero_le_one, true_and]
  have e : z.im * (1 / (1 + (Real.log (z : ℂ).im - μ) ^ 2) * ((z : ℂ).im)⁻¹) = 1 / (1 + (Real.log (z : ℂ).im - μ) ^ 2) := by
    have : (z : ℂ).im = z.im := rfl
    rw [this]; field_simp
  rw [e, abs_of_pos (by positivity), div_le_one h3]
  linarith [sq_nonneg (Real.log (z : ℂ).im - μ)]

/-- The side position seen from `p`, in units of the height, has slopes at most `1`. -/
theorem side_slope (p : ℝ) : ContDiffOn ℝ 1 (fun ζ : ℂ => Real.arctan ((ζ.re - p) * (ζ.im)⁻¹)) upper ∧
    ∀ z : ℍ, |z.im * fderiv ℝ (fun ζ : ℂ => Real.arctan ((ζ.re - p) * (ζ.im)⁻¹)) z 1| ≤ 1 ∧
      |z.im * fderiv ℝ (fun ζ : ℂ => Real.arctan ((ζ.re - p) * (ζ.im)⁻¹)) z Complex.I| ≤ 1 := by
  refine ⟨Real.contDiff_arctan.comp_contDiffOn ((Complex.reCLM.contDiff.contDiffOn.sub contDiffOn_const).mul
    (Complex.imCLM.contDiff.contDiffOn.inv fun ζ hζ => (ne_of_gt hζ))), fun z => ?_⟩
  have hz := z.im_pos
  have h1 : HasFDerivAt (fun ζ : ℂ => ζ.im) Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have h0 : HasFDerivAt (fun ζ : ℂ => ζ.re) Complex.reCLM (z : ℂ) := Complex.reCLM.hasFDerivAt
  have h2 : fderiv ℝ (fun ζ : ℂ => Real.arctan ((ζ.re - p) * (ζ.im)⁻¹)) z = _ :=
    ((h0.sub_const p).mul ((hasDerivAt_inv (show (z : ℂ).im ≠ 0 from hz.ne')).comp_hasFDerivAt (z : ℂ) h1)).arctan.fderiv
  have e1 : (z : ℂ).im = z.im := rfl
  have e2 : (z : ℂ).re = z.re := rfl
  rw [h2]
  simp only [smul_apply, add_apply, Complex.imCLM_apply, Complex.reCLM_apply, Complex.one_im, Complex.I_im, Complex.one_re, Complex.I_re, smul_eq_mul,
    mul_zero, mul_one, zero_add, add_zero, e1, e2, Function.comp_apply]
  set t := (z.re - p) * z.im⁻¹ with ht
  have h3 : 0 < 1 + t ^ 2 := by positivity
  have e3 : z.im * (1 / (1 + t ^ 2) * z.im⁻¹) = 1 / (1 + t ^ 2) := by field_simp
  have e4 : z.im * (1 / (1 + t ^ 2) * ((z.re - p) * -(z.im ^ 2)⁻¹)) = -(t / (1 + t ^ 2)) := by rw [ht]; field_simp
  have e5 : ((fun x : ℂ => x.re - p) * (fun y : ℝ => y⁻¹) ∘ Complex.im) (z : ℂ) = t := rfl
  rw [e5, e3, e4, abs_neg, abs_div, abs_div, abs_of_pos h3, abs_one, div_le_one h3, div_le_one h3]
  refine ⟨by linarith [sq_nonneg t], ?_⟩
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]

theorem sin_arctan_sq (t : ℝ) : Real.sin (Real.arctan t) ^ 2 = t ^ 2 / (1 + t ^ 2) := by
  have h1 := Real.sin_sq_add_cos_sq (Real.arctan t)
  rw [Real.cos_sq_arctan] at h1
  have h2 : 0 < 1 + t ^ 2 := by positivity
  field_simp at h1 ⊢
  linarith

theorem sin_arctan_far {t : ℝ} (h : 1 / 320 < |t|) : 1 ≤ 102401 * Real.sin (Real.arctan t) ^ 2 := by
  rw [sin_arctan_sq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have := mul_lt_mul'' h h (by norm_num) (by norm_num)
  have k := sq_abs t
  linarith

/-- **The cut is paid by the two positions**: where the cut acts, the height or the side position is away from the centre. -/
theorem cut_small {θ : ℂ → ℝ} (h0 : ∀ ζ, ‖ζ - Complex.I‖ ≤ 1 / 64 → θ ζ = 0) (μ p : ℝ) (z : ℍ) :
    Real.sin (θ (fr (Real.exp (-μ)) (-p * Real.exp (-μ)) z)) ^ 2 ≤
      102401 * (Real.sin (Real.arctan (Real.log z.im - μ)) ^ 2 + Real.sin (Real.arctan ((z.re - p) * z.im⁻¹)) ^ 2) := by
  have hz := z.im_pos
  set t := Real.log z.im - μ with ht
  set r := (z.re - p) * z.im⁻¹ with hr
  have n1 := sq_nonneg (Real.sin (Real.arctan t))
  have n2 := sq_nonneg (Real.sin (Real.arctan r))
  have h1 := Real.sin_sq_le_one (θ (fr (Real.exp (-μ)) (-p * Real.exp (-μ)) z))
  by_cases ht1 : |t| ≤ 1 / 320
  · by_cases hr1 : |r| ≤ 1 / 320
    · have e1 : Real.exp (-μ) * z.im = Real.exp t := by
        rw [ht, sub_eq_add_neg, Real.exp_add, Real.exp_log hz, mul_comm]
      have e2 : Real.exp (-μ) * z.re + -p * Real.exp (-μ) = r * Real.exp t := by
        rw [← e1, hr]; field_simp; ring
      have k1 := Real.abs_exp_sub_one_le (ht1.trans (by norm_num))
      have k2 : Real.exp t ≤ 2 := by have := (abs_le.1 k1).2; linarith
      rw [h0, Real.sin_zero]
      · rw [zero_pow two_ne_zero]; positivity
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, fr_re, fr_im, sub_zero]
        show |Real.exp (-μ) * z.re + -p * Real.exp (-μ)| + |Real.exp (-μ) * z.im - 1| ≤ 1 / 64
        rw [e1, e2, abs_mul, abs_of_pos (Real.exp_pos t)]
        have k3 := mul_le_mul hr1 k2 (Real.exp_pos t).le (by norm_num)
        linarith
    · linarith [sin_arctan_far (not_le.1 hr1)]
  · linarith [sin_arctan_far (not_le.1 ht1)]

theorem one_sub_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h2 : ∏ k ∈ s, (1 - x k) ≤ 1 := Finset.prod_le_one (fun k _ => sub_nonneg.2 (h1 k)) fun k _ => sub_le_self _ (h0 k)
    nlinarith [h0 i, h1 i]

/-! ## 4. Functions that vanish off a compact set, and the disc -/

/-- A `C²` function that vanishes off a compact set of the half plane, and on the walls, is in the core. -/
theorem isCore_of_off {N : ℕ} {f : (Fin N → ℂ) → ℂ} (hf : ContDiff ℝ 2 f) {K : Set (Fin N → ℂ)} (hK : IsCompact K) (hKu : K ⊆ upN N) (h0 : ∀ ζ, ζ ∉ K → f ζ = 0)
    (hw : ∀ (i : Fin N) (z : Fin N → ℍ), (∀ k, k ≠ i → z k ∈ tile) → Walls (sl f (cz z) i)) : IsCore f := by
  have h1 : ContDiffOn ℝ 1 f (upN N) := (hf.of_le (by norm_num)).contDiffOn
  have hs : tsupport f ⊆ K := closure_minimal (fun ζ h => by_contra fun hc => h (h0 ζ hc)) hK.isClosed
  refine ⟨hf.contDiffOn, hw, memLp_of_compact (continuous_F h1) hK hKu fun z hz => h0 _ hz, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · refine memLp_of_compact (continuous_Dx h1 i) hK hKu fun z hz => ?_
    rw [Dx_eq h1, fderiv_zero_of_notMem fun h => hz (hs h)]; simp
  · refine memLp_of_compact (continuous_Dy h1 i) hK hKu fun z hz => ?_
    rw [Dy_eq h1, fderiv_zero_of_notMem fun h => hz (hs h)]; simp
  · exact memLp_of_compact (continuous_lapAt hf.contDiffOn i) hK hKu fun z hz => lapAt_zero_of_notMem hf.contDiffOn i fun h => hz (hs h)

/-- The configurations with every point in the disc of radius `1/32` around `i`, in the frame. -/
def disc (N : ℕ) (a b : ℝ) : Set (Fin N → ℂ) := {ζ | ∀ i, ‖fr a b (ζ i) - Complex.I‖ ≤ 1 / 32}

theorem disc_im {N : ℕ} {a b : ℝ} (ha : 0 < a) {ζ : Fin N → ℂ} (h : ζ ∈ disc N a b) (i : Fin N) : 0 < (ζ i).im := by
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (h i))).1
  rw [Complex.sub_im, Complex.I_im, fr_im] at h1
  exact pos_of_mul_pos_right (show 0 < a * (ζ i).im by linarith) ha.le

theorem isCompact_disc (N : ℕ) {a : ℝ} (b : ℝ) (ha : 0 < a) : IsCompact (disc N a b) := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin N => Metric.closedBall ((Complex.I - b) / a) (1 / 32 / a)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ fun ζ h i _ => ?_
  · have e : disc N a b = ⋂ i, {ζ : Fin N → ℂ | ‖fr a b (ζ i) - Complex.I‖ ≤ 1 / 32} := by ext ζ; simp [disc]
    rw [e]
    exact isClosed_iInter fun i => isClosed_le
      (((contDiff_fr a b (m := 0)).continuous.comp (continuous_apply i)).sub continuous_const).norm continuous_const
  · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [mem_closedBall_iff_norm, le_div_iff₀ ha]
    have e : fr a b (ζ i) - Complex.I = (ζ i - (Complex.I - b) / a) * a := by rw [fr]; field_simp; ring
    have := h i
    rwa [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at this

/-! ## 5. Off the walls -/

/-- A `C²` map of the line that is `0` near `0`, does not increase distances and moves nothing by more than `2δ`. -/
theorem exists_shrink {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ t, |t| ≤ δ → φ t = 0) ∧ LipschitzWith 1 φ ∧ ∀ t, |φ t - t| ≤ 2 * δ := by
  let ρ : ℝ → ℝ := fun u => Real.smoothTransition (u ^ 2 / δ ^ 2 - 1)
  have cρ : ContDiff ℝ 1 ρ := Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).div_const _).sub contDiff_const)
  have r0 : ∀ u, 0 ≤ ρ u := fun u => Real.smoothTransition.nonneg _
  have r1 : ∀ u, ρ u ≤ 1 := fun u => Real.smoothTransition.le_one _
  have rs : ∀ u, |u| ≤ δ → ρ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one (by positivity), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
  have rl : ∀ u, 2 * δ ≤ |u| → ρ u = 1 := fun u hu => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u]
    have := pow_le_pow_left₀ (by positivity) hu 2
    nlinarith [sq_nonneg δ])
  let φ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ρ u
  have hd : ∀ t, HasDerivAt φ (ρ t) t := fun t => (cρ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd' : deriv φ = ρ := funext fun t => (hd t).deriv
  have df : Differentiable ℝ φ := fun t => (hd t).differentiableAt
  have φ0 : φ 0 = 0 := intervalIntegral.integral_same
  refine ⟨φ, ?_, fun t ht => ?_, ?_, fun t => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨df, fun h => absurd h (by simp), by rw [hd']; exact cρ⟩
  · have : ∫ u in (0 : ℝ)..t, ρ u = ∫ _u in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_congr fun u hu => rs u (by
      have := abs_sub_left_of_mem_uIcc hu
      rw [sub_zero, sub_zero] at this
      exact this.trans ht)
    show ∫ u in (0 : ℝ)..t, ρ u = 0
    rw [this, intervalIntegral.integral_zero]
  · refine lipschitzWith_of_nnnorm_deriv_le df fun t => ?_
    rw [hd', ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (r0 t)]
    exact r1 t
  · -- the displacement grows only within `2δ` of `0`
    have hψ : ∀ s, HasDerivAt (fun s => φ s - s) (ρ s - 1) s := fun s => (hd s).sub (hasDerivAt_id s)
    have near : ∀ s, |φ s - s| ≤ |s| := fun s => by
      have k := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => φ s - s) (f' := fun s => ρ s - 1) (C := 1)
        (fun x _ => (hψ x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [r0 x, r1 x]) (mem_univ 0) (mem_univ s)
      simpa [φ0] using k
    have far : ∀ (S : Set ℝ), Convex ℝ S → (∀ x ∈ S, 2 * δ ≤ |x|) → ∀ x ∈ S, ∀ y ∈ S, φ y - y = φ x - x := fun S hS h2 x hx y hy => by
      have k := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => φ s - s) (f' := fun s => ρ s - 1) (C := 0)
        (fun x _ => (hψ x).hasDerivWithinAt) (fun x hx => by rw [rl x (h2 x hx), sub_self, norm_zero]) hx hy
      rw [zero_mul] at k
      exact sub_eq_zero.1 (norm_le_zero_iff.1 k)
    rcases le_or_gt |t| (2 * δ) with h | h
    · exact (near t).trans h
    · rcases le_or_gt 0 t with h' | h'
      · rw [abs_of_nonneg h'] at h
        rw [far (Ici (2 * δ)) (convex_Ici _) (fun x hx => le_trans hx (le_abs_self x)) (2 * δ) self_mem_Ici t h.le]
        refine (near _).trans (le_of_eq (abs_of_pos (by positivity)))
      · rw [abs_of_neg h'] at h
        rw [far (Iic (-(2 * δ))) (convex_Iic _) (fun x hx => by have : x ≤ -(2 * δ) := hx; exact (by linarith : 2 * δ ≤ -x).trans (neg_le_abs x))
          (-(2 * δ)) self_mem_Iic t (by show t ≤ -(2 * δ); linarith)]
        refine (near _).trans (le_of_eq ?_)
        rw [abs_neg, abs_of_pos (by positivity)]

/-- The same for complex numbers. -/
theorem exists_shrinkC {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ (∀ w, ‖w‖ ≤ δ → g w = 0) ∧ LipschitzWith 1 g ∧ ∀ w, ‖g w - w‖ ≤ 4 * δ := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_shrink hδ
  refine ⟨fun w => (φ w.re : ℂ) + (φ w.im : ℂ) * Complex.I, ?_, fun w hw => ?_, ?_, fun w => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (h1.comp Complex.reCLM.contDiff)).add
      ((Complex.ofRealCLM.contDiff.comp (h1.comp Complex.imCLM.contDiff)).mul contDiff_const)
  · simp only [h2 _ ((Complex.abs_re_le_norm w).trans hw), h2 _ ((Complex.abs_im_le_norm w).trans hw), Complex.ofReal_zero, zero_mul, add_zero]
  · refine LipschitzWith.of_dist_le_mul fun w v => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have a1 := h3.dist_le_mul w.re v.re
    have a2 := h3.dist_le_mul w.im v.im
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at a1 a2
    have b1 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rw [sq_abs, sq_abs] at b1 b2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linarith [h4 w.re, h4 w.im]

/-- The components depend on the function near the configuration. -/
theorem comp_congr {N : ℕ} {F G : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (hG : ContDiffOn ℝ 1 G (upN N)) {z : Fin N → ℍ} (h : F =ᶠ[𝓝 (cz z)] G)
    (k : Comp N) : comp F k z = comp G k z := by
  rcases k with _ | ⟨i, _ | _⟩
  · exact h.eq_of_nhds
  · show Dy i F z = Dy i G z
    rw [Dy_eq hF, Dy_eq hG, h.fderiv_eq]
  · show Dx i F z = Dx i G z
    rw [Dx_eq hF, Dx_eq hG, h.fderiv_eq]

/-- **A function of the core that is `C²` everywhere and vanishes off the disc, moved off the walls**: the change is as small as one likes and no component of the gradient grows. -/
theorem off_walls {N : ℕ} {a b : ℝ} (ha : 0 < a) (f : Core N) (cf : ContDiff ℝ 2 f.1) (hoff : ∀ ζ, ζ ∉ disc N a b → f.1 ζ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Core N, ContDiff ℝ 2 P.1 ∧ HasCompactSupport P.1 ∧ tsupport P.1 ⊆ tc N ∩ disc N a b ∧
      ∀ᵐ z ∂muN N, (∀ k, ‖comp P.1 k z‖ ≤ ‖comp f.1 k z‖) ∧ ‖P.1 (cz z) - f.1 (cz z)‖ ≤ 4 * δ := by
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_shrinkC hδ
  have g0 : g 0 = 0 := g2 0 (by rw [norm_zero]; exact hδ.le)
  set K : Set (Fin N → ℂ) := disc N a b ∩ ((⋂ i, {ζ | 0 ≤ (ζ i).re ∧ (ζ i).re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (ζ i)}) ∩ {ζ | δ ≤ ‖f.1 ζ‖}) with hK
  have hKc : IsCompact K := by
    refine (isCompact_disc N b ha).inter_right ((isClosed_iInter fun i => ?_).inter (isClosed_le continuous_const cf.continuous.norm))
    have c1 : Continuous fun ζ : Fin N → ℂ => (ζ i).re := by fun_prop
    exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_normSq.comp (continuous_apply i))))
  have hKt : K ⊆ tc N := fun ζ hζ => by
    let z : Fin N → ℍ := fun i => ⟨ζ i, disc_im ha hζ.1 i⟩
    have e : cz z = ζ := rfl
    have hz : ∀ i, z i ∈ closure tile := fun i => by
      rw [closure_tile]
      exact mem_iInter.1 hζ.2.1 i
    rw [← e]
    refine cz_mem_tc.2 fun i => ?_
    by_contra hi
    have h1 : f.1 ζ = 0 := core_wall f.2 hz hi
    have h2 : δ ≤ ‖f.1 ζ‖ := hζ.2.2
    rw [h1, norm_zero] at h2
    linarith
  let P : (Fin N → ℂ) → ℂ := (tc N).indicator fun ζ => g (f.1 ζ)
  have hPoff : ∀ ζ, ζ ∉ K → P ζ = 0 := fun ζ hζ => by
    by_cases ht : ζ ∈ tc N
    · show (tc N).indicator (fun ζ => g (f.1 ζ)) ζ = 0
      rw [indicator_of_mem ht]
      by_cases hd : ζ ∈ disc N a b
      · refine g2 _ (not_lt.1 fun h => hζ ⟨hd, mem_iInter.2 fun i => ⟨(ht i).1.le, (ht i).2.1.le, (ht i).2.2.1.le⟩, h.le⟩)
      · rw [hoff ζ hd, g0]
    · exact indicator_of_notMem ht _
  have hPnear : ∀ ζ ∈ tc N, P =ᶠ[𝓝 ζ] fun ζ => g (f.1 ζ) := fun ζ hζ => by
    filter_upwards [isOpen_tc.mem_nhds hζ] with ξ hξ using indicator_of_mem hξ _
  have cP : ContDiff ℝ 2 P := contDiff_iff_contDiffAt.2 fun ζ => by
    by_cases hζ : ζ ∈ tc N
    · exact (g1.comp cf).contDiffAt.congr_of_eventuallyEq (hPnear ζ hζ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hζ (hKt h)] with ξ hξ using hPoff ξ hξ
  have hPc : HasCompactSupport P := HasCompactSupport.intro hKc hPoff
  have hPs : tsupport P ⊆ K := closure_minimal (fun ζ h => by_contra fun hc => h (hPoff ζ hc)) hKc.isClosed
  refine ⟨⟨P, isCore_of_compact cP hPc (hPs.trans hKt)⟩, cP, hPc, hPs.trans fun ζ h => ⟨hKt h, h.1⟩, ?_⟩
  filter_upwards [ae_mem_tile N] with z hz
  have hn := hPnear _ (cz_mem_tc.2 hz)
  refine ⟨fun k => ?_, ?_⟩
  · show ‖comp P k z‖ ≤ _
    rw [comp_congr (cP.of_le (by norm_num)).contDiffOn ((g1.comp cf).of_le (by norm_num)).contDiffOn hn k]
    exact comp_comp_le (g1.of_le (by norm_num)) g3 g0 (IsCore.c1 f.2) k z
  · show ‖P (cz z) - _‖ ≤ _
    rw [hn.eq_of_nhds]
    exact g4 _

/-! ## 6. Moved by a common affine map -/

section move

variable {N : ℕ} {a b : ℝ} (ha : 0 < a)

/-- `[[a, b], [0, 1]]`. -/
def frG (a b : ℝ) (ha : 0 < a) : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by rw [Matrix.det_fin_two_of]; simpa using ha.ne')

theorem frG_det : (frG a b ha).det.val = a := (Matrix.det_fin_two_of a b 0 1).trans (by ring)

theorem coe_frG (z : ℍ) : ((frG a b ha • z : ℍ) : ℂ) = fr a b z := by
  rw [coe_smul_of_det_pos (by rw [frG_det]; exact ha)]
  simp [num, denom, frG, fr]

theorem frG_im (z : ℍ) : (frG a b ha • z).im = a * z.im := by
  rw [← coe_im, coe_frG, fr_im]; rfl

theorem dist_frG (z w : ℍ) : dist (frG a b ha • z) (frG a b ha • w) = dist z w := by
  have e : ∀ z : ℍ, frG a b ha • z = b +ᵥ ((⟨a, ha⟩ : {x : ℝ // 0 < x}) • z) := fun z => UpperHalfPlane.ext (by
    rw [coe_frG, coe_vadd, coe_pos_real_smul, fr, Complex.real_smul, add_comm])
  rw [e, e, (isometry_real_vadd b).dist_eq, (isometry_pos_mul ⟨a, ha⟩).dist_eq]

/-- A configuration moved. -/
def mv (z : Fin N → ℍ) : Fin N → ℍ := fun i => frG a b ha • z i

theorem coupling_mv (z : Fin N → ℍ) : coupling (mv (b := b) ha z) = coupling z := by
  simp only [coupling, gap, mv, dist_frG]

/-- **An integral over the configurations in the table does not change when the function is moved**, as long as it lives in the table before and after. -/
theorem integral_mv {h : (Fin N → ℍ) → ℝ} (h1 : ∀ z, (¬ ∀ i, z i ∈ tile) → h z = 0) (h2 : ∀ z, (¬ ∀ i, z i ∈ tile) → h (mv (b := b) ha z) = 0) :
    ∫ z, h (mv (b := b) ha z) ∂muN N = ∫ z, h z ∂muN N := by
  have e : muN N = (volN N).restrict (allTile N) := by
    rw [allTile_eq_pi, restrict_pi]
  have k1 : ∫ z in allTile N, h z ∂volN N = ∫ z, h z ∂volN N :=
    setIntegral_eq_integral_of_forall_compl_eq_zero h1
  have k2 : ∫ z in allTile N, h (mv (b := b) ha z) ∂volN N =
      ∫ z, h (mv (b := b) ha z) ∂volN N := setIntegral_eq_integral_of_forall_compl_eq_zero h2
  rw [e, k1, k2]
  have hp : MeasurePreserving (mv (N := N) (b := b) ha) (volN N) (volN N) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_smul (frG a b ha) (volume : Measure ℍ)
  exact hp.integral_comp (MeasurableEquiv.piCongrRight fun _ : Fin N => MeasurableEquiv.smul (frG a b ha)).measurableEmbedding h

/-- The affine map at every point. -/
def frN (a b : ℝ) (ζ : Fin N → ℂ) : Fin N → ℂ := fun i => fr a b (ζ i)

theorem cz_mv (z : Fin N → ℍ) : cz (mv (b := b) ha z) = frN a b (cz z) := funext fun i => coe_frG ha (z i)

theorem contDiff_frN {m : WithTop ℕ∞} : ContDiff ℝ m (frN (N := N) a b) := contDiff_pi.2 fun i => (contDiff_fr a b).comp (contDiff_apply ℝ ℂ i)

theorem hasFDerivAt_frN (ζ : Fin N → ℂ) : HasFDerivAt (frN (N := N) a b) (a • ContinuousLinearMap.id ℝ (Fin N → ℂ)) ζ := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_smul a).add_const (fun _ : Fin N => (b : ℂ))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => funext fun i => ?_)
  show (a : ℂ) * w i + b = a • w i + b
  rw [Complex.real_smul]

/-- **The components of the moved function are the components moved**: the hyperbolic gradient is carried by the affine maps. -/
theorem comp_mv {P : (Fin N → ℂ) → ℂ} (cP : ContDiff ℝ 1 P) (k : Comp N) (z : Fin N → ℍ) :
    comp (fun ζ => P (frN a b ζ)) k z = comp P k (mv (b := b) ha z) := by
  have cQ : ContDiffOn ℝ 1 (fun ζ => P (frN a b ζ)) (upN N) := (cP.comp contDiff_frN).contDiffOn
  have key : ∀ (i : Fin N) (v : ℂ), ((z i).im : ℂ) * fderiv ℝ (fun ζ => P (frN a b ζ)) (cz z) (Pi.single i v) =
      (((mv (b := b) ha z) i).im : ℂ) * fderiv ℝ P (cz (mv (b := b) ha z)) (Pi.single i v) := fun i v => by
    have h1 : HasFDerivAt P (fderiv ℝ P (frN a b (cz z))) (frN a b (cz z)) := (cP.differentiable one_ne_zero _).hasFDerivAt
    have h2 : fderiv ℝ (fun ζ => P (frN a b ζ)) (cz z) = _ := (h1.comp (cz z) (hasFDerivAt_frN (cz z))).fderiv
    have h3 : ((mv (b := b) ha z) i).im = a * (z i).im := frG_im ha (z i)
    rw [h2, cz_mv, h3]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
    push_cast
    ring
  rcases k with _ | ⟨i, _ | _⟩
  · show P (frN a b (cz z)) = P (cz (mv ha z))
    rw [cz_mv]
  · show Dy i _ z = Dy i P _
    rw [Dy_eq cQ, Dy_eq cP.contDiffOn, key]
  · show Dx i _ z = Dx i P _
    rw [Dx_eq cQ, Dx_eq cP.contDiffOn, key]

theorem comp_off {P : (Fin N → ℂ) → ℂ} (cP : ContDiff ℝ 1 P) (k : Comp N) {z : Fin N → ℍ} (hz : cz z ∉ tsupport P) : comp P k z = 0 := by
  rcases k with _ | ⟨i, _ | _⟩
  · show P (cz z) = 0
    exact image_eq_zero_of_notMem_tsupport hz
  · show Dy i P z = 0
    rw [Dy_eq cP.contDiffOn, fderiv_zero_of_notMem hz]; simp
  · show Dx i P z = 0
    rw [Dx_eq cP.contDiffOn, fderiv_zero_of_notMem hz]; simp

theorem norm_cv_sq (F : Core N) (k : Comp N) : ‖cv k F‖ ^ 2 = ∫ z, ‖comp F.1 k z‖ ^ 2 ∂muN N := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [cv_ae k F] with z hz
  rw [hz]

theorem int_coupling_core (F : Core N) : ∫ z, coupling z * ‖embN N (toQ F) z‖ ^ 2 ∂muN N = ∫ z, coupling z * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  refine integral_congr_ae ?_
  have h : (embN N (toQ F) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp F.1 none := cv_ae none F
  filter_upwards [h] with z hz
  rw [hz]; rfl

include ha in
/-- **A function with compact support in the table, moved by one affine map at every point to another place of the table, has the same norm and the same energy at every coupling.** -/
theorem moved (P : Core N) (cP : ContDiff ℝ 2 P.1) (hc : HasCompactSupport P.1) (hs : tsupport P.1 ⊆ tc N)
    (hm : ∀ ζ : Fin N → ℂ, frN a b ζ ∈ tsupport P.1 → ζ ∈ tc N) : ∃ Q : Core N, (∀ ζ, Q.1 ζ ≠ 0 → frN a b ζ ∈ tsupport P.1) ∧
      (∀ k, ‖cv k Q‖ ^ 2 = ‖cv k P‖ ^ 2) ∧ ∀ ε, energyN N ε (toQ Q) = energyN N ε (toQ P) := by
  let Q : (Fin N → ℂ) → ℂ := fun ζ => P.1 (frN a b ζ)
  have cQ : ContDiff ℝ 2 Q := cP.comp contDiff_frN
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hne : ∀ ζ, Q ζ ≠ 0 → frN a b ζ ∈ tsupport P.1 := fun ζ h => subset_tsupport _ h
  let inv : (Fin N → ℂ) → Fin N → ℂ := fun ζ i => (ζ i - b) / a
  have hinv : ∀ ζ, inv (frN a b ζ) = ζ := fun ζ => funext fun i => by
    show ((a : ℂ) * ζ i + b - b) / a = ζ i
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha']
  have cinv : Continuous inv := continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _
  have hK : IsCompact (inv '' tsupport P.1) := IsCompact.image hc cinv
  have hoff : ∀ ζ, ζ ∉ inv '' tsupport P.1 → Q ζ = 0 := fun ζ hζ => by
    by_contra h
    exact hζ ⟨_, hne ζ h, hinv ζ⟩
  have hQs : tsupport Q ⊆ tc N := fun ζ hζ => by
    have h1 : IsClosed {ζ | frN a b ζ ∈ tsupport P.1} := (isClosed_tsupport P.1).preimage (contDiff_frN (m := 0)).continuous
    exact hm ζ (closure_minimal (fun ζ h => hne ζ h) h1 hζ)
  have off1 : ∀ (k : Comp N) (z : Fin N → ℍ), (¬ ∀ i, z i ∈ tile) → comp P.1 k z = 0 := fun k z hz =>
    comp_off (cP.of_le (by norm_num)) k fun h => hz (cz_mem_tc.1 (hs h))
  have off2 : ∀ (k : Comp N) (z : Fin N → ℍ), (¬ ∀ i, z i ∈ tile) → comp P.1 k (mv (b := b) ha z) = 0 := fun k z hz =>
    comp_off (cP.of_le (by norm_num)) k fun h => hz (cz_mem_tc.1 (hm _ (by rwa [cz_mv] at h)))
  let Q' : Core N := ⟨Q, isCore_of_compact cQ (HasCompactSupport.intro hK hoff) hQs⟩
  have n1 : ∀ k, ‖cv k Q'‖ ^ 2 = ‖cv k P‖ ^ 2 := fun k => by
    rw [norm_cv_sq, norm_cv_sq, ← integral_mv (b := b) ha (h := fun z => ‖comp P.1 k z‖ ^ 2) (fun z hz => by simp only [off1 k z hz]; norm_num)
      fun z hz => by simp only [off2 k z hz]; norm_num]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ‖comp Q k z‖ ^ 2 = _
    rw [comp_mv ha (cP.of_le (by norm_num)) k z]
  refine ⟨Q', hne, n1, fun ε => ?_⟩
  have n2 : ∫ z, coupling z * ‖embN N (toQ Q') z‖ ^ 2 ∂muN N = ∫ z, coupling z * ‖embN N (toQ P) z‖ ^ 2 ∂muN N := by
    rw [int_coupling_core, int_coupling_core, ← integral_mv (b := b) ha (h := fun z => coupling z * ‖P.1 (cz z)‖ ^ 2)
      (fun z hz => by have := off1 none z hz; simp only [show P.1 (cz z) = 0 from this]; norm_num)
      fun z hz => by have := off2 none z hz; simp only [show P.1 (cz (mv ha z)) = 0 from this]; norm_num]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [coupling_mv]
    rw [cz_mv]
  rw [energyN, energyN, n2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [toQ_apply, toQ_apply, toQ_apply, toQ_apply, n1, n1]

end move

end RH.StiffLattice

#print axioms RH.StiffLattice.cut_all
#print axioms RH.StiffLattice.off_walls
#print axioms RH.StiffLattice.moved
