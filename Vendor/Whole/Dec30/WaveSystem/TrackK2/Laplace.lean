import Vendor.Whole.Dec30.WaveSystem.TrackK2.KernelCT
import Vendor.Whole.Dec21.BilliardBound.Existence

/-!
# Wave system, Track K2, module 2: the even Laplacian

The odd sector's Laplacian of the smoothed function is `Lop f = [op2 (E f)]` (`RH.BilliardBound.Lop`): by `Lh_op`, the
Laplacian `Lh = y²(∂ₓ² + ∂ᵧ²)` of `op Φ₀ F` is the integral of `F` against the point-pair kernel `−b2`. Here is the same
operator on the even extension, with its two laws: it commutes with the even smoothing operator, and it keeps the cusp forms.

**Hits used by name.**
* `BilliardBound/Laplace.lean`: **`Lh`**, **`op2`**, **`Lh_op`**, **`Lh_comm`**, `Lh_continuous`, `op2_congr`,
  `locInt_of_continuous` (all parity-free). Templates mirrored: `op2_odd`, `op2_sq`, `op2_add`, `op2_smul`.
* `BilliardBound/Existence.lean`: templates `Lop`, `Kop_Lop`. `BilliardBound`: `b2`, `b2_cut`, `cut_integrable`, `op_congr`,
  `memLp_of_sq`.
* `TrackC2/EvenExt.lean`: `EE`, `even_EE`, `measurable_EE`, `locInt_EE`, `sq_EE`, `EE_ae`, `EE_add`, `EE_smul`, `psiE`,
  `psiE_smooth`, `psiE_continuous`, **`bound_tileE`**, `KopE`, `KopE_ae`, `EE_KopE`.
* `TrackJ1/CuspInvariant.lean`: **`ct_full_eq`**, `KopC`, `KopC_apply`, `instCompleteCusp`.
* Module 1: **`opk_ct_zero`**, **`opk_even`**, **`mem_cusp_of_rep`**. `ClassicalLimit/PointPair.lean`: `opk`.

## Here

* `op2_eq_opk`: `op2 F = −opk b2 F`; **`op2_even`**: `op2` keeps even functions even.
* `op2E_sq`: `∫_tile |op2 (EE f)|² ≤ C²‖f‖²` (Schur, `bound_tileE`); `op2E_eq`: `op2 (EE f) = Lh (psiE f)`.
* **`LopE : H →L[ℂ] H`**, `LopE f = [op2 (EE f)] = [Lh (psiE f)]`; `LopE_ae`, `EE_LopE`.
* **`KopE_LopE`**: `KopE (LopE f) = LopE (KopE f)`.
* `op2_ct_zero`: for `f ∈ cusp`, `∫₀¹ op2 (EE f) (x + iy) dx = 0` at every height.
* **`LopE_mem_cusp`**: `f ∈ cusp → LopE f ∈ cusp`; `LopC : cusp →L[ℂ] cusp`, `KopC_LopC`.

## What it teaches

The Laplacian of a smoothed wave is again a smoothing, by the kernel `−b2 = Δ hb`. So everything proved for one point-pair
kernel holds for it at once: it is bounded on `L²` after one smoothing, it is even, it keeps the cusp, and it commutes with
`KopE` because the kernel has the same Laplacian in either variable.

## What is not here

`LopE` is the Laplacian of `psiE f`, not of `f`: the Laplacian itself is unbounded, and appears on an eigenvector `x` of `KopE²`
as `μ⁻¹ LopE (KopE x)` (module 5, `Joint.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile upper uu b2 b2_cut Lh op2 Lh_op Lh_comm Lh_continuous op2_congr locInt_of_continuous
  op_congr memLp_of_sq)
open RH.GravityLaw.ClassicalLimit (opk)
open RH.WaveSystem.TrackD1 (cpt)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE measurable_EE locInt_EE psiE psiE_smooth psiE_continuous KopE KopE_ae
  EE_KopE EE_ae)
open scoped ENNReal Topology ComplexConjugate

/-! ## 1. The kernel of the Laplacian on even functions -/

theorem op2_eq_opk (F : ℍ → ℂ) (z : ℍ) : op2 F z = -opk b2 F z := by
  rw [op2, opk, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [mul_neg]

/-- **`op2` keeps even functions even.** -/
theorem op2_even {F : ℍ → ℂ} (hF : EvenF F) : EvenF (op2 F) := fun g z => by
  rw [op2_eq_opk, op2_eq_opk, opk_even hF g z]

theorem op2E_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖op2 (EE f) z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackC2.bound_tileE b2_cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← RH.WaveSystem.TrackC2.sq_EE f]
  refine le_trans (lintegral_mono fun z => ?_) (h (EE f) (measurable_EE f) (even_EE f))
  gcongr
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [enorm_mul, mul_comm, enorm_neg]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

theorem op2E_eq (f : H) : op2 (EE f) = Lh (psiE f) := funext fun z => (Lh_op (locInt_EE f) z).symm

theorem psiE_smooth2 (f : H) : ContDiffOn ℝ 2 (psiE f) upper := by exact_mod_cast psiE_smooth f 2

theorem op2E_continuous (f : H) : Continuous (op2 (EE f)) := by
  rw [op2E_eq]; exact Lh_continuous (psiE_smooth2 f)

theorem memLp_op2E (f : H) : MemLp (op2 (EE f)) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := op2E_sq
  exact memLp_of_sq (op2E_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

theorem op2E_integrable (f : H) (z : ℍ) : Integrable (fun w : ℍ => EE f w * -((b2 (uu z w) : ℝ) : ℂ)) volume := by
  simpa only [mul_neg, Pi.neg_def] using (RH.BilliardBound.cut_integrable b2_cut (locInt_EE f) z).neg

theorem op2E_add (f g : H) (z : ℍ) : op2 (EE (f + g)) z = op2 (EE f) z + op2 (EE g) z := by
  rw [op2_congr (RH.WaveSystem.TrackC2.EE_add f g), op2, op2, op2,
    ← integral_add (op2E_integrable f z) (op2E_integrable g z)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  ring

theorem op2E_smul (c : ℂ) (f : H) (z : ℍ) : op2 (EE (c • f)) z = c * op2 (EE f) z := by
  rw [op2_congr (RH.WaveSystem.TrackC2.EE_smul c f), op2, op2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  ring

/-! ## 2. The operator -/

/-- **The even Laplacian of the smoothed function**, `LopE f = [Lh (psiE f)]`, a bounded operator. -/
noncomputable def LopE : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_op2E f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2E_add f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2E_smul c f z) } (by
    obtain ⟨C, hC, h⟩ := op2E_sq
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_op2E f).toLp _‖ ≤ _
    have h1 : ‖(memLp_op2E f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [RH.BilliardBound.eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

theorem LopE_ae (f : H) : (LopE f : ℍ → ℂ) =ᵐ[volume.restrict tile] op2 (EE f) := (memLp_op2E f).coeFn_toLp

theorem EE_LopE (f : H) : EE (LopE f) =ᵐ[volume] op2 (EE f) := EE_ae (op2_even (even_EE f)) (LopE_ae f)

/-- **The even Laplacian commutes with the even smoothing operator.** -/
theorem KopE_LopE (f : H) : KopE (LopE f) = LopE (KopE f) := by
  refine Lp.ext ?_
  have h2 : ∀ z : ℍ, psiE (LopE f) z = op2 (EE (KopE f)) z := by
    intro z
    rw [psiE, op_congr (EE_LopE f), op2E_eq, ← Lh_comm (psiE_smooth2 f), op2_congr (EE_KopE f),
      Lh_op (locInt_of_continuous (psiE_continuous f))]
  filter_upwards [KopE_ae (LopE f), LopE_ae (KopE f)] with z h3 h4
  rw [h3, h4, h2]

/-! ## 3. The even Laplacian keeps the cusp forms -/

/-- For `f ∈ cusp`, `op2 (EE f)` has no constant term at any height. -/
theorem op2_ct_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, op2 (EE f) (cpt x y) = 0 := by
  simp_rw [op2_eq_opk]
  rw [intervalIntegral.integral_neg, opk_ct_zero b2_cut hf hy, neg_zero]

/-- **The even Laplacian maps cusp forms to cusp forms.** -/
theorem LopE_mem_cusp {f : H} (hf : f ∈ RH.WaveSystem.cusp) : LopE f ∈ RH.WaveSystem.cusp := by
  refine mem_cusp_of_rep (op2E_continuous f).measurable (op2_even (even_EE f)) (EE_LopE f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h := RH.WaveSystem.TrackJ1.ct_full_eq (op2_even (even_EE f)) (v := y) hy
  rw [op2_ct_zero hf hy] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- **`LopE` on the cuspidal subspace.** -/
def LopC : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp :=
  (LopE.comp RH.WaveSystem.cusp.subtypeL).codRestrict RH.WaveSystem.cusp fun v => LopE_mem_cusp v.2

theorem LopC_apply (v : RH.WaveSystem.cusp) : (LopC v : H) = LopE v := rfl

theorem KopC_LopC (v : RH.WaveSystem.cusp) :
    RH.WaveSystem.TrackJ1.KopC (LopC v) = LopC (RH.WaveSystem.TrackJ1.KopC v) :=
  Subtype.ext (KopE_LopE v)

end RH.WaveSystem.TrackK2
