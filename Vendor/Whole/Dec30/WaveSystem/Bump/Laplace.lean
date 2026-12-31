import Vendor.Whole.Dec30.WaveSystem.Bump.Cusp

/-!
# Bumps, module 5: the even Laplacian and the Hecke operators, for any bump

Track K2 (`Laplace.lean`, `HeckeE.lean`, `HeckeCusp.lean`) for `hb`, copied for any bump. The Laplacian of `op (PhiB b) F` is
the operator of the point-pair profile `D (prof b) = (u² + 4u) b″ + (2u + 4) b′` (`WaveBasis.Lh_op`, by name), so
`LopB b f = [Lh (psiB b f)]` is a bounded operator; it commutes with `KopB b` because the kernel has the same Laplacian in either
variable (`WaveBasis.Lh_comm`), and it keeps the cusp forms because any `Cut` kernel does (`opk_ct_zero`). The even Hecke
operators `HopE p` are kernel-free (K2's, used by name); a point-pair kernel commutes with `T_p` (`kernel_hecke`), and `T_p` of
a smoothed cusp form is a cusp form (`ct_heckeOp`).

| tree | names | what it is |
|---|---|---|
| `WaveBasis/Kernel.lean`, `Operator.lean` | `Phi`, `D`, `good_Phi`, `enorm_op_le`, `Lh_op`, `Lh_comm` | the Laplacian of a point-pair kernel of any profile |
| `TrackK2/KernelCT.lean` | `opk_even`, `opk_ct_zero`, `mem_cusp_of_rep` | evenness and the constant term through any `Cut` kernel |
| `TrackK2/HeckeE.lean` | `HopE`, `HopE_ae`, `EE_HopE`, `per_of_even`; templates `KopE_HopE`, `LopE_HopE` | the even Hecke operators (kernel-free) |
| `TrackK2/HeckeCusp.lean` | `ct_heckeOp`, `pos_p`; templates `HopE_KopE_mem_cusp`, `HopE_mem_cusp_of_eigen` | the constant term of `T_p F` |
| `TrackK2/Laplace.lean` | templates `op2_even`, `op2E_sq`, `LopE`, `KopE_LopE`, `LopE_mem_cusp` | the even Laplacian of `hb` |
| `BilliardBound/` | `Lh`, `Lh_continuous`, `kernel_hecke`, `cut_integrable`, `heckeOp`, `heckeOp_ae`, `continuous_heckeOp`, `continuous_line`, `Per`, `op_congr`, `memLp_of_sq`, `eLpNorm_sq` | the Laplacian, the Hecke operator on functions |
| `ColeyProblems/RamanujanBianchi.lean` | `heckeOp_even` | `T_p` keeps `W`-invariant functions invariant |
| modules 1, 2 | `prof`, `psiB`, `KopB`, `KopB_ae`, `EE_KopB`, `psiB_ct_line`, `KopB_mem_cusp` | the operator of a bump on the cusp forms |

## Here

* `op2B b F = op (Phi (D (prof b))) F`, `op2B_eq_opk`, `Lh_opB`, `op2B_even`, `op2BE_sq`, `op2BE_eq` (`op2B b (EE f) = Lh (psiB b f)`).
* **`LopB b : H →L[ℂ] H`**, `LopB_ae`, `EE_LopB`, **`KopB_LopB`**, `op2B_ct_zero`, **`LopB_mem_cusp`**.
* `opB_hecke`, `op2B_hecke`, **`KopB_HopE`**, **`LopB_HopE`**.
* **`HopE_KopB_mem_cusp`**, `HopE_mem_cusp_of_eigenB`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set Filter Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile upper uu Lh Lh_continuous op op_congr memLp_of_sq coe_mem_upper heckeOp heckeOp_ae
  Per continuous_heckeOp continuous_line kernel_hecke cut_integrable LocInt)
open RH.GravityLaw.ClassicalLimit (opk)
open RH.GravityLaw.WaveBasis (Phi D good_Phi)
open RH.WaveSystem.TrackD1 (cpt coe_cpt)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE measurable_EE locInt_EE EE_ae)
open RH.WaveSystem.TrackK2 (HopE HopE_ae EE_HopE per_of_even ct_heckeOp pos_p)
open scoped ENNReal Topology ComplexConjugate MatrixGroups

variable {b : ℝ → ℝ} [hB : Bump b]

/-! ## 1. The kernel of the Laplacian -/

variable (b) in
/-- The operator of the Laplacian's point-pair profile `D (prof b)`: `Lh (op (PhiB b) F) = op2B b F` (`Lh_opB`). -/
def op2B (F : ℍ → ℂ) (z : ℍ) : ℂ := op (Phi (D (prof b))) F z

theorem op2B_eq_opk (F : ℍ → ℂ) (z : ℍ) : op2B b F z = opk (D (prof b)).f F z := by
  simp only [op2B, op, opk, Phi, smul_eq_mul]

theorem op2B_congr {F G : ℍ → ℂ} (h : F =ᵐ[volume] G) (z : ℍ) : op2B b F z = op2B b G z := op_congr h z

/-- **The Laplacian of a smoothed function is a smoothing by the profile `D (prof b)`.** -/
theorem Lh_opB {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) : Lh (op (PhiB b) F) z = op2B b F z :=
  RH.GravityLaw.WaveBasis.Lh_op (prof b) hF z

/-- **`op2B b` keeps even functions even.** -/
theorem op2B_even {F : ℍ → ℂ} (hF : EvenF F) : EvenF (op2B b F) := fun g z => by
  rw [op2B_eq_opk, op2B_eq_opk, RH.WaveSystem.TrackK2.opk_even hF g z]

theorem op2BE_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖op2B b (EE f) z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := RH.WaveSystem.TrackC2.bound_tileE (D (prof b)).cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← RH.WaveSystem.TrackC2.sq_EE f]
  refine le_trans (lintegral_mono fun z => ?_) (h (EE f) (measurable_EE f) (even_EE f))
  gcongr
  exact RH.GravityLaw.WaveBasis.enorm_op_le (D (prof b)) _ _

theorem op2BE_eq (f : H) : op2B b (EE f) = Lh (psiB b f) :=
  funext fun z => (Lh_opB (b := b) (locInt_EE f) z).symm

theorem psiB_smooth2 (f : H) : ContDiffOn ℝ 2 (psiB b f) upper := by exact_mod_cast psiB_smooth f 2

theorem op2BE_continuous (f : H) : Continuous (op2B b (EE f)) := by
  rw [op2BE_eq]; exact Lh_continuous (psiB_smooth2 f)

theorem memLp_op2BE (f : H) : MemLp (op2B b (EE f)) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := op2BE_sq (b := b)
  exact memLp_of_sq (op2BE_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

theorem op2BE_add (f g : H) (z : ℍ) : op2B b (EE (f + g)) z = op2B b (EE f) z + op2B b (EE g) z := by
  have hz := coe_mem_upper z
  rw [op2B, op_congr (RH.WaveSystem.TrackC2.EE_add f g), op, op2B, op2B, op, op,
    ← integral_add ((good_Phi (D (prof b))).integrable (locInt_EE f) hz)
      ((good_Phi (D (prof b))).integrable (locInt_EE g) hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_smul]

theorem op2BE_smul (c : ℂ) (f : H) (z : ℍ) : op2B b (EE (c • f)) z = c * op2B b (EE f) z := by
  rw [op2B, op_congr (RH.WaveSystem.TrackC2.EE_smul c f), op, op2B, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  ring

/-! ## 2. The operator -/

variable (b) in
/-- **The even Laplacian of the smoothed function of a bump**, `LopB b f = [Lh (psiB b f)]`, a bounded operator. -/
def LopB : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_op2BE (b := b) f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2BE_add (b := b) f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => op2BE_smul (b := b) c f z) } (by
    obtain ⟨C, hC, h⟩ := op2BE_sq (b := b)
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_op2BE (b := b) f).toLp _‖ ≤ _
    have h1 : ‖(memLp_op2BE (b := b) f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [RH.BilliardBound.eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

theorem LopB_ae (f : H) : (LopB b f : ℍ → ℂ) =ᵐ[volume.restrict tile] op2B b (EE f) := (memLp_op2BE f).coeFn_toLp

theorem EE_LopB (f : H) : EE (LopB b f) =ᵐ[volume] op2B b (EE f) := EE_ae (op2B_even (even_EE f)) (LopB_ae f)

/-- **The even Laplacian commutes with the smoothing operator of the bump.** -/
theorem KopB_LopB (f : H) : KopB b (LopB b f) = LopB b (KopB b f) := by
  refine Lp.ext ?_
  have h2 : ∀ z : ℍ, psiB b (LopB b f) z = op2B b (EE (KopB b f)) z := by
    intro z
    have e1 : psiB b (LopB b f) z = op (Phi (prof b)) (Lh (psiB b f)) z := by
      show op (Phi (prof b)) (EE (LopB b f)) z = _
      rw [op_congr (EE_LopB f), op2BE_eq]
    rw [e1, ← RH.GravityLaw.WaveBasis.Lh_comm (prof b) (psiB_smooth2 f) z]
    exact (op2B_congr (EE_KopB f) z).symm
  filter_upwards [KopB_ae (b := b) (LopB b f), LopB_ae (b := b) (KopB b f)] with z h3 h4
  rw [h3, h4, h2]

/-! ## 3. The even Laplacian keeps the cusp forms -/

/-- For `f ∈ cusp`, `op2B b (EE f)` has no constant term at any height. -/
theorem op2B_ct_zero {f : H} (hf : f ∈ RH.WaveSystem.cusp) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, op2B b (EE f) (cpt x y) = 0 := by
  simp_rw [op2B_eq_opk]
  exact RH.WaveSystem.TrackK2.opk_ct_zero (D (prof b)).cut hf hy

/-- **The even Laplacian of any bump maps cusp forms to cusp forms.** -/
theorem LopB_mem_cusp {f : H} (hf : f ∈ RH.WaveSystem.cusp) : LopB b f ∈ RH.WaveSystem.cusp := by
  refine RH.WaveSystem.TrackK2.mem_cusp_of_rep (op2BE_continuous (b := b) f).measurable
    (op2B_even (b := b) (even_EE f)) (EE_LopB f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h := RH.WaveSystem.TrackJ1.ct_full_eq (op2B_even (b := b) (even_EE f)) (v := y) hy
  rw [op2B_ct_zero hf hy] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-! ## 4. The Hecke operators -/

variable (p : ℕ) [Fact p.Prime]

theorem opB_hecke {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) :
    op (PhiB b) (heckeOp p F) z = heckeOp p (fun w : ℍ => op (PhiB b) F w) z := by
  have h := kernel_hecke p (k := fun u => ((b u : ℝ) : ℂ)) (fun G hG z => cut_integrable hB.cut hG z) hF z
  simpa only [op, PhiB, smul_eq_mul] using h

theorem op2B_hecke {F : ℍ → ℂ} (hF : LocInt F) (z : ℍ) : op2B b (heckeOp p F) z = heckeOp p (op2B b F) z := by
  have h := kernel_hecke p (k := fun u => (((D (prof b)).f u : ℝ) : ℂ))
    (fun G hG z => cut_integrable (D (prof b)).cut hG z) hF z
  have e : op2B b F = fun z' : ℍ => ∫ w : ℍ, F w * (((D (prof b)).f (uu z' w) : ℝ) : ℂ) :=
    funext fun z' => op2B_eq_opk F z'
  rw [e, op2B_eq_opk]
  exact h

/-- **`T_p` commutes with the smoothing operator of any bump.** -/
theorem KopB_HopE (f : H) : KopB b (HopE p f) = HopE p (KopB b f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, psiB b (HopE p f) z = heckeOp p (fun w : ℍ => psiB b f w) z := by
    intro z
    rw [psiB, op_congr (EE_HopE p f), opB_hecke p (locInt_EE f)]
    rfl
  filter_upwards [KopB_ae (b := b) (HopE p f), HopE_ae p (KopB b f),
    ae_restrict_of_ae (heckeOp_ae p (EE_KopB (b := b) f))] with
    z h2 h3 h4
  rw [h2, h3, h4, h1]

/-- **`T_p` commutes with the even Laplacian of any bump.** -/
theorem LopB_HopE (f : H) : LopB b (HopE p f) = HopE p (LopB b f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, op2B b (EE (HopE p f)) z = heckeOp p (op2B b (EE f)) z := by
    intro z
    rw [op2B_congr (EE_HopE p f), op2B_hecke p (locInt_EE f)]
  filter_upwards [LopB_ae (b := b) (HopE p f), HopE_ae p (LopB b f),
    ae_restrict_of_ae (heckeOp_ae p (EE_LopB (b := b) f))] with
    z h2 h3 h4
  rw [h2, h3, h4, h1]

/-! ## 5. `T_p` on the smoothed cusp forms -/

omit hB in
theorem slice_psiB (f : H) {v : ℝ} (hv : 0 < v) :
    (fun x : ℝ => psiB b f (cpt x v)) = fun x : ℝ => psiB b f ((x : ℂ) + (v : ℂ) * Complex.I) :=
  funext fun x => by rw [coe_cpt hv]

theorem intervalIntegrable_psiB (f : H) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ => psiB b f (cpt x v)) volume 0 1 := by
  rw [slice_psiB f hv]
  exact (continuous_line (psiB_smooth f 0).continuousOn hv).intervalIntegrable _ _

/-- **`T_p` of a smoothed cusp form is a cusp form**, for any bump. -/
theorem HopE_KopB_mem_cusp {w : H} (hw : w ∈ RH.WaveSystem.cusp) : HopE p (KopB b w) ∈ RH.WaveSystem.cusp := by
  set G : ℍ → ℂ := heckeOp p fun z : ℍ => psiB b w z with hG
  have hGe : EvenF G := RH.ColeyProblems.heckeOp_even p (G := fun z : ℍ => psiB b w z) (psiB_even w)
  have hrep : EE (HopE p (KopB b w)) =ᵐ[volume] G := (EE_HopE p (KopB b w)).trans (heckeOp_ae p (EE_KopB w))
  refine RH.WaveSystem.TrackK2.mem_cusp_of_rep (continuous_heckeOp p (psiB_continuous w)).measurable hGe hrep ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := hy
  have hper : Per fun z : ℍ => psiB b w z := per_of_even (psiB_even w)
  have h := RH.WaveSystem.TrackJ1.ct_full_eq hGe (v := y) hy0
  rw [hG, ct_heckeOp p hper hy0 (intervalIntegrable_psiB w (mul_pos (pos_p p) hy0))
    (intervalIntegrable_psiB w (div_pos hy0 (pos_p p))), psiB_ct_line hw (mul_pos (pos_p p) hy0),
    psiB_ct_line hw (div_pos hy0 (pos_p p)), mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

/-- On an eigenspace of `KopB b²` with a nonzero eigenvalue inside `cusp`, `T_p` stays in `cusp`. -/
theorem HopE_mem_cusp_of_eigenB {μ : ℂ} (hμ : μ ≠ 0) {v : H} (hv : v ∈ RH.WaveSystem.cusp)
    (he : KopB b (KopB b v) = μ • v) : HopE p v ∈ RH.WaveSystem.cusp := by
  have hv' : v = μ⁻¹ • KopB b (KopB b v) := by rw [he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hv', map_smul]
  exact RH.WaveSystem.cusp.smul_mem _ (HopE_KopB_mem_cusp p (KopB_mem_cusp hv))

end RH.WaveSystem.Bump
