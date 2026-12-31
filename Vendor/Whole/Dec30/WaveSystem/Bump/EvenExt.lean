import Vendor.Whole.Dec30.WaveSystem.TrackK2.Exists
import Vendor.Whole.Dec30.WaveSystem.Bump.Base

/-!
# Bumps, module 1: the even smoothing operator of any bump

`TrackC2/EvenExt.lean` built the even smoothing operator `KopE f = [op Φ₀ (EE f)]` on the one bump `hb`. Here it is built on
any bump `b` (`Bump b`: smooth, zero for `u ≥ 1/100`): `psiB b f = op (PhiB b) (EE f)` and `KopB b : H →L[ℂ] H`. The proofs are
C2's, word for word, with `hb` replaced by `b`: they used of `hb` only that it is smooth and cut off. Where C2 used the
derivatives of `Φ₀` (`px_Phi0_le`, `py_Phi0_le`), the tree already has them for every smooth cut-off profile, in
`WaveBasis/Kernel.lean`; a bump is such a profile (`prof b`), with the same kernel (`PhiB b = Phi (prof b)`, by `rfl`).

| tree | names | what it is |
|---|---|---|
| `Bump/Base.lean` | `Bump`, `PhiB`, `PhiB_symm`, `good_PhiB`, `bump_hb`, `PhiB_hb` | a bump and its kernel |
| `TrackC2/EvenExt.lean` | `EvenF`, `EE`, `even_EE`, `measurable_EE`, `locInt_EE`, `sq_EE`, `EE_ae`, `EE_add`, `EE_smul`, `bound_tileE`, `coe_ae_EE`, `psiE`, `KopE`, `KopE_ae` | the even extension (kernel-free), Schur for any `Cut` kernel; the template of every proof here |
| `WaveBasis/Kernel.lean` | `Prof`, `Phi`, `D`, `b1`, `b1_cut`, `good_Phi`, `px_Phi_le`, `py_Phi_le` | the kernel calculus of any smooth cut-off profile |
| `BilliardBound/` | `H`, `tile`, `W`, `uu`, `uu_smul`, `op`, `op_congr`, `op_contDiffOn`, `px_op`, `py_op`, `coe_mem_upper`, `measurable_B`, `mul_le_sq_add`, `fold_integral`, `memLp_of_sq`, `eLpNorm_sq`, `inner_eq`, `coe_eq`, `lintegral_tile_grad`, `continuousOn_px`, `continuousOn_py`, `table`, `px`, `py`, `continuous_uu` | the table, the smoothing integral and its bounds |

## Here

* `prof b`, `PhiB_eq`: a bump as a profile of `WaveBasis`.
* `psiB b f = op (PhiB b) (EE f)`, `psiB_smooth`, `psiB_add`, `psiB_smul`, `opB_even`, `psiB_even`, `psiB_continuous`.
* `psiB_sq`, `memLp_psiB`, **`KopB b : H →L[ℂ] H`**, **`KopB_ae`**, `EE_KopB`.
* `pair_symmB`, **`KopB_symm`**: the operator is symmetric.
* `grad_leB`, **`gradB_sq`**: the energy of `psiB b f` is at most a constant times `‖f‖²`.
* `psiB_hb`, **`KopB_hb`**: on the tree's bump, `psiB hb = psiE` and `KopB hb = KopE`.

## What it teaches

Nothing in the even sector's smoothing operator sees which bump it is built on: symmetry comes from `PhiB b (z, w) = PhiB b (w, z)`
and the folding, the bound from the kernel's mass, the energy from the profile `b1` of its gradient. So every later step of the
chain (cusp forms, compactness, the Laplacian, the Hecke operators, the even wave) holds for every bump at once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set UpperHalfPlane Topology Filter
open RH.BilliardBound (H tile W uu uu_smul Cut op op_congr LocInt upper coe_mem_upper op_contDiffOn measurable_B
  mul_le_sq_add fold_integral memLp_of_sq eLpNorm_sq inner_eq coe_eq lintegral_tile_grad continuousOn_px continuousOn_py
  px_op py_op px py table continuous_uu hb)
open RH.GravityLaw.WaveBasis (Prof Phi D b1 b1_cut good_Phi px_Phi_le py_Phi_le)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE measurable_EE locInt_EE sq_EE EE_ae EE_add EE_smul bound_tileE coe_ae_EE)

open scoped ENNReal ComplexConjugate

variable {b : ℝ → ℝ}

/-! ## 1. The smoothed even extension -/

/-- **The even extension of `f`, smoothed by the kernel of the bump `b`.** -/
def psiB (b : ℝ → ℝ) (f : H) : ℂ → ℂ := op (PhiB b) (EE f)

theorem PhiB_inv (g : W) (z w : ℍ) : PhiB b ((g • z : ℍ), (g • w : ℍ)) = PhiB b (z, w) := by
  simp only [PhiB, uu_smul]

/-- **An even function stays even** under the smoothing operator of any kernel `PhiB b`. -/
theorem opB_even {F : ℍ → ℂ} (hF : EvenF F) : EvenF fun z : ℍ => op (PhiB b) F z := by
  intro g z
  simp only [op]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w • PhiB b ((g • z : ℍ), w)) (g := g)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, PhiB_inv]

theorem psiB_even (f : H) : EvenF fun z : ℍ => psiB b f z := opB_even (even_EE f)

theorem psiB_smul (c : ℂ) (f : H) (z : ℂ) : psiB b (c • f) z = c * psiB b f z := by
  rw [psiB, op_congr (EE_smul c f), op, psiB, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  ring

theorem enorm_opB_le (F : ℍ → ℂ) (z : ℂ) :
    ‖op (PhiB b) F z‖ₑ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖F w‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
  rw [enorm_smul, mul_comm]
  congr 1
  rw [PhiB, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

/-- On the tree's bump the smoothed extension is C2's `psiE`. -/
theorem psiB_hb : psiB hb = RH.WaveSystem.TrackC2.psiE := rfl

variable [hB : Bump b]

variable (b) in
/-- A bump as a profile of the tree's `WaveBasis` kernel calculus. -/
def prof : Prof := ⟨b, hB.smooth, hB.cut⟩

theorem PhiB_eq : PhiB b = Phi (prof b) := rfl

theorem psiB_smooth (f : H) (n : ℕ) : ContDiffOn ℝ n (psiB b f) upper := op_contDiffOn (locInt_EE f) n (good_PhiB b)

theorem psiB_add (f g : H) (z : ℍ) : psiB b (f + g) z = psiB b f z + psiB b g z := by
  have hz := coe_mem_upper z
  rw [psiB, op_congr (EE_add f g), op, psiB, psiB, op, op,
    ← integral_add ((good_PhiB b).integrable (locInt_EE f) hz) ((good_PhiB b).integrable (locInt_EE g) hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_smul]

theorem psiB_continuous (f : H) : Continuous fun z : ℍ => psiB b f z := by
  rw [← continuousOn_univ]
  exact (psiB_smooth f 0).continuousOn.comp continuous_coe.continuousOn fun z _ => coe_mem_upper z

/-! ## 2. The operator -/

theorem psiB_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖psiB b f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tileE hB.cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← sq_EE f]
  refine le_trans (lintegral_mono fun z => ?_) (h (EE f) (measurable_EE f) (even_EE f))
  gcongr
  exact enorm_opB_le _ _

theorem memLp_psiB (f : H) : MemLp (fun z : ℍ => psiB b f z) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := psiB_sq (b := b)
  exact memLp_of_sq (psiB_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

variable (b) in
/-- **The smoothing operator of the bump `b` on the even sector of `H`**, `KopB b f = [psiB b f]`. -/
def KopB : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_psiB (b := b) f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psiB_add (b := b) f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psiB_smul (b := b) c f z) } (by
    obtain ⟨C, hC, h⟩ := psiB_sq (b := b)
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_psiB (b := b) f).toLp _‖ ≤ _
    have h1 : ‖(memLp_psiB (b := b) f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

/-- **`KopB b f` is `psiB b f` on the tile.** -/
theorem KopB_ae (f : H) : (KopB b f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psiB b f z :=
  (memLp_psiB f).coeFn_toLp

theorem EE_KopB (f : H) : EE (KopB b f) =ᵐ[volume] fun z => psiB b f z := EE_ae (psiB_even f) (KopB_ae f)

/-! ## 3. Symmetry -/

/-- The pairing of `psiB b f` with `g` as a double integral, which folding makes symmetric. -/
theorem pair_symmB (f g : H) :
    ∫ z in tile, EE g z * conj (psiB b f z) = ∫ z in tile, psiB b g z * conj (EE f z) := by
  let Φ : ℍ × ℍ → ℂ := fun p => EE g p.1 * (conj (EE f p.2) * PhiB b (p.1, p.2))
  have hP : Measurable fun p : ℍ × ℍ => PhiB b (p.1, p.2) :=
    (Complex.continuous_ofReal.comp (hB.cut.1.comp continuous_uu)).measurable
  have hm : Measurable Φ := ((measurable_EE g).comp measurable_fst).mul
    ((Complex.continuous_conj.measurable.comp ((measurable_EE f).comp measurable_snd)).mul hP)
  have hconj : ∀ z w : ℂ, conj (PhiB b (z, w)) = PhiB b (z, w) := fun z w => Complex.conj_ofReal _
  have hi : ∀ (a : W) p, Φ (a • p) = Φ p := by
    intro a p
    show EE g (a • p.1) * (conj (EE f (a • p.2)) * PhiB b ((a • p.1 : ℍ), (a • p.2 : ℍ))) = _
    rw [even_EE g, even_EE f, PhiB_inv]
  have hint : IntegrableOn Φ (tile ×ˢ (univ : Set ℍ)) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.enorm.aemeasurable]
    obtain ⟨C, hC, h⟩ := bound_tileE hB.cut
    have h1 := h (EE f) (measurable_EE f) (even_EE f)
    rw [sq_EE] at h1
    calc ∫⁻ z in tile, ∫⁻ w, ‖Φ (z, w)‖ₑ
        = ∫⁻ z in tile, ‖EE g z‖ₑ * ∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖EE f w‖ₑ := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun w => ?_
            simp only [Φ, enorm_mul]
            congr 1
            rw [mul_comm]
            congr 1
            · rw [PhiB, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            · rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
          · exact ((measurable_B hB.cut).comp measurable_prodMk_left).mul (measurable_EE f).enorm
      _ ≤ ∫⁻ z in tile, (‖EE g z‖ₑ ^ 2 + (∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖EE f w‖ₑ) ^ 2) :=
          lintegral_mono fun z => mul_le_sq_add _ _
      _ = ‖g‖ₑ ^ 2 + ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖EE f w‖ₑ) ^ 2 := by
          rw [lintegral_add_left ((measurable_EE g).enorm.pow_const 2), sq_EE]
      _ ≤ ‖g‖ₑ ^ 2 + C ^ 2 * ‖f‖ₑ ^ 2 := by gcongr
      _ < ⊤ := by finiteness
  have h := fold_integral hi hint
  have e1 : ∀ z : ℍ, ∫ w, Φ (z, w) = EE g z * conj (psiB b f z) := by
    intro z
    rw [psiB, op, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, map_mul, hconj]
  have e2 : ∀ z : ℍ, ∫ w, Φ (w, z) = psiB b g z * conj (EE f z) := by
    intro z
    rw [psiB, op, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, PhiB_symm b (w : ℂ) z]
    ring
  simpa only [e1, e2] using h

/-- **The smoothing operator of any bump is symmetric.** -/
theorem KopB_symm (f g : H) : inner ℂ (KopB b f) g = inner ℂ f (KopB b g) := by
  rw [inner_eq _ _ (KopB_ae f) (coe_ae_EE g), inner_eq _ _ (coe_ae_EE f) (KopB_ae g)]
  exact pair_symmB f g

/-! ## 4. The energy of `psiB b f` -/

theorem grad_leB {d : (ℂ → ℂ) → ℝ × ℝ → ℂ}
    (hop : ∀ F : ℍ → ℂ, LocInt F → ∀ p : ℝ × ℝ, 0 < p.2 →
      d (op (PhiB b) F) p = ∫ w : ℍ, F w * d (fun z => PhiB b (z, w)) p)
    (hle : ∀ (w : ℍ) (p : ℝ × ℝ), 0 < p.2 →
      p.2 * ‖d (fun z => PhiB b (z, w)) p‖ ≤ b1 (prof b) (uu (p.1 + p.2 * Complex.I) w))
    (f : H) (z : ℍ) : ENNReal.ofReal z.im * ‖d (psiB b f) (z.re, z.im)‖ₑ ≤
      ∫⁻ w : ℍ, ENNReal.ofReal |b1 (prof b) (uu z w)| * ‖EE f w‖ₑ := by
  rw [psiB, hop _ (locInt_EE f) (z.re, z.im) z.im_pos]
  calc ENNReal.ofReal z.im * ‖∫ w : ℍ, EE f w * d (fun z => PhiB b (z, w)) (z.re, z.im)‖ₑ
      ≤ ENNReal.ofReal z.im * ∫⁻ w : ℍ, ‖EE f w * d (fun z => PhiB b (z, w)) (z.re, z.im)‖ₑ := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w : ℍ, ENNReal.ofReal z.im * ‖EE f w * d (fun z => PhiB b (z, w)) (z.re, z.im)‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |b1 (prof b) (uu z w)| * ‖EE f w‖ₑ := by
        refine lintegral_mono fun w => ?_
        have h := hle w (z.re, z.im) z.im_pos
        rw [coe_eq] at h
        rw [enorm_mul, mul_comm (‖EE f w‖ₑ), ← mul_assoc]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_mul z.im_pos.le]
        exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))

/-- **The energy of `psiB b f` is at most a constant times `‖f‖²`.** -/
theorem gradB_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H,
    ∫⁻ p in table, ENNReal.ofReal (‖px (psiB b f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 ∧
    ∫⁻ p in table, ENNReal.ofReal (‖py (psiB b f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tileE (b1_cut (prof b))
  refine ⟨C, hC, fun f => ?_⟩
  have hs : ContDiffOn ℝ 1 (psiB b f) upper := by exact_mod_cast psiB_smooth f 1
  have hf := h (EE f) (measurable_EE f) (even_EE f)
  rw [sq_EE] at hf
  constructor
  · rw [lintegral_tile_grad (continuousOn_px hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_leB (d := px) (fun F hF p hp => px_op (good_PhiB b) hF hp)
      (fun w p hp => px_Phi_le (prof b) w hp) f z
  · rw [lintegral_tile_grad (continuousOn_py hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_leB (d := py) (fun F hF p hp => py_op (good_PhiB b) hF hp)
      (fun w p hp => py_Phi_le (prof b) w hp) f z

/-! ## 5. The tree's bump -/

/-- **On the tree's bump the operator is C2's `KopE`.** -/
theorem KopB_hb : KopB hb = RH.WaveSystem.TrackC2.KopE := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [KopB_ae (b := hb) f, RH.WaveSystem.TrackC2.KopE_ae f] with z h1 h2
  rw [h1, h2, psiB_hb]

end RH.WaveSystem.Bump
