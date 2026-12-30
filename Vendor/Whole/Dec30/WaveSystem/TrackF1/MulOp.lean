import Vendor.Whole.Dec30.WaveSystem.TrackF1.Shift

/-!
# Layer L3, Track F1, module 2: multiplication operators on `L²(μ)`

**Tree hits used by name.**
* `Vendor/Whole/Dec24/TransferCluster/SlicePair.lean`: `memLp_mul`, `mulOp`, `mulOp_ae`, `norm_mulOp_le` (multiplication by a
  continuous real function on a real `L²(μ)`, built by `LinearMap.mkContinuous`): the construction followed here, now for a
  complex bounded measurable symbol on a complex `L²(μ)`.
* `Vendor/Whole/Dec24/GravityLaw/Evolution/Diagonal.lean`: `mulL2`, `diag`, `norm_diag_le`, `flow` (the unitary built from a
  multiplier of modulus one and its inverse): the shape of `mulIso`.
* Mathlib: `MemLp.of_le_mul`, `MemLp.toLp`, `MemLp.coeFn_toLp`, `Lp.norm_le_mul_norm_of_ae_le_mul`, `LinearMap.mkContinuous`,
  `ContinuousLinearMap.opNorm_le_bound`, `Complex.conj_mul'`, `Complex.mul_conj'`.

**Here** (for any measure `μ` on `ℝ`; used with `μ = dt` on `(0, ∞)`, i.e. on `L2p`).
* **`mulL m hm hb : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`**, multiplication by a bounded a.e.-strongly-measurable `m`, with
  **`mulL_ae`** (`mulL m f = m · f` a.e.) and **`norm_mulL_le`**: `‖mulL m‖ ≤ C` whenever `|m| ≤ C`.
* `mulL_comp` (`mulL m ∘ mulL m' = mulL (m m')`), `mulL_add`, `mulL_smul`, `mulL_neg`, `mulL_congr` (a.e.-equal symbols give
  the same operator), `mulL_one`.
* **`mulIso m hm h1 : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ`** for `|m| = 1`, with inverse multiplication by `conj m`.

**What is not here.** The symbols of the wave groups (module 4: `e^{iτt}`, `cos τt`, `sin(τt)/t`); continuity and derivatives
in the parameter (module 3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackF1

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate

variable {μ : Measure ℝ}

/-! ## 1. Bounded multipliers -/

theorem memLp_mul {m : ℝ → ℂ} {C : ℝ} (hm : AEStronglyMeasurable m μ) (hC : ∀ t, ‖m t‖ ≤ C)
    (f : Lp ℂ 2 μ) : MemLp (fun t => m t * f t) 2 μ :=
  (Lp.memLp f).of_le_mul (c := C) (hm.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

/-- Multiplication by a bounded measurable symbol, as a linear map. -/
def mulLin (m : ℝ → ℂ) (hm : AEStronglyMeasurable m μ) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_mul hm hb.choose_spec f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec (f + g)), Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul hm hb.choose_spec f).toLp _) ((memLp_mul hm hb.choose_spec g).toLp _),
      MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec f), MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec g)]
      with t h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec (c • f)), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mul hm hb.choose_spec f).toLp _), MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec f)]
      with t h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem mulLin_ae {m : ℝ → ℂ} (hm : AEStronglyMeasurable m μ) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C) (f : Lp ℂ 2 μ) :
    (mulLin m hm hb f : ℝ → ℂ) =ᵐ[μ] fun t => m t * f t :=
  MemLp.coeFn_toLp (memLp_mul hm hb.choose_spec f)

theorem norm_mulLin_le {m : ℝ → ℂ} (hm : AEStronglyMeasurable m μ) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C) {C : ℝ}
    (hC : ∀ t, ‖m t‖ ≤ C) (f : Lp ℂ 2 μ) : ‖mulLin m hm hb f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulLin_ae hm hb f] with t ht
  rw [ht, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

/-- **Multiplication by a bounded measurable symbol** on `L²(μ)`. -/
def mulL (m : ℝ → ℂ) (hm : AEStronglyMeasurable m μ) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous (mulLin m hm hb) hb.choose (norm_mulLin_le hm hb hb.choose_spec)

section

variable {m m' : ℝ → ℂ} (hm : AEStronglyMeasurable m μ) (hb : ∃ C, ∀ t, ‖m t‖ ≤ C)
  (hm' : AEStronglyMeasurable m' μ) (hb' : ∃ C, ∀ t, ‖m' t‖ ≤ C)

theorem mulL_apply (f : Lp ℂ 2 μ) : mulL m hm hb f = mulLin m hm hb f := rfl

/-- **`mulL m f = m · f` almost everywhere.** -/
theorem mulL_ae (f : Lp ℂ 2 μ) : (mulL m hm hb f : ℝ → ℂ) =ᵐ[μ] fun t => m t * f t :=
  mulLin_ae hm hb f

theorem norm_mulL_apply_le {C : ℝ} (hC : ∀ t, ‖m t‖ ≤ C) (f : Lp ℂ 2 μ) : ‖mulL m hm hb f‖ ≤ C * ‖f‖ :=
  norm_mulLin_le hm hb hC f

/-- **`‖mulL m‖ ≤ sup |m|`.** -/
theorem norm_mulL_le {C : ℝ} (hC : ∀ t, ‖m t‖ ≤ C) : ‖mulL m hm hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) (norm_mulL_apply_le hm hb hC)

/-- **Equal symbols a.e. give the same operator.** -/
theorem mulL_congr (h : m =ᵐ[μ] m') : mulL m hm hb = mulL m' hm' hb' := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [mulL_ae hm hb f, mulL_ae hm' hb' f, h] with t h1 h2 h3
  rw [h1, h2, h3]

/-- **Composition multiplies the symbols.** -/
theorem mulL_comp (hmm : AEStronglyMeasurable (fun t => m t * m' t) μ) (hbb : ∃ C, ∀ t, ‖m t * m' t‖ ≤ C)
    (f : Lp ℂ 2 μ) : mulL m hm hb (mulL m' hm' hb' f) = mulL (fun t => m t * m' t) hmm hbb f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae hm hb (mulL m' hm' hb' f), mulL_ae hm' hb' f, mulL_ae hmm hbb f] with t h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

/-- **The sum of two symbols.** -/
theorem mulL_add (hmm : AEStronglyMeasurable (fun t => m t + m' t) μ) (hbb : ∃ C, ∀ t, ‖m t + m' t‖ ≤ C)
    (f : Lp ℂ 2 μ) : mulL (fun t => m t + m' t) hmm hbb f = mulL m hm hb f + mulL m' hm' hb' f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae hmm hbb f, mulL_ae hm hb f, mulL_ae hm' hb' f,
    Lp.coeFn_add (mulL m hm hb f) (mulL m' hm' hb' f)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, add_mul]

/-- **A constant multiple of a symbol.** -/
theorem mulL_smul (c : ℂ) (hcm : AEStronglyMeasurable (fun t => c * m t) μ) (hcb : ∃ C, ∀ t, ‖c * m t‖ ≤ C)
    (f : Lp ℂ 2 μ) : mulL (fun t => c * m t) hcm hcb f = c • mulL m hm hb f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae hcm hcb f, mulL_ae hm hb f, Lp.coeFn_smul c (mulL m hm hb f)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, mul_assoc]

theorem mulL_one (h1m : AEStronglyMeasurable (fun _ : ℝ => (1 : ℂ)) μ) (h1b : ∃ C, ∀ _ : ℝ, ‖(1 : ℂ)‖ ≤ C)
    (f : Lp ℂ 2 μ) : mulL (fun _ => 1) h1m h1b f = f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae h1m h1b f] with t h1
  rw [h1, one_mul]

end

/-! ## 2. Symbols of modulus one: unitaries -/

section

variable {m : ℝ → ℂ} (hm : AEStronglyMeasurable m μ) (h1 : ∀ t, ‖m t‖ = 1)

include h1 in
theorem bdd_of_norm_one : ∃ C, ∀ t, ‖m t‖ ≤ C := ⟨1, fun t => (h1 t).le⟩

include hm in
theorem aesm_conj : AEStronglyMeasurable (fun t => conj (m t)) μ :=
  Complex.continuous_conj.comp_aestronglyMeasurable hm

include h1 in
theorem norm_conj_one (t : ℝ) : ‖conj (m t)‖ = 1 := by rw [Complex.norm_conj, h1 t]

include h1 in
theorem conj_mul_one (t : ℝ) : conj (m t) * m t = 1 := by
  rw [Complex.conj_mul', h1 t]
  norm_num

include h1 in
theorem mul_conj_one (t : ℝ) : m t * conj (m t) = 1 := by
  rw [Complex.mul_conj', h1 t]
  norm_num

theorem mulL_conj_mulL (f : Lp ℂ 2 μ) :
    mulL (fun t => conj (m t)) (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1))
      (mulL m hm (bdd_of_norm_one h1) f) = f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1)) (mulL m hm (bdd_of_norm_one h1) f),
    mulL_ae hm (bdd_of_norm_one h1) f] with t ha hb
  rw [ha, hb, ← mul_assoc, conj_mul_one h1, one_mul]

theorem mulL_mulL_conj (f : Lp ℂ 2 μ) :
    mulL m hm (bdd_of_norm_one h1)
      (mulL (fun t => conj (m t)) (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1)) f) = f := by
  refine Lp.ext ?_
  filter_upwards [mulL_ae hm (bdd_of_norm_one h1)
      (mulL (fun t => conj (m t)) (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1)) f),
    mulL_ae (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1)) f] with t ha hb
  rw [ha, hb, ← mul_assoc, mul_conj_one h1, one_mul]

/-- **Multiplication by a symbol of modulus one is a unitary of `L²(μ)`**, with inverse multiplication by `conj m`. -/
def mulIso : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := mulL m hm (bdd_of_norm_one h1)
  invFun := mulL (fun t => conj (m t)) (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1))
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := mulL_conj_mulL hm h1 f
  right_inv f := mulL_mulL_conj hm h1 f
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · simpa using norm_mulL_apply_le hm (bdd_of_norm_one h1) (fun t => (h1 t).le) f
    · have h := norm_mulL_apply_le (aesm_conj hm) (bdd_of_norm_one (norm_conj_one h1))
        (fun t => (norm_conj_one h1 t).le) (mulL m hm (bdd_of_norm_one h1) f)
      rwa [mulL_conj_mulL hm h1 f, one_mul] at h

theorem mulIso_apply (f : Lp ℂ 2 μ) : mulIso hm h1 f = mulL m hm (bdd_of_norm_one h1) f := rfl

theorem mulIso_ae (f : Lp ℂ 2 μ) : (mulIso hm h1 f : ℝ → ℂ) =ᵐ[μ] fun t => m t * f t :=
  mulL_ae hm (bdd_of_norm_one h1) f

end

end RH.WaveSystem.TrackF1
