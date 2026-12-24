import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The unitary group with given frequencies on a Hilbert basis, and its generator

For a Hilbert basis `b` of a complex Hilbert space and real frequencies `γ j`:

* `flow b γ τ`: the unitary operator with `flow b γ τ (b j) = e^{-i γ_j τ} b j`; group law, identity, strong continuity,
  uniqueness.
* `gen b γ`: the partially defined operator `b j ↦ γ_j b j` on `{f | ∑ γ_j² |⟨b j, f⟩|² < ∞}`; it is self-adjoint.
* `hasDerivAt_flow_iff`: `τ ↦ flow b γ τ f` is differentiable in norm exactly when `f` is in that domain, and then
  `i d/dτ (flow τ f) = gen (flow τ f)`.
* `pmapSpectrum_gen`: the spectrum of `gen b γ` is the closure of the set of frequencies.

On the proof path: applied to the waves of Hartnoll–Yang's table it is the evolution of the Wheeler–DeWitt solutions in
the time `τ = log s`, with the square root of `hypLap − ¼` as its generator.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set Filter Topology MeasureTheory

open scoped InnerProductSpace ENNReal lp

/-- Square-summable sequences of complex numbers. -/
abbrev L2N : Type := lp (fun _ : ℕ => ℂ) 2

theorem memL2_iff {c : ℕ → ℂ} : Memℓp c 2 ↔ Summable fun j => ‖c j‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem normSq_L2 (g : L2N) : ‖g‖ ^ 2 = ∑' j, ‖g j‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  simpa using h

/-! ## 1. Bounded multiplication operators -/

theorem memL2_mul {m : ℕ → ℂ} {C : ℝ} (h : ∀ j, ‖m j‖ ≤ C) (g : L2N) : Memℓp (fun j => m j * g j) 2 := by
  rw [memL2_iff]
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((memL2_iff.1 (lp.memℓp g)).mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  have := h j
  gcongr

/-- Multiplication of a square-summable sequence by a bounded one. -/
def mulL2 (m : ℕ → ℂ) (C : ℝ) (h : ∀ j, ‖m j‖ ≤ C) : L2N →L[ℂ] L2N :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun j => m j * g j, memL2_mul h g⟩
      map_add' := fun f g => by ext j; exact mul_add _ _ _
      map_smul' := fun c g => by ext j; exact mul_left_comm _ _ _ } C fun g => by
    have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [normSq_L2, mul_pow, normSq_L2, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) (memL2_iff.1 (memL2_mul h g))
      ((memL2_iff.1 (lp.memℓp g)).mul_left (C ^ 2))
    show ‖m j * g j‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow]
    have := h j
    gcongr

theorem mulL2_apply {m : ℕ → ℂ} {C : ℝ} (h : ∀ j, ‖m j‖ ≤ C) (g : L2N) (j : ℕ) : mulL2 m C h g j = m j * g j := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (b : HilbertBasis ℕ ℂ E)

/-- The operator `b j ↦ m j • b j` for a bounded sequence `m`. -/
def diag (m : ℕ → ℂ) (C : ℝ) (h : ∀ j, ‖m j‖ ≤ C) : E →L[ℂ] E :=
  (b.repr.symm.toContinuousLinearEquiv : L2N →L[ℂ] E) ∘L mulL2 m C h ∘L
    (b.repr.toContinuousLinearEquiv : E →L[ℂ] L2N)

theorem ext_coef {f g : E} (h : ∀ j, b.repr f j = b.repr g j) : f = g :=
  b.repr.injective (by ext j; exact h j)

@[simp] theorem repr_diag {m : ℕ → ℂ} {C : ℝ} (h : ∀ j, ‖m j‖ ≤ C) (f : E) (j : ℕ) :
    b.repr (diag b m C h f) j = m j * b.repr f j := by
  have : b.repr (diag b m C h f) = mulL2 m C h (b.repr f) := b.repr.apply_symm_apply _
  rw [this, mulL2_apply]

theorem repr_add' (f g : E) (j : ℕ) : b.repr (f + g) j = b.repr f j + b.repr g j := by
  rw [map_add]; rfl

theorem repr_smul' (c : ℂ) (f : E) (j : ℕ) : b.repr (c • f) j = c * b.repr f j := by
  rw [map_smul]; rfl

theorem repr_basis (i j : ℕ) : b.repr (b i) j = if j = i then 1 else 0 := by
  classical
  rw [b.repr_self, lp.single_apply, Pi.single_apply]

theorem norm_diag_le {m : ℕ → ℂ} {C : ℝ} (h : ∀ j, ‖m j‖ ≤ C) (f : E) : ‖diag b m C h f‖ ≤ C * ‖f‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  have h1 : ‖diag b m C h f‖ = ‖mulL2 m C h (b.repr f)‖ := b.repr.symm.norm_map _
  rw [h1, ← b.repr.norm_map f]
  exact ((mulL2 m C h).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg _))

/-! ## 2. The unitary group -/

variable (γ : ℕ → ℝ)

/-- The phase `e^{-i γ_j τ}`. -/
def phase (τ : ℝ) (j : ℕ) : ℂ := exp (-I * γ j * τ)

theorem norm_phase (τ : ℝ) (j : ℕ) : ‖phase γ τ j‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem phase_add (σ τ : ℝ) (j : ℕ) : phase γ (σ + τ) j = phase γ σ j * phase γ τ j := by
  simp only [phase]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero (j : ℕ) : phase γ 0 j = 1 := by simp [phase]

/-- **The evolution operator**, `b j ↦ e^{-i γ_j τ} b j`, as a unitary operator. -/
def flow (τ : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := diag b (phase γ τ) 1 fun j => (norm_phase γ τ j).le
  invFun := diag b (phase γ (-τ)) 1 fun j => (norm_phase γ (-τ) j).le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := ext_coef b fun j => by
    rw [repr_diag, repr_diag, ← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]
  right_inv f := ext_coef b fun j => by
    rw [repr_diag, repr_diag, ← mul_assoc, ← phase_add, add_neg_cancel, phase_zero, one_mul]
  norm_map' f := by
    show ‖diag b (phase γ τ) 1 _ f‖ = ‖f‖
    refine le_antisymm (by simpa using norm_diag_le b (fun j => (norm_phase γ τ j).le) f) ?_
    have h := norm_diag_le b (fun j => (norm_phase γ (-τ) j).le) (diag b (phase γ τ) 1 (fun j => (norm_phase γ τ j).le) f)
    rwa [one_mul, show diag b (phase γ (-τ)) 1 (fun j => (norm_phase γ (-τ) j).le)
      (diag b (phase γ τ) 1 (fun j => (norm_phase γ τ j).le) f) = f from ext_coef b fun j => by
        rw [repr_diag, repr_diag, ← mul_assoc, ← phase_add, neg_add_cancel, phase_zero, one_mul]] at h

@[simp] theorem repr_flow (τ : ℝ) (f : E) (j : ℕ) : b.repr (flow b γ τ f) j = phase γ τ j * b.repr f j :=
  repr_diag b _ f j

theorem flow_basis (τ : ℝ) (j : ℕ) : flow b γ τ (b j) = phase γ τ j • b j := ext_coef b fun i => by
  rw [repr_flow, repr_smul', repr_basis]
  split_ifs with h
  · rw [h]
  · simp

theorem flow_zero : flow b γ 0 = 1 := LinearIsometryEquiv.ext fun f => ext_coef b fun j => by
  rw [repr_flow, phase_zero, one_mul]; rfl

theorem flow_add (σ τ : ℝ) : flow b γ (σ + τ) = flow b γ σ * flow b γ τ :=
  LinearIsometryEquiv.ext fun f => ext_coef b fun j => by
    rw [repr_flow, phase_add, mul_assoc]
    show _ = b.repr (flow b γ σ (flow b γ τ f)) j
    rw [repr_flow, repr_flow]

theorem continuous_phase (j : ℕ) : Continuous fun τ : ℝ => phase γ τ j := by
  unfold phase
  fun_prop

/-- **Strong continuity**: `τ ↦ flow b γ τ f` is continuous for every `f`. -/
theorem continuous_flow (f : E) : Continuous fun τ : ℝ => flow b γ τ f := by
  let S : Submodule ℂ E :=
    { carrier := {f | Continuous fun τ : ℝ => flow b γ τ f}
      zero_mem' := by simpa using continuous_const
      add_mem' := fun {f g} hf hg => by
        simp only [mem_ofPred_eq, map_add] at *
        exact hf.add hg
      smul_mem' := fun c f hf => by
        simp only [mem_ofPred_eq, map_smul] at *
        exact hf.const_smul c }
  have h1 : Submodule.span ℂ (range b) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show Continuous fun τ : ℝ => flow b γ τ (b j)
    simp only [flow_basis]
    exact (continuous_phase γ j).smul continuous_const
  have h2 : f ∈ (Submodule.span ℂ (range b)).topologicalClosure := by rw [b.dense_span]; trivial
  refine Metric.continuous_iff.2 fun τ ε hε => ?_
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 h2 (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 (show Continuous fun τ : ℝ => flow b γ τ g from h1 hg) τ (ε / 3)
    (by positivity)
  refine ⟨δ, hδ, fun σ hσ => ?_⟩
  have e : ∀ t : ℝ, dist (flow b γ t f) (flow b γ t g) = dist f g := fun t => (flow b γ t).dist_map f g
  calc dist (flow b γ σ f) (flow b γ τ f)
      ≤ dist (flow b γ σ f) (flow b γ σ g) + dist (flow b γ σ g) (flow b γ τ g) +
          dist (flow b γ τ g) (flow b γ τ f) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [e σ, dist_comm (flow b γ τ g), e τ]
        linarith [hd σ hσ]

/-- A bounded operator with the same values on the basis is the evolution operator. -/
theorem flow_unique (τ : ℝ) (T : E →L[ℂ] E) (h : ∀ j, T (b j) = phase γ τ j • b j) (f : E) : T f = flow b γ τ f := by
  have hd : Dense (Submodule.span ℂ (range b) : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
  have := ContinuousLinearMap.ext_on (f := T) (g := (flow b γ τ).toContinuousLinearEquiv.toContinuousLinearMap) hd
    (by rintro _ ⟨j, rfl⟩; exact (h j).trans (flow_basis b γ τ j).symm)
  exact congrArg (fun S : E →L[ℂ] E => S f) this

/-! ## 3. The generator -/

theorem memL2_coef_iff {f : E} :
    Memℓp (fun j => (γ j : ℂ) * b.repr f j) 2 ↔ ∃ g : E, ∀ j, b.repr g j = γ j * b.repr f j := by
  constructor
  · intro h
    exact ⟨b.repr.symm ⟨_, h⟩, fun j => by rw [b.repr.apply_symm_apply]⟩
  · rintro ⟨g, hg⟩
    rw [← funext hg]
    exact lp.memℓp _

/-- The vectors `f` with `∑ γ_j² |⟨b j, f⟩|² < ∞`. -/
def genDomain : Submodule ℂ E where
  carrier := {f | Memℓp (fun j => (γ j : ℂ) * b.repr f j) 2}
  zero_mem' := (memL2_coef_iff b γ).2 ⟨0, fun j => by simp⟩
  add_mem' := fun {f g} hf hg => by
    obtain ⟨f', hf'⟩ := (memL2_coef_iff b γ).1 hf
    obtain ⟨g', hg'⟩ := (memL2_coef_iff b γ).1 hg
    exact (memL2_coef_iff b γ).2 ⟨f' + g', fun j => by rw [repr_add', repr_add', hf', hg', mul_add]⟩
  smul_mem' := fun c f hf => by
    obtain ⟨f', hf'⟩ := (memL2_coef_iff b γ).1 hf
    exact (memL2_coef_iff b γ).2 ⟨c • f', fun j => by rw [repr_smul', repr_smul', hf', mul_left_comm]⟩

/-- The vector `∑ γ_j ⟨b j, f⟩ b j`. -/
def genVec (f : genDomain b γ) : E := b.repr.symm ⟨fun j => (γ j : ℂ) * b.repr (f : E) j, f.2⟩

theorem repr_genVec (f : genDomain b γ) (j : ℕ) : b.repr (genVec b γ f) j = γ j * b.repr (f : E) j := by
  rw [genVec, b.repr.apply_symm_apply]

/-- **The generator**: `f ↦ ∑ γ_j ⟨b j, f⟩ b j`, on the vectors for which that sum is square-summable. -/
def gen : E →ₗ.[ℂ] E where
  domain := genDomain b γ
  toFun :=
    { toFun := genVec b γ
      map_add' := fun f g => ext_coef b fun j => by
        rw [repr_add', repr_genVec, repr_genVec, repr_genVec, Submodule.coe_add, repr_add', mul_add]
      map_smul' := fun c f => ext_coef b fun j => by
        rw [RingHom.id_apply, repr_smul', repr_genVec, repr_genVec, Submodule.coe_smul, repr_smul', mul_left_comm] }

theorem mem_gen_domain {f : E} : f ∈ (gen b γ).domain ↔ Memℓp (fun j => (γ j : ℂ) * b.repr f j) 2 := Iff.rfl

@[simp] theorem repr_gen (f : (gen b γ).domain) (j : ℕ) : b.repr (gen b γ f) j = γ j * b.repr (f : E) j :=
  repr_genVec b γ f j

/-- A vector whose coefficients times the frequencies are those of some `g` is in the domain, with value `g`. -/
theorem gen_of_coef {f g : E} (h : ∀ j, b.repr g j = γ j * b.repr f j) :
    ∃ hf : f ∈ (gen b γ).domain, gen b γ ⟨f, hf⟩ = g := by
  have hf : f ∈ (gen b γ).domain := by
    rw [mem_gen_domain, ← funext h]
    exact lp.memℓp _
  exact ⟨hf, ext_coef b fun j => by rw [repr_gen, h]⟩

theorem gen_basis (j : ℕ) : ∃ hj : b j ∈ (gen b γ).domain, gen b γ ⟨b j, hj⟩ = (γ j : ℂ) • b j :=
  gen_of_coef b γ fun i => by
    rw [repr_smul', repr_basis]
    split_ifs with h
    · rw [h]
    · simp

theorem dense_gen_domain : Dense ((gen b γ).domain : Set E) := by
  have hd : Dense (Submodule.span ℂ (range b) : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact b.dense_span
  refine hd.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  exact (gen_basis b γ j).1

theorem gen_formalAdjoint : (gen b γ).IsFormalAdjoint (gen b γ) := fun f g => by
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [repr_gen, repr_gen]
  simp only [RCLike.inner_apply, map_mul, conj_ofReal]
  ring

/-- **The generator is self-adjoint.** -/
theorem gen_isSelfAdjoint [CompleteSpace E] : IsSelfAdjoint (gen b γ) := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle := (gen_formalAdjoint b γ).le_adjoint (dense_gen_domain b γ)
  refine le_antisymm ?_ hle
  have hc : ∀ (y : (gen b γ).adjoint.domain) (j : ℕ), b.repr ((gen b γ).adjoint y) j = γ j * b.repr (y : E) j := by
    intro y j
    obtain ⟨hj, e⟩ := gen_basis b γ j
    have h := LinearPMap.adjoint_isFormalAdjoint (dense_gen_domain b γ) y ⟨b j, hj⟩
    rw [e, inner_smul_right] at h
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_mul, inner_conj_symm, inner_conj_symm, conj_ofReal] at h'
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact h'
  refine ⟨fun y hy => (gen_of_coef b γ (hc ⟨y, hy⟩)).1, fun y f hyf => ?_⟩
  refine ext_coef b fun j => ?_
  rw [hc, repr_gen, hyf]

/-- `m ‖f‖² ≤ ⟨f, gen f⟩` when every frequency is at least `m`, and the right side is real. -/
theorem gen_lower_bound {m : ℝ} (hm : ∀ j, m ≤ γ j) (f : (gen b γ).domain) :
    m * ‖(f : E)‖ ^ 2 ≤ (⟪(f : E), gen b γ f⟫_ℂ).re ∧ (⟪(f : E), gen b γ f⟫_ℂ).im = 0 := by
  have h1 : HasSum (fun j => ((γ j * ‖b.repr (f : E) j‖ ^ 2 : ℝ) : ℂ)) ⟪(f : E), gen b γ f⟫_ℂ := by
    rw [← b.repr.inner_map_map]
    refine (lp.hasSum_inner _ _).congr_fun fun j => ?_
    rw [repr_gen, RCLike.inner_apply]
    push_cast
    rw [← Complex.mul_conj', mul_assoc]
  have h2 : HasSum (fun j => ‖b.repr (f : E) j‖ ^ 2) (‖(f : E)‖ ^ 2) := by
    rw [← b.repr.norm_map, normSq_L2]
    exact (memL2_iff.1 (lp.memℓp _)).hasSum
  refine ⟨?_, ?_⟩
  · refine hasSum_le (fun j => ?_) (h2.mul_left m) (Complex.hasSum_re h1)
    rw [ofReal_re]
    exact mul_le_mul_of_nonneg_right (hm j) (by positivity)
  · have := Complex.hasSum_im h1
    simp only [ofReal_im] at this
    exact this.unique hasSum_zero

/-! ## 4. The Schrödinger equation -/

theorem flow_mem_domain {f : E} (hf : f ∈ (gen b γ).domain) (τ : ℝ) :
    ∃ h : flow b γ τ f ∈ (gen b γ).domain, gen b γ ⟨_, h⟩ = flow b γ τ (gen b γ ⟨f, hf⟩) :=
  gen_of_coef b γ fun j => by
    rw [repr_flow, repr_flow, repr_gen]
    ring

theorem hasDerivAt_phase (τ : ℝ) (j : ℕ) : HasDerivAt (fun t : ℝ => phase γ t j) (-I * γ j * phase γ τ j) τ := by
  have h1 : HasDerivAt (fun t : ℝ => -I * γ j * (t : ℂ)) (-I * γ j) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-I * γ j)
  simpa only [phase, mul_comm (cexp _)] using h1.cexp

/-- **The coefficients evolve by `i ċ_j = γ_j c_j`**, for every `f`. -/
theorem hasDerivAt_coef (f : E) (τ : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ => b.repr (flow b γ t f) j) (-I * (γ j * b.repr (flow b γ τ f) j)) τ := by
  simp only [repr_flow]
  have h := (hasDerivAt_phase γ τ j).mul_const (b.repr f j)
  rwa [mul_assoc (-I * (γ j : ℂ)), mul_assoc (-I)] at h

/-- `flow τ f = f + ∫₀^τ flow t (−i gen f) dt`. -/
theorem flow_eq_integral [CompleteSpace E] (f : (gen b γ).domain) (τ : ℝ) :
    flow b γ τ (f : E) = f + ∫ t in (0 : ℝ)..τ, flow b γ t (-I • gen b γ f) := by
  refine ext_coef b fun j => ?_
  rw [repr_add', b.repr_apply_apply (∫ t in (0 : ℝ)..τ, _)]
  have hc := continuous_flow b γ (-I • gen b γ f)
  have h1 := (innerSL ℂ (b j)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 τ)
  simp only [innerSL_apply_apply] at h1
  rw [← h1]
  have h2 : ∀ t : ℝ, ⟪b j, flow b γ t (-I • gen b γ f)⟫_ℂ = -I * (γ j * b.repr (flow b γ t (f : E)) j) := fun t => by
    rw [← b.repr_apply_apply, map_smul, repr_smul', repr_flow, repr_flow, repr_gen]
    ring
  rw [intervalIntegral.integral_congr fun t _ => h2 t,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_coef b γ (f : E) t j)]
  · rw [flow_zero]
    simp
  · simp only [← h2]
    exact ((innerSL ℂ (b j)).continuous.comp hc).intervalIntegrable _ _

/-- **The Schrödinger equation in norm**: for `f` in the domain, `d/dτ (flow τ f) = −i gen (flow τ f)`. -/
theorem hasDerivAt_flow [CompleteSpace E] (f : (gen b γ).domain) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => flow b γ t (f : E)) (-I • flow b γ τ (gen b γ f)) τ := by
  have hc := continuous_flow b γ (-I • gen b γ f)
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 τ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (f : E)
  rw [map_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => flow_eq_integral b γ f t)

/-- **The domain is exactly where the evolution is differentiable.** -/
theorem hasDerivAt_flow_iff [CompleteSpace E] (f g : E) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => flow b γ t f) g τ ↔
      ∃ h : flow b γ τ f ∈ (gen b γ).domain, I • g = gen b γ ⟨flow b γ τ f, h⟩ := by
  constructor
  · intro h
    have hc : ∀ j, b.repr g j = -I * (γ j * b.repr (flow b γ τ f) j) := fun j => by
      have h1 := ((innerSL ℂ (b j)).hasFDerivAt (x := flow b γ τ f)).restrictScalars ℝ |>.comp_hasDerivAt τ h
      have h2 := hasDerivAt_coef b γ f τ j
      have e : (fun t : ℝ => b.repr (flow b γ t f) j) = (innerSL ℂ (b j)) ∘ fun t : ℝ => flow b γ t f :=
        funext fun t => b.repr_apply_apply _ _
      rw [e] at h2
      rw [b.repr_apply_apply]
      exact h1.unique h2
    obtain ⟨hd, e⟩ := gen_of_coef b γ (f := flow b γ τ f) (g := I • g) fun j => by
      rw [repr_smul', hc, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    exact ⟨hd, e.symm⟩
  · rintro ⟨h, e⟩
    obtain ⟨h0, -⟩ := flow_mem_domain b γ h (-τ)
    have hf : flow b γ (-τ) (flow b γ τ f) = f := by
      have := congrArg (fun T : E ≃ₗᵢ[ℂ] E => T f) (flow_add b γ (-τ) τ)
      simp only [neg_add_cancel, flow_zero] at this
      exact this.symm
    rw [hf] at h0
    have h1 := hasDerivAt_flow b γ ⟨f, h0⟩ τ
    obtain ⟨h2, e2⟩ := flow_mem_domain b γ h0 τ
    rw [← e2, ← e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h1
    exact h1

/-! ## 5. The spectrum of the generator -/

/-- `z` is a resolvent point of the partially defined operator `A`: `A − z` has a bounded inverse, from the whole space
onto the domain. -/
def IsResolventPoint (A : E →ₗ.[ℂ] E) (z : ℂ) : Prop :=
  ∃ R : E →L[ℂ] E, (∀ f, ∃ h : R f ∈ A.domain, A ⟨R f, h⟩ - z • R f = f) ∧ ∀ f : A.domain, R (A f - z • (f : E)) = f

/-- The spectrum of a partially defined operator: the points that are not resolvent points. -/
def pmapSpectrum (A : E →ₗ.[ℂ] E) : Set ℂ := {z | ¬ IsResolventPoint A z}

/-- **The spectrum of the generator is the closure of the set of frequencies.** -/
theorem pmapSpectrum_gen : pmapSpectrum (gen b γ) = closure (range fun j => (γ j : ℂ)) := by
  refine Set.ext fun z => ?_
  rw [pmapSpectrum, mem_ofPred_eq, ← not_iff_not, not_not]
  constructor
  · rintro ⟨R, -, hR⟩ hz
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.1 hz (1 / (‖R‖ + 1)) (by positivity)
    obtain ⟨hd, e⟩ := gen_basis b γ j
    have h1 := hR ⟨b j, hd⟩
    rw [e] at h1
    simp only [← sub_smul, map_smul] at h1
    have hn : ‖b j‖ = 1 := b.orthonormal.1 j
    have h2 : (1 : ℝ) ≤ ‖(γ j : ℂ) - z‖ * ‖R‖ := by
      have h3 := congrArg norm h1
      rw [norm_smul, hn] at h3
      rw [← h3]
      have := R.le_opNorm (b j)
      rw [hn, mul_one] at this
      gcongr
    rw [dist_eq_norm, norm_sub_rev, lt_div_iff₀ (by positivity)] at hj
    nlinarith [norm_nonneg ((γ j : ℂ) - z)]
  · intro hz
    rw [Metric.mem_closure_iff] at hz
    push Not at hz
    obtain ⟨ε, hε, h⟩ := hz
    have h0 : ∀ j, ε ≤ ‖(γ j : ℂ) - z‖ := fun j => by
      have := h _ ⟨j, rfl⟩
      rwa [dist_eq_norm, norm_sub_rev] at this
    have hne : ∀ j, (γ j : ℂ) - z ≠ 0 := fun j => norm_pos_iff.1 (hε.trans_le (h0 j))
    have hb : ∀ j, ‖((γ j : ℂ) - z)⁻¹‖ ≤ ε⁻¹ := fun j => by
      rw [norm_inv]
      exact inv_anti₀ hε (h0 j)
    refine ⟨diag b (fun j => ((γ j : ℂ) - z)⁻¹) ε⁻¹ hb, fun f => ?_, fun f => ?_⟩
    · obtain ⟨hd, e⟩ := gen_of_coef b γ (f := diag b (fun j => ((γ j : ℂ) - z)⁻¹) ε⁻¹ hb f)
        (g := f + z • diag b (fun j => ((γ j : ℂ) - z)⁻¹) ε⁻¹ hb f) fun j => by
          rw [map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, repr_diag]
          linear_combination (-(b.repr f j)) * mul_inv_cancel₀ (hne j)
      exact ⟨hd, by rw [e, add_sub_cancel_right]⟩
    · refine ext_coef b fun j => ?_
      have e : b.repr (gen b γ f - z • (f : E)) j = γ j * b.repr (f : E) j - z * b.repr (f : E) j := by
        rw [← repr_gen, ← repr_smul', map_sub]
        rfl
      rw [repr_diag, e]
      linear_combination (b.repr (f : E) j) * mul_inv_cancel₀ (hne j)

/-- **The spectrum lies on the real half line from any lower bound of the frequencies.** -/
theorem pmapSpectrum_gen_subset {m : ℝ} (hm : ∀ j, m ≤ γ j) :
    pmapSpectrum (gen b γ) ⊆ {z : ℂ | z.im = 0 ∧ m ≤ z.re} := by
  rw [pmapSpectrum_gen]
  refine closure_minimal ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨ofReal_im _, by simpa using hm j⟩
  · exact (isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)

end RH.GravityLaw.Evolution
