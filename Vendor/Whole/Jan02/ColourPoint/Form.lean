import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Eigenvalues

/-!
# The energy form `s² ∫ |∇f|² + ∫ Σ_c P_c² |f|²` on `L²(ℝ^ι)`, closed

* `Test ι`: the smooth functions of compact support on `ℝ^ι`; `toSt` puts them in `L²`, and `dense_toSt` says they are dense there.
* `pd k`, `mulP P`: the partial derivative and the product with a smooth real function, on test functions; `pd_adj`, `mulP_adj`: integration by parts.
* `Dom s P`: the states of finite energy, the closure of the test functions in the norm `‖f‖² + s² ∑ ‖∂_k f‖² + ∑ ‖P_c f‖²`.
* **`form`**: its embedding in `L²` is injective and dense, so it is a closed form in the sense of `RH.GravityLaw.ManyPoints.FormEmb`, and the tree's operator theory applies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The states. -/
abbrev St (ι : Type*) [Fintype ι] := Lp ℂ 2 (volume : Measure (ι → ℝ))

/-- Smooth functions of compact support. -/
def Test (ι : Type*) [Fintype ι] : Submodule ℂ ((ι → ℝ) → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ => c)⟩

theorem smooth (f : Test ι) : ContDiff ℝ ∞ f.1 := f.2.1
theorem cpt (f : Test ι) : HasCompactSupport f.1 := f.2.2
theorem cont (f : Test ι) : Continuous f.1 := f.2.1.continuous
theorem diff (f : Test ι) : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)
theorem memLp (f : Test ι) : MemLp f.1 2 (volume : Measure (ι → ℝ)) := (cont f).memLp_of_hasCompactSupport (cpt f)


/-- A test function as a state. -/
def toSt : Test ι →ₗ[ℂ] St ι where
  toFun f := (memLp f).toLp f.1
  map_add' f g := MemLp.toLp_add (memLp f) (memLp g)
  map_smul' c f := MemLp.toLp_const_smul c (memLp f)

theorem toSt_ae (f : Test ι) : (toSt f : (ι → ℝ) → ℂ) =ᵐ[volume] f.1 := (memLp f).coeFn_toLp

theorem inner_toSt (f g : Test ι) : ⟪toSt f, toSt g⟫_ℂ = ∫ x, conj (f.1 x) * g.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toSt_ae f, toSt_ae g] with x h k
  rw [h, k, RCLike.inner_apply, mul_comm]

theorem norm_toSt (f : Test ι) : ‖toSt f‖ ^ 2 = ∫ x, ‖f.1 x‖ ^ 2 := by
  have h := inner_toSt f f
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : ∀ x, conj (f.1 x) * f.1 x = ((‖f.1 x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [conj_mul']; push_cast; rfl
  simp only [e] at h
  rw [integral_complex_ofReal] at h
  refine Complex.ofReal_injective ?_
  rw [← h]; push_cast; rfl

theorem dense_toSt : DenseRange (toSt : Test ι → St ι) := by
  refine (Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure (ι → ℝ))) (F := ℂ) (p := 2) (by simp)).mono ?_
  rintro f ⟨g, hg, h1, h2⟩
  exact ⟨⟨g, h2, h1⟩, Lp.ext ((toSt_ae _).trans hg.symm)⟩

/-! ## 1. The two operations -/

/-- The partial derivative. -/
def pd (k : ι) : Test ι →ₗ[ℂ] Test ι where
  toFun f := ⟨fun x => fderiv ℝ f.1 x (Pi.single k 1),
    ((smooth f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, (cpt f).fderiv_apply ℝ _⟩
  map_add' f g := Subtype.ext (funext fun x => by
    show fderiv ℝ (f.1 + g.1) x _ = _
    rw [fderiv_add ((diff f) x) ((diff g) x)]; rfl)
  map_smul' c f := Subtype.ext (funext fun x => by
    show fderiv ℝ (c • f.1) x _ = _
    rw [fderiv_const_smul ((diff f) x)]; rfl)

theorem pd_apply (k : ι) (f : Test ι) (x : ι → ℝ) : (pd k f).1 x = fderiv ℝ f.1 x (Pi.single k 1) := rfl

/-- The product with a smooth real function. -/
def mulP (P : (ι → ℝ) → ℝ) (hP : ContDiff ℝ ∞ P) : Test ι →ₗ[ℂ] Test ι where
  toFun f := ⟨fun x => (P x : ℂ) * f.1 x, (ofRealCLM.contDiff.comp hP).mul (smooth f), (cpt f).mul_left⟩
  map_add' f g := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun x => mul_left_comm _ _ _)

/-- The conjugate of a test function. -/
def cj (f : Test ι) : Test ι := ⟨fun x => conj (f.1 x), conjCLE.contDiff.comp (smooth f), (cpt f).comp_left (map_zero _)⟩

theorem pd_cj (k : ι) (f : Test ι) (x : ι → ℝ) : (pd k (cj f)).1 x = conj ((pd k f).1 x) := by
  have h := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x ((diff f) x).hasFDerivAt).fderiv
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L (Pi.single k 1)) h

theorem integrable_mul (f g : Test ι) : Integrable fun x => f.1 x * g.1 x :=
  ((cont f).mul (cont g)).integrable_of_hasCompactSupport (cpt f).mul_right

/-- Integration by parts. -/
theorem parts (k : ι) (f g : Test ι) : ∫ x, f.1 x * (pd k g).1 x = -∫ x, (pd k f).1 x * g.1 x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (integrable_mul (pd k f) g) (integrable_mul f (pd k g)) (integrable_mul f g)
    (fun x _ => (diff f) x) (fun x _ => (diff g) x)

theorem pd_adj (k : ι) (f g : Test ι) : ⟪toSt f, toSt (pd k g)⟫_ℂ = -⟪toSt (pd k f), toSt g⟫_ℂ := by
  rw [inner_toSt, inner_toSt]
  have h := parts k (cj f) g
  simp only [pd_cj] at h
  exact h

theorem mulP_adj (P : (ι → ℝ) → ℝ) (hP : ContDiff ℝ ∞ P) (f g : Test ι) :
    ⟪toSt f, toSt (mulP P hP g)⟫_ℂ = ⟪toSt (mulP P hP f), toSt g⟫_ℂ := by
  rw [inner_toSt, inner_toSt]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show conj (f.1 x) * ((P x : ℂ) * g.1 x) = conj ((P x : ℂ) * f.1 x) * g.1 x
  rw [map_mul, conj_ofReal]; ring

/-! ## 2. The states of finite energy -/

/-- What the energy is made of: a rate for the motion and a list of smooth functions whose squares add up to the potential. -/
structure Pot (ι κ : Type*) [Fintype ι] where
  /-- the square root of the coefficient of `−Δ` -/
  s : ℝ
  /-- the potential is `∑ P_c²` -/
  P : κ → (ι → ℝ) → ℝ
  smooth : ∀ c, ContDiff ℝ ∞ (P c)

variable (W : Pot ι κ)

/-- The state and the pieces of its energy. -/
abbrev Big (ι κ : Type*) [Fintype ι] [Fintype κ] := PiLp 2 (fun _ : Option (ι ⊕ κ) => St ι)

/-- The pieces, on test functions. -/
def piece : Option (ι ⊕ κ) → Test ι →ₗ[ℂ] Test ι
  | none => LinearMap.id
  | some (.inl k) => (W.s : ℂ) • pd k
  | some (.inr c) => mulP (W.P c) (W.smooth c)

/-- Every piece can be moved to the other side. -/
theorem piece_adj (i : Option (ι ⊕ κ)) : ∃ D : Test ι →ₗ[ℂ] Test ι, ∀ f g, ⟪toSt f, toSt (piece W i g)⟫_ℂ = ⟪toSt (D f), toSt g⟫_ℂ := by
  match i with
  | none => exact ⟨LinearMap.id, fun _ _ => rfl⟩
  | some (.inr c) => exact ⟨mulP (W.P c) (W.smooth c), fun f g => mulP_adj _ _ f g⟩
  | some (.inl k) =>
    refine ⟨-((W.s : ℂ) • pd k), fun f g => ?_⟩
    show ⟪toSt f, toSt ((W.s : ℂ) • pd k g)⟫_ℂ = ⟪toSt (-((W.s : ℂ) • pd k f)), toSt g⟫_ℂ
    rw [map_smul, inner_smul_right, pd_adj, map_neg, map_smul, inner_neg_left, inner_smul_left, conj_ofReal]; ring

/-- A test function with the pieces of its energy. -/
def graph : Test ι →ₗ[ℂ] Big ι κ :=
  (WithLp.linearEquiv 2 ℂ (Option (ι ⊕ κ) → St ι)).symm.toLinearMap ∘ₗ LinearMap.pi fun i => toSt ∘ₗ piece W i

theorem graph_apply (f : Test ι) (i : Option (ι ⊕ κ)) : graph W f i = toSt (piece W i f) := rfl

/-- **The states of finite energy.** -/
def dom : Submodule ℂ (Big ι κ) := (LinearMap.range (graph W)).topologicalClosure

/-- The same as a type: a Hilbert space with the norm `‖f‖² + energy`. -/
abbrev Dom := dom W

instance : CompleteSpace (Dom W) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A test function has finite energy. -/
def ofTest : Test ι →ₗ[ℂ] Dom W := (graph W).codRestrict _ fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩

theorem ofTest_coe (f : Test ι) : ((ofTest W f : Dom W) : Big ι κ) = graph W f := rfl

theorem dense_ofTest : DenseRange (ofTest W) := by
  intro u
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := Metric.mem_closure_iff.1 u.2 ε hε
  exact ⟨f, h⟩

/-- One piece of a state of finite energy. -/
def part (i : Option (ι ⊕ κ)) : Dom W →L[ℂ] St ι := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (ι ⊕ κ) => St ι) i) ∘L (dom W).subtypeL

theorem part_ofTest (i : Option (ι ⊕ κ)) (f : Test ι) : part W i (ofTest W f) = toSt (piece W i f) := rfl

/-- Every state of finite energy satisfies the adjoint relations. -/
theorem part_weak (i : Option (ι ⊕ κ)) : ∃ D : Test ι →ₗ[ℂ] Test ι, ∀ f u, ⟪toSt f, part W i u⟫_ℂ = ⟪toSt (D f), part W none u⟫_ℂ := by
  obtain ⟨D, hD⟩ := piece_adj W i
  refine ⟨D, fun f u => ?_⟩
  refine (dense_ofTest W).induction_on (p := fun u => ⟪toSt f, part W i u⟫_ℂ = ⟪toSt (D f), part W none u⟫_ℂ) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  rw [part_ofTest, part_ofTest]
  exact hD f g

/-- **The state determines its energy**: the form is closable. -/
theorem part_injective : Function.Injective (part W none) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h : ∀ i, part W i u = 0 := fun i => by
    obtain ⟨D, hD⟩ := part_weak W i
    refine (dense_toSt (ι := ι)).eq_zero_of_inner_right ℂ fun f => ?_
    rw [hD, hu, inner_zero_right]
  exact Subtype.ext (PiLp.ext fun i => h i)

theorem norm_dom (u : Dom W) : ‖u‖ ^ 2 = ∑ i, ‖part W i u‖ ^ 2 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Option (ι ⊕ κ) => St ι) (u : Big ι κ)
  exact h

/-- **The closed form**, in the sense of the tree. -/
def form : FormEmb (Dom W) (St ι) where
  emb := part W none
  inj := part_injective W
  dense := by
    refine (dense_toSt (ι := ι)).mono ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨ofTest W f, rfl⟩
  contr u := by
    have h := norm_dom W u
    have h1 : ‖part W none u‖ ^ 2 ≤ ∑ i, ‖part W i u‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖part W i u‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ none)
    rw [← h] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The energy of a state. -/
def energy (u : Dom W) : ℝ := ∑ i : ι ⊕ κ, ‖part W (some i) u‖ ^ 2

theorem energy_nonneg (u : Dom W) : 0 ≤ energy W u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_eq_energy (u : Dom W) : ‖u‖ ^ 2 = ‖(form W).emb u‖ ^ 2 + energy W u := by
  rw [norm_dom, Fintype.sum_option]; rfl

/-- **The energy of a test function** is `s² ∑ ∫ |∂_k f|² + ∑ ∫ P_c² |f|²`. -/
theorem energy_ofTest (f : Test ι) : energy W (ofTest W f) =
    W.s ^ 2 * (∑ k, ∫ x, ‖(pd k f).1 x‖ ^ 2) + ∑ c, ∫ x, W.P c x ^ 2 * ‖f.1 x‖ ^ 2 := by
  rw [energy, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [part_ofTest, norm_toSt, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show ‖(W.s : ℂ) * (pd k f).1 x‖ ^ 2 = _
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [part_ofTest, norm_toSt]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show ‖(W.P c x : ℂ) * f.1 x‖ ^ 2 = _
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

end RH.ColourPoint

end
