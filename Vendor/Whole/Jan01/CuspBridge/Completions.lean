import Vendor.Whole.Jan01.OpenAIGalois.GRDefs
import Vendor.Whole.Dec29.GLnGalois.Statement

/-!
# The cusp bridge, part B1: OpenAI's completions are Mathlib's completions

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B1).

OpenAI's `Completions F` (`Vendor/Whole/Jan01/OpenAIGalois/GRDefs.lean`) gives, at every place `v` of a number field `F`, an
abstract complete normed field `C.K v` with a dense embedding `C.emb v : F →+* C.K v` and a fixed norm on `F`:
at a finite place `‖emb v x‖ = v.adicAbv hb x` for some base `b > 1`, at an infinite place `‖emb v x‖ = v x`.
OpenAI's `FinPlace F` is Mathlib's `HeightOneSpectrum (𝓞 F)` (an `abbrev`), which is constantterm/gln's `Pl F`: no map is needed.

What is proved here, for every number field `F`, every `C : Completions F`, with no hypothesis:
* `completionEquiv`: the general uniqueness of completions. Two complete normed fields with dense embeddings of one field `F`
  whose norms on `F` satisfy `‖i₁ x‖ = ‖i₂ x‖ ^ c` (`c > 0`) are isomorphic by a unique ring isomorphism over `F`, which satisfies
  `‖y‖ = ‖e y‖ ^ c` everywhere and is a homeomorphism.
* `finEquiv C v : C.K v ≃+* v.adicCompletion F` at a finite place, with `finEquiv_emb` (it commutes with the embeddings of `F`),
  `norm_finEquiv` (`‖y‖ = ‖finEquiv C v y‖ ^ logb (N v) b`, `b` OpenAI's base, `N v` the norm of the prime), `continuous_finEquiv`,
  `continuous_finEquiv_symm`, `mem_ring_iff` (`C.ring v` goes onto `v.adicCompletionIntegers F`).
* `infEquiv C w : C.K w ≃+* w.Completion` at an infinite place, with `infEquiv_emb`, `norm_infEquiv` (an isometry),
  `continuous_infEquiv`, `continuous_infEquiv_symm`.

Nothing is assumed beyond the fields of `Completions`. Not here: the adeles and `GL_n` (part B2, `Adeles.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology

/-! ## 1. Uniqueness of completions up to a power of the norm -/

section General

variable {F : Type*} [Field F] {L₁ L₂ : Type*} [NormedField L₁] [NormedField L₂]
  [CompleteSpace L₁] [CompleteSpace L₂]

/-- The absolute value on `F` pulled back from a normed field along a ring map. -/
def pullAbv (i : F →+* L₂) : AbsoluteValue F ℝ where
  toFun x := ‖i x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (i x) (i y)

variable (i₁ : F →+* L₁) (i₂ : F →+* L₂)

/-- `i₁` read on `F` with the pulled-back absolute value. -/
def j₁ : WithAbs (pullAbv i₂) →+* L₁ := i₁.comp (WithAbs.equiv (pullAbv i₂)).toRingHom

/-- `i₂` read on `F` with the pulled-back absolute value. -/
def j₂ : WithAbs (pullAbv i₂) →+* L₂ := i₂.comp (WithAbs.equiv (pullAbv i₂)).toRingHom

lemma norm_j₂ (x : WithAbs (pullAbv i₂)) : ‖j₂ i₂ x‖ = ‖x‖ := rfl

lemma isometry_j₂ : Isometry (j₂ i₂) :=
  AddMonoidHomClass.isometry_of_norm (j₂ i₂) (norm_j₂ i₂)

variable {i₁ i₂} {c : ℝ}

lemma norm_j₁ (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) (x : WithAbs (pullAbv i₂)) :
    ‖j₁ i₁ i₂ x‖ = ‖x‖ ^ c := hn _

lemma dist_j₁ (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) (a b : WithAbs (pullAbv i₂)) :
    dist (j₁ i₁ i₂ a) (j₁ i₁ i₂ b) = dist a b ^ c := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_j₁ hn]

lemma isUniformInducing_j₁ (hc : 0 < c) (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) :
    IsUniformInducing (j₁ i₁ i₂) := by
  rw [Metric.isUniformInducing_iff]
  refine ⟨Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε ^ c⁻¹, Real.rpow_pos_of_pos hε _,
    fun {a b} h => ?_⟩, fun δ hδ => ⟨δ ^ c, Real.rpow_pos_of_pos hδ _, fun {a b} h => ?_⟩⟩
  · rw [dist_j₁ hn]
    calc dist a b ^ c < (ε ^ c⁻¹) ^ c := Real.rpow_lt_rpow dist_nonneg h hc
      _ = ε := Real.rpow_inv_rpow hε.le hc.ne'
  · rw [dist_j₁ hn] at h
    exact (Real.rpow_lt_rpow_iff dist_nonneg hδ.le hc).1 h

lemma denseRange_j (i : F →+* L₁) (h : DenseRange i) :
    DenseRange (i.comp (WithAbs.equiv (pullAbv i₂)).toRingHom) := by
  unfold DenseRange
  rw [RingHom.coe_comp, Set.range_comp, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    (WithAbs.equiv (pullAbv i₂)).surjective.range_eq, Set.image_univ]
  exact h

variable (i₁ i₂)

/-- OpenAI's side as an abstract completion of `F` with the pulled-back absolute value. -/
def pkg₁ (h₁ : DenseRange i₁) (hc : 0 < c) (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) :
    AbstractCompletion (WithAbs (pullAbv i₂)) where
  space := L₁
  coe := j₁ i₁ i₂
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := isUniformInducing_j₁ hc hn
  dense := denseRange_j i₁ h₁

/-- The other side as an abstract completion of the same space. -/
def pkg₂ (h₂ : DenseRange i₂) : AbstractCompletion (WithAbs (pullAbv i₂)) where
  space := L₂
  coe := j₂ i₂
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := (isometry_j₂ i₂).isUniformInducing
  dense := denseRange_j (i₂ := i₂) i₂ h₂

variable {i₁ i₂}

/-- The comparison map, a uniform equivalence `L₁ ≃ᵤ L₂`. -/
def compareU (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) (hc : 0 < c)
    (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) : L₁ ≃ᵤ L₂ :=
  (pkg₁ i₁ i₂ h₁ hc hn).compareEquiv (pkg₂ i₂ h₂)

lemma compareU_emb (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) (hc : 0 < c)
    (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) (x : F) : compareU h₁ h₂ hc hn (i₁ x) = i₂ x :=
  (pkg₁ i₁ i₂ h₁ hc hn).compare_coe (pkg₂ i₂ h₂) ((WithAbs.equiv (pullAbv i₂)).symm x)

/-- **Uniqueness of completions.** The ring isomorphism `L₁ ≃+* L₂` over `F`. -/
def completionEquiv (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) (hc : 0 < c)
    (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c) : L₁ ≃+* L₂ :=
  { (compareU h₁ h₂ hc hn).toEquiv with
    map_mul' := fun x y => by
      have hd := denseRange_j (i₂ := i₂) i₁ h₁
      have hu := (compareU h₁ h₂ hc hn).continuous
      refine hd.induction_on₂ (p := fun x y =>
        compareU h₁ h₂ hc hn (x * y) = compareU h₁ h₂ hc hn x * compareU h₁ h₂ hc hn y)
        (isClosed_eq (hu.comp continuous_mul)
          ((hu.comp continuous_fst).mul (hu.comp continuous_snd))) (fun a b => ?_) x y
      have e := fun z => compareU_emb h₁ h₂ hc hn z
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [← map_mul i₁, e, e, e, map_mul]
    map_add' := fun x y => by
      have hd := denseRange_j (i₂ := i₂) i₁ h₁
      have hu := (compareU h₁ h₂ hc hn).continuous
      refine hd.induction_on₂ (p := fun x y =>
        compareU h₁ h₂ hc hn (x + y) = compareU h₁ h₂ hc hn x + compareU h₁ h₂ hc hn y)
        (isClosed_eq (hu.comp continuous_add)
          ((hu.comp continuous_fst).add (hu.comp continuous_snd))) (fun a b => ?_) x y
      have e := fun z => compareU_emb h₁ h₂ hc hn z
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [← map_add i₁, e, e, e, map_add] }

variable (h₁ : DenseRange i₁) (h₂ : DenseRange i₂) (hc : 0 < c) (hn : ∀ x, ‖i₁ x‖ = ‖i₂ x‖ ^ c)

lemma completionEquiv_apply (y : L₁) :
    completionEquiv h₁ h₂ hc hn y = compareU h₁ h₂ hc hn y := rfl

lemma completionEquiv_emb (x : F) : completionEquiv h₁ h₂ hc hn (i₁ x) = i₂ x :=
  compareU_emb h₁ h₂ hc hn x

lemma continuous_completionEquiv : Continuous (completionEquiv h₁ h₂ hc hn) :=
  (compareU h₁ h₂ hc hn).continuous

lemma continuous_completionEquiv_symm : Continuous (completionEquiv h₁ h₂ hc hn).symm :=
  (compareU h₁ h₂ hc hn).symm.continuous

/-- The norms: `‖y‖ = ‖e y‖ ^ c` on all of `L₁`. -/
lemma norm_completionEquiv (y : L₁) : ‖y‖ = ‖completionEquiv h₁ h₂ hc hn y‖ ^ c := by
  have hd := denseRange_j (i₂ := i₂) i₁ h₁
  have hu := continuous_completionEquiv h₁ h₂ hc hn
  refine hd.induction_on (p := fun y => ‖y‖ = ‖completionEquiv h₁ h₂ hc hn y‖ ^ c) y
    (isClosed_eq continuous_norm ((continuous_norm.comp hu).rpow_const fun _ => Or.inr hc.le))
    fun a => ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    completionEquiv_emb]
  exact hn _

lemma norm_le_one_iff (y : L₁) : ‖y‖ ≤ 1 ↔ ‖completionEquiv h₁ h₂ hc hn y‖ ≤ 1 := by
  have h := Real.rpow_le_rpow_iff (norm_nonneg (completionEquiv h₁ h₂ hc hn y)) zero_le_one hc
  rw [Real.one_rpow] at h
  rw [norm_completionEquiv h₁ h₂ hc hn y, h]

end General

/-! ## 2. The finite places -/

section Finite

variable {F : Type} [Field F] [NumberField F]

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges

/-- OpenAI's absolute value with base `b` is Mathlib's (base the norm `N v` of the prime) to the power `logb (N v) b`. -/
lemma adicAbv_eq_rpow (v : FinPlace F) {b N : NNReal} (hb : 1 < b) (hN : 1 < N) (x : F) :
    v.adicAbv hb x = (v.adicAbv hN x) ^ Real.logb N b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast zero_lt_one.trans hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast zero_lt_one.trans hN
  have hN1 : (N : ℝ) ≠ 1 := by exact_mod_cast hN.ne'
  have hc : 0 < Real.logb N b := Real.logb_pos (by exact_mod_cast hN) (by exact_mod_cast hb)
  change ((v.adicAbvDef hb x : NNReal) : ℝ) = ((v.adicAbvDef hN x : NNReal) : ℝ) ^ _
  unfold HeightOneSpectrum.adicAbvDef
  by_cases h0 : v.valuation F x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ h0, WithZeroMulInt.toNNReal_pos_apply _ h0]
    simp [Real.zero_rpow hc.ne']
  · rw [WithZeroMulInt.toNNReal_neg_apply _ h0, WithZeroMulInt.toNNReal_neg_apply _ h0,
      NNReal.coe_zpow, NNReal.coe_zpow]
    set k : ℤ := (WithZero.unzero h0).toAdd
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hN0.le, mul_comm,
      Real.rpow_mul hN0.le, Real.rpow_logb hN0 hN1 hb0]

variable (C : Completions F)

/-- The base of OpenAI's absolute value at `v`, chosen. -/
def base (v : FinPlace F) : NNReal := (C.finiteNorm v).choose

lemma one_lt_base (v : FinPlace F) : 1 < base C v := (C.finiteNorm v).choose_spec.choose

/-- The exponent `c = logb (N v) b` comparing OpenAI's norm at `v` with Mathlib's. -/
def expo (v : FinPlace F) : ℝ :=
  Real.logb (Ideal.absNorm v.asIdeal : NNReal) (base C v)

lemma expo_pos (v : FinPlace F) : 0 < expo C v :=
  Real.logb_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal v)
    (by exact_mod_cast one_lt_base C v)

lemma norm_emb_fin (v : FinPlace F) (x : F) :
    ‖C.emb v x‖ = ‖FinitePlace.embedding v x‖ ^ expo C v := by
  rw [FinitePlace.norm_embedding, (C.finiteNorm v).choose_spec.choose_spec x]
  exact adicAbv_eq_rpow v (one_lt_base C v) (HeightOneSpectrum.one_lt_absNorm_nnreal v) x

lemma denseRange_embedding (v : FinPlace F) :
    DenseRange (FinitePlace.embedding (K := F) v) := by
  have e : ⇑(FinitePlace.embedding (K := F) v) = ⇑(algebraMap F (v.adicCompletion F)) := by
    funext x; rw [FinitePlace.embedding_apply]; rfl
  rw [e]
  exact HeightOneSpectrum.denseRange_algebraMap (K := F) v

/-- **B1 at a finite place.** OpenAI's `C.K v` is Mathlib's `v.adicCompletion F`. -/
def finEquiv (v : FinPlace F) : C.K v ≃+* v.adicCompletion F :=
  completionEquiv (C.dense v) (denseRange_embedding v) (expo_pos C v) (norm_emb_fin C v)

lemma finEquiv_emb (v : FinPlace F) (x : F) :
    finEquiv C v (C.emb v x) = FinitePlace.embedding v x :=
  completionEquiv_emb _ _ _ _ x

lemma norm_finEquiv (v : FinPlace F) (y : C.K v) :
    ‖y‖ = ‖finEquiv C v y‖ ^ expo C v :=
  norm_completionEquiv _ _ _ _ y

lemma continuous_finEquiv (v : FinPlace F) : Continuous (finEquiv C v) :=
  continuous_completionEquiv _ _ _ _

lemma continuous_finEquiv_symm (v : FinPlace F) : Continuous (finEquiv C v).symm :=
  continuous_completionEquiv_symm _ _ _ _

lemma norm_le_one_finEquiv (v : FinPlace F) (y : C.K v) :
    ‖y‖ ≤ 1 ↔ ‖finEquiv C v y‖ ≤ 1 :=
  norm_le_one_iff _ _ _ _ y

lemma mem_integers_iff {L : Type} [NormedField L] [IsUltrametricDist L] (y : L) :
    y ∈ integers L ↔ ‖y‖ ≤ 1 := by
  change NormedField.valuation y ≤ 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

lemma mem_adicCompletionIntegers_iff_norm (v : FinPlace F) (y : v.adicCompletion F) :
    y ∈ v.adicCompletionIntegers F ↔ ‖y‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

/-- The unit balls correspond: `C.ring v` (OpenAI's integers) onto `v.adicCompletionIntegers F`. -/
lemma mem_ring_iff (v : FinPlace F) (y : C.K v) :
    y ∈ C.ring v ↔ finEquiv C v y ∈ v.adicCompletionIntegers F := by
  change y ∈ integers (C.K v.toPlace) ↔ _
  rw [mem_integers_iff, mem_adicCompletionIntegers_iff_norm, norm_le_one_finEquiv]

end Finite

/-! ## 3. The infinite places -/

section Infinite

variable {F : Type} [Field F] [NumberField F]

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges

variable (C : Completions F)

lemma norm_emb_inf (w : InfinitePlace F) (x : F) :
    ‖C.emb w x‖ = ‖algebraMap F w.Completion x‖ ^ (1 : ℝ) := by
  rw [Real.rpow_one, C.archNorm w x, InfinitePlace.Completion.algebraMap_apply,
    InfinitePlace.Completion.norm_coe]
  try rfl

omit [NumberField F] in
lemma denseRange_algebraMap_inf (w : InfinitePlace F) :
    DenseRange (algebraMap F w.Completion) := by
  have h := InfinitePlace.Completion.denseRange_coe (v := w)
  unfold DenseRange at h ⊢
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨WithAbs.toAbs _ x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x.ofAbs, rfl⟩

/-- **B1 at an infinite place.** OpenAI's `C.K w` is Mathlib's `w.Completion`. -/
def infEquiv (w : InfinitePlace F) : C.K w ≃+* w.Completion :=
  completionEquiv (C.dense w) (denseRange_algebraMap_inf w) zero_lt_one (norm_emb_inf C w)

lemma infEquiv_emb (w : InfinitePlace F) (x : F) :
    infEquiv C w (C.emb w x) = algebraMap F w.Completion x :=
  completionEquiv_emb _ _ _ _ x

lemma norm_infEquiv (w : InfinitePlace F) (y : C.K w) : ‖infEquiv C w y‖ = ‖y‖ := by
  rw [norm_completionEquiv (C.dense w) (denseRange_algebraMap_inf w) zero_lt_one
    (norm_emb_inf C w) y, Real.rpow_one]; rfl

lemma continuous_infEquiv (w : InfinitePlace F) : Continuous (infEquiv C w) :=
  continuous_completionEquiv _ _ _ _

lemma continuous_infEquiv_symm (w : InfinitePlace F) : Continuous (infEquiv C w).symm :=
  continuous_completionEquiv_symm _ _ _ _

end Infinite

end RH.CuspBridge

#print axioms RH.CuspBridge.completionEquiv
#print axioms RH.CuspBridge.norm_completionEquiv
#print axioms RH.CuspBridge.finEquiv
#print axioms RH.CuspBridge.finEquiv_emb
#print axioms RH.CuspBridge.norm_finEquiv
#print axioms RH.CuspBridge.mem_ring_iff
#print axioms RH.CuspBridge.infEquiv
#print axioms RH.CuspBridge.infEquiv_emb
#print axioms RH.CuspBridge.norm_infEquiv
