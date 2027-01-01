import Vendor.Whole.Jan01.CuspBridge.WeilTop
import Vendor.Whole.Jan01.CuspBridge.TwistCont
import Vendor.Whole.Jan01.CuspBridge.Twist

/-!
# The cusp bridge, M1 (third part): OpenAI's automorphic quotient and the uniqueness of its invariant measure

Tom, 2027-01-01: "keep going" (M1 item 3 of the B4 report, `dag/plans/2027-01-01_cusp_bridge_plan.md`).

Let `G = MGL n (Adeles C)`, `A : Atlas C n` with `A.Sound`, `0 < n`. OpenAI's quotient is `A.Space = G ⧸ A.center`, the centre
being the rational points times the split scalars `Z x` (`Twist.lean`). Instead of dividing by the split scalars we cut them
off with the norm: `G¹ = {g | A.norm g = 1}` (`G1`) is a closed subgroup containing the rational points (`norm_rational`,
`TwistNorm.lean`), and `g ↦ g · Z(−log ‖g‖ / (n [F:ℚ]))` retracts `G` onto it along the split scalars.

Proved here, with no hypothesis beyond the fields of OpenAI's structures (and `0 < n`):
* `spaceEquiv A hA hn : (G1 A hA ⧸ Γ1 A hA) ≃ᵐ A.Space`, a measurable equivalence, `G¹`-equivariant, where
  `Γ1 = GL_n(F) ∩ G¹`, a countable discrete subgroup of the locally compact, second countable, Hausdorff group `G¹`.
* **`space_invariant_unique`**: any two finite `G`-invariant measures on `A.Space`, the second nonzero, are proportional.
* **`eq_smul_space`**: every finite `G`-invariant measure on `A.Space` is `c • A.space`.
The norm facts `continuous_norm`, `norm_rational`, `anorm_mul`, `norm_scalar` are joined by name from `TwistCont.lean`,
`TwistNorm.lean`; the split scalars `Z`, `Scalar_Z`, `scalar_unique` from `Twist.lean`; uniqueness on `G¹ ⧸ Γ1` is
`Weil.invariant_unique`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.WeilSpace

open NumberField IsDedekindDomain Filter Topology Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}
variable (A : Atlas C n)

/-! ## 1. The norm-one subgroup and the rational points in it -/

/-- `G¹`: the elements of norm one. -/
def G1 (hA : A.Sound) : Subgroup (MGL n (Adeles C)) where
  carrier := {g | A.norm g = 1}
  mul_mem' {a b} ha hb := by
    change A.norm (a * b) = 1
    rw [anorm_mul A hA, show A.norm a = 1 from ha, show A.norm b = 1 from hb, one_mul]
  one_mem' := anorm_one A hA
  inv_mem' {a} ha := by
    have h := anorm_mul A hA a⁻¹ a
    rw [inv_mul_cancel, anorm_one A hA, show A.norm a = 1 from ha, mul_one] at h
    exact h.symm

lemma mem_G1 (hA : A.Sound) {g : MGL n (Adeles C)} : g ∈ G1 A hA ↔ A.norm g = 1 := Iff.rfl

lemma isClosed_G1 (hA : A.Sound) : IsClosed (G1 A hA : Set (MGL n (Adeles C))) :=
  isClosed_eq (continuous_norm A hA) continuous_const

/-- The rational points of norm one, as a subgroup of `G¹`. -/
def Γ1 (hA : A.Sound) : Subgroup (G1 A hA) := A.rational.range.subgroupOf (G1 A hA)

lemma rational_mem_G1 (hA : A.Sound) (γ : MGL n F) : A.rational γ ∈ G1 A hA := norm_rational A hA γ

/-! ## 2. The retraction along the split scalars -/


/-- `n [F : ℚ]`. -/
def dim : ℝ := (n : ℝ) * (Module.finrank ℚ F : ℝ)

lemma dim_pos (hn : 0 < n) : 0 < dim (F := F) (n := n) :=
  mul_pos (by exact_mod_cast hn) (by exact_mod_cast Module.finrank_pos)

/-- The exponent that brings `g` to norm one. -/
def sh (g : MGL n (Adeles C)) : ℝ := -Real.log (A.norm g) / dim (F := F) (n := n)

/-- The retraction `g ↦ g · Z(sh g)`. -/
def r (hA : A.Sound) (g : MGL n (Adeles C)) : MGL n (Adeles C) := g * RH.CuspBridge.Z A hA (sh A g)

lemma norm_Z (hA : A.Sound) (hn : 0 < n) (x : ℝ) : A.norm (RH.CuspBridge.Z (n := n) A hA x) = Real.exp (dim (F := F) (n := n) * x) := by
  rw [norm_scalar A hA hn (Real.exp_pos x) (RH.CuspBridge.Scalar_Z A hA x), ← Real.exp_nat_mul]
  congr 1
  simp [dim]

lemma Z_comm (hA : A.Sound) (x : ℝ) (g : MGL n (Adeles C)) :
    RH.CuspBridge.Z A hA x * g = g * RH.CuspBridge.Z A hA x :=
  Matrix.GeneralLinearGroup.scalar_commute _ g

lemma norm_r (hA : A.Sound) (hn : 0 < n) (g : MGL n (Adeles C)) : A.norm (r A hA g) = 1 := by
  rw [r, anorm_mul A hA, norm_Z A hA hn, sh, mul_div_cancel₀ _ (dim_pos hn).ne', Real.exp_neg,
    Real.exp_log (anorm_pos A hA g)]
  exact mul_inv_cancel₀ (anorm_pos A hA g).ne'

lemma r_of_mem (hA : A.Sound) {g : MGL n (Adeles C)} (hg : g ∈ G1 A hA) : r A hA g = g := by
  rw [r, sh, show A.norm g = 1 from hg, Real.log_one, neg_zero, zero_div, RH.CuspBridge.Z_zero, mul_one]

lemma continuous_r (hA : A.Sound) : Continuous (r A hA) := by
  refine continuous_id.mul ((RH.CuspBridge.continuous_Z A hA).comp ?_)
  exact ((continuous_norm A hA).log fun g => (anorm_pos A hA g).ne').neg.div_const _

lemma Z_mem_center (hA : A.Sound) (x : ℝ) : RH.CuspBridge.Z A hA x ∈ A.center :=
  (hA.center _).2 ⟨1, _, _, Real.exp_pos x, RH.CuspBridge.Scalar_Z A hA x, by rw [map_one, one_mul]⟩

lemma rational_mem_center (hA : A.Sound) (γ : MGL n F) : A.rational γ ∈ A.center :=
  (hA.center _).2 ⟨γ, _, _, Real.exp_pos 0, RH.CuspBridge.Scalar_Z A hA 0, by
    rw [RH.CuspBridge.Z_zero, mul_one]⟩

lemma center_eq (hA : A.Sound) {c : MGL n (Adeles C)} (hc : c ∈ A.center) :
    ∃ γ x, c = A.rational γ * RH.CuspBridge.Z A hA x := by
  obtain ⟨γ, z, a, ha, hz, rfl⟩ := (hA.center c).1 hc
  refine ⟨γ, Real.log a, ?_⟩
  have hz' := RH.CuspBridge.Scalar_Z (n := n) A hA (Real.log a)
  rw [Real.exp_log ha] at hz'
  rw [RH.CuspBridge.scalar_unique A hA hz hz']

lemma r_mul_center (hA : A.Sound) (hn : 0 < n) (g : MGL n (Adeles C)) {c : MGL n (Adeles C)} (hc : c ∈ A.center) :
    ∃ γ, r A hA (g * c) = r A hA g * A.rational γ := by
  obtain ⟨γ, x, rfl⟩ := center_eq A hA hc
  refine ⟨γ, ?_⟩
  have hN : A.norm (g * (A.rational γ * RH.CuspBridge.Z A hA x)) = A.norm g * Real.exp (dim (F := F) (n := n) * x) := by
    rw [anorm_mul A hA, anorm_mul A hA, norm_rational A hA, one_mul, norm_Z A hA hn]
  have hs : sh A (g * (A.rational γ * RH.CuspBridge.Z A hA x)) = sh A g - x := by
    rw [sh, sh, hN, Real.log_mul (anorm_pos A hA g).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hd := (dim_pos (F := F) hn).ne'
    field_simp
    ring
  rw [r, r, hs, show sh A g - x = -x + sh A g by ring, RH.CuspBridge.Z_add, ← RH.CuspBridge.Z_neg,
    mul_assoc g (RH.CuspBridge.Z A hA (sh A g)), Z_comm A hA (sh A g) (A.rational γ)]
  group

lemma sh_mul_of_mem (hA : A.Sound) {h : MGL n (Adeles C)} (hh : h ∈ G1 A hA) (g : MGL n (Adeles C)) :
    sh A (h * g) = sh A g := by
  rw [sh, sh, anorm_mul A hA, show A.norm h = 1 from hh, one_mul]

/-! ## 3. The measurable equivalence `G¹ ⧸ Γ1 ≃ A.Space` -/

/-- `G¹ ⧸ Γ1 → A.Space`. -/
def eFun (hA : A.Sound) : G1 A hA ⧸ Γ1 A hA → A.Space :=
  Quotient.lift (s := QuotientGroup.leftRel (Γ1 A hA))
    (fun h => (QuotientGroup.mk (h : MGL n (Adeles C)) : A.Space)) fun a b hab => by
      refine QuotientGroup.eq.2 ?_
      have h := QuotientGroup.leftRel_apply.1 hab
      obtain ⟨γ, hγ⟩ : ((a⁻¹ * b : G1 A hA) : MGL n (Adeles C)) ∈ A.rational.range := h
      have : (a : MGL n (Adeles C))⁻¹ * b = A.rational γ := by rw [hγ]; rfl
      rw [this]
      exact rational_mem_center A hA γ

/-- `A.Space → G¹ ⧸ Γ1`, through the retraction. -/
def fFun (hA : A.Sound) (hn : 0 < n) : A.Space → G1 A hA ⧸ Γ1 A hA :=
  Quotient.lift (s := QuotientGroup.leftRel A.center)
    (fun g => (QuotientGroup.mk (⟨r A hA g, norm_r A hA hn g⟩ : G1 A hA) : G1 A hA ⧸ Γ1 A hA))
    fun a b hab => by
      refine QuotientGroup.eq.2 ?_
      have hc := QuotientGroup.leftRel_apply.1 hab
      obtain ⟨γ, hγ⟩ := r_mul_center A hA hn a hc
      rw [mul_inv_cancel_left] at hγ
      change ((_ : MGL n (Adeles C))) ∈ A.rational.range
      change (r A hA a)⁻¹ * r A hA b ∈ A.rational.range
      rw [hγ, inv_mul_cancel_left]
      exact ⟨γ, rfl⟩

lemma fFun_eFun (hA : A.Sound) (hn : 0 < n) (y : G1 A hA ⧸ Γ1 A hA) : fFun A hA hn (eFun A hA y) = y := by
  induction y using QuotientGroup.induction_on with
  | H h =>
    change (QuotientGroup.mk (⟨r A hA h, _⟩ : G1 A hA) : G1 A hA ⧸ Γ1 A hA) = QuotientGroup.mk h
    congr 1
    exact Subtype.ext (r_of_mem A hA h.2)

lemma eFun_fFun (hA : A.Sound) (hn : 0 < n) (x : A.Space) : eFun A hA (fFun A hA hn x) = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change (QuotientGroup.mk (r A hA g) : A.Space) = QuotientGroup.mk g
    refine QuotientGroup.eq.2 ?_
    change (g * RH.CuspBridge.Z A hA (sh A g))⁻¹ * g ∈ A.center
    rw [mul_inv_rev, inv_mul_cancel_right, RH.CuspBridge.Z_neg]
    exact Z_mem_center A hA _

lemma fFun_smul (hA : A.Sound) (hn : 0 < n) (h : G1 A hA) (x : A.Space) :
    fFun A hA hn ((h : MGL n (Adeles C)) • x) = h • fFun A hA hn x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk]
    change (QuotientGroup.mk (⟨r A hA (h * g), _⟩ : G1 A hA) : G1 A hA ⧸ Γ1 A hA) =
      h • (QuotientGroup.mk (⟨r A hA g, _⟩ : G1 A hA) : G1 A hA ⧸ Γ1 A hA)
    rw [MulAction.Quotient.smul_mk]
    congr 1
    refine Subtype.ext ?_
    change r A hA (h * g) = h * r A hA g
    rw [r, r, sh_mul_of_mem A hA h.2, mul_assoc]

section Meas

variable [hb : BorelSpace (MGL n (Adeles C))]

lemma measurable_eFun (hA : A.Sound) : Measurable (eFun A hA) :=
  measurable_from_quotient.2 <| (measurable_quotient_mk'' (s := QuotientGroup.leftRel A.center)).comp
    measurable_subtype_coe

lemma measurable_fFun (hA : A.Sound) (hn : 0 < n) : Measurable (fFun A hA hn) := by
  refine measurable_from_quotient.2 ?_
  change Measurable ((QuotientGroup.mk : G1 A hA → G1 A hA ⧸ Γ1 A hA) ∘
    fun g => (⟨r A hA g, norm_r A hA hn g⟩ : G1 A hA))
  exact (measurable_quotient_mk'' (s := QuotientGroup.leftRel (Γ1 A hA))).comp
    ((continuous_r A hA).measurable.subtype_mk)

/-- **`G¹ ⧸ Γ1 ≃ᵐ A.Space`.** -/
def spaceEquiv (hA : A.Sound) (hn : 0 < n) : (G1 A hA ⧸ Γ1 A hA) ≃ᵐ A.Space where
  toFun := eFun A hA
  invFun := fFun A hA hn
  left_inv := fFun_eFun A hA hn
  right_inv := eFun_fFun A hA hn
  measurable_toFun := measurable_eFun A hA
  measurable_invFun := measurable_fFun A hA hn

/-- The transported measure on `G¹ ⧸ Γ1` is `G¹`-invariant. -/
lemma smulInvariant_map (hA : A.Sound) (hn : 0 < n) (μ : Measure A.Space) [SMulInvariantMeasure (MGL n (Adeles C)) A.Space μ] :
    SMulInvariantMeasure (G1 A hA) (G1 A hA ⧸ Γ1 A hA) (μ.map (fFun A hA hn)) where
  measure_preimage_smul h B hB := by
    have hmeas : MeasurableSet ((fun y : G1 A hA ⧸ Γ1 A hA => h • y) ⁻¹' B) :=
      measurable_from_quotient.2 ((measurable_quotient_mk'' (s := QuotientGroup.leftRel (Γ1 A hA))).comp
        (measurable_const_mul h)) hB
    rw [Measure.map_apply (measurable_fFun A hA hn) hmeas, Measure.map_apply (measurable_fFun A hA hn) hB]
    have : fFun A hA hn ⁻¹' ((fun y => h • y) ⁻¹' B) =
        (fun x : A.Space => (h : MGL n (Adeles C)) • x) ⁻¹' (fFun A hA hn ⁻¹' B) := by
      ext x; simp [fFun_smul A hA hn h x]
    rw [this]
    exact measure_preimage_smul μ (h : MGL n (Adeles C)) _

end Meas

/-! ## 4. Uniqueness on `A.Space` -/

lemma countable_mgl_rat : Countable (MGL n F) := by
  have := RH.CuspBridge.countable_numberField' F
  have : Countable (Matrix (Fin n) (Fin n) F) := inferInstanceAs (Countable (Fin n → Fin n → F))
  exact Function.Injective.countable (f := fun g : MGL n F => (g : Matrix (Fin n) (Fin n) F)) Units.val_injective

lemma countable_Γ1 (hA : A.Sound) : Countable (Γ1 A hA) := by
  have := countable_mgl_rat (F := F) (n := n)
  have : Countable (Set.range A.rational) := (Set.countable_range _).to_subtype
  exact Function.Injective.countable
    (f := fun x : Γ1 A hA => (⟨((x : G1 A hA) : MGL n (Adeles C)), x.2⟩ : Set.range A.rational))
    fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))

lemma discrete_Γ1 (hA : A.Sound) : DiscreteTopology (Γ1 A hA) := by
  obtain ⟨W, hW, h1, hγ⟩ := RH.CuspBridge.WeilTop.rational_range_nhd A hA
  rw [discreteTopology_iff_isOpen_singleton_one]
  have hc : Continuous fun x : Γ1 A hA => ((x : G1 A hA) : MGL n (Adeles C)) :=
    continuous_subtype_val.comp continuous_subtype_val
  convert hW.preimage hc using 1
  ext x
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · rintro rfl; exact h1
  · intro hx
    obtain ⟨γ, hγx⟩ : ((x : G1 A hA) : MGL n (Adeles C)) ∈ A.rational.range := x.2
    have h1' := hγ γ (hγx ▸ hx)
    rw [h1', map_one] at hγx
    exact Subtype.ext (Subtype.ext hγx.symm)

/-- **Uniqueness of invariant measures on OpenAI's automorphic quotient**: two finite `G`-invariant measures on
`A.Space`, the second nonzero, are proportional. -/
theorem space_invariant_unique (hA : A.Sound) (hn : 0 < n) (μ₁ μ₂ : Measure A.Space)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [SMulInvariantMeasure (MGL n (Adeles C)) A.Space μ₁] [SMulInvariantMeasure (MGL n (Adeles C)) A.Space μ₂]
    (h₂ : μ₂ ≠ 0) : ∃ c : ℝ≥0, μ₁ = c • μ₂ := by
  have := hA.borel
  have : SecondCountableTopology (MGL n (Adeles C)) := secondCountable_MGL (n := n) C
  have : SecondCountableTopology (G1 A hA) :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have : LocallyCompactSpace (G1 A hA) :=
    (isClosed_G1 A hA).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := countable_Γ1 A hA
  have := discrete_Γ1 A hA
  have := smulInvariant_map A hA hn μ₁
  have := smulInvariant_map A hA hn μ₂
  have hf := measurable_fFun A hA hn
  have he := measurable_eFun A hA
  have back : ∀ μ : Measure A.Space, (μ.map (fFun A hA hn)).map (eFun A hA) = μ := fun μ => by
    rw [Measure.map_map he hf]
    have : eFun A hA ∘ fFun A hA hn = id := funext (eFun_fFun A hA hn)
    rw [this, Measure.map_id]
  have hne : μ₂.map (fFun A hA hn) ≠ 0 := fun h => h₂ (by rw [← back μ₂, h, Measure.map_zero])
  obtain ⟨c, hc⟩ := RH.CuspBridge.Weil.invariant_unique (Γ1 A hA) (μ₂ := μ₂.map (fFun A hA hn))
    (μ₁.map (fFun A hA hn)) hne
  refine ⟨c, ?_⟩
  rw [← back μ₁, hc, Measure.map_smul, back]

/-- **Every finite invariant measure on `A.Space` is a multiple of OpenAI's `A.space`.** -/
theorem eq_smul_space (hA : A.Sound) (hn : 0 < n) (μ : Measure A.Space) [IsFiniteMeasure μ]
    [SMulInvariantMeasure (MGL n (Adeles C)) A.Space μ] : ∃ c : ℝ≥0, μ = c • A.space := by
  have := hA.finite
  have : SMulInvariantMeasure (MGL n (Adeles C)) A.Space A.space :=
    ⟨fun g _ hs => (hA.invariant g).measure_preimage hs.nullMeasurableSet⟩
  exact space_invariant_unique A hA hn μ A.space hA.nonzero

end RH.CuspBridge.WeilSpace

#print axioms RH.CuspBridge.WeilSpace.spaceEquiv
#print axioms RH.CuspBridge.WeilSpace.space_invariant_unique
#print axioms RH.CuspBridge.WeilSpace.eq_smul_space
