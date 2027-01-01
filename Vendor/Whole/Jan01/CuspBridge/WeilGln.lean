import Vendor.Whole.Jan01.CuspBridge.WeilSpace
import GroundTheory.AutomorphicForms.AdelicGLn
import GroundTheory.AutomorphicForms.QuotientMeasure

/-!
# The cusp bridge, M1 (fourth part): gln's automorphic quotient has one invariant probability measure

Tom, 2027-01-01: "keep going" (what the irreducibility assembly of B4 needs: gln's `generated` asks for `L²` approximation
against every invariant probability measure `μ` on `G F n ⧸ RationalTimesCentre F n`).

Let `G = G F n = GL_n(𝔸_F)`, `S` its scalars, `Γ = GL_n(F)`. gln's quotient is `X = G ⧸ (Γ ⊔ S)`. Since `S` is central and
closed, `G' = G ⧸ S` (`PGL_n(𝔸_F)`) is a locally compact, second countable, Hausdorff group, `Γ' = Γ S / S` is a countable
discrete subgroup of it, and `X ≃ᵐ G' ⧸ Γ'` (`glnEquiv`). So `Weil.invariant_unique` applies.

Proved here, for every number field `F` and `0 < n`, with no hypothesis:
* `discrete_Γ'`: `PGL_n(F)` is discrete in `PGL_n(𝔸_F)`, from the discreteness of `F` in `𝔸_F` (Alpöge's
  `discreteTopology_principalSubgroup`) applied to the products `γ_ij (γ⁻¹)_kl`.
* **`gln_invariant_unique`**: two finite `G`-invariant measures on gln's quotient, the second nonzero, are proportional;
  **`isInvariant_eq`**: two invariant probability measures (gln's `IsInvariant`) are equal.
And for `C : Completions F`, `A : Atlas C n` with `A.Sound`:
* `proj A hA : A.Space → G F n ⧸ RationalTimesCentre F n`, OpenAI's quotient onto gln's through `glEquiv`;
* **`isInvariant_eq_pushforward`**: every `μ` with `IsInvariant μ` is `(A.space univ)⁻¹ • A.space.map (proj A hA)`, and
  **`integral_eq_space`**: `∫ f dμ = (A.space univ).toReal⁻¹ * ∫ f ∘ proj dA.space` for every `f`.
Joined by name: Alpöge's `polishSpace_of_locallyCompact`, `AdelicGLn` instances; `glEquiv_center`, `eq_scalar_of_forall`
(`Cusp.lean`); `countable_mgl_rat` (`WeilSpace.lean`); `Weil.invariant_unique`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.WeilGln

open NumberField IsDedekindDomain Filter Topology Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped NNReal ENNReal

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- The Borel structure on gln's group (used only to form the quotient σ-algebras). -/
local instance measG : MeasurableSpace (G F n) := borel _
local instance : BorelSpace (G F n) := ⟨rfl⟩

instance polishG : PolishSpace (G F n) := GroundTheory.Automorphic.polishSpace_of_locallyCompact

/-! ## 1. The scalars and `PGL_n` -/

variable (F n)

/-- gln's scalars. -/
abbrev S : Subgroup (G F n) := (Matrix.GeneralLinearGroup.scalar (Fin n)).range

/-- gln's rational points. -/
abbrev Γ : Subgroup (G F n) := (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F))).range

variable {F n}

instance normal_S : (S F n).Normal where
  conj_mem s hs g := by
    obtain ⟨u, rfl⟩ := hs
    rw [← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
    exact ⟨u, rfl⟩

lemma mem_S_iff (hn : 0 < n) (g : G F n) :
    g ∈ S F n ↔ ∀ i j, g.val i j = if i = j then g.val ⟨0, hn⟩ ⟨0, hn⟩ else 0 := by
  constructor
  · rintro ⟨u, rfl⟩ i j
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, if_pos rfl]
  · intro h
    obtain ⟨u, hu⟩ := RH.CuspBridge.eq_scalar_of_forall g ⟨0, hn⟩ h
    exact ⟨u, hu.symm⟩

lemma isClosed_S (hn : 0 < n) : IsClosed (S F n : Set (G F n)) := by
  have : (S F n : Set (G F n)) = ⋂ i, ⋂ j, {g : G F n | g.val i j = if i = j then g.val ⟨0, hn⟩ ⟨0, hn⟩ else 0} := by
    ext g; simp only [SetLike.mem_coe, mem_iInter, mem_setOf_eq]; exact mem_S_iff hn g
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hij : i = j
  · simp only [hij, if_true]
    exact isClosed_eq (Units.continuous_val.matrix_elem j j) (Units.continuous_val.matrix_elem _ _)
  · simp only [hij, if_false]
    exact isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

/-- `PGL_n(F)` inside `PGL_n(𝔸_F)`. -/
abbrev Γ' : Subgroup (G F n ⧸ S F n) := (Γ F n).map (QuotientGroup.mk' (S F n))

lemma mem_rtc_iff (g : G F n) : g ∈ RationalTimesCentre F n ↔ (g : G F n ⧸ S F n) ∈ Γ' (F := F) (n := n) := by
  change g ∈ Γ F n ⊔ S F n ↔ g ∈ (Γ' (F := F) (n := n)).comap (QuotientGroup.mk' (S F n))
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

lemma countable_Γ' : Countable (Γ' (F := F) (n := n)) := by
  have := RH.CuspBridge.WeilSpace.countable_mgl_rat (F := F) (n := n)
  have : Countable (Set.range ((QuotientGroup.mk' (S F n)).comp
      (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F))))) := (Set.countable_range _).to_subtype
  exact Function.Injective.countable (f := fun x : Γ' (F := F) (n := n) =>
    (⟨(x : G F n ⧸ S F n), by
      obtain ⟨y, ⟨γ, rfl⟩, hy⟩ := Subgroup.mem_map.1 x.2
      exact ⟨γ, hy⟩⟩ : Set.range ((QuotientGroup.mk' (S F n)).comp
      (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F))))))
    fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)

/-! ## 2. `PGL_n(F)` is discrete in `PGL_n(𝔸_F)` -/

/-- An open neighbourhood of `0` in `𝔸_F` meeting `F` only in `0`. -/
lemma exists_V : ∃ V : Set (Ad F), IsOpen V ∧ (0 : Ad F) ∈ V ∧ ∀ x : F, algebraMap F (Ad F) x ∈ V → x = 0 := by
  have hd := GroundTheory.Global.discreteTopology_principalSubgroup F
  obtain ⟨V, hV, hV0⟩ : ∃ V : Set (Ad F), IsOpen V ∧
      (Subtype.val ⁻¹' V : Set (AdeleRing.principalSubgroup (𝓞 F) F)) = {0} :=
    isOpen_induced_iff.1 (isOpen_discrete ({0} : Set (AdeleRing.principalSubgroup (𝓞 F) F)))
  have memV : ∀ y : AdeleRing.principalSubgroup (𝓞 F) F, (y : Ad F) ∈ V ↔ y = 0 := fun y => by
    change y ∈ (Subtype.val ⁻¹' V : Set _) ↔ _
    rw [hV0]; rfl
  refine ⟨V, hV, (memV 0).2 rfl, fun x hx => ?_⟩
  have h := (memV ⟨algebraMap F (Ad F) x, x, rfl⟩).1 hx
  have h' : algebraMap F (Ad F) x = 0 := congrArg Subtype.val h
  exact (AdeleRing.algebraMap_injective (𝓞 F) F) (h'.trans (map_zero _).symm)

/-- The continuous functions `g ↦ g_ij (g⁻¹)_kl`. -/
def pr (i j k l : Fin n) (g : G F n) : Ad F := g.val i j * (g⁻¹).val k l

lemma continuous_pr (i j k l : Fin n) : Continuous (pr (F := F) i j k l) :=
  (Units.continuous_val.matrix_elem i j).mul ((Units.continuous_val.comp continuous_inv).matrix_elem k l)

lemma pr_mul_scalar (i j k l : Fin n) (g : G F n) (u : (Ad F)ˣ) :
    pr i j k l (g * Matrix.GeneralLinearGroup.scalar (Fin n) u) = pr i j k l g := by
  simp only [pr, mul_inv_rev, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have : (Matrix.GeneralLinearGroup.scalar (Fin n) u)⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ := by
    rw [map_inv]
  rw [Matrix.mul_diagonal, this, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
  calc g.val i j * u * (↑u⁻¹ * (g⁻¹).val k l) = g.val i j * (g⁻¹).val k l * (u * ↑u⁻¹) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

lemma pr_rational (i j k l : Fin n) (γ : GL (Fin n) F) :
    pr i j k l (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ) =
      algebraMap F (Ad F) (γ.val i j * (γ⁻¹).val k l) := by
  rw [pr, ← map_inv, map_mul]
  rfl

lemma pr_one (i j k l : Fin n) :
    pr i j k l (1 : G F n) = (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
  simp [pr, Matrix.one_apply]

/-- A rational matrix whose products `γ_ij (γ⁻¹)_kl` are `δ_ij δ_kl` is a scalar. -/
lemma scalar_of_pr (hn : 0 < n) (γ : GL (Fin n) F)
    (h : ∀ i j k l, γ.val i j * (γ⁻¹).val k l = (if i = j then 1 else 0) * (if k = l then 1 else 0)) :
    ∀ i j, γ.val i j = if i = j then γ.val ⟨0, hn⟩ ⟨0, hn⟩ else 0 := by
  set o : Fin n := ⟨0, hn⟩
  have hdiag : ∀ i k, γ.val i i * (γ⁻¹).val k k = 1 := fun i k => by simpa using h i i k k
  have hne : (γ⁻¹).val o o ≠ 0 := fun h0 => by simpa [h0] using hdiag o o
  intro i j
  split_ifs with hij
  · subst hij
    have h1 := hdiag i o
    have h2 := hdiag o o
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  · have := h i j o o
    rw [if_neg hij, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hne

lemma discrete_Γ' (hn : 0 < n) : DiscreteTopology (Γ' (F := F) (n := n)) := by
  obtain ⟨V, hV, h0, hVF⟩ := exists_V (F := F)
  -- `W`: all `pr i j k l g - δ δ` in `V`
  let W : Set (G F n) := ⋂ i, ⋂ j, ⋂ k, ⋂ l,
    {g | pr i j k l g - (if i = j then 1 else 0) * (if k = l then 1 else 0) ∈ V}
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      hV.preimage ((continuous_pr i j k l).sub continuous_const)
  have h1W : (1 : G F n) ∈ W := by
    simp only [W, mem_iInter, mem_setOf_eq, pr_one, sub_self]
    exact fun _ _ _ _ => h0
  have key : ∀ (γ : GL (Fin n) F) (u : (Ad F)ˣ),
      Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ * Matrix.GeneralLinearGroup.scalar (Fin n) u ∈ W →
      Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ ∈ S F n := by
    intro γ u hγ
    have hall : ∀ i j k l, γ.val i j * (γ⁻¹).val k l = (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
      intro i j k l
      have hm := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hγ i) j) k) l
      simp only [mem_setOf_eq, pr_mul_scalar, pr_rational] at hm
      have e : algebraMap F (Ad F) (γ.val i j * (γ⁻¹).val k l) -
          (if i = j then 1 else 0) * (if k = l then 1 else 0) =
          algebraMap F (Ad F) (γ.val i j * (γ⁻¹).val k l - (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
        split_ifs <;> simp
      rw [e] at hm
      exact sub_eq_zero.1 (hVF _ hm)
    rw [mem_S_iff hn]
    intro i j
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply, scalar_of_pr hn γ hall i j]
    split_ifs <;> simp
  rw [discreteTopology_iff_isOpen_singleton_one]
  have hW' : IsOpen (QuotientGroup.mk '' W : Set (G F n ⧸ S F n)) := QuotientGroup.isOpenMap_coe _ hW
  convert hW'.preimage continuous_subtype_val using 1
  ext ⟨x, y, ⟨γ, rfl⟩, rfl⟩
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · intro h
    have hx : (QuotientGroup.mk' (S F n) (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ) : G F n ⧸ S F n) = 1 :=
      congrArg Subtype.val h
    refine ⟨1, h1W, ?_⟩
    rw [QuotientGroup.mk_one]
    exact hx.symm
  · rintro ⟨w, hw, hwx⟩
    refine Subtype.ext ?_
    change (QuotientGroup.mk' (S F n) (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ) : G F n ⧸ S F n) = 1
    obtain ⟨s, hs⟩ : (Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ)⁻¹ * w ∈ S F n :=
      QuotientGroup.eq.1 hwx.symm
    have hw' : w = Matrix.GeneralLinearGroup.map (algebraMap F (Ad F)) γ * Matrix.GeneralLinearGroup.scalar (Fin n) s := by
      rw [hs, mul_inv_cancel_left]
    rw [hw'] at hw
    exact (QuotientGroup.eq_one_iff _).2 (key γ s hw)

/-! ## 3. gln's quotient is `PGL_n(𝔸_F) ⧸ PGL_n(F)` -/

variable (F n) in
/-- gln's automorphic quotient. -/
abbrev X := G F n ⧸ RationalTimesCentre F n

variable (F n) in
/-- `PGL_n(𝔸_F) ⧸ PGL_n(F)`. -/
abbrev Y := (G F n ⧸ S F n) ⧸ Γ' (F := F) (n := n)

/-- `X → Y`. -/
def aFun : X F n → Y F n :=
  Quotient.lift (s := QuotientGroup.leftRel (RationalTimesCentre F n))
    (fun g => (((g : G F n ⧸ S F n)) : Y F n)) fun a b h => QuotientGroup.eq.2 (by
      have := (mem_rtc_iff _).1 (QuotientGroup.leftRel_apply.1 h)
      rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this)

/-- `G ⧸ S → X`. -/
def bS : G F n ⧸ S F n → X F n :=
  Quotient.lift (s := QuotientGroup.leftRel (S F n)) (fun g => (g : X F n)) fun a b h =>
    QuotientGroup.eq.2 (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.1 h))

/-- `Y → X`. -/
def bFun : Y F n → X F n :=
  Quotient.lift (s := QuotientGroup.leftRel (Γ' (F := F) (n := n))) bS fun y₁ y₂ h => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y₂
    have h' := QuotientGroup.leftRel_apply.1 h
    refine QuotientGroup.eq.2 ((mem_rtc_iff _).2 ?_)
    rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv]

lemma bFun_aFun (x : X F n) : bFun (aFun x) = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

lemma aFun_bFun (y : Y F n) : aFun (bFun y) = y := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rfl

lemma aFun_smul (g : G F n) (x : X F n) : aFun (g • x) = (g : G F n ⧸ S F n) • aFun x := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk]
  change (((g * h : G F n) : G F n ⧸ S F n) : Y F n) = (g : G F n ⧸ S F n) • (((h : G F n ⧸ S F n)) : Y F n)
  rw [MulAction.Quotient.smul_mk, QuotientGroup.mk_mul]
  rfl

section Top

variable (hn : 0 < n)

instance : BorelSpace (X F n) := ⟨rfl⟩

lemma measurable_bFun : Measurable (bFun (F := F) (n := n)) :=
  measurable_from_quotient.2 (measurable_from_quotient.2 (QuotientGroup.continuous_mk.measurable))

include hn in
lemma isClosed_rtc : IsClosed (RationalTimesCentre F n : Set (G F n)) := by
  have : IsClosed (S F n : Set (G F n)) := isClosed_S hn
  have : DiscreteTopology (Γ' (F := F) (n := n)) := discrete_Γ' hn
  have hc : IsClosed (Γ' (F := F) (n := n) : Set (G F n ⧸ S F n)) := Subgroup.isClosed_of_discrete
  have : (RationalTimesCentre F n : Set (G F n)) = QuotientGroup.mk ⁻¹' ((Γ' (F := F) (n := n) : Subgroup (G F n ⧸ S F n)) : Set (G F n ⧸ S F n)) := by
    ext g; exact mem_rtc_iff g
  rw [this]
  exact hc.preimage QuotientGroup.continuous_mk

include hn in
lemma borel_X : (borel (X F n)) = MeasurableSpace.map (QuotientGroup.mk : G F n → X F n) measG := by
  have : IsClosed (RationalTimesCentre F n : Set (G F n)) := isClosed_rtc hn
  exact (Continuous.map_borel_eq QuotientGroup.continuous_mk QuotientGroup.mk_surjective).symm

include hn in
lemma measurable_aFun : Measurable (aFun (F := F) (n := n)) := by
  intro s hs
  change MeasurableSet[borel (X F n)] _
  rw [borel_X hn]
  exact ((measurable_quotient_mk'' (s := QuotientGroup.leftRel (Γ' (F := F) (n := n)))).comp
    (measurable_quotient_mk'' (s := QuotientGroup.leftRel (S F n)))) hs

/-- **gln's quotient is `PGL_n(𝔸_F) ⧸ PGL_n(F)`**, measurably. -/
def glnEquiv : X F n ≃ᵐ Y F n where
  toFun := aFun
  invFun := bFun
  left_inv := bFun_aFun
  right_inv := aFun_bFun
  measurable_toFun := measurable_aFun hn
  measurable_invFun := measurable_bFun

include hn in
/-- **Uniqueness of invariant measures on gln's quotient.** -/
theorem gln_invariant_unique (μ₁ μ₂ : Measure (X F n)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [SMulInvariantMeasure (G F n) (X F n) μ₁] [SMulInvariantMeasure (G F n) (X F n) μ₂] (h₂ : μ₂ ≠ 0) :
    ∃ c : ℝ≥0, μ₁ = c • μ₂ := by
  have : IsClosed (S F n : Set (G F n)) := isClosed_S hn
  have := countable_Γ' (F := F) (n := n)
  have := discrete_Γ' (F := F) hn
  have ha := measurable_aFun (F := F) hn
  have hb := measurable_bFun (F := F) (n := n)
  have inv : ∀ (μ : Measure (X F n)) [SMulInvariantMeasure (G F n) (X F n) μ],
      SMulInvariantMeasure (G F n ⧸ S F n) (Y F n) (μ.map aFun) := fun μ _ => ⟨fun y B hB => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hmeas := RH.CuspBridge.Weil.measurable_smul_quot (Γ' (F := F) (n := n)) (g : G F n ⧸ S F n) hB
    rw [Measure.map_apply ha hmeas, Measure.map_apply ha hB]
    have e : aFun ⁻¹' ((fun y : Y F n => (g : G F n ⧸ S F n) • y) ⁻¹' B) = (fun x : X F n => g • x) ⁻¹' (aFun ⁻¹' B) := by
      ext x; simp [aFun_smul g x]
    rw [e]
    exact measure_preimage_smul μ g _⟩
  have := inv μ₁
  have := inv μ₂
  have back : ∀ μ : Measure (X F n), (μ.map aFun).map bFun = μ := fun μ => by
    rw [Measure.map_map hb ha]
    have : bFun ∘ aFun = (id : X F n → X F n) := funext bFun_aFun
    rw [this, Measure.map_id]
  have hne : μ₂.map aFun ≠ 0 := fun h => h₂ (by rw [← back μ₂, h, Measure.map_zero])
  obtain ⟨c, hc⟩ := RH.CuspBridge.Weil.invariant_unique (Γ' (F := F) (n := n)) (μ₂ := μ₂.map aFun)
    (μ₁.map aFun) hne
  exact ⟨c, by rw [← back μ₁, hc, Measure.map_smul, back]⟩

include hn in
/-- **gln's invariant probability measure is unique.** -/
theorem isInvariant_eq {μ₁ μ₂ : Measure (X F n)} (h₁ : IsInvariant μ₁) (h₂ : IsInvariant μ₂) : μ₁ = μ₂ := by
  have := h₁.1; have := h₂.1; have := h₁.2; have := h₂.2
  obtain ⟨c, hc⟩ := gln_invariant_unique hn μ₁ μ₂ (IsProbabilityMeasure.ne_zero μ₂)
  have h1 : (1 : ℝ≥0∞) = c := by
    have := congrArg (fun μ : Measure (X F n) => μ univ) hc
    simpa [measure_univ] using this
  rw [hc, show c = 1 by exact_mod_cast h1.symm, one_smul]

end Top

/-! ## 4. OpenAI's quotient onto gln's, and the comparison of integrals -/

section Proj

variable {C : Completions F} (A : Atlas C n) (hA : A.Sound)

/-- OpenAI's quotient onto gln's, through `glEquiv`. -/
def proj : A.Space → X F n :=
  Quotient.lift (s := QuotientGroup.leftRel A.center) (fun h => (glEquiv C n h : X F n)) fun a b hab =>
    QuotientGroup.eq.2 (by
      rw [← map_inv, ← map_mul]
      exact RH.CuspBridge.glEquiv_center A hA (QuotientGroup.leftRel_apply.1 hab))

lemma proj_smul (g : MGL n (Adeles C)) (y : A.Space) :
    proj A hA (g • y) = glEquiv C n g • proj A hA y := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MulAction.Quotient.smul_mk]
  change ((glEquiv C n (g * h) : G F n) : X F n) = glEquiv C n g • ((glEquiv C n h : G F n) : X F n)
  rw [MulAction.Quotient.smul_mk, map_mul]
  rfl

lemma measurable_proj : Measurable (proj A hA) := by
  have := hA.borel
  exact measurable_from_quotient.2
    ((QuotientGroup.continuous_mk.comp (glEquiv C n).continuous).measurable)

/-- The push-forward of OpenAI's `A.space`, normalised. -/
def pushed : Measure (X F n) := (A.space univ)⁻¹ • A.space.map (proj A hA)

lemma isInvariant_pushed : IsInvariant (pushed A hA) := by
  have := hA.finite
  have hm := measurable_proj A hA
  refine ⟨⟨?_⟩, ⟨fun g B hB => ?_⟩⟩
  · rw [pushed, Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ, preimage_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hA.nonzero) (measure_ne_top _ _)]
  · have hgB : MeasurableSet ((fun x : X F n => g • x) ⁻¹' B) := (continuous_const_smul g).measurable hB
    rw [pushed, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hm hgB, Measure.map_apply hm hB]
    congr 1
    have e : proj A hA ⁻¹' ((fun x => g • x) ⁻¹' B) =
        (fun y : A.Space => (glEquiv C n).symm g • y) ⁻¹' (proj A hA ⁻¹' B) := by
      ext y; simp [proj_smul A hA]
    rw [e]
    exact (hA.invariant _).measure_preimage (hm hB).nullMeasurableSet

include hA in
/-- **Every gln-invariant probability measure is the normalised push-forward of OpenAI's `A.space`.** -/
theorem isInvariant_eq_pushforward (hn : 0 < n) {μ : Measure (X F n)} (hμ : IsInvariant μ) :
    μ = (A.space univ)⁻¹ • A.space.map (proj A hA) :=
  isInvariant_eq hn hμ (isInvariant_pushed A hA)

/-- **The comparison of integrals**: for every invariant probability `μ` on gln's quotient and measurable `f`,
`∫ f dμ = (A.space univ)⁻¹ ∫ f ∘ proj dA.space`. -/
theorem integral_eq_space (hn : 0 < n) {μ : Measure (X F n)} (hμ : IsInvariant μ) {f : X F n → ℂ}
    (hf : Measurable f) :
    ∫ x, f x ∂μ = (A.space univ).toReal⁻¹ • ∫ y, f (proj A hA y) ∂A.space := by
  rw [isInvariant_eq_pushforward A hA hn hμ, integral_smul_measure,
    integral_map (measurable_proj A hA).aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_inv]

end Proj

end RH.CuspBridge.WeilGln

#print axioms RH.CuspBridge.WeilGln.discrete_Γ'
#print axioms RH.CuspBridge.WeilGln.glnEquiv
#print axioms RH.CuspBridge.WeilGln.gln_invariant_unique
#print axioms RH.CuspBridge.WeilGln.isInvariant_eq
#print axioms RH.CuspBridge.WeilGln.isInvariant_eq_pushforward
#print axioms RH.CuspBridge.WeilGln.integral_eq_space
