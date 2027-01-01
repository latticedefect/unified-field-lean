import Vendor.Whole.Jan01.CuspBridge.IrredGen
import Vendor.Whole.Jan01.CuspBridge.AlpogeSpace
import Vendor.Whole.Jan01.CuspBridge.IrredCusp

/-!
# The cusp bridge, B4 irreducibility (T3): `L²(A.space)` is Alpöge's `L²(Γ₁\G¹)`, equivariantly

Tom, 2027-01-01: "we have it, build it, connect it" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

For every number field `F`, `C`, `A : Atlas C n` with `A.Sound`, `0 < n`:
* `exists_haar_map`: there is a Haar measure `μ` on `normOneGL F n` with `A.space.map (alpogeEquiv A hA hn) =
  quotientMeasure Γ₁ μ` exactly (from `AlpogeSpace.map_space_eq`, scaling Haar by the constant: `quotientMeasure_smul`);
* `tr A hA hn μ hμ : Lp ℂ 2 A.space →ₗᵢ[ℂ] Lp ℂ 2 (quotientMeasure Γ₁ μ)`, composition with `alpogeEquiv⁻¹`, a linear
  **isometry** (`tr_apply` a.e.);
* **`tr_transl`**, **`tr_rho0`**: for `h ∈ G¹` (where the twist `‖h‖^{it}` is `1`),
  `tr (rho0 t h w) = rightRegularRep (normOneEquiv h) (tr w)`: OpenAI's action on `G¹` is Alpöge's right regular action.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.Irred

open NumberField IsDedekindDomain Filter Topology Function Set MeasureTheory
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open RH.CuspBridge RH.CuspBridge.WeilSpace RH.CuspBridge.AlpogeSpace
open scoped NNReal

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

lemma quotientMeasure_smul (μ : Measure (normOneGL F n)) (c : ℝ≥0) :
    quotientMeasure (rationalGLOne F n) (c • μ) = c • quotientMeasure (rationalGLOne F n) μ := by
  unfold quotientMeasure
  rw [Measure.restrict_smul, Measure.map_smul]

variable (A : Atlas C n) (hA : A.Sound) (hn : 0 < n)

/-- **A Haar measure on `G¹` whose quotient measure is exactly OpenAI's `A.space`.** -/
theorem exists_haar_map : ∃ μ : Measure (normOneGL F n), μ.IsHaarMeasure ∧
    A.space.map (alpogeEquiv A hA hn) = quotientMeasure (rationalGLOne F n) μ := by
  obtain ⟨c, hc, h⟩ := map_space_eq A hA hn (Measure.haar : Measure (normOneGL F n))
  exact ⟨c • Measure.haar, Measure.IsHaarMeasure.nnreal_smul _ hc.ne', by rw [h, quotientMeasure_smul]⟩

variable (μ : Measure (normOneGL F n)) [μ.IsHaarMeasure]
  (hμ : A.space.map (alpogeEquiv A hA hn) = quotientMeasure (rationalGLOne F n) μ)

include hμ in
lemma mp_alpoge : MeasurePreserving (alpogeEquiv A hA hn) A.space (quotientMeasure (rationalGLOne F n) μ) :=
  ⟨(alpogeEquiv A hA hn).measurable, hμ⟩

include hμ in
lemma mp_alpoge_symm :
    MeasurePreserving (alpogeEquiv A hA hn).symm (quotientMeasure (rationalGLOne F n) μ) A.space :=
  (mp_alpoge A hA hn μ hμ).symm _

/-- **The transport**, `w ↦ w ∘ alpogeEquiv⁻¹`, a linear isometry. -/
def tr : Lp ℂ 2 A.space →ₗᵢ[ℂ] Lp ℂ 2 (quotientMeasure (rationalGLOne F n) μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (alpogeEquiv A hA hn).symm (mp_alpoge_symm A hA hn μ hμ)

lemma tr_apply (w : Lp ℂ 2 A.space) :
    tr A hA hn μ hμ w =ᵐ[quotientMeasure (rationalGLOne F n) μ] fun y => w ((alpogeEquiv A hA hn).symm y) :=
  Lp.coeFn_compMeasurePreserving w _

lemma tr_injective : Function.Injective (tr A hA hn μ hμ) := (tr A hA hn μ hμ).injective

lemma symm_rightMul (h : G1 A hA) (y : RightCosetSpace (rationalGLOne F n)) :
    (alpogeEquiv A hA hn).symm (rightMul (rationalGLOne F n) (normOneEquiv A hA h) y) =
      ((h : MGL n (Adeles C)))⁻¹ • (alpogeEquiv A hA hn).symm y := by
  apply (alpogeEquiv A hA hn).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have := alpogeEquiv_smul A hA hn h⁻¹ ((alpogeEquiv A hA hn).symm y)
  rw [Subgroup.coe_inv, map_inv, inv_inv, MeasurableEquiv.apply_symm_apply] at this
  exact this.symm

/-- **OpenAI's translation on `G¹` is Alpöge's right regular action.** -/
theorem tr_transl (h : G1 A hA) (w : Lp ℂ 2 A.space) :
    tr A hA hn μ hμ (transl A hA (h : MGL n (Adeles C)) w) =
      rightRegularRep (rationalGLOne F n) μ (normOneEquiv A hA h) (tr A hA hn μ hμ w) := by
  haveI := isFiniteMeasure_quotientMeasure (K := F) (n := n) μ
  refine Lp.ext ?_
  have hq := (mp_alpoge_symm A hA hn μ hμ).quasiMeasurePreserving
  have hr := (measurePreserving_rightMul (Γ := rationalGLOne F n) μ (normOneEquiv A hA h)).quasiMeasurePreserving
  filter_upwards [tr_apply A hA hn μ hμ (transl A hA (h : MGL n (Adeles C)) w),
    hq.ae_eq_comp (coeFn_transl A hA (h : MGL n (Adeles C)) w),
    coeFn_rightRegularRep (rationalGLOne F n) μ (normOneEquiv A hA h) (tr A hA hn μ hμ w),
    hr.ae_eq_comp (tr_apply A hA hn μ hμ w)] with y h1 h2 h3 h4
  rw [h1, h3]
  have h2' : (transl A hA (h : MGL n (Adeles C)) w) ((alpogeEquiv A hA hn).symm y) =
      w (((h : MGL n (Adeles C)))⁻¹ • (alpogeEquiv A hA hn).symm y) := h2
  have h4' : (tr A hA hn μ hμ w) (rightMul (rationalGLOne F n) (normOneEquiv A hA h) y) =
      w ((alpogeEquiv A hA hn).symm (rightMul (rationalGLOne F n) (normOneEquiv A hA h) y)) := h4
  rw [h2', h4', symm_rightMul]

/-- On `G¹` the twist is `1`, so `rho0 = transl`. -/
lemma rho0_of_G1 (t : ℝ) (h : G1 A hA) (w : Lp ℂ 2 A.space) :
    rho0 A hA t (h : MGL n (Adeles C)) w = transl A hA (h : MGL n (Adeles C)) w := by
  have h1 : A.norm (h : MGL n (Adeles C)) = 1 := (mem_G1 A hA).1 h.2
  unfold rho0
  rw [h1, Complex.ofReal_one, Complex.one_cpow, inv_one, one_smul]
  rfl

/-- **T3: OpenAI's action on `G¹`, transported, is Alpöge's right regular representation.** -/
theorem tr_rho0 (t : ℝ) (h : G1 A hA) (w : Lp ℂ 2 A.space) :
    tr A hA hn μ hμ (rho0 A hA t (h : MGL n (Adeles C)) w) =
      rightRegularRep (rationalGLOne F n) μ (normOneEquiv A hA h) (tr A hA hn μ hμ w) := by
  rw [rho0_of_G1]
  exact tr_transl A hA hn μ hμ h w

end RH.CuspBridge.Irred

end

#print axioms RH.CuspBridge.Irred.exists_haar_map
#print axioms RH.CuspBridge.Irred.tr_transl
#print axioms RH.CuspBridge.Irred.tr_rho0
