-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/DimGenCongLevels/NormReduction.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.DimGenCongLevels.FiniteDimensional  -- PORT: was `public import SpherePacking.ModularForms.DimGenCongLevels.FiniteDimensional`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.DimGenCongLevels.AuxLemmas  -- PORT: was `public import SpherePacking.ModularForms.DimGenCongLevels.AuxLemmas`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Norm reduction for `q`-coefficients

This file sets up the group-theoretic data and auxiliary factors used in the norm argument for
`dim_gen_cong_levels`.

In particular, it defines the cusp width at `∞` for a finite-index subgroup and the product
`restProd` of the nontrivial slash translates which appears in the norm formula.

## Main definitions
* `SpherePacking.ModularForms.NormReduction.G`
* `SpherePacking.ModularForms.NormReduction.Q`
* `SpherePacking.ModularForms.NormReduction.cuspWidth`
* `SpherePacking.ModularForms.NormReduction.restProd`
-/

namespace SpherePacking.ModularForms.NormReduction

open scoped MatrixGroups
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section
variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- View a subgroup `Γ ≤ SL(2,ℤ)` as a subgroup of `GL(2,ℝ)` via the standard coercion. -/
@[reducible] def G (Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ) :=  -- PORT: dropped `@[expose]`, dropped `public`
  (Γ : Subgroup (GL (Fin 2) ℝ))

/-- The quotient indexing the factors in the norm product. -/
@[reducible] def Q (Γ : Subgroup SL(2, ℤ)) : Type :=  -- PORT: dropped `@[expose]`, dropped `public`
  𝒮ℒ ⧸ ((G Γ).subgroupOf 𝒮ℒ)

/-- `G Γ` is an arithmetic subgroup when `Γ` has finite index. -/
lemma instIsArithmetic (Γ : Subgroup SL(2, ℤ)) (hΓ : Subgroup.index Γ ≠ 0) :  -- PORT: dropped `public`
    (G Γ).IsArithmetic := by
  simpa [G] using (Subgroup.isArithmetic_iff_finiteIndex (Γ := Γ)).2 ⟨hΓ⟩

/-- The strict width at `∞` for the subgroup `G Γ`. -/
noncomputable def cuspWidth : ℝ := (G Γ).strictWidthInfty  -- PORT: dropped `public`

/-- The cusp width `cuspWidth` is positive. -/
lemma cuspWidth_pos (Γ : Subgroup SL(2, ℤ)) (hΓ : Subgroup.index Γ ≠ 0) :  -- PORT: dropped `public`
    0 < cuspWidth (Γ := Γ) := by
  letI := instIsArithmetic Γ hΓ
  simpa [cuspWidth] using Subgroup.strictWidthInfty_pos (𝒢 := G Γ)

/-- The cusp width belongs to the strict period set of `G Γ`. -/
lemma cuspWidth_mem_strictPeriods (Γ : Subgroup SL(2, ℤ)) :  -- PORT: dropped `public`
    cuspWidth (Γ := Γ) ∈ (G Γ).strictPeriods := by
  simpa [cuspWidth] using Subgroup.strictWidthInfty_mem_strictPeriods (𝒢 := G Γ)

/-- The cusp width belongs to the strict period set of the full level-one group `𝒮ℒ`. -/
lemma cuspWidth_mem_strictPeriods_levelOne (Γ : Subgroup SL(2, ℤ)) :  -- PORT: dropped `public`
    cuspWidth (Γ := Γ) ∈ ((𝒮ℒ : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  have hle : G Γ ≤ 𝒮ℒ := by
    simpa [G] using (Subgroup.map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ) (H := Γ))
  have h : cuspWidth (Γ := Γ) ∈ (G Γ).strictPeriods := cuspWidth_mem_strictPeriods (Γ := Γ)
  exact (Subgroup.mem_strictPeriods_iff).2 (hle ((Subgroup.mem_strictPeriods_iff).1 h))

section BoundedFactors

lemma quotientFunc_isBoundedAtImInfty
    (Γ : Subgroup SL(2, ℤ)) (hΓ : Subgroup.index Γ ≠ 0) (f : ModularForm (G Γ) k) (q : Q Γ) :
    IsBoundedAtImInfty (SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) (k := k) f q) := by
  haveI : (G Γ).IsArithmetic := instIsArithmetic Γ hΓ
  refine Quotient.inductionOn q fun ⟨_, ⟨γ, rfl⟩⟩ => ?_
  simpa [SlashInvariantForm.quotientFunc_mk, ModularForm.SL_slash, G] using!
    (ModularFormClass.bdd_at_infty_slash (f := f) (Γ := G Γ) (k := k) (g := γ⁻¹))

/-- The product of all nontrivial quotient factors appearing in the norm formula.

This is the product of `SlashInvariantForm.quotientFunc` over `Q Γ`, excluding the identity coset.
-/
noncomputable def restProd (Γ : Subgroup SL(2, ℤ))  -- PORT: dropped `@[expose]`, dropped `public`
    [(G Γ).IsFiniteRelIndex 𝒮ℒ]
    (f : ModularForm (G Γ) k) :
    ℍ → ℂ := by
  letI : Fintype (Q Γ) := Fintype.ofFinite (Q Γ)
  letI : DecidableEq (Q Γ) := Classical.decEq _
  exact (Finset.univ.erase (⟦(1 : 𝒮ℒ)⟧ : Q Γ)).prod fun q =>
    SlashInvariantForm.quotientFunc (ℋ := 𝒮ℒ) (𝒢 := G Γ) (k := k) f q

/-- The product `restProd` is bounded at `Im z → ∞`. -/
lemma restProd_isBoundedAtImInfty  -- PORT: dropped `public`
    (Γ : Subgroup SL(2, ℤ)) [(G Γ).IsFiniteRelIndex 𝒮ℒ]
    (hΓ : Subgroup.index Γ ≠ 0)
    (f : ModularForm (G Γ) k) :
    IsBoundedAtImInfty (restProd (k := k) (Γ := Γ) f) := by
  haveI : (G Γ).IsArithmetic := instIsArithmetic Γ hΓ
  letI : Fintype (Q Γ) := Fintype.ofFinite (Q Γ)
  letI : DecidableEq (Q Γ) := Classical.decEq _
  let s : Finset (Q Γ) := Finset.univ.erase (⟦(1 : 𝒮ℒ)⟧ : Q Γ)
  simpa [IsBoundedAtImInfty, restProd, s] using!
    (Filter.BoundedAtFilter.prod (l := atImInfty) (s := s) fun q _ => by
      simpa [IsBoundedAtImInfty] using quotientFunc_isBoundedAtImInfty (k := k) Γ hΓ f q)

end BoundedFactors

end

end SpherePacking.ModularForms.NormReduction

end SPPort  -- PORT: see the namespace line
