import Vendor.Whole.Dec25.EichlerNew.Independent
import Vendor.FLT.Theorems.Thm_UpperHalfPlane_qExpansion_prod
import Vendor.FLT.Theorems.Thm_ModularForm_levelOne_eq_zero_of_lt_order_qExpansion
import Vendor.FLT.Theorems.Thm_UpperHalfPlane_qExpansion_coeff_nat_mul
import Vendor.FLT.Theorems.Thm_Subgroup_IsArithmetic_exists_nat_mem_strictPeriods_conj
import Vendor.FLT.P2M.Sol.S_ModularForm_sturm_bound_Gamma0

/-!
# The open half of Eichler's link, N7: the sharp Sturm bound for cusp forms on `Γ₀(2)`

**What is new here.** The Fermat tree proves its Sturm bound (`ModularForm.sturm_bound_Gamma0`, through
`ModularForm.eq_zero_of_lt_order_qExpansion_of_isArithmetic`) by the norm to level 1: `F = ∏_{q ∈ SL₂(ℤ)/Γ₀(2)} f ∣ q⁻¹`
has `q_M`-order at least that of the factor `q = 1`, `f` itself. For a **cusp form** every factor vanishes at `∞`
(`CuspForm.translate`), and there are three cosets, so at least one more factor contributes order `≥ 1`: the norm has
`q_M`-order `≥ M · ord(f) + 1 > M · ⌊3k/12⌋` as soon as `ord(f) ≥ ⌊3k/12⌋`. Hence

* **`cuspForm_eq_zero_of_coeff_lt`**: a cusp form of weight `k` on `Γ₀(2)` whose coefficients `0, …, ⌊3k/12⌋ − 1` vanish
  is `0` (one coefficient fewer than `cuspForm_eq_zero_of_coeff` of `Independent.lean`);
* **`finrank_le_sharp`**: `dim S_k(Γ₀(2)) ≤ ⌊3k/12⌋ − 1`, and `finrank_le_quarter_sub_one`: `≤ ⌊k/4⌋ − 1` for `k : ℕ`.

The proof follows the Fermat tree's
`P2MW.S_ModularForm_eq_zero_of_lt_order_qExpansion_of_isArithmetic.solution` step by step (its private analyticity
lemma for the factors is re-proved here in five lines, the same proof), with the one added factor.

**Used by name.** The Fermat tree: `Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj`,
`UpperHalfPlane.qExpansion_prod`, `ModularForm.levelOne_eq_zero_of_lt_order_qExpansion`,
`UpperHalfPlane.qExpansion_coeff_nat_mul`, `P2MW.S_ModularForm_sturm_bound_Gamma0.Subgroup.relIndex_map_mapGL_W2D`.
Mathlib: `ModularForm.norm`, `ModularForm.coe_norm`, `ModularForm.norm_eq_zero_iff`, `SlashInvariantForm.quotientFunc`,
`ModularForm.translate`, `CuspForm.translate`, `CuspFormClass.qExpansion_coeff_zero`, `PowerSeries.order_prod`.
`Independent.lean`: `index_Gamma0_two`, `coeffLin`. Part B: `RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two`.

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerNew

open CongruenceSubgroup UpperHalfPlane ModularForm SlashInvariantForm Matrix.SpecialLinearGroup ConjAct
open scoped MatrixGroups ModularForm Pointwise

/-- `Γ₀(2)` in `GL₂(ℝ)`. -/
abbrev G2 : Subgroup (GL (Fin 2) ℝ) := ((Gamma0 2 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem relIndex_G2 : G2.relIndex 𝒮ℒ = 3 := by
  rw [P2MW.S_ModularForm_sturm_bound_Gamma0.Subgroup.relIndex_map_mapGL_W2D, index_Gamma0_two]

/-- **The sharp Sturm bound at level 2.** A cusp form of weight `k` on `Γ₀(2)` whose coefficients `0, …, ⌊3k/12⌋ − 1`
vanish is zero. -/
theorem cuspForm_eq_zero_of_coeff_lt {k : ℤ} (f : CuspForm (Gamma0 2) k)
    (h : ∀ m, m < (k * 3).toNat / 12 → (qExpansion 1 f).coeff m = 0) : f = 0 := by
  obtain ⟨M, hM, hconj⟩ := Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj G2
  have h1 := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  set B := (k * 3).toNat / 12 with hB
  set F := ModularForm.norm 𝒮ℒ f with hF
  have hanalytic : ∀ q : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ, AnalyticAt ℂ (cuspFunction M (quotientFunc f q)) 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ, hγ⟩ := r.2
      have hp : (M : ℝ) ∈ (toConjAct (r.1⁻¹)⁻¹ • G2).strictPeriods := by
        rw [inv_inv, ← hγ]
        exact hconj γ
      exact ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.translate f r.1⁻¹)
        (Nat.cast_pos.mpr hM) hp
  have hzero : ∀ q : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ, (qExpansion M (quotientFunc f q)).coeff 0 = 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ, hγ⟩ := r.2
      have hp : (M : ℝ) ∈ (toConjAct (r.1⁻¹)⁻¹ • G2).strictPeriods := by
        rw [inv_inv, ← hγ]
        exact hconj γ
      exact CuspFormClass.qExpansion_coeff_zero (CuspForm.translate f r.1⁻¹) (Nat.cast_pos.mpr hM) hp
  let _ : Fintype (𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  have hprod : qExpansion M F = ∏ q : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ, qExpansion M (quotientFunc f q) := by
    rw [hF, ModularForm.coe_norm]
    exact UpperHalfPlane.qExpansion_prod Finset.univ fun q _ ↦ hanalytic q
  have hone : quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ) = ⇑f := by
    rw [quotientFunc_mk]
    simp
  have hcard : Nat.card (𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ) = 3 := relIndex_G2
  obtain ⟨q0, hq0⟩ : ∃ q0 : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ, q0 ≠ ⟦1⟧ := by
    apply Fintype.exists_ne_of_one_lt_card
    rw [← Nat.card_eq_fintype_card, hcard]
    norm_num
  -- the factor `q = 1` has order `≥ M · B`
  have hord1 : ((M * B : ℕ) : ℕ∞) ≤ (qExpansion M (quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ))).order := by
    rw [hone]
    refine PowerSeries.nat_le_order _ _ fun n hn ↦ ?_
    have := UpperHalfPlane.qExpansion_coeff_nat_mul one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f h1) (ModularFormClass.holo f)
      (ModularFormClass.bdd_at_infty f) hM n
    rw [mul_one] at this
    rw [this]
    split_ifs with hd
    · exact h _ ((Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact hn))
    · rfl
  -- another factor has order `≥ 1`
  have hord2 : (1 : ℕ∞) ≤ (qExpansion M (quotientFunc f q0)).order := by
    have := PowerSeries.nat_le_order (qExpansion M (quotientFunc f q0)) 1 fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hzero q0
    exact_mod_cast this
  have horder : ((M * B : ℕ) : ℕ∞) < (qExpansion M F).order := by
    rw [hprod, PowerSeries.order_prod]
    have hpair : ∑ q ∈ ({⟦1⟧, q0} : Finset (𝒮ℒ ⧸ G2.subgroupOf 𝒮ℒ)), (qExpansion M (quotientFunc f q)).order ≤
        ∑ q, (qExpansion M (quotientFunc f q)).order :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (Ne.symm hq0)] at hpair
    refine lt_of_lt_of_le ?_ ((add_le_add hord1 hord2).trans hpair)
    exact ENat.lt_add_one_iff (ENat.coe_ne_top _) |>.mpr le_rfl
  have hF0 : F = 0 := by
    refine ModularForm.levelOne_eq_zero_of_lt_order_qExpansion M hM F (lt_of_le_of_lt ?_ horder)
    rw [hcard]
    push_cast
    exact le_rfl
  rw [hF, ModularForm.norm_eq_zero_iff] at hF0
  ext τ
  exact congrFun hF0 τ

/-- **`dim S_k(Γ₀(2)) ≤ ⌊3k/12⌋ − 1`**: the coefficients `1, …, ⌊3k/12⌋ − 1` are an injective linear map. -/
theorem finrank_le_sharp (k : ℤ) : Module.finrank ℂ (CuspForm (Gamma0 2) k) ≤ (k * 3).toNat / 12 - 1 := by
  set B := (k * 3).toNat / 12 - 1
  let L : CuspForm (Gamma0 2) k →ₗ[ℂ] (Fin B → ℂ) :=
    (LinearMap.pi fun i : Fin B => LinearMap.proj (R := ℂ) (φ := fun _ : ℕ => ℂ) (i.1 + 1)) ∘ₗ coeffLin k
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply cuspForm_eq_zero_of_coeff_lt
    intro m hm
    rcases m with _ | m
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
    · have := congrFun hf ⟨m, by omega⟩
      simp only [L, LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply, LinearMap.coe_proj,
        Function.eval, Pi.zero_apply] at this
      exact this
  haveI := CuspForm.finiteDimensional_Gamma0 2 k
  have := LinearMap.finrank_le_finrank_of_injective hL
  rwa [Module.finrank_fin_fun] at this

/-- **`dim S_k(Γ₀(2)) ≤ ⌊k/4⌋ − 1`** for every `k : ℕ`. -/
theorem finrank_le_quarter_sub_one (k : ℕ) : Module.finrank ℂ (CuspForm (Gamma0 2) (k : ℤ)) ≤ k / 4 - 1 := by
  have h := finrank_le_sharp (k : ℤ)
  have e : (k : ℤ) * 3 = ((3 * k : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.toNat_natCast] at h
  omega

end RH.EichlerNew

#print axioms RH.EichlerNew.relIndex_G2
#print axioms RH.EichlerNew.cuspForm_eq_zero_of_coeff_lt
#print axioms RH.EichlerNew.finrank_le_sharp
#print axioms RH.EichlerNew.finrank_le_quarter_sub_one
