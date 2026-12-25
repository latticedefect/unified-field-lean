import Vendor.Whole.Dec25.EichlerNew.SharpSturm
import Vendor.Whole.Dec25.EichlerLink.Check

/-!
# The open half of Eichler's link, N8: `k/4 − 1` independent cusp forms of weight `k` on `Γ₀(2)`, from the tree's objects

**What is new here.** Three forms on `Γ₀(2)`, all from objects the tree already has:
* `D` of weight 8, the `n = 6` form of Eichler's link (`RH.EichlerLink.eichler_link_six`): a cusp form with `a(1) = 1`,
  so of order exactly 1 at `∞` (`order_qD`);
* `A` of weight 2, the theta series of the Hurwitz order (`RH.EichlerTheta.eichler_theta_weight_two`, Jacobi's four
  squares on `Γ₀(2)`): `a(m) = #S(m)`, so `A = 1 + 24 q + ⋯` (`order_qA = 0`);
* `B = E₄ − A²` of weight 4, with Mathlib's level-1 `E₄ = 1 + 240 q + ⋯` restricted to `Γ₀(2)` (`toG2`):
  `B = 0 + (240 − 48) q + ⋯ = 192 q + ⋯`, a modular form of order exactly 1 (`order_qB`), not a cusp form.

For weight `k = 8 + 2t` and `j = 0, …, ⌊t/2⌋` the cusp forms `F_j = D · A^{t−2j} · B^j` have order exactly `1 + j` at
`∞` (`order_qF`), so they are linearly independent (`linearIndependent_of_orders`):
* **`finrank_ge`**: `⌊t/2⌋ + 1 ≤ dim S_{8+2t}(Γ₀(2))`, i.e. `⌊k/4⌋ − 1 ≤ dim S_k(Γ₀(2))` for even `k ≥ 8`.

**Used by name.** `RH.EichlerLink.eichler_link_six` (`EichlerLink/Check.lean`), `RH.EichlerLink.IsNormalizedEigenformWt`;
`RH.EichlerTheta.eichler_theta_weight_two` (`EichlerTheta/ThetaForm.lean`), `RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two`;
`RH.DLadder.Four.card_S_one`, `mem_S`, `nrm_eq_zero`; Mathlib: `ModularForm.E₄`, `ModularForm.E₄_qExpansion_coeff_one`,
`EisensteinSeries.E_qExpansion_coeff_zero`, `ModularForm.mul`, `ModularForm.pow`, `CuspForm.mulModularForm`,
`ModularForm.mcast`, `CuspForm.mcast`, `ModularForm.qExpansion_mul`, `ModularForm.qExpansion_mul_coe`,
`ModularForm.qExpansion_pow`, `ModularForm.qExpansion_sub`, `OnePoint.IsCusp.mono`, `PowerSeries.order_mul`,
`PowerSeries.order_pow`, `PowerSeries.order_eq_nat`. `Independent.lean`: `coeffLin`.

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerNew

open CongruenceSubgroup UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

/-! ## Independence from the orders at `∞` -/

/-- **Sequences of pairwise different orders are independent**: if `v j` vanishes below `j + 1` and not at `j + 1`. -/
theorem linearIndependent_of_orders {N : ℕ} (v : Fin N → (ℕ → ℂ)) (hz : ∀ j m, m < j.1 + 1 → v j m = 0)
    (hnz : ∀ j, v j (j.1 + 1) ≠ 0) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  set T := s.filter (fun i => g i ≠ 0) with hTdef
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  set j := T.min' hT with hjdef
  have hjT : j ∈ T := T.min'_mem hT
  have hjs : j ∈ s := (Finset.mem_filter.mp hjT).1
  have hgj : g j ≠ 0 := (Finset.mem_filter.mp hjT).2
  have hc := congrFun hg (j.1 + 1)
  rw [Finset.sum_apply, Finset.sum_eq_single j] at hc
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    exact mul_ne_zero hgj (hnz j) hc
  · intro b hb hbj
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hgb : g b = 0
    · rw [hgb, zero_mul]
    · have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hb, hgb⟩
      have hle : j ≤ b := T.min'_le b hbT
      have hle' : j.1 ≤ b.1 := hle
      have hne : j.1 ≠ b.1 := fun h => hbj (Fin.ext h).symm
      rw [hz b (j.1 + 1) (by omega), mul_zero]
  · intro h
    exact absurd hjs h

/-- Order exactly `n` gives the two facts used. -/
theorem coeff_of_order_eq {P : PowerSeries ℂ} {n : ℕ} (h : P.order = n) :
    (∀ m, m < n → PowerSeries.coeff m P = 0) ∧ PowerSeries.coeff n P ≠ 0 := by
  have := PowerSeries.order_eq_nat.mp h
  exact ⟨fun m hm => this.2 m hm, this.1⟩

/-! ## The three forms -/

theorem G2_le_SL : G2 ≤ 𝒮ℒ := Subgroup.map_le_range _ _

/-- A level-1 modular form as a modular form on `Γ₀(2)`. -/
def toG2 {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm (Gamma0 2) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (G2_le_SL hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono G2_le_SL)

theorem qExpansion_toG2 {k : ℤ} (f : ModularForm 𝒮ℒ k) : qExpansion 1 (toG2 f) = qExpansion 1 f := rfl

theorem card_S_zero : (RH.DLadder.Four.S 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp [RH.DLadder.Four.mem_S, RH.DLadder.Four.nrm_eq_zero]

theorem hΓ2 : (1 : ℝ) ∈ G2.strictPeriods := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two

/-- The coefficients of a modular form on `Γ₀(2)`, as a linear map. -/
def coeffLinM (k : ℤ) : ModularForm (Gamma0 2) k →ₗ[ℂ] (ℕ → ℂ) where
  toFun f m := (qExpansion 1 f).coeff m
  map_add' f g := by
    funext m
    simp only [Pi.add_apply]
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓ2 f g, map_add]
  map_smul' c f := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ2 c f, PowerSeries.coeff_smul, smul_eq_mul]

theorem order_qA (A : ModularForm (Gamma0 2) 2) (hA : ∀ m, (qExpansion 1 A).coeff m = ((RH.DLadder.Four.S m).card : ℂ)) :
    (qExpansion 1 A).order = (0 : ℕ) := by
  refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [hA, card_S_zero]
  norm_num

/-- `B = E₄ − A²` on `Γ₀(2)`. -/
def formB (A : ModularForm (Gamma0 2) 2) : ModularForm (Gamma0 2) 4 :=
  toG2 ModularForm.E₄ - ModularForm.mcast (by norm_num) (A.mul A)

theorem coeff_formB (A : ModularForm (Gamma0 2) 2) (m : ℕ) :
    (qExpansion 1 (formB A)).coeff m = (qExpansion 1 ModularForm.E₄).coeff m - ((qExpansion 1 A) * (qExpansion 1 A)).coeff m := by
  have h := congrFun (map_sub (coeffLinM 4) (toG2 ModularForm.E₄) (ModularForm.mcast (by norm_num) (A.mul A))) m
  simp only [Pi.sub_apply] at h
  change (qExpansion 1 (formB A)).coeff m = _
  rw [show (qExpansion 1 (formB A)).coeff m = coeffLinM 4 (formB A) m from rfl, formB, h]
  change (qExpansion 1 (toG2 ModularForm.E₄)).coeff m - (qExpansion 1 (A.mul A)).coeff m = _
  rw [qExpansion_toG2, ModularForm.qExpansion_mul one_pos hΓ2 A A]

theorem order_qB (A : ModularForm (Gamma0 2) 2) (hA : ∀ m, (qExpansion 1 A).coeff m = ((RH.DLadder.Four.S m).card : ℂ)) :
    (qExpansion 1 (formB A)).order = (1 : ℕ) := by
  have hE0 : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
  have hE1 := ModularForm.E₄_qExpansion_coeff_one
  have hA0 : (qExpansion 1 A).coeff 0 = 1 := by rw [hA, card_S_zero]; norm_num
  have hA1 : (qExpansion 1 A).coeff 1 = 24 := by rw [hA, RH.DLadder.Four.card_S_one]; norm_num
  refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi => ?_⟩
  · rw [coeff_formB, hE1, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hA0, hA1]
    norm_num
  · obtain rfl : i = 0 := by omega
    rw [coeff_formB, hE0, PowerSeries.coeff_mul]
    simp [hA0]

theorem order_qD (D : CuspForm (Gamma0 2) 8) (h1 : (qExpansion 1 D).coeff 1 = 1) :
    (qExpansion 1 D).order = (1 : ℕ) := by
  refine PowerSeries.order_eq_nat.mpr ⟨by rw [h1]; exact one_ne_zero, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  exact CuspFormClass.qExpansion_coeff_zero D one_pos hΓ2

/-! ## The products and the lower bound -/

theorem weight_eq (t j : ℕ) (hj : 2 * j ≤ t) :
    (8 : ℤ) + (((t - 2 * j : ℕ) : ℤ) * 2 + (j : ℤ) * 4) = ((8 + 2 * t : ℕ) : ℤ) := by
  rw [Nat.cast_sub hj]
  push_cast
  ring

/-- `F_j = D · A^{t−2j} · B^j`, a cusp form of weight `8 + 2t` on `Γ₀(2)`. -/
def formF (D : CuspForm (Gamma0 2) 8) (A : ModularForm (Gamma0 2) 2) (t : ℕ) (j : Fin (t / 2 + 1)) :
    CuspForm (Gamma0 2) ((8 + 2 * t : ℕ) : ℤ) :=
  CuspForm.mcast (weight_eq t j.1 (by have := j.2; omega))
    (D.mulModularForm ((A.pow (t - 2 * j.1)).mul ((formB A).pow j.1)))

theorem qExpansion_formF (D : CuspForm (Gamma0 2) 8) (A : ModularForm (Gamma0 2) 2) (t : ℕ) (j : Fin (t / 2 + 1)) :
    qExpansion 1 (formF D A t j) =
      qExpansion 1 D * ((qExpansion 1 A) ^ (t - 2 * j.1) * (qExpansion 1 (formB A)) ^ j.1) := by
  change qExpansion 1 (⇑D * ⇑((A.pow (t - 2 * j.1)).mul ((formB A).pow j.1))) = _
  rw [ModularForm.qExpansion_mul_coe one_pos hΓ2 D, ModularForm.qExpansion_mul one_pos hΓ2,
    ModularForm.qExpansion_pow one_pos hΓ2, ModularForm.qExpansion_pow one_pos hΓ2]

theorem order_qF (D : CuspForm (Gamma0 2) 8) (A : ModularForm (Gamma0 2) 2) (t : ℕ) (j : Fin (t / 2 + 1))
    (hD : (qExpansion 1 D).coeff 1 = 1)
    (hA : ∀ m, (qExpansion 1 A).coeff m = ((RH.DLadder.Four.S m).card : ℂ)) :
    (qExpansion 1 (formF D A t j)).order = ((j.1 + 1 : ℕ) : ℕ∞) := by
  rw [qExpansion_formF, PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_pow,
    PowerSeries.order_pow, order_qD D hD, order_qA A hA, order_qB A hA]
  push_cast
  simp only [smul_zero, nsmul_eq_mul, mul_one, zero_add]
  ring

/-- **The lower bound**: `⌊t/2⌋ + 1 ≤ dim S_{8+2t}(Γ₀(2))`. -/
theorem finrank_ge (t : ℕ) : t / 2 + 1 ≤ Module.finrank ℂ (CuspForm (Gamma0 2) ((8 + 2 * t : ℕ) : ℤ)) := by
  obtain ⟨A, hA⟩ := RH.EichlerTheta.eichler_theta_weight_two
  obtain ⟨-, -, -, g6, hg6, -, -⟩ := RH.EichlerLink.eichler_link_six
  let D : CuspForm (Gamma0 2) 8 := CuspForm.mcast (by norm_num) g6
  have hD : (qExpansion 1 D).coeff 1 = 1 := hg6.qCoeff_one
  have hli : LinearIndependent ℂ (formF D A t) := by
    apply LinearIndependent.of_comp (coeffLin ((8 + 2 * t : ℕ) : ℤ))
    refine linearIndependent_of_orders _ (fun j m hm => ?_) (fun j => ?_)
    · exact (coeff_of_order_eq (order_qF D A t j hD hA)).1 m hm
    · exact (coeff_of_order_eq (order_qF D A t j hD hA)).2
  haveI := CuspForm.finiteDimensional_Gamma0 2 ((8 + 2 * t : ℕ) : ℤ)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

end RH.EichlerNew

#print axioms RH.EichlerNew.linearIndependent_of_orders
#print axioms RH.EichlerNew.order_qB
#print axioms RH.EichlerNew.order_qD
#print axioms RH.EichlerNew.order_qF
#print axioms RH.EichlerNew.finrank_ge
