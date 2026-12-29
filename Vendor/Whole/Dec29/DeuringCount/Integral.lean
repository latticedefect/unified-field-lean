import Vendor.Whole.Dec29.DeuringCount.LiftAll

/-!
# Isomorphisms of good-reduction models are integral, and reduce

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

Let `A` be a valuation subring of a field `L` in which `2` and `3` are units, and `W₁, W₂` Weierstrass curves over `A`
with unit discriminants (good reduction).

* **`exists_integral_variableChange`**: every change of variables `γ` over `L` with `γ • W₁ = W₂` (over `L`) comes from
  one over `A`: `Δ₂ = u⁻¹² Δ₁` makes `u` a unit of `A`, and `a₁, a₂, a₃` give `2s, 3r, 2t ∈ A`;
* **`reduceHom_equivOfVariableChangeEq`**: the reduction map commutes with the point maps of an integral change of
  variables and of its reduction.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve IsLocalRing
open P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringTransport
  (equivOfVariableChangeEq_zero equivOfVariableChangeEq_some)

namespace RH.DeuringCount

section Integral

variable {L : Type*} [Field L] {A : ValuationSubring L}

theorem valuation_eq_one_of_pow {w : L} {d : Aˣ} (hw : w ^ 12 = ((d : A) : L)) : A.valuation w = 1 := by
  have h1 : A.valuation w ^ 12 = 1 := by
    rw [← map_pow, hw]; exact A.valuation_unit d
  rcases lt_trichotomy (A.valuation w) 1 with h | h | h
  · exfalso
    have : A.valuation w ^ 12 < 1 := pow_lt_one₀ zero_le' h (by norm_num)
    rw [h1] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have : 1 < A.valuation w ^ 12 := one_lt_pow₀ h (by norm_num)
    rw [h1] at this; exact lt_irrefl _ this

theorem inv_mem_of_isUnit {n : A} (h : IsUnit n) : ((n : L))⁻¹ ∈ A := by
  have e : (((h.unit⁻¹ : Aˣ) : A) : L) = ((n : L))⁻¹ := by
    have h1 : ((h.unit⁻¹ : Aˣ) : A) * n = 1 := by
      have := h.unit.inv_mul
      rwa [IsUnit.unit_spec] at this
    have h2 : (((h.unit⁻¹ : Aˣ) : A) : L) * (n : L) = 1 := by exact_mod_cast congrArg Subtype.val h1
    have hn : (n : L) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
    field_simp
    exact h2
  rw [← e]; exact SetLike.coe_mem _

/-- **A change of variables between good-reduction models is integral.** -/
theorem exists_integral_variableChange (W₁ W₂ : WeierstrassCurve A) (hΔ₁ : IsUnit W₁.Δ) (hΔ₂ : IsUnit W₂.Δ)
    (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A)) (γ : VariableChange L)
    (hγ : γ • W₁.map A.subtype = W₂.map A.subtype) :
    ∃ γA : VariableChange A, γA.map A.subtype = γ ∧ γA • W₁ = W₂ := by
  set u : L := (γ.u : L) with hu
  have hu0 : u ≠ 0 := γ.u.ne_zero
  set w : L := u⁻¹ with hw
  have hwu : w * u = 1 := inv_mul_cancel₀ hu0
  have hΔ : w ^ 12 * (W₁.Δ : L) = (W₂.Δ : L) := by
    have := congrArg WeierstrassCurve.Δ hγ
    rw [variableChange_Δ, map_Δ, map_Δ] at this
    simpa [hw, hu, inv_pow] using this
  have hΔ1 : (W₁.Δ : L) ≠ 0 := by
    intro h0
    have : W₁.Δ = 0 := Subtype.ext h0
    rw [this] at hΔ₁; exact not_isUnit_zero hΔ₁
  set d : Aˣ := hΔ₂.unit * hΔ₁.unit⁻¹
  have hdA : (d : A) * W₁.Δ = W₂.Δ := by
    have e1 : ((hΔ₁.unit⁻¹ : Aˣ) : A) * W₁.Δ = 1 := by
      have := hΔ₁.unit.inv_mul
      rwa [IsUnit.unit_spec] at this
    simp only [d, Units.val_mul]
    rw [mul_assoc, e1, mul_one, IsUnit.unit_spec]
  have hd : w ^ 12 = ((d : A) : L) := by
    have h' : ((d : A) : L) * (W₁.Δ : L) = (W₂.Δ : L) := by exact_mod_cast congrArg Subtype.val hdA
    apply mul_right_cancel₀ hΔ1
    rw [hΔ, h']
  have hv := valuation_eq_one_of_pow hd
  have hwA : w ∈ A := (A.valuation_le_one_iff w).1 hv.le
  have huA : u ∈ A := by
    have e : u = w⁻¹ := by rw [hw, inv_inv]
    rw [e]
    refine (A.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, hv, inv_one]
  have e2A : ((2 : A) : L) = 2 := map_ofNat A.subtype 2
  have e3A : ((3 : A) : L) = 3 := map_ofNat A.subtype 3
  have h2L : (2 : L)⁻¹ ∈ A := by
    have := inv_mem_of_isUnit (L := L) h2
    rwa [e2A] at this
  have h3L : (3 : L)⁻¹ ∈ A := by
    have := inv_mem_of_isUnit (L := L) h3
    rwa [e3A] at this
  have h2ne : (2 : L) ≠ 0 := by
    intro h0
    have := inv_mem_of_isUnit (L := L) h2
    rw [e2A, h0, inv_zero] at this
    have hu2 : IsUnit ((2 : A) : L) := h2.map A.subtype
    rw [e2A, h0] at hu2
    exact not_isUnit_zero hu2
  have h3ne : (3 : L) ≠ 0 := by
    intro h0
    have hu3 : IsUnit ((3 : A) : L) := h3.map A.subtype
    rw [e3A, h0] at hu3
    exact not_isUnit_zero hu3
  -- the coefficients
  have e1 := congrArg WeierstrassCurve.a₁ hγ
  have e2 := congrArg WeierstrassCurve.a₂ hγ
  have e3 := congrArg WeierstrassCurve.a₃ hγ
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, map_a₁, map_a₂, map_a₃,
    ValuationSubring.coe_subtype, Units.val_inv_eq_inv_val] at e1 e2 e3
  rw [← hu, ← hw] at e1 e2 e3
  have ha₁ : ((W₁.a₁ : A) : L) ∈ A := SetLike.coe_mem _
  have hb₁ : ((W₂.a₁ : A) : L) ∈ A := SetLike.coe_mem _
  have ha₂ : ((W₁.a₂ : A) : L) ∈ A := SetLike.coe_mem _
  have hb₂ : ((W₂.a₂ : A) : L) ∈ A := SetLike.coe_mem _
  have ha₃ : ((W₁.a₃ : A) : L) ∈ A := SetLike.coe_mem _
  have hb₃ : ((W₂.a₃ : A) : L) ∈ A := SetLike.coe_mem _
  have hs : γ.s ∈ A := by
    have e1' : (2 : L) * γ.s = u * W₂.a₁ - W₁.a₁ := by
      rw [← e1]; linear_combination (-((W₁.a₁ : L) + 2 * γ.s)) * hwu
    have e : γ.s = (2 : L)⁻¹ * (u * W₂.a₁ - W₁.a₁) := by rw [← e1']; field_simp
    rw [e]
    exact mul_mem h2L (sub_mem (mul_mem huA hb₁) ha₁)
  have hr : γ.r ∈ A := by
    have e2' : (3 : L) * γ.r = u ^ 2 * W₂.a₂ - W₁.a₂ + γ.s * W₁.a₁ + γ.s ^ 2 := by
      rw [← e2]
      linear_combination (-((W₁.a₂ : L) - γ.s * W₁.a₁ + 3 * γ.r - γ.s ^ 2)) * (w * u + 1) * hwu
    have e : γ.r = (3 : L)⁻¹ * (u ^ 2 * W₂.a₂ - W₁.a₂ + γ.s * W₁.a₁ + γ.s ^ 2) := by
      rw [← e2']; field_simp
    rw [e]
    exact mul_mem h3L (add_mem (add_mem (sub_mem (mul_mem (pow_mem huA 2) hb₂) ha₂)
      (mul_mem hs ha₁)) (pow_mem hs 2))
  have ht : γ.t ∈ A := by
    have e3' : (2 : L) * γ.t = u ^ 3 * W₂.a₃ - W₁.a₃ - γ.r * W₁.a₁ := by
      rw [← e3]
      linear_combination (-((W₁.a₃ : L) + γ.r * W₁.a₁ + 2 * γ.t)) * ((w * u) ^ 2 + w * u + 1) * hwu
    have e : γ.t = (2 : L)⁻¹ * (u ^ 3 * W₂.a₃ - W₁.a₃ - γ.r * W₁.a₁) := by
      rw [← e3']; field_simp
    rw [e]
    exact mul_mem h2L (sub_mem (sub_mem (mul_mem (pow_mem huA 3) hb₃) ha₃) (mul_mem hr ha₁))
  let uA : Aˣ := ⟨⟨u, huA⟩, ⟨w, hwA⟩, Subtype.ext (by show u * w = 1; rw [mul_comm]; exact hwu),
    Subtype.ext (by show w * u = 1; exact hwu)⟩
  let γA : VariableChange A := ⟨uA, ⟨γ.r, hr⟩, ⟨γ.s, hs⟩, ⟨γ.t, ht⟩⟩
  have hmap : γA.map A.subtype = γ := by
    rcases γ with ⟨u', r, s, t⟩
    simp only [VariableChange.map]
    congr 1
    exact Units.ext rfl
  refine ⟨γA, hmap, ?_⟩
  apply WeierstrassCurve.map_injective A.subtype_injective
  show (γA • W₁).map A.subtype = W₂.map A.subtype
  rw [← map_variableChange, hmap, hγ]

end Integral

section Reduce

variable {L : Type*} [Field L] {A : ValuationSubring L} [DecidableEq L] [DecidableEq (ResidueField A)]

theorem pt_congr {K : Type*} [Field K] {V : Affine K} {x₁ x₂ y₁ y₂ : K} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : V.Nonsingular x₁ y₁} {h₂ : V.Nonsingular x₂ y₂} :
    Affine.Point.some x₁ y₁ h₁ = Affine.Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

theorem reduceHom_eq_reducePoint {W : WeierstrassCurve A} (hΔ : (W.map (residue A)).Δ ≠ 0)
    (P : (W.map A.subtype).toAffine.Point) : reduceHom hΔ P = reducePoint hΔ P := rfl

/-- **Reduction commutes with an integral change of variables.** -/
theorem reduceHom_equivOfVariableChangeEq {W₁ W₂ : WeierstrassCurve A}
    (hΔ₁ : (W₁.map (residue A)).Δ ≠ 0) (hΔ₂ : (W₂.map (residue A)).Δ ≠ 0) (γA : VariableChange A)
    (hL : γA.map A.subtype • W₁.map A.subtype = W₂.map A.subtype)
    (hκ : γA.map (residue A) • W₁.map (residue A) = W₂.map (residue A))
    (Q : (W₂.map A.subtype).toAffine.Point) :
    reduceHom hΔ₁ (Affine.Point.equivOfVariableChangeEq hL Q) =
      Affine.Point.equivOfVariableChangeEq hκ (reduceHom hΔ₂ Q) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show reduceHom hΔ₁ (Affine.Point.equivOfVariableChangeEq hL 0) =
      Affine.Point.equivOfVariableChangeEq hκ (reduceHom hΔ₂ 0)
    rw [equivOfVariableChangeEq_zero, map_zero, map_zero, equivOfVariableChangeEq_zero]
  · rw [equivOfVariableChangeEq_some hL h]
    have hX : Affine.vcX (γA.map A.subtype) x = ((γA.u : A) : L) ^ 2 * x + (γA.r : L) := by
      simp [Affine.vcX, VariableChange.map]
    have hY : Affine.vcY (γA.map A.subtype) x y =
        ((γA.u : A) : L) ^ 3 * y + ((γA.u : A) : L) ^ 2 * (γA.s : L) * x + (γA.t : L) := by
      simp [Affine.vcY, VariableChange.map]
    have hu : ((γA.u : A) : L) ∈ A := SetLike.coe_mem _
    have huinv : (((γA.u⁻¹ : Aˣ) : A) : L) ∈ A := SetLike.coe_mem _
    have hu1 : (((γA.u⁻¹ : Aˣ) : A) : L) * ((γA.u : A) : L) = 1 := by
      exact_mod_cast congrArg Subtype.val γA.u.inv_mul
    by_cases hx : x ∈ A
    · have hx' : Affine.vcX (γA.map A.subtype) x ∈ A := by
        rw [hX]; exact add_mem (mul_mem (pow_mem hu 2) hx) (SetLike.coe_mem _)
      have hy : y ∈ A := Affine.Y_mem_of_X_mem W₂ h.1 hx
      rw [reduceHom_eq_reducePoint, reduceHom_eq_reducePoint, reducePoint_some_of_mem _ _ hx', reducePoint_some_of_mem _ _ hx, equivOfVariableChangeEq_some hκ]
      refine pt_congr ?_ ?_
      · rw [A.residue_eq_of_coe_eq hx' (v := γA.u ^ 2 * ⟨x, hx⟩ + γA.r) (by rw [hX]; push_cast; rfl)]
        simp [Affine.vcX, VariableChange.map]
      · have hy' : Affine.vcY (γA.map A.subtype) x y ∈ A := by
          rw [hY]
          exact add_mem (add_mem (mul_mem (pow_mem hu 3) hy) (mul_mem (mul_mem (pow_mem hu 2)
            (SetLike.coe_mem _)) hx)) (SetLike.coe_mem _)
        rw [A.residue_eq_of_coe_eq hy'
          (v := γA.u ^ 3 * ⟨y, hy⟩ + γA.u ^ 2 * γA.s * ⟨x, hx⟩ + γA.t) (by rw [hY]; push_cast; rfl)]
        simp [Affine.vcY, VariableChange.map]
    · have hx' : Affine.vcX (γA.map A.subtype) x ∉ A := by
        intro hmem
        apply hx
        have e : x = (((γA.u⁻¹ : Aˣ) : A) : L) ^ 2 * (Affine.vcX (γA.map A.subtype) x - γA.r) := by
          rw [hX]
          linear_combination (-x) * (((γA.u⁻¹ : Aˣ) : A) * ((γA.u : A) : L) + 1) * hu1
        rw [e]
        exact mul_mem (pow_mem huinv 2) (sub_mem hmem (SetLike.coe_mem _))
      rw [reduceHom_eq_reducePoint, reduceHom_eq_reducePoint, reducePoint_some_of_notMem _ _ hx', reducePoint_some_of_notMem _ _ hx]
      exact (equivOfVariableChangeEq_zero hκ).symm

end Reduce

end RH.DeuringCount
