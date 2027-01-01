import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_Point_vcInvFun_add
import Vendor.FLT.Definitions.Def_WeierstrassCurve_VariableChangePointEquiv

/-!
# A rational isomorphism of elliptic curves is a change of variables, on the points

The Fermat tree proves that two elliptic curves with rational maps inverse to each other differ by a change of variables
(`WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet`): it gives the change of variables and
says nothing about the points. Here the change of variables is the given map on every point
(`exists_variableChange_points`). It is what lets a level structure be carried along an isomorphism
(`Vendor/Whole/Jan01/FibreCount/EveryLevel.lean`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet.WeierstrassCurve.RationalHomInverse

namespace RH.FibreCount

variable {κ : Type*} [Field κ] [DecidableEq κ]

/-- The change of variables `γ` on points, as a homomorphism. -/
def vcHom (γ : VariableChange κ) (W : WeierstrassCurve κ) : W.toAffine.Point →+ (γ • W).toAffine.Point where
  toFun := Point.vcInvFun γ W.toAffine
  map_zero' := rfl
  map_add' := WeierstrassCurve.Affine.Point.vcInvFun_add γ W

/-- Two homomorphisms out of an infinite group that agree off a finite set are equal. -/
theorem hom_eq_of_finite {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Infinite A] (u v : A →+ B)
    (h : {P | u P ≠ v P}.Finite) : u = v := by
  ext P
  have h2 : ((fun R => P - R) ⁻¹' {P | u P ≠ v P}).Finite :=
    h.preimage (sub_right_injective.injOn)
  obtain ⟨R, hR⟩ := (h.union h2).infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hR
  have h3 : u R = v R := not_not.mp hR.1
  have h4 : u (P - R) = v (P - R) := not_not.mp hR.2
  have : P = R + (P - R) := by abel
  rw [this, map_add, map_add, h3, h4]

/-- A homomorphism given by the formula of `γ` off finitely many abscissae is `γ` on every point. -/
theorem heq_of_formula (γ : VariableChange κ) (W W' : WeierstrassCurve κ) (hγ : γ • W = W')
    [Infinite W.toAffine.Point] (u : W.toAffine.Point →+ W'.toAffine.Point) (S : Set W.toAffine.Point)
    (hS : S.Finite)
    (h : ∀ (x y : κ) (hxy : W.toAffine.Nonsingular x y), (.some x y hxy : W.toAffine.Point) ∉ S →
      ∃ h', u (.some x y hxy) = .some (vcXInv γ x) (vcYInv γ x y) h') (P : W.toAffine.Point) :
    HEq (Point.vcInvFun γ W.toAffine P) (u P) := by
  subst hγ
  have : vcHom γ W = u := by
    refine hom_eq_of_finite _ _ (hS.subset ?_)
    intro Q hQ
    by_contra hQS
    apply hQ
    rcases Q with _ | ⟨x, y, hxy⟩
    · exact (map_zero u).symm
    · obtain ⟨h', e⟩ := h x y hxy hQS
      rw [e]
      rfl
  rw [← this]
  exact HEq.rfl

/-- **A rational isomorphism of elliptic curves is a change of variables, on every point.** -/
theorem exists_variableChange_points [IsAlgClosed κ] (W W' : WeierstrassCurve κ) [W.IsElliptic] [W'.IsElliptic]
    (u : W.toAffine.Point →+ W'.toAffine.Point) (hu : u ∈ WeierstrassCurve.rationalHomSet κ W W')
    (u' : W'.toAffine.Point →+ W.toAffine.Point) (hu' : u' ∈ WeierstrassCurve.rationalHomSet κ W' W)
    (h : u'.comp u = AddMonoidHom.id _) (h' : u.comp u' = AddMonoidHom.id _) :
    ∃ γ : VariableChange κ, γ • W = W' ∧ ∀ P, HEq (Point.vcInvFun γ W.toAffine P) (u P) := by
  have : (W.baseChange κ).IsElliptic := (inferInstance : (W.map (algebraMap κ κ)).IsElliptic)
  have : (W'.baseChange κ).IsElliptic := (inferInstance : (W'.map (algebraMap κ κ)).IsElliptic)
  have hc : ∀ P, u' (u P) = P := fun P => DFunLike.congr_fun h P
  have hc' : ∀ Q, u (u' Q) = Q := fun Q => DFunLike.congr_fun h' Q
  have hinj : Function.Injective u := Function.LeftInverse.injective hc
  have hinj' : Function.Injective u' := Function.LeftInverse.injective hc'
  obtain ⟨pX, qX, pY, qY, B, hB, hrep⟩ :=
    WeierstrassCurve.exists_polynomial_rep_of_injective_of_mem_rationalHomSet κ W W' u hu hinj
  obtain ⟨pX', qX', pY', qY', B', hB', hrep'⟩ :=
    WeierstrassCurve.exists_polynomial_rep_of_injective_of_mem_rationalHomSet κ W' W u' hu' hinj'
  obtain ⟨hqX, hpX, hqY, hqY0, hpY⟩ :=
    shapes (k := κ) (W := W) (W' := W') (u := u) (u' := u') hinj hinj' hc hc' hB hrep hB' hrep'
  set α : κ := pX.coeff 1 with hα_def
  set r : κ := pX.coeff 0 with hr_def
  set β : κ := qY.coeff 0 with hβ_def
  set σ : κ := pY.coeff 1 with hσ_def
  set t : κ := pY.coeff 0 with ht_def
  have hα : α ≠ 0 := by
    intro h0
    have h1 : pX.leadingCoeff = 0 := by rw [leadingCoeff, hpX]; exact h0
    rw [leadingCoeff_eq_zero] at h1
    rw [h1, natDegree_zero] at hpX
    exact zero_ne_one hpX
  have hβ : β ≠ 0 := by
    intro h0
    apply hqY
    rw [eq_C_of_natDegree_eq_zero hqY0, ← hβ_def, h0, map_zero]
  have hXev : ∀ x y : κ, pX.eval x + qX.eval x * y = α * x + r := by
    intro x y
    rw [hqX, eval_zero, zero_mul, add_zero, eval_eq_of_natDegree_le_one hpX.le]
  have hYev : ∀ x y : κ, pY.eval x + qY.eval x * y = β * y + σ * x + t := by
    intro x y
    have h2 : qY.eval x = β := by rw [eq_C_of_natDegree_eq_zero hqY0, eval_C]
    rw [eval_eq_of_natDegree_le_one hpY, h2]
    ring
  have hrel := eq_zero_of_eval_eq_zero (W.baseChange κ).toAffine hB
    (p := C (β ^ 2 - α ^ 3) * X ^ 3
      + C (σ ^ 2 + W'.a₁ * α * σ - 3 * α ^ 2 * r - W'.a₂ * α ^ 2 + β ^ 2 * W.a₂) * X ^ 2
      + C (2 * σ * t + W'.a₁ * (α * t + r * σ) + W'.a₃ * σ - 3 * α * r ^ 2 - 2 * W'.a₂ * α * r - W'.a₄ * α
          + β ^ 2 * W.a₄) * X
      + C (t ^ 2 + W'.a₁ * r * t + W'.a₃ * t - r ^ 3 - W'.a₂ * r ^ 2 - W'.a₄ * r - W'.a₆ + β ^ 2 * W.a₆))
    (q := C (2 * β * σ + W'.a₁ * α * β - β ^ 2 * W.a₁) * X
      + C (2 * β * t + W'.a₁ * r * β + W'.a₃ * β - β ^ 2 * W.a₃))
    (fun x y hxy hx => by
      obtain ⟨h1, -⟩ := hrep x y hxy hx
      have hE' : (pY.eval x + qY.eval x * y) ^ 2 + W'.a₁ * (pX.eval x + qX.eval x * y) * (pY.eval x + qY.eval x * y)
          + W'.a₃ * (pY.eval x + qY.eval x * y) = (pX.eval x + qX.eval x * y) ^ 3
          + W'.a₂ * (pX.eval x + qX.eval x * y) ^ 2 + W'.a₄ * (pX.eval x + qX.eval x * y) + W'.a₆ :=
        (Affine.equation_iff ..).mp h1.left
      rw [hXev, hYev] at hE'
      have hE : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
        (Affine.equation_iff ..).mp hxy.left
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
      linear_combination hE' - β ^ 2 * hE)
  obtain ⟨M3, M2, M1, M0, L1, L0⟩ := coeffs_eq_zero_of_eq_zero hrel.1 hrel.2
  obtain ⟨μ, hμ, hαμ, hβμ⟩ : ∃ μ : κ, μ ≠ 0 ∧ α = μ ^ 2 ∧ β = μ ^ 3 := by
    refine ⟨β / α, div_ne_zero hβ hα, ?_, ?_⟩
    · field_simp; linear_combination -M3
    · field_simp; linear_combination -M3
  clear_value α r β σ t
  subst hαμ hβμ
  have h3 : μ ^ 3 ≠ 0 := pow_ne_zero 3 hμ
  have L1' : 2 * σ + W'.a₁ * μ ^ 2 - μ ^ 3 * W.a₁ = 0 := by
    apply mul_left_cancel₀ h3; linear_combination L1
  have L0' : 2 * t + W'.a₁ * r + W'.a₃ - μ ^ 3 * W.a₃ = 0 := by
    apply mul_left_cancel₀ h3; linear_combination L0
  let γ : VariableChange κ := ⟨(Units.mk0 μ hμ)⁻¹, -r / μ ^ 2, -σ / μ ^ 3, (σ * r - μ ^ 2 * t) / μ ^ 5⟩
  have huγ : ((γ.u⁻¹ : κˣ) : κ) = μ := by
    show (((Units.mk0 μ hμ)⁻¹)⁻¹ : κˣ) = (μ : κ)
    rw [inv_inv, Units.val_mk0]
  have hγ : γ • W = W' := by
    ext
    · simp only [variableChange_a₁, huγ]; simp only [γ]; field_simp
      linear_combination (-1 : κ) * L1'
    · simp only [variableChange_a₂, huγ]; simp only [γ]; field_simp
      linear_combination M2 - σ * L1'
    · simp only [variableChange_a₃, huγ]; simp only [γ]; field_simp
      linear_combination -μ ^ 2 * L0' + r * L1'
    · simp only [variableChange_a₄, huγ]; simp only [γ]; field_simp
      linear_combination μ ^ 2 * M1 - 2 * r * M2 - σ * μ ^ 2 * L0' - (μ ^ 2 * t - 2 * r * σ) * L1'
    · simp only [variableChange_a₆, huγ]; simp only [γ]; field_simp
      linear_combination μ ^ 4 * M0 - μ ^ 2 * r * M1 + r ^ 2 * M2
        + r * (μ ^ 2 * t - σ * r) * L1' - μ ^ 2 * (μ ^ 2 * t - σ * r) * L0'
  have : Infinite W.toAffine.Point := infinite_point (k := κ) W
  refine ⟨γ, hγ, heq_of_formula γ W W' hγ u _ (finite_not_good (k := κ) W hB) fun x y hxy hS => ?_⟩
  have hxB : x ∉ B := by
    obtain ⟨x₁, y₁, h₁, e, hx₁⟩ := not_not.mp hS
    rw [(Affine.Point.some.inj e).1]
    exact hx₁
  obtain ⟨h1, e⟩ := hrep x y hxy hxB
  have ex : pX.eval x + qX.eval x * y = vcXInv γ x := by
    rw [hXev, vcXInv, huγ]; simp only [γ]; field_simp; ring
  have ey : pY.eval x + qY.eval x * y = vcYInv γ x y := by
    rw [hYev, vcYInv, huγ]; simp only [γ]; field_simp; ring
  have key : ∀ (a b : κ) (_ : pX.eval x + qX.eval x * y = a) (_ : pY.eval x + qY.eval x * y = b),
      ∃ h', u (.some x y hxy) = (.some a b h' : W'.toAffine.Point) := by
    rintro _ _ rfl rfl
    exact ⟨h1, e⟩
  exact key _ _ ex ey

end RH.FibreCount

#print axioms RH.FibreCount.exists_variableChange_points
