import Vendor.Whole.Jan01.FibreCount.IsoPoints
import Vendor.FLT.P2M.Sol.S_ModularCurve_exists_orbitMap_cyclicAddSubgroup_places_restrictAlong_heckeAlphaC_heckeBetaC_eq
import Vendor.FLT.P2M.Sol.S_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair

/-!
# The quotient by a subgroup of prime order, with its formula

The Fermat tree's description of the second degeneracy map on moduli places (`BetaLawFull`, `BetaLawVelu`) asks for a
quotient map `E → E/⟨Q⟩` given by Vélu's formula; its theory of rational maps gives a rational quotient map with a dual.
`quotient_package` is one map with both.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open AlgebraicCurve ModularCurve WeierstrassCurve WeierstrassCurve.Affine
open P2MW.S_ModularCurve_exists_orbitMap_cyclicAddSubgroup_places_restrictAlong_heckeAlphaC_heckeBetaC_eq.P2MKcDegenOrbit
open P2MW.S_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair.ModularCurve.RoofCountE7c
  (surjective_and_exists_dual_of_universal)

namespace RH.FibreCount

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- Vélu's map of degree two is the sum formula of the quotient by `⟨(x₀, y₀)⟩`. -/
theorem velu2_formula (E : WeierstrassCurve κ) {x₀ y₀ x y : κ} (h₀ : E.toAffine.Nonsingular x₀ y₀)
    (h : E.toAffine.Nonsingular x y) (hgy : E.veluGy x₀ y₀ = 0) (hx : x ≠ x₀) :
    E.velu2X x₀ y₀ x = x + (((.some x y h : E.toAffine.Point) + .some x₀ y₀ h₀).coordsOrZero.1 - x₀) ∧
      E.velu2Y x₀ y₀ x y = y + (((.some x y h : E.toAffine.Point) + .some x₀ y₀ h₀).coordsOrZero.2 - y₀) := by
  have hd : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have e := (Affine.equation_iff ..).mp h.1
  have e₀ := (Affine.equation_iff ..).mp h₀.1
  have eX : E.toAffine.addX x x₀ ((y - y₀) / (x - x₀)) = x₀ + E.veluGx x₀ y₀ / (x - x₀) := by
    simp only [veluGy] at hgy
    simp only [veluGx, Affine.addX]
    field_simp
    linear_combination e - e₀ + (y - y₀) * hgy
  rw [Point.add_of_X_ne hx]
  simp only [Point.coordsOrZero_some, slope_of_X_ne hx]
  refine ⟨by rw [eX, velu2X]; ring, ?_⟩
  simp only [velu2Y, Affine.addY, Affine.negAddY]
  rw [eX]
  generalize E.veluGx x₀ y₀ = G
  simp only [veluGy] at hgy
  simp only [Affine.negY]
  field_simp
  first
    | linear_combination (x - x₀) ^ 2 * hgy
    | linear_combination (-(x - x₀) ^ 2) * hgy
    | linear_combination (x - x₀) * hgy
    | linear_combination (-(x - x₀)) * hgy
    | linear_combination hgy
    | linear_combination -hgy

/-- The second degeneracy map on a moduli place, with the quotient curve named. -/
theorem beta_full (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (hNℓ : ((N * ℓ : ℕ) : κ) ≠ 0) (E : WeierstrassCurve κ)
    [E.IsElliptic] (Q : E.toAffine.Point) (hQ : addOrderOf Q = ℓ) (A : WeierstrassCurve κ)
    (hA : E.fullKernelQuotient Q ℓ = A) (hΔ : A.Δ ≠ 0) (φ : E.toAffine.Point →+ A.toAffine.Point)
    (hker : φ.ker = AddSubgroup.zmultiples Q)
    (hφ : ∀ P : E.toAffine.Point, P ∉ AddSubgroup.zmultiples Q →
      (φ P).coordsOrZero =
        (P.coordsOrZero.1 + ∑ k ∈ Finset.Icc 1 (ℓ - 1), ((P + k • Q).coordsOrZero.1 - (k • Q).coordsOrZero.1),
         P.coordsOrZero.2 + ∑ k ∈ Finset.Icc 1 (ℓ - 1), ((P + k • Q).coordsOrZero.2 - (k • Q).coordsOrZero.2)))
    (hb : (betaMS κ N ℓ).toRingHom.IsIntegral) (H : CycSub κ E (N * ℓ)) (hQH : Q ∈ H.1) (C'' : CycSub κ A N)
    (hC'' : ∀ T ∈ H.1, φ T ∈ C''.1) :
    (moduliPlace κ (N * ℓ) E H.1).restrictAlong (betaMS κ N ℓ) hb = moduliPlace κ N A C''.1 := by
  subst hA
  exact betaLawFull_modPi κ N ℓ hNℓ E hb H Q hQH hQ hΔ φ hker hφ C'' hC''

/-- **The quotient by `⟨Q⟩`, rational, with a dual, and with the second degeneracy map read on it.** -/
theorem quotient_package (N ℓ : ℕ) [NeZero N] [NeZero ℓ] (hℓ : ℓ.Prime) (hNℓ : ((N * ℓ : ℕ) : κ) ≠ 0)
    (E : WeierstrassCurve κ) [E.IsElliptic] (Q : E.toAffine.Point) (hQ : addOrderOf Q = ℓ) :
    ∃ (A : WeierstrassCurve κ) (_ : A.IsElliptic) (φ : E.toAffine.Point →+ A.toAffine.Point),
      φ ∈ rationalHomSet κ E A ∧ φ.ker = AddSubgroup.zmultiples Q ∧
      (∃ φ' : A.toAffine.Point →+ E.toAffine.Point, φ' ∈ rationalHomSet κ A E ∧
        φ'.comp φ = ℓ • AddMonoidHom.id _ ∧ φ.comp φ' = ℓ • AddMonoidHom.id _) ∧
      ∀ (hb : (betaMS κ N ℓ).toRingHom.IsIntegral) (H : CycSub κ E (N * ℓ)), Q ∈ H.1 →
        ∀ C'' : CycSub κ A N, (∀ T ∈ H.1, φ T ∈ C''.1) →
          (moduliPlace κ (N * ℓ) E H.1).restrictAlong (betaMS κ N ℓ) hb = moduliPlace κ N A C''.1 := by
  have hℓ0 : (ℓ : κ) ≠ 0 := by
    intro h; apply hNℓ; rw [Nat.cast_mul, h, mul_zero]
  have hΔ : (E.fullKernelQuotient Q ℓ).Δ ≠ 0 := fullKernelQuotient_discriminant_ne_zero ℓ E hℓ0 Q hQ
  have hℓQ : ℓ • Q = 0 := by rw [← hQ]; exact addOrderOf_nsmul_eq_zero Q
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hQ
    exact hℓ.one_lt.ne hQ
  rcases hℓ.eq_two_or_odd' with h2 | hodd
  · subst h2
    rcases Q with _ | ⟨x₀, y₀, hns⟩
    · exact absurd rfl hQ0
    have hneg : -(Affine.Point.some x₀ y₀ hns) = Affine.Point.some x₀ y₀ hns := by
      rw [neg_eq_iff_add_eq_zero, ← two_nsmul, hℓQ]
    have hy₀ : E.toAffine.negY x₀ y₀ = y₀ := by
      rw [Affine.Point.neg_some] at hneg
      exact ((Affine.Point.some.injEq _ _ _ _ _ _).mp hneg).2
    have hgy : E.veluGy x₀ y₀ = 0 := E.veluGy_eq_zero_of_negY_eq hy₀
    have hA2 : E.fullKernelQuotient (.some x₀ y₀ hns) 2 = E.veluQuotient2 x₀ y₀ := fullKernelQuotient_two E hns hgy
    have hΔ2 : (E.veluQuotient2 x₀ y₀).Δ ≠ 0 := hA2 ▸ hΔ
    obtain ⟨π, hπcoe, hπrat, ⟨π', hπ', hd1, hd2⟩, -⟩ :=
      exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul hℓ0 E hns.1 hgy hΔ2
    have hπapp : ∀ P : E.toAffine.Point, π P = veluPointMap2 hℓ0 hns.1 hgy hΔ2 P := fun P => by rw [hπcoe]
    have hx_of : ∀ (x y : κ) (h : E.toAffine.Nonsingular x y),
        (.some x y h : E.toAffine.Point) ∉ AddSubgroup.zmultiples (Affine.Point.some x₀ y₀ hns) → x ≠ x₀ := by
      rintro x y h hP rfl
      apply hP
      have hy : y = y₀ := by
        rcases eq_or_ne y (E.toAffine.negY x y₀) with h1 | h1
        · rw [h1, hy₀]
        · exact Affine.Y_eq_of_Y_ne h.1 hns.1 rfl h1
      subst hy
      exact AddSubgroup.mem_zmultiples _
    have hπQ : π (.some x₀ y₀ hns) = 0 := by
      rw [hπapp]; exact veluPointMap2_some_of_eq hℓ0 hns.1 hgy hΔ2 hns rfl
    have hπker : π.ker = AddSubgroup.zmultiples (Affine.Point.some x₀ y₀ hns) := by
      refine le_antisymm ?_ ((AddSubgroup.zmultiples_le_of_mem) hπQ)
      intro P hP
      rw [AddMonoidHom.mem_ker] at hP
      by_contra hPQ
      rcases P with _ | ⟨x, y, h⟩
      · exact hPQ (zero_mem _)
      · rw [hπapp] at hP
        exact Affine.Point.some_ne_zero _ ((veluPointMap2_some_of_ne hℓ0 hns.1 hgy hΔ2 h (hx_of x y h hPQ)).symm.trans hP)
    refine ⟨E.veluQuotient2 x₀ y₀, ⟨isUnit_iff_ne_zero.mpr hΔ2⟩, π, hπrat, hπker, ⟨π', hπ', hd1, hd2⟩, ?_⟩
    intro hb H hQH C'' hC''
    refine beta_full N 2 hNℓ E _ hQ _ hA2 hΔ2 π hπker ?_ hb H hQH C'' hC''
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd (zero_mem _) hP
    · have hx := hx_of x y h hP
      obtain ⟨e1, e2⟩ := velu2_formula E hns h hgy hx
      rw [hπapp, veluPointMap2_some_of_ne hℓ0 hns.1 hgy hΔ2 h hx]
      simp only [show Finset.Icc 1 (2 - 1) = {1} from rfl, Finset.sum_singleton, one_nsmul, Point.coordsOrZero_some]
      exact Prod.ext e1 e2
  · have hℓ2 : ℓ ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) even_two
    have hℓn : ℓ = 2 * (ℓ / 2) + 1 := (Nat.two_mul_div_two_add_one_of_odd hodd).symm
    have hQ' : addOrderOf Q = 2 * (ℓ / 2) + 1 := hQ.trans hℓn
    have hAv : E.fullKernelQuotient Q ℓ = E.veluQuotient (E.oddOrderSummingSet Q (ℓ / 2)) := by
      have h := fullKernelQuotient_eq_veluQuotient_oddOrderSummingSet E Q (ℓ / 2) hQ'
      rwa [← hℓn] at h
    have hΔv : (E.veluQuotient (E.oddOrderSummingSet Q (ℓ / 2))).Δ ≠ 0 := hAv ▸ hΔ
    have hell : (E.veluQuotient (E.oddOrderSummingSet Q (ℓ / 2))).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔv⟩
    obtain ⟨φ, hker, hφ⟩ := exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed E hℓ hℓ2 hℓ0 Q hQ
    obtain ⟨hφrat, huniv⟩ :=
      veluPointHom_mem_rationalHomSet_and_exists_mem_rationalHomSet_comp_eq E (ℓ / 2) Q hQ' φ hker hφ
    obtain ⟨-, φ', hφ', h1, h2⟩ := surjective_and_exists_dual_of_universal E
      (E.veluQuotient (E.oddOrderSummingSet Q (ℓ / 2))) hℓ hℓ0 Q hQ φ hφrat hker
      (fun V _ α hα hαQ => huniv V α hα hαQ)
    refine ⟨_, hell, φ, hφrat, hker, ⟨φ', hφ', h1, h2⟩, ?_⟩
    intro hb H hQH C'' hC''
    exact betaLawVelu_modPi κ N ℓ hNℓ E hb H (ℓ / 2) Q hℓn hQH hQ' hΔv φ hker hφ C'' hC''

end RH.FibreCount
