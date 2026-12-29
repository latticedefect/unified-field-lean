import Vendor.Whole.Dec29.WeilModel.Affine

/-!
# `𝔽_q` is algebraically closed in the function field of an elliptic curve

For `W` elliptic over a finite field `k`, an element `c` of the function field `L = Frac k[W]` algebraic over `k` lies in
a finite field, so `c^Q = c` for some `Q ≥ 2`. It is integral over `k[x]`, so it lies in `k[W]` (a Dedekind domain,
the integral closure of `k[x]`: `coordinateRingEquivIntegers`), `c = p(x) + q(x) y`. Mathlib's degree of the norm,
`deg N(p + q y) = max (2 deg p, 2 deg q + 3)` (`CoordinateRing.degree_norm_smul_basis`), is multiplied by `Q` under
`c ↦ c^Q`, so it is `0`: `q = 0` and `p` is a constant.

* **`mem_range_of_isIntegral`**: an element of `L` integral over `k` is in `k`;
* **`separableClosure_eq_bot`**: `separableClosure k L = ⊥` (the input of Stacks 054Q for geometric irreducibility).
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Polynomial WeierstrassCurve.Affine
open scoped Polynomial.Bivariate IntermediateField

namespace RH.WeilModel

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-- **An element of `k[W]` with `r^Q = r`, `Q ≥ 2`, is a constant.** -/
theorem coordinate_mem_range_of_pow_eq (r : W.toAffine.CoordinateRing) (Q : ℕ) (hQ : 2 ≤ Q) (hr : r ^ Q = r) :
    ∃ a : k, r = algebraMap k _ a := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq r
  by_cases h0 : p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  set N := Algebra.norm k[X] (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) with hNdef
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  have hpow : N ^ Q = N := by rw [hNdef, ← map_pow, hr]
  have hnat : N.natDegree = 0 := by
    have h := congrArg natDegree hpow
    rw [natDegree_pow] at h
    rcases Nat.eq_zero_or_pos N.natDegree with h' | h'
    · exact h'
    · nlinarith
  have hdeg0 : N.degree = 0 := by rw [degree_eq_natDegree hN, hnat]; rfl
  rw [hNdef, CoordinateRing.degree_norm_smul_basis] at hdeg0
  have hq : q = 0 := by
    by_contra hq
    have h3 : (3 : WithBot ℕ) ≤ 2 • q.degree + 3 := by
      rw [degree_eq_natDegree hq, nsmul_eq_mul]
      exact_mod_cast (by omega : 3 ≤ 2 * q.natDegree + 3)
    have := (le_max_right (2 • p.degree) (2 • q.degree + 3)).trans_eq hdeg0
    exact absurd (h3.trans this) (by decide)
  subst hq
  have hp : p.degree ≤ 0 := by
    have h := (le_max_left (2 • p.degree) (2 • (0 : k[X]).degree + 3)).trans_eq hdeg0
    by_cases hp0 : p = 0
    · rw [hp0, degree_zero]; exact bot_le
    rw [degree_eq_natDegree hp0] at h ⊢
    have h' : ((2 • p.natDegree : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by simpa using h
    have h'' : 2 • p.natDegree ≤ 0 := WithBot.coe_le_coe.mp h'
    have : p.natDegree = 0 := by simp at h''; omega
    rw [this]; rfl
  obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_degree_le_zero hp⟩
  refine ⟨a, ?_⟩
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

variable [W.IsElliptic]

/-- **`k` is algebraically closed in the function field of `W`** (`k` finite). -/
theorem mem_range_of_isIntegral [Finite k] (c : FF W) (hc : IsIntegral k c) : ∃ a : k, c = algebraMap k (FF W) a := by
  -- `c` lies in the finite field `k⟮c⟯`, so `c ^ #k⟮c⟯ = c`
  have : FiniteDimensional k k⟮c⟯ := IntermediateField.adjoin.finiteDimensional hc
  have : Finite k⟮c⟯ := Module.finite_of_finite k
  let _ : Fintype k⟮c⟯ := Fintype.ofFinite _
  set Q := Fintype.card k⟮c⟯
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have hcQ : c ^ Q = c := by
    have := congrArg Subtype.val (FiniteField.pow_card (IntermediateField.AdjoinSimple.gen k c))
    simpa using this
  -- `c` is integral over `k[x]`, so it comes from `k[W]`
  have hA : c ∈ AChart W := (mem_AChart_iff W c).mpr ((mem_integralClosure_iff k[X] (FF W)).mpr hc.tower_top)
  set r := chartEquivCoordinate W ⟨c, hA⟩
  have hrc : algebraMap W.toAffine.CoordinateRing (FF W) r = c := by
    rw [← coe_chartEquivCoordinate_symm, AlgEquiv.symm_apply_apply]
  have hrQ : r ^ Q = r := IsFractionRing.injective W.toAffine.CoordinateRing (FF W) (by rw [map_pow, hrc, hcQ])
  obtain ⟨a, ha⟩ := coordinate_mem_range_of_pow_eq W r Q hQ hrQ
  exact ⟨a, by rw [← hrc, ha, ← IsScalarTower.algebraMap_apply]⟩

/-- **`separableClosure k L = ⊥`** for the function field `L` of `W` over a finite field. -/
theorem separableClosure_eq_bot [Finite k] : separableClosure k (FF W) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨a, rfl⟩ := mem_range_of_isIntegral W c ((mem_separableClosure_iff.mp hc).isIntegral)
  exact IntermediateField.algebraMap_mem _ a

end RH.WeilModel
