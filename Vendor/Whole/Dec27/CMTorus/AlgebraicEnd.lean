import Vendor.Whole.Dec27.CMTorus.HodgeLocus
import Vendor.FLT.Theorems.Thm_PeriodPair_exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul
import Vendor.FLT.Theorems.Thm_PeriodPair_exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_PeriodPair_isUniformization_toPoint
import Vendor.FLT.Theorems.Thm_PeriodPair_discriminant_ne_zero

/-!
# The endomorphisms of the lattice are the algebraic endomorphisms of the curve

Tom, 2026-12-27: "Prove the Hodge locus", then "did you look for z". Searched for `z` itself, the tree's FLT body has the
complex side of the torus `ℂ/(ℤτ + ℤ)`: `PeriodPair.ofTau τ` (periods `τ`, `1`), its Weierstrass curve, the uniformization
`toPoint` (`PeriodPair.isUniformization_toPoint`), and the two directions of "an algebraic endomorphism is multiplication by
a number that preserves the lattice" (`PeriodPair.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul`,
`PeriodPair.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet`; `WeierstrassCurve.rationalHomSet`, the maps
given by rational functions). With them `RH.CMTorus.HodgeLocus.endSet τ` is the endomorphism set of the algebraic curve, not
only of the lattice.

* `mem_lattice_ofTau_iff`: the lattice of `ofTau τ` is `ℤτ + ℤ`.
* **`mem_endSet_iff_algebraic`**: `α ∈ endSet τ` exactly when some algebraic endomorphism `β` of the curve is
  multiplication by `α` on the points, `β(℘-point of w) = ℘-point of αw`.
* **`exists_nonint_algEnd_iff`**: the curve has an algebraic endomorphism that is not multiplication by an integer exactly
  when `τ` is imaginary quadratic.
* **`nsRank_eq_four_iff_algEnd`**: so the rank of `NS(E_τ × E_τ)` is 4 exactly when the curve has such an endomorphism, and
  3 otherwise (`nsRank_eq_three_iff_algEnd`).

What is cited now is only `NS(E × E') ≅ ℤ² ⊕ Hom(E, E')`, the divisors. Nothing in codimension `≥ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

open Complex

/-- The curve of `τ`. -/
abbrev curve (τ : UpperHalfPlane) : WeierstrassCurve ℂ := (PeriodPair.ofTau τ).weierstrassCurve

/-- The uniformization `ℂ → E_τ`, `w ↦ (℘(w), ℘'(w))`. -/
abbrev toPt (τ : UpperHalfPlane) (w : ℂ) : (curve τ).toAffine.Point :=
  (PeriodPair.ofTau τ).toPoint (PeriodPair.discriminant_ne_zero _) w

/-- **The lattice of `ofTau τ` is `ℤτ + ℤ`.** -/
theorem mem_lattice_ofTau_iff (τ : UpperHalfPlane) (w : ℂ) :
    w ∈ (PeriodPair.ofTau τ).lattice ↔ IsPeriod τ w := by
  unfold PeriodPair.lattice
  rw [Submodule.mem_span_pair]
  simp only [PeriodPair.ofTau_ω₁, PeriodPair.ofTau_ω₂, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨c, d, h.symm⟩
  · rintro ⟨m, n, h⟩
    exact ⟨m, n, h.symm⟩

/-- **The endomorphisms of the lattice are the algebraic endomorphisms of the curve**: `α ∈ endSet τ` iff an algebraic
endomorphism is multiplication by `α` through the uniformization. -/
theorem mem_endSet_iff_algebraic (τ : UpperHalfPlane) (α : ℂ) :
    α ∈ endSet τ ↔ ∃ β ∈ WeierstrassCurve.rationalHomSet ℂ (curve τ) (curve τ),
      ∀ w : ℂ, β (toPt τ w) = toPt τ (α * w) := by
  constructor
  · intro hα
    exact PeriodPair.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul _ _ _ _ α
      (fun l hl => (mem_lattice_ofTau_iff τ _).2
        ((mem_endSet_iff _ α).1 hα l ((mem_lattice_ofTau_iff τ l).1 hl)))
  · rintro ⟨β, -, hβ⟩
    refine (mem_endSet_iff _ α).2 fun w hw => ?_
    have hU := PeriodPair.isUniformization_toPoint (PeriodPair.ofTau τ) (PeriodPair.discriminant_ne_zero _)
    have h0 : toPt τ (α * w) = 0 := by
      rw [← hβ w, toPt, PeriodPair.toPoint_of_mem _ _ ((mem_lattice_ofTau_iff τ w).2 hw)]
      exact map_zero β
    exact (mem_lattice_ofTau_iff τ _).1 (hU.2.2 _ h0)

/-- **Every algebraic endomorphism is multiplication by an element of `endSet τ`.** -/
theorem exists_mem_endSet_of_algebraic (τ : UpperHalfPlane) {β : (curve τ).toAffine.Point →+ (curve τ).toAffine.Point}
    (hβ : β ∈ WeierstrassCurve.rationalHomSet ℂ (curve τ) (curve τ)) :
    ∃ a ∈ endSet τ, ∀ w : ℂ, β (toPt τ w) = toPt τ (a * w) := by
  obtain ⟨a, ha⟩ := PeriodPair.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet _ _
    (PeriodPair.discriminant_ne_zero _) (PeriodPair.discriminant_ne_zero _) hβ
  exact ⟨a, (mem_endSet_iff_algebraic τ a).2 ⟨β, hβ, ha⟩, ha⟩

/-- `τ/2` is not a period. -/
theorem not_isPeriod_half (τ : UpperHalfPlane) : ¬ IsPeriod τ ((τ : ℂ) / 2) := by
  rintro ⟨m, k, h⟩
  have him := congrArg Complex.im h
  simp at him
  have hpos := UpperHalfPlane.im_pos τ
  have h2 : (2 * (m : ℝ) - 1) * τ.im = 0 := by linarith
  have h3 : (2 * (m : ℝ) - 1) = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
  have h4 : (2 * m - 1 : ℤ) = 0 := by exact_mod_cast h3
  omega

/-- **The algebraic Hodge locus**: the curve of `τ` has an algebraic endomorphism that is not multiplication by an integer
exactly when `τ` is imaginary quadratic. -/
theorem exists_nonint_algEnd_iff (τ : UpperHalfPlane) :
    (∃ β ∈ WeierstrassCurve.rationalHomSet ℂ (curve τ) (curve τ),
      ¬ ∃ n : ℤ, ∀ w : ℂ, β (toPt τ w) = toPt τ ((n : ℂ) * w)) ↔ IsImagQuad τ := by
  have hz : (τ : ℂ).im ≠ 0 := (UpperHalfPlane.im_pos τ).ne'
  constructor
  · rintro ⟨β, hβ, hn⟩
    obtain ⟨a, ha, hmul⟩ := exists_mem_endSet_of_algebraic τ hβ
    refine (isCM_iff_imagQuad hz).1 (isCM_of_mem_endSet ha fun n han => hn ⟨n, fun w => ?_⟩)
    exact (hmul w).trans (congrArg (toPt τ) (by rw [han]))
  · intro hq
    obtain ⟨A, B, C, hA, hrel⟩ := (isCM_iff_imagQuad hz).2 hq
    obtain ⟨β, hβ, hmul⟩ := (mem_endSet_iff_algebraic τ _).1 (mem_endSet_of_isCM hrel)
    refine ⟨β, hβ, ?_⟩
    rintro ⟨n, hn⟩
    have hU := PeriodPair.isUniformization_toPoint (PeriodPair.ofTau τ) (PeriodPair.discriminant_ne_zero _)
    have hc : (A : ℂ) * τ - n ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp [hA] at this
      exact (UpperHalfPlane.im_pos τ).ne' this
    have key : ∀ w : ℂ, ((A : ℂ) * τ - n) * w ∈ (PeriodPair.ofTau τ).lattice := by
      intro w
      apply hU.2.2
      have e1 := hmul w
      rw [hn w] at e1
      have hadd := hU.1 (((A : ℂ) * τ - n) * w) ((n : ℂ) * w)
      rw [show ((A : ℂ) * τ - n) * w + n * w = (A : ℂ) * τ * w by ring] at hadd
      change toPt τ ((A : ℂ) * τ * w) = toPt τ (((A : ℂ) * τ - n) * w) + toPt τ ((n : ℂ) * w) at hadd
      rw [← e1] at hadd
      exact add_eq_right.1 hadd.symm
    have e : ((A : ℂ) * τ - n) * (((τ : ℂ) / 2) / ((A : ℂ) * τ - n)) = (τ : ℂ) / 2 := by
      field_simp
    have h := key (((τ : ℂ) / 2) / ((A : ℂ) * τ - n))
    rw [e] at h
    exact not_isPeriod_half τ ((mem_lattice_ofTau_iff τ _).1 h)

/-- **The rank of `NS(E_τ × E_τ)` is 4 exactly when the curve has an algebraic endomorphism that is not an integer.** -/
theorem nsRank_eq_four_iff_algEnd (τ : UpperHalfPlane) :
    nsRank τ = 4 ↔ ∃ β ∈ WeierstrassCurve.rationalHomSet ℂ (curve τ) (curve τ),
      ¬ ∃ n : ℤ, ∀ w : ℂ, β (toPt τ w) = toPt τ ((n : ℂ) * w) := by
  rw [exists_nonint_algEnd_iff]
  exact (hodge_locus τ).1

/-- **And 3 when every algebraic endomorphism is an integer.** -/
theorem nsRank_eq_three_iff_algEnd (τ : UpperHalfPlane) :
    nsRank τ = 3 ↔ ¬ ∃ β ∈ WeierstrassCurve.rationalHomSet ℂ (curve τ) (curve τ),
      ¬ ∃ n : ℤ, ∀ w : ℂ, β (toPt τ w) = toPt τ ((n : ℂ) * w) := by
  rw [exists_nonint_algEnd_iff]
  exact (hodge_locus τ).2

end RH.CMTorus.HodgeLocus
