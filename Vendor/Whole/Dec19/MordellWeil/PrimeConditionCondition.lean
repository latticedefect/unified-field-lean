module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/CanonicalHeightBounds/PrimeConditionCondition.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.NegCubicDiscr  -- PORT: their `P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr`
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace Corollaries

open scoped WithZero

def weierstrassCurve_6 {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def weierstrassCurveToAffine {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (weierstrassCurve_6 A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def ValuationWeierstrassCurveCondition : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (weierstrassCurve_6 A B).toAffine.Point,
      ¬ weierstrassCurveToAffine v P → ¬ weierstrassCurveToAffine v Q → ¬ weierstrassCurveToAffine v (P - Q)

def ValuationWithZeroCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (weierstrassCurve_6 A B).toAffine.Point, ¬ weierstrassCurveToAffine v ((n + 2).factorial • P)

def CorollariesCondition_194 : Prop := ValuationWeierstrassCurveCondition → ValuationWithZeroCondition_2

def ValuationWithZeroCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (weierstrassCurve_6 A B).toAffine.Point, ¬ weierstrassCurveToAffine v ((12 : ℕ) • P)

def CorollariesCondition_82 : Prop := ValuationWeierstrassCurveCondition → ValuationWithZeroCondition_3

def PrimeConditionCondition_21 : Prop :=
  ValuationWeierstrassCurveCondition → ValuationWithZeroCondition_2 → ValuationWithZeroCondition_3 →
    PrimeCondition_10 ∧ PrimePadicValIntCondition ∧ PrimeCondition_7

end Corollaries

end Alpoge  -- PORT: see the namespace line
