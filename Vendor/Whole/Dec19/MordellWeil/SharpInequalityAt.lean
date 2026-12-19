module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/AbcPolynomialMethod/AbcStatements/SharpInequalityAt.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.NaturalAndRelativeAbc  -- PORT: their `P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc`

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace AbcStatement

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

def SharpInequalityAtCondition : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt d ε C

def ComputableSharpInequalityAtCondition : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (C d n)

end AbcStatement

end Alpoge  -- PORT: see the namespace line
