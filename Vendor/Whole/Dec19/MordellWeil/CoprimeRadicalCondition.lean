module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/AbcPolynomialMethod/NumberFieldAbcTriples/CoprimeRadicalCondition.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.

public import Mathlib
public import Vendor.Whole.Dec19.MordellWeil.MathlibNaiveHeight  -- PORT: at their pin `Mathlib` has the naive height

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

open UniqueFactorizationMonoid

namespace ArithmeticProofFramework

def RationalAbcWithUnspecifiedConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end ArithmeticProofFramework

end Alpoge  -- PORT: see the namespace line
