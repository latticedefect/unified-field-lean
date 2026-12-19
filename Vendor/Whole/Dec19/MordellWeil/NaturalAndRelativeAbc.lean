module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/AbcPolynomialMethod/AbcStatements/NaturalAndRelativeAbc.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.CoprimeRadicalCondition  -- PORT: their `P.AbcPolynomialMethod.NumberFieldAbcTriples.CoprimeRadicalCondition`

@[expose] public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def QualitativeNaturalAbc : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K

def ComputableNaturalAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def RelativeInequalityAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)

def RelativeInequalityAllDegreesAt (ε : ℝ) : Prop := ∀ d, ∃ A, RelativeInequalityAt d ε A

def UniformImpl : Prop := ∀ ε > 0, RelativeInequalityAllDegreesAt ε

def ComputableRelativeAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, RelativeInequalityAt d (1 / (n + 1)) (A d n)

def ComputableRelativeAbcFixedExponent : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, RelativeInequalityAt d ε (A d)

end AbcStatement

end Alpoge  -- PORT: see the namespace line
