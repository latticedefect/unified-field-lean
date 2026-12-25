module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M71087.lean`, readable `P/AbcPolynomialMethod/AbcStatements/NaturalAndRelativeAbc.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M07174  -- PORT: their `P.M07174`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

namespace w351061

open NumberField Height IsDedekindDomain Real Module

def w856042 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def w481361 (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (w856042 (a * b * c) : ℝ) ^ (1 + ε)

def w705132 : Prop := ∀ ε > 0, ∃ K, w481361 ε K

def w553820 : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, w481361 (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def w647290 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w588642 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * w647290 x + A * (1 + log |(discr F : ℝ)|)

def w838212 (ε : ℝ) : Prop := ∀ d, ∃ A, w588642 d ε A

def v419420 : Prop := ∀ ε > 0, w838212 ε

def w593162 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, w588642 d (1 / (n + 1)) (A d n)

def w635674 : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, w588642 d ε (A d)

end w351061

end AlpogeP05  -- PORT: see the namespace line
