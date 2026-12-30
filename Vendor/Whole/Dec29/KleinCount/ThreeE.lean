import Vendor.Whole.Dec29.KleinCount.JacobiSum
import Vendor.Whole.Dec29.KleinCount.ModSeven
import Vendor.Whole.Dec29.KleinCount.Unique

/-!
# `KleinTraceIsThreeE` from Deuring's theorem for `E` alone

Tom, 2026-12-29: "Build A, B, C", "Klein Jacobi side, E mod 7, uniqueness; Deuring for E stays named".

Before this file, the `E³` statement at `p ≡ 1 (mod 7)` was the named `KleinTraceIsThreeE`, which mixes the two curves. It now follows from
a named statement about `E` alone:
* `DeuringE` (**named; Deuring 1953 for this curve, not proved here**): at every prime `p ≠ 2` split in `ℚ(√−7)`, Frobenius lies in
  `ℤ[(1 + √−7)/2]`, i.e. `4p = a_p(E)² + 7b²` for some integer `b`. At stdout it holds at all 80 split primes below 1000.
* `kleinTraceIsThreeE_of_deuring`: `DeuringE → KleinTraceIsThreeE`. The pieces:
  - Klein: `#X(𝔽_p) = p + 1 + 3s` with `4p = s² + 7b²` (`kleinCount_jacobi`, Jacobi sums of order 7, no hypothesis).
  - E: `4p = a_p(E)² + 7b'²` (`DeuringE`).
  - Uniqueness: `a_p(E) = ±s` (`eq_or_eq_neg_of_four_mul`).
  - The signs: `a_p(E) ≡ 2 (mod 7)` (`aE_mod_seven_of_one`, the 7-torsion point over `ℚ(ζ₇)`). `#X(𝔽_p) ≡ 3 (mod 7)`
    (`kleinCount_mod_seven`, the order-7 symmetry) gives `s ≡ 5`. `+s ≡ 2` is impossible, so `a_p(E) = −s`.
  - So `#X(𝔽_p) = p + 1 − 3 a_p(E)`.
* `kleinCount_formula_of_deuring`: on `DeuringE`, the trace formula at every prime.

Triviality. `DeuringE` mentions only `E`; nothing about the Klein quartic is in it. The work is in `kleinCount_jacobi` (Klein) and
`aE_mod_seven_of_one` (`E` mod 7), both unconditional.
-/

set_option autoImplicit false

namespace RH.KleinCount

open RH.RHCurves

/-- **Deuring's theorem for `E = cm7` at the split primes** (named; Deuring 1953, not proved here): Frobenius lies in
`ℤ[(1 + √−7)/2]`, i.e. `4p = a_p(E)² + 7b²`. -/
def DeuringE : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
    ∃ b : ℤ, 4 * (p : ℤ) = aE p ^ 2 + 7 * b ^ 2

/-- **Deuring for `E` gives the `E³` statement**: `#X(𝔽_p) = p + 1 − 3 a_p(E)` at every prime `p ≡ 1 (mod 7)`. -/
theorem kleinTraceIsThreeE_of_deuring (hD : DeuringE) : KleinTraceIsThreeE := by
  intro p hp h
  have hp2 : p ≠ 2 := by omega
  obtain ⟨s, b, hs, hk⟩ := kleinCount_jacobi h
  obtain ⟨b', hb'⟩ := hD p hp2 (Or.inl h)
  have hmod := aE_mod_seven_of_one (p := p) h
  have hkm := kleinCount_mod_seven (p := p) h
  rcases eq_or_eq_neg_of_four_mul hp.out hp2 hs hb' with e | e
  · exfalso
    rw [e] at hmod
    omega
  · rw [hk, e]
    ring

/-- **The trace formula at every prime, on Deuring for `E`**: `#X(𝔽_p) = p + 1 − [p ≡ 1 (mod 7)] · 3 a_p(E)`. -/
theorem kleinCount_formula_of_deuring (hD : DeuringE) (p : ℕ) [Fact p.Prime] :
    (kleinCount p : ℤ) = p + 1 - (if p % 7 = 1 then 3 * aE p else 0) :=
  kleinCount_formula (kleinTraceIsThreeE_of_deuring hD) p

end RH.KleinCount
