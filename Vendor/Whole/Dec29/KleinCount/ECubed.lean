import Vendor.Whole.Dec29.KleinCount.Count

/-!
# The Klein quartic's counts and `E³`: the trace at `p ≡ 1 (mod 7)` is `3 a_p(E)`, as a named statement

Tom, 2026-12-29: "Join the Klein quartic", "Tie the tree's Klein point counts to E³, the second point of Loeffler's genus".

`E` is the tree's `RH.OggShtuka.cm7`, `y² = x³ − 35x − 98`, with `j = −3375` and CM by `ℤ[(1 + √−7)/2]`. Scaled by 3 it is the Cremona curve
49a1, and its discriminant `−2¹²·7³` makes it good away from 2 and 7. The tree proves it supersingular at every prime inert in `ℚ(√−7)`
(`RH.OggShtuka.cm7_supersingular`). Over `ℚ̄`, Klein's quartic `X` has Jacobian `E³` with Klein's polarisation. That polarisation is the
second lattice class of Loeffler's genus, whose stabiliser `±PSL₂(𝔽₇)` is the curve's symmetry group (joins record §356).

* `cm7Count p`, `aE p = p + 1 − cm7Count p`: the points of `E` over `𝔽_p`, and its Frobenius trace.
* `KleinTraceIsThreeE` (**named; not proved here**): for every prime `p ≡ 1 (mod 7)`, `kleinCount p = p + 1 − 3 a_p(E)`. It is the
  `p ≡ 1` case of `H¹(X) = H¹(E) ⊗ (1 ⊕ χ ⊕ χ²)` over `ℚ`, with `χ` a cubic character mod 7. At `p ≡ 1 (mod 7)`, `χ(p) = 1`, and the three
  copies of `E` count alike. At stdout it holds for every prime `p ≡ 1 (mod 7)` below 400: 29, 43, 71, 113, 127, 197, 211, 239, 281,
  337, 379, with `a_p(E) = 2, −12, 16, 2, 16, −26, −12, 16, −26, 30, −12`.
* `check_29`, `check_43`: it holds at 29 and 43, by the kernel.
* `kleinCount_formula`: on the named statement, every prime has `kleinCount p = p + 1 − [p ≡ 1 (mod 7)] · 3 a_p(E)`. The other primes are
  `kleinCount_of_not_one`, proved.
* `aE_mod_seven`: on the named statement, `a_p(E) ≡ 2 (mod 7)` for every prime `p ≡ 1 (mod 7)`. Klein's order-7 symmetry
  (`kleinCount_mod_seven`) passes through `E³` to `E`. This is the congruence of `E`'s rational 7-isogeny, read here from the curve's
  symmetry.

Triviality. The named statement mentions both curves, so it is not the conclusion of anything proved here. `check_29` and `check_43` are
kernel evaluations of it. `aE_mod_seven` uses `kleinCount_mod_seven`, which is proved for every prime with no hypothesis.
-/

set_option autoImplicit false

namespace RH.KleinCount

open Finset RH.RHCurves

/-- The points of `E : y² = x³ − 35x − 98` over `𝔽_p`: the affine points and the point at infinity. -/
def cm7Count (p : ℕ) [NeZero p] : ℕ :=
  ((univ : Finset (ZMod p × ZMod p)).filter fun v => v.2 ^ 2 = v.1 ^ 3 - 35 * v.1 - 98).card + 1

/-- The Frobenius trace of `E` at `p`, `a_p(E) = p + 1 − #E(𝔽_p)`. -/
def aE (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - cm7Count p

/-- **The trace of Klein's quartic at `p ≡ 1 (mod 7)` is three times that of `E`** (named; not proved here): the `p ≡ 1` case of
`H¹(X) = H¹(E) ⊗ (1 ⊕ χ ⊕ χ²)`. -/
def KleinTraceIsThreeE : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 7 = 1 → (kleinCount p : ℤ) = p + 1 - 3 * aE p

/-- At 29: `kleinCount 29 = 24 = 30 − 3·2`, `a_29(E) = 2`. -/
theorem check_29 : kleinCount 29 = 24 ∧ aE 29 = 2 := by decide +kernel

/-- At 43: `kleinCount 43 = 80 = 44 + 3·12`, `a_43(E) = −12`. -/
theorem check_43 : kleinCount 43 = 80 ∧ aE 43 = -12 := by decide +kernel

/-- **The trace formula at every prime**, on the named statement: `kleinCount p = p + 1` off `p ≡ 1 (mod 7)` (proved), and
`p + 1 − 3 a_p(E)` on it. -/
theorem kleinCount_formula (hE : KleinTraceIsThreeE) (p : ℕ) [Fact p.Prime] :
    (kleinCount p : ℤ) = p + 1 - (if p % 7 = 1 then 3 * aE p else 0) := by
  split_ifs with h
  · exact hE p h
  · rw [kleinCount_of_not_one h]
    push_cast
    ring

/-- **Klein's order-7 symmetry, through `E³`, gives `a_p(E) ≡ 2 (mod 7)`** for every prime `p ≡ 1 (mod 7)`, on the named
statement. -/
theorem aE_mod_seven (hE : KleinTraceIsThreeE) (p : ℕ) [Fact p.Prime] (h : p % 7 = 1) : aE p % 7 = 2 := by
  have h1 := kleinCount_mod_seven (p := p) h
  have h2 := hE p h
  omega

end RH.KleinCount
