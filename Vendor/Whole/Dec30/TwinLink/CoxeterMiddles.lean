import Vendor.Whole.Dec30.TwinLink.ThirteenPrime

/-!
# The three Coxeter middles of a twin pair: the pentagram turn, its reverse, the identity

Tom, 2026-12-30: "wire the twin rungs to their Coxeter middles".

Every twin middle `K` past 6 is `0`, `12` or `18` mod 30 (`twin_middle_turn`, join 497), and the Coxeter element has order 30, so `C^K` is
`1`, `C¹²` or `C¹⁸`. On the icosians `C¹²` is the pentagram turn `x ↦ ζ² x` (join 472) and `C¹⁸` is `x ↦ ζ³ x`, the pentagram turn back.
These are matrix statements, kept in a file with E8Fold's instances and packaged as predicates for the chain.

**What was there**, used by name: `RH.Connect.E8Fold.coxE8_pow_thirty_vendored`; `coxeter_twelve`, `middle_turn` (joins 472, 497).

* `coxE8_pow_mod`: `C^K = C^{K mod 30}`.
* `PentagramMiddle K`, `ReverseMiddle K`, `IdentityMiddle K`: `C^K` is `C¹²` (`x ↦ ζ² x`), `C¹⁸` (`x ↦ ζ³ x`), or `1`.
* **`pentagram_middle_of`**, **`reverse_middle_of`**, **`identity_middle_of`**: for `K ≡ 12, 18, 0 (mod 30)`.

**Triviality check.** `C³⁰ = 1` and the readings of joins 472, 497; the content is in the classification of the middles (`RungCoxeter.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell
open scoped Matrix

local notation "φ" => Real.goldenRatio

theorem coxE8_pow_mod (K : ℕ) : RH.Connect.E8Fold.coxE8 ^ K = RH.Connect.E8Fold.coxE8 ^ (K % 30) := by
  conv_lhs => rw [← Nat.div_add_mod K 30, pow_add, pow_mul, RH.Connect.E8Fold.coxE8_pow_thirty_vendored, one_pow, one_mul]

/-- `C^K` is the pentagram turn: `C¹²`, `x ↦ ζ² x` on the icosians. -/
def PentagramMiddle (K : ℕ) : Prop :=
  RH.Connect.E8Fold.coxE8 ^ K = RH.Connect.E8Fold.coxE8 ^ 12 ∧
    ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ K *ᵥ v))) = R φ zeta5 * R φ zeta5 * R φ (ico (coxW *ᵥ v))

/-- `C^K` is the pentagram turn back: `C¹⁸`, `x ↦ ζ³ x`. -/
def ReverseMiddle (K : ℕ) : Prop :=
  RH.Connect.E8Fold.coxE8 ^ K = RH.Connect.E8Fold.coxE8 ^ 18 ∧
    ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ K *ᵥ v))) = R φ zeta5 ^ 3 * R φ (ico (coxW *ᵥ v))

/-- `C^K` is the identity. -/
def IdentityMiddle (K : ℕ) : Prop :=
  RH.Connect.E8Fold.coxE8 ^ K = 1 ∧ ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ K *ᵥ v))) = R φ (ico (coxW *ᵥ v))

theorem pentagram_middle_of {K : ℕ} (h : K % 30 = 12) : PentagramMiddle K := by
  have e : RH.Connect.E8Fold.coxE8 ^ K = RH.Connect.E8Fold.coxE8 ^ 12 := by rw [coxE8_pow_mod, h]
  exact ⟨e, fun v => by rw [e, coxeter_twelve]⟩

theorem reverse_middle_of {K : ℕ} (h : K % 30 = 18) : ReverseMiddle K := by
  have e : RH.Connect.E8Fold.coxE8 ^ K = RH.Connect.E8Fold.coxE8 ^ 18 := by rw [coxE8_pow_mod, h]
  exact ⟨e, fun v => by rw [e, middle_turn (by norm_num) v]⟩

theorem identity_middle_of {K : ℕ} (h : K % 30 = 0) : IdentityMiddle K := by
  have e : RH.Connect.E8Fold.coxE8 ^ K = 1 := by rw [coxE8_pow_mod, h, pow_zero]
  exact ⟨e, fun v => by rw [e, Matrix.one_mulVec]⟩

end RH.TwinLink
