import Vendor.Whole.Dec30.TwinLink.CoxeterMiddles

/-!
# The three stacking positions in E8's Coxeter element: `1`, `C¹⁰`, `C²⁰`, the three-fold screw on the Hurwitz side

Tom, 2026-12-30: "chirality to abc stacking".

The Coxeter element splits by the primes of `30 = 2 · 3 · 5`: `C = C¹⁵ · C¹⁰ · C⁶`, the half turn `C¹⁵ = −1`, the three-fold screw `C¹⁰`, and the
pentagon turn `C⁶` (`coxeter_three_factors`). On the icosians the screw is a right multiplication by a power of the Hurwitz sixth turn:
`C¹⁰ = x ↦ x ω⁴`, `C²⁰ = x ↦ x ω²`, and `C¹⁰ + C²⁰ = −1` is the stack's `1 + ω + ω² = 0` (`stack_readings`). The pentagon turn is on the left,
`C⁶ = x ↦ ζ x` (join 470). So the three positions `A, B, C` of a close-packed stack are `1, C¹⁰, C²⁰`, and the power `C^{10m}` puts `m` in
position `A`, `B` or `C` as `m ≡ 0, 1, 2 (mod 3)` (`layer_A_of`, `layer_B_of`, `layer_C_of`). Matrix statements, kept with E8Fold's instances.

**What was there**, used by name: `RH.Connect.E8Fold.coxE8_pow_thirty_vendored`, `c15_neg_vendored`, `c10_sum_vendored`; `coxeter_pow_turn`,
`zeta5_pow_five`, `omega6_pow_six` (join 470); `coxE8_pow_mod` (join 508).

* **`coxeter_three_factors`**, **`stack_readings`**, `LayerA`, `LayerB`, `LayerC`, **`layer_A_of`**, **`layer_B_of`**, **`layer_C_of`**.

**Triviality check.** `C³⁰ = 1`, `C¹⁵ = −1`, `C¹⁰ + C²⁰ = −1` are E8Fold's; the readings are `coxeter_pow_turn` with `ζ⁵ = ω⁶ = 1`. The content is
where the screw sits: on the Hurwitz side, the right factor, apart from the pentagon on the left.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell
open scoped Matrix

local notation "φ" => Real.goldenRatio

/-- **`C = C¹⁵ · C¹⁰ · C⁶`**: the half turn, the three-fold screw and the pentagon turn; `C¹⁵ = −1`, the screw has order 3, and
`C¹⁰ + C²⁰ = −1`. -/
theorem coxeter_three_factors :
    RH.Connect.E8Fold.coxE8 = RH.Connect.E8Fold.coxE8 ^ 15 * RH.Connect.E8Fold.coxE8 ^ 10 * RH.Connect.E8Fold.coxE8 ^ 6 ∧
    RH.Connect.E8Fold.coxE8 ^ 15 = -1 ∧ (RH.Connect.E8Fold.coxE8 ^ 10) ^ 3 = 1 ∧
    RH.Connect.E8Fold.coxE8 ^ 10 + RH.Connect.E8Fold.coxE8 ^ 20 = -1 := by
  refine ⟨?_, RH.Connect.E8Fold.c15_neg_vendored, ?_, RH.Connect.E8Fold.c10_sum_vendored⟩
  · rw [← pow_add, ← pow_add, show 15 + 10 + 6 = 30 + 1 by norm_num, pow_add, RH.Connect.E8Fold.coxE8_pow_thirty_vendored, one_mul,
      pow_one]
  · rw [← pow_mul, show 10 * 3 = 30 by norm_num, RH.Connect.E8Fold.coxE8_pow_thirty_vendored]

/-- **The screw is on the Hurwitz side**: `C¹⁰ = x ↦ x ω⁴`, `C²⁰ = x ↦ x ω²`, `C¹⁵ = x ↦ x ω³ = −x`; `ω²` has order 3. -/
theorem stack_readings (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 10 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ 4 ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 20 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ 2 ∧
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 15 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ 3 ∧
    (R φ omega6 ^ 2) ^ 3 = 1 := by
  have z10 : R φ zeta5 ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, zeta5_pow_five, one_pow]
  have z20 : R φ zeta5 ^ 20 = 1 := by rw [show (20 : ℕ) = 5 * 4 by norm_num, pow_mul, zeta5_pow_five, one_pow]
  have z15 : R φ zeta5 ^ 15 = 1 := by rw [show (15 : ℕ) = 5 * 3 by norm_num, pow_mul, zeta5_pow_five, one_pow]
  have w10 : R φ omega6 ^ 10 = R φ omega6 ^ 4 := by rw [show (10 : ℕ) = 6 + 4 by norm_num, pow_add, omega6_pow_six, one_mul]
  have w20 : R φ omega6 ^ 20 = R φ omega6 ^ 2 := by
    rw [show (20 : ℕ) = 6 * 3 + 2 by norm_num, pow_add, pow_mul, omega6_pow_six, one_pow, one_mul]
  have w15 : R φ omega6 ^ 15 = R φ omega6 ^ 3 := by
    rw [show (15 : ℕ) = 6 * 2 + 3 by norm_num, pow_add, pow_mul, omega6_pow_six, one_pow, one_mul]
  refine ⟨by rw [coxeter_pow_turn, z10, one_mul, w10], by rw [coxeter_pow_turn, z20, one_mul, w20],
    by rw [coxeter_pow_turn, z15, one_mul, w15], by rw [← pow_mul, omega6_pow_six]⟩

/-- Position `A`: `C^{10m} = 1`. -/
def LayerA (m : ℕ) : Prop := RH.Connect.E8Fold.coxE8 ^ (10 * m) = 1

/-- Position `B`: `C^{10m} = C¹⁰`, `x ↦ x ω⁴`. -/
def LayerB (m : ℕ) : Prop :=
  RH.Connect.E8Fold.coxE8 ^ (10 * m) = RH.Connect.E8Fold.coxE8 ^ 10 ∧
    ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ (10 * m) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ 4

/-- Position `C`: `C^{10m} = C²⁰`, `x ↦ x ω²`. -/
def LayerC (m : ℕ) : Prop :=
  RH.Connect.E8Fold.coxE8 ^ (10 * m) = RH.Connect.E8Fold.coxE8 ^ 20 ∧
    ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ (10 * m) *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ 2

theorem layer_A_of {m : ℕ} (h : m % 3 = 0) : LayerA m := by
  unfold LayerA; rw [coxE8_pow_mod, show 10 * m % 30 = 0 by omega, pow_zero]

theorem layer_B_of {m : ℕ} (h : m % 3 = 1) : LayerB m := by
  have e : RH.Connect.E8Fold.coxE8 ^ (10 * m) = RH.Connect.E8Fold.coxE8 ^ 10 := by
    rw [coxE8_pow_mod, show 10 * m % 30 = 10 by omega]
  exact ⟨e, fun v => by rw [e]; exact (stack_readings v).1⟩

theorem layer_C_of {m : ℕ} (h : m % 3 = 2) : LayerC m := by
  have e : RH.Connect.E8Fold.coxE8 ^ (10 * m) = RH.Connect.E8Fold.coxE8 ^ 20 := by
    rw [coxE8_pow_mod, show 10 * m % 30 = 20 by omega]
  exact ⟨e, fun v => by rw [e]; exact (stack_readings v).2.1⟩

end RH.TwinLink
