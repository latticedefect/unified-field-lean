import Vendor.Whole.Dec24.TwistHasse.TwistHasse
import Vendor.Whole.Dec24.InversionPath.TwistJoin

/-!
# The kernel checks and the Golay twist, from Hasse at every `n`

`RH.TwistLadder.weil_3_to_8` checks `(W − 1)² ≤ 4·2ⁿ` on the models `F8, …, F256` by listing every Kloosterman sum,
and `RH.InversionPath.golay_twist_hasse` uses its `n = 3` case for the Golay twist `inv8`. Here both come from the
general bound `RH.TwistHasse.walsh_hasse` (P2M's Hasse theorem for `E_a : y² + xy = x³ + a`), with no table, and the
InversionPath statements are restated on Mathlib's elliptic curve.

Used by name: `RH.TwistHasse.walsh_hasse`, `kloosterman_hasse_all`, `card_point_eq`, `traceOfFrobenius_eq`,
`twist_spin_circle`, `kloosterman_extension_lucas`, `isElliptic_iff`; `RH.TwistLadder.BinField.card_eq`, the models
`F8 … F256`; `RH.InversionPath.walshZ_inv8_eq_kloosterman`, `toF8_traceDual_ne_zero`, `twist_is_kloosterman`;
`RH.FreyCollapse.kloostermanCurve`.

* `weil_every_n`: the statement of `weil_3_to_8` for every `n ≥ 1` and every field with `2ⁿ` elements;
* `weil_3_to_8_of_hasse`: `weil_3_to_8`'s six statements, each an instance of `weil_every_n`;
* `golay_twist_hasse_of_curve`: `golay_twist_hasse` from the general bound;
* `golay_twist_card_point`, `golay_twist_trace`: for `u, v ≠ 0`, Mathlib's `#E_a(F8) = 8 + walshZ inv8 u v` and the
  trace of Frobenius of `E_a` is `1 − walshZ inv8 u v`, `a = d(u) d(v)`;
* `golay_twist_spin_circle`: `1 − walshZ inv8 u v = α + ᾱ` with `|α| = √8`;
* `golay_twist_tower`: up P2M's tower `𝔽_{8^k}`, `K_k(a) = 1 − V_k(1 − walshZ inv8 u v, 8)`;
* `twist_is_frobenius`: `twist_is_kloosterman` with each Walsh coefficient a trace of Frobenius under Hasse's bound.
-/

set_option autoImplicit false

noncomputable section

open RH.TwistLadder RH.Turyn RH.InversionPath RH.FreyCollapse RH.LucasDiophantine ComplexConjugate

namespace RH.TwistHasse

/-- **The Weil bound for the twist at every `n`**: for every `n ≥ 1` and every field `F` with `2ⁿ` elements,
`(W(u, v) − 1)² ≤ 4·2ⁿ` for all `u ≠ 0` and `v`. The statement of `weil_3_to_8`, with `n` free. -/
theorem weil_every_n (n : ℕ) (hn : 0 < n) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF : Fintype.card F = 2 ^ n) : ∀ u v : F, u ≠ 0 → (walsh n u v - 1) ^ 2 ≤ 4 * 2 ^ n :=
  fun _ v hu => walsh_hasse hF hn hu v

/-- **`weil_3_to_8` from Hasse**: the six kernel-checked bounds, each an instance of `weil_every_n`. -/
theorem weil_3_to_8_of_hasse :
    (∀ u v : F8, u ≠ 0 → (walsh 3 u v - 1) ^ 2 ≤ 4 * 2 ^ 3) ∧
    (∀ u v : F16, u ≠ 0 → (walsh 4 u v - 1) ^ 2 ≤ 4 * 2 ^ 4) ∧
    (∀ u v : F32, u ≠ 0 → (walsh 5 u v - 1) ^ 2 ≤ 4 * 2 ^ 5) ∧
    (∀ u v : F64, u ≠ 0 → (walsh 6 u v - 1) ^ 2 ≤ 4 * 2 ^ 6) ∧
    (∀ u v : F128, u ≠ 0 → (walsh 7 u v - 1) ^ 2 ≤ 4 * 2 ^ 7) ∧
    (∀ u v : F256, u ≠ 0 → (walsh 8 u v - 1) ^ 2 ≤ 4 * 2 ^ 8) :=
  ⟨weil_every_n 3 (by norm_num) F8 BinField.card_eq, weil_every_n 4 (by norm_num) F16 BinField.card_eq,
    weil_every_n 5 (by norm_num) F32 BinField.card_eq, weil_every_n 6 (by norm_num) F64 BinField.card_eq,
    weil_every_n 7 (by norm_num) F128 BinField.card_eq, weil_every_n 8 (by norm_num) F256 BinField.card_eq⟩

/-- For `u, v ≠ 0` the label `a = d(u) d(v)` of the Golay twist is nonzero, so `E_a` is elliptic. -/
theorem golay_label_ne_zero (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) :
    toF8 (traceDual u) * toF8 (traceDual v) ≠ 0 :=
  mul_ne_zero (toF8_traceDual_ne_zero u hu) (toF8_traceDual_ne_zero v hv)

/-- **Hasse for the Golay twist, from the curve**: `(walshZ inv8 u v − 1)² ≤ 4·2³` for `u ≠ 0`, the statement of
`golay_twist_hasse` through `kloosterman_hasse_all` instead of the `n = 3` table. -/
theorem golay_twist_hasse_of_curve (u v : Fin 8) (hu : u ≠ 0) : (walshZ inv8 u v - 1) ^ 2 ≤ 4 * 2 ^ 3 := by
  rw [walshZ_inv8_eq_kloosterman u v hu]
  exact kloosterman_hasse_all BinField.card_eq (by norm_num) _

/-- **The Golay twist counts Mathlib's points**: for `u, v ≠ 0`, `#E_a(F8) = 8 + walshZ inv8 u v` with
`a = d(u) d(v)`, `E_a = kloostermanCurve a`, the point at infinity included. -/
theorem golay_twist_card_point (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) :
    (Nat.card (kloostermanCurve (toF8 (traceDual u) * toF8 (traceDual v))).toAffine.Point : ℤ) =
      2 ^ 3 + walshZ inv8 u v := by
  have := (isElliptic_iff _).2 (golay_label_ne_zero u v hu hv)
  rw [card_point_eq BinField.card_eq (by norm_num), walshZ_inv8_eq_kloosterman u v hu]

/-- **The Golay twist is a trace of Frobenius**: for `u, v ≠ 0`, the FLT tree's `traceOfFrobenius` of `E_a`,
`a = d(u) d(v)`, is `1 − walshZ inv8 u v`. -/
theorem golay_twist_trace (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) :
    (kloostermanCurve (toF8 (traceDual u) * toF8 (traceDual v))).traceOfFrobenius = 1 - walshZ inv8 u v := by
  have := (isElliptic_iff _).2 (golay_label_ne_zero u v hu hv)
  rw [traceOfFrobenius_eq BinField.card_eq (by norm_num), walshZ_inv8_eq_kloosterman u v hu]

/-- **The Golay twist on the spin circle**: for `u, v ≠ 0`, `1 − walshZ inv8 u v = α + ᾱ` with `|α| = √8`,
`αᾱ = 8`, and `#E_a(𝔽_{8ᵐ}) = 8ᵐ + 1 − (αᵐ + ᾱᵐ)` over P2M's extensions. -/
theorem golay_twist_spin_circle (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ α : ℂ, ‖α‖ = √((2 : ℝ) ^ 3) ∧ α + conj α = ((1 - walshZ inv8 u v : ℤ) : ℂ) ∧ α * conj α = 2 ^ 3 ∧
      ∀ (m : ℕ) [NeZero m],
        (Nat.card ((kloostermanCurve (toF8 (traceDual u) * toF8 (traceDual v))).baseChange
          (FiniteField.Extension F8 2 m)).toAffine.Point : ℂ) = ((2 : ℂ) ^ 3) ^ m + 1 - (α ^ m + conj α ^ m) := by
  rw [walshZ_inv8_eq_kloosterman u v hu]
  exact twist_spin_circle BinField.card_eq (by norm_num) (golay_label_ne_zero u v hu hv)

/-- **The Golay twist up the tower**: for `u, v ≠ 0` and every `k ≥ 1`, the Kloosterman sum of `a = d(u) d(v)` over
P2M's degree-`k` extension of `F8` is `1 − V_k(1 − walshZ inv8 u v, 8)`. -/
theorem golay_twist_tower (u v : Fin 8) (hu : u ≠ 0) (hv : v ≠ 0) (k : ℕ) [NeZero k]
    [Fintype (FiniteField.Extension F8 2 k)] [DecidableEq (FiniteField.Extension F8 2 k)] :
    kloosterman (3 * k) (algebraMap F8 (FiniteField.Extension F8 2 k) (toF8 (traceDual u) * toF8 (traceDual v))) =
      1 - lucasV (1 - walshZ inv8 u v) (2 ^ 3 : ℤ) k := by
  rw [walshZ_inv8_eq_kloosterman u v hu]
  exact kloosterman_extension_lucas BinField.card_eq (by norm_num) (golay_label_ne_zero u v hu hv) k

/-- **The twist is inversion in `F8`, and each Walsh coefficient is a trace of Frobenius under Hasse.**
`twist_is_kloosterman` (`toF8` a bijection carrying `pmul` to the product and `inv8` to the inverse), and for `u, v ≠ 0`
the trace of Frobenius of `E_{d(u)d(v)}` is `1 − walshZ inv8 u v`, with `(walshZ inv8 u v − 1)² ≤ 4·2³`. -/
theorem twist_is_frobenius :
    Function.Bijective toF8 ∧ (∀ x y : Fin 8, toF8 (pmul x y) = toF8 x * toF8 y) ∧
      (∀ x : Fin 8, toF8 (inv8 x) = (toF8 x)⁻¹) ∧
      ∀ u v : Fin 8, u ≠ 0 → v ≠ 0 →
        (kloostermanCurve (toF8 (traceDual u) * toF8 (traceDual v))).traceOfFrobenius = 1 - walshZ inv8 u v ∧
          (walshZ inv8 u v - 1) ^ 2 ≤ 4 * 2 ^ 3 :=
  ⟨twist_is_kloosterman.1, twist_is_kloosterman.2.1, twist_is_kloosterman.2.2.1,
    fun u v hu hv => ⟨golay_twist_trace u v hu hv, golay_twist_hasse_of_curve u v hu⟩⟩

end RH.TwistHasse

end

#print axioms RH.TwistHasse.weil_every_n
#print axioms RH.TwistHasse.weil_3_to_8_of_hasse
#print axioms RH.TwistHasse.golay_twist_hasse_of_curve
#print axioms RH.TwistHasse.golay_twist_card_point
#print axioms RH.TwistHasse.golay_twist_trace
#print axioms RH.TwistHasse.golay_twist_spin_circle
#print axioms RH.TwistHasse.golay_twist_tower
#print axioms RH.TwistHasse.twist_is_frobenius
