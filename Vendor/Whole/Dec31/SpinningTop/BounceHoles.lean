import Vendor.Whole.Dec31.SpinningTop.HandleKerr

/-!
# The Bianchi II bounce moves the holes

Tom, 2026-12-31: "join the Bianchi II bounce to the hole".

The bounce that carries one Kasner epoch near the bang into the next is the flip of a racket (`bounce_is_flip`, for any three moments), and the flip is the handle (`CircleHandle.lean`). The handle at a prime `ℓ` is the Kerr hole of `ℓ`
(`handle_is_kerr`). Arithmetically the bounce inside an era is `u ↦ u − 1` on the epoch's curve `y² = x(x − 1)(x + u)`, `u = P/Q` (`Penrose.lean`), and the Euler factor of that curve at an odd node is `1 − a_ℓ X` with `a_ℓ = +1`
for a handle (split, a line) and `a_ℓ = −1` for a circle (`LocalSigns.lean`).

* **`bounce_moves_holes`**: for coprime `P`, `Q` and an odd prime `ℓ ∤ Q`:
  - at the primes of `P + Q` the epoch has a handle, `a_ℓ = 1`, and after the bounce there is no node there: **the bounce closes those holes**;
  - at the primes of `P` the epoch has `a_ℓ = (−1/ℓ)`, and after the bounce `a_ℓ = 1`: **the bounce opens a hole at every prime of the number it keeps**, out of a circle when `ℓ ≡ 3 (mod 4)`;
  - at the primes of `P − Q` there is no node before, and after the bounce `a_ℓ = (−1/ℓ)`: new nodes, holes exactly at `ℓ ≡ 1 (mod 4)`;
  - at every such hole the Kerr hole of `ℓ` has horizons `ℓ/2`, `½` in the ratio `ℓ`, and the flip's rapidity is `½ log(r₊/r₋)`.

**What it teaches.** The bounce near the bang is one flip of one racket, and it moves the holes of the primes: it closes those of `P + Q`, makes every prime of the kept number `P` a hole, and seeds new nodes at the primes of `P − Q`. The row
of bounces (`Row.lean`) is a walk of holes among the primes.

**Not here.** A map from a Bianchi II universe in Lean to its rational Kasner parameter `u = P/Q`: the flip and the epoch's curve are joined through the row of bounces (`einstein_row`), not through one solution. The bounce at the end of an era.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.BoostRotation (rapidity)
open RH.KerrComplexTime (rp rm)

/-- **The bounce moves the holes.** -/
theorem bounce_moves_holes {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) (hPQ : P - Q ≠ 0)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hQℓ : ¬ (ℓ : ℤ) ∣ Q) :
    ((((P - Q : ℤ) : ℚ) / Q) = (P : ℚ) / Q - 1) ∧
      ((ℓ : ℤ) ∣ P + Q → apAt (epochCurve ((P : ℚ) / Q)) ℓ = 1 ∧ ¬ (ℓ : ℤ) ∣ (P - Q) * P) ∧
      ((ℓ : ℤ) ∣ P → apAt (epochCurve ((P : ℚ) / Q)) ℓ = jacobiSym (-1) ℓ ∧ apAt (epochCurve (((P - Q : ℤ) : ℚ) / Q)) ℓ = 1) ∧
      ((ℓ : ℤ) ∣ P - Q → ¬ (ℓ : ℤ) ∣ P * (P + Q) ∧ apAt (epochCurve (((P - Q : ℤ) : ℚ) / Q)) ℓ = jacobiSym (-1) ℓ) ∧
      (rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = (ℓ : ℝ) / 2 ∧ rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = 1 / 2 ∧
        rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) / rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) = ℓ ∧
        rapidity ℓ = Real.log (rp (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2) / rm (((ℓ : ℝ) + 1) / 4) (√(ℓ : ℝ) / 2)) / 2) := by
  have hp := hℓ.out
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hc' : IsCoprime (P - Q) Q := by rw [show P - Q = P + Q * (-1) by ring]; exact hc.add_mul_left_left (-1)
  have before := epoch_ap hℓ2 hc hP h1 hQℓ
  have after := epoch_ap hℓ2 hc' hPQ (by rw [sub_add_cancel]; exact hP) hQℓ
  have hp1 : (1 : ℝ) < ℓ := by exact_mod_cast hp.one_lt
  obtain ⟨hr1, hr2⟩ := RH.Bootstrap.Kerr.rung_horizons hp1
  have hratio := RH.KerrDoubling.rung_horizon_ratio hp1
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hu : (((P - Q : ℤ) : ℚ) / Q) = (P : ℚ) / Q - 1 := by push_cast; field_simp
  refine ⟨hu, fun hd => ⟨before.2 hd, fun hd' => ?_⟩, fun hd => ⟨before.1 hd, ?_⟩, fun hd => ⟨fun hd' => ?_, after.1 hd⟩,
    hr1, hr2, hratio, by rw [hratio]; rfl⟩
  · rcases hpr.dvd_or_dvd hd' with h | h
    · exact not_both hp hc (odd_of_two hp hℓ2 (by rw [show 2 * P = (P + Q) + (P - Q) by ring]; exact dvd_add hd h)) (by
        have := odd_of_two hp hℓ2 (show (ℓ : ℤ) ∣ 2 * Q by rw [show 2 * Q = (P + Q) - (P - Q) by ring]; exact dvd_sub hd h)
        exact this)
    · exact hQℓ (by rw [show Q = (P + Q) - P by ring]; exact dvd_sub hd h)
  · exact after.2 (by rw [sub_add_cancel]; exact hd)
  · rcases hpr.dvd_or_dvd hd' with h | h
    · exact hQℓ (by rw [show Q = P - (P - Q) by ring]; exact dvd_sub h hd)
    · exact hQℓ (odd_of_two hp hℓ2 (by rw [show 2 * Q = (P + Q) - (P - Q) by ring]; exact dvd_sub h hd))

end RH.SpinningTop
