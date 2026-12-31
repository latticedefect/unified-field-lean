import Vendor.Whole.Dec31.SpinningTop.BounceHoles
import Vendor.Whole.Dec31.SpinningTop.EvenNodes

/-!
# The bounce at the end of an era

Tom, 2026-12-31: "do the bounce at the end of the era".

When `1 < u = P/Q < 2` the next bounce ends the era: `u ↦ 1/(u − 1)`, that is `P/Q ↦ Q/(P − Q)` (`bkl_epoch`). The new epoch has `P' = Q`, `Q' = P − Q` and `P' + Q' = P`.

* **`era_end_moves_holes`**: for coprime `0 < Q < P < 2Q` and an odd prime `ℓ`:
  - `ℓ ∣ P + Q`: a handle before (`a_ℓ = 1`), no node after. **The holes of `P + Q` close**, as inside an era.
  - `ℓ ∣ P`: `a_ℓ = (−1/ℓ)` before, a handle after. **Every prime of `P` becomes a hole**, as inside an era.
  - `ℓ ∣ Q`: after the bounce `a_ℓ = (−1/ℓ)`. Before, `Q` was the denominator: additive where `ℓ` divides it an odd number of times (`epoch_cusp`), and a node of sign `((P Q/ℓ^v)/ℓ)` where an even number (`epoch_ap_even`).
    **The cusps of the old denominator become nodes**, holes exactly at `ℓ ≡ 1 (mod 4)`.
  - `ℓ ∣ P − Q`: no node before; after, `P − Q` is the new denominator: a node of sign `((Q (P − Q)/ℓ^v)/ℓ)` where `ℓ` divides it an even number of times, additive where odd. **The primes of `P − Q` become the new cusps.**

**What it teaches.** Inside an era the denominator `Q` stays and its primes stay cusps. At the end of an era the denominator changes from `Q` to `P − Q`, and the roles swap: the old cusps become nodes, and the primes that would have opened as nodes
become the new cusps. In both kinds of bounce the holes of `P + Q` close and the kept number's primes all become holes.

**Not here.** The prime `2`. That at an odd power the cusp's Euler factor is `1` (additive reduction) is `OddCusps.lean`'s `epoch_ap_odd`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

/-- **The bounce at the end of an era.** -/
theorem era_end_moves_holes {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hQP : Q < P) (hP2 : P < 2 * Q)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    RH.BilliardBound.bkl ((P : ℝ) / Q) = (Q : ℝ) / ((P - Q : ℤ) : ℝ) ∧
      ((ℓ : ℤ) ∣ P + Q → apAt (epochCurve ((P : ℚ) / Q)) ℓ = 1 ∧ ¬ (ℓ : ℤ) ∣ Q * P * (P - Q)) ∧
      ((ℓ : ℤ) ∣ P → apAt (epochCurve ((P : ℚ) / Q)) ℓ = jacobiSym (-1) ℓ ∧ apAt (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))) ℓ = 1) ∧
      ((ℓ : ℤ) ∣ Q → apAt (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))) ℓ = jacobiSym (-1) ℓ ∧
        (Even (qVal ℓ Q) → apAt (epochCurve ((P : ℚ) / Q)) ℓ = jacobiSym (P * qRest ℓ Q) ℓ)) ∧
      ((ℓ : ℤ) ∣ P - Q → ¬ (ℓ : ℤ) ∣ Q * P * (P + Q) ∧
        (Even (qVal ℓ (P - Q)) → apAt (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))) ℓ = jacobiSym (Q * qRest ℓ (P - Q)) ℓ)) := by
  have hp := hℓ.out
  have hpr : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hP : P ≠ 0 := by omega
  have h1 : P + Q ≠ 0 := by omega
  have hR : P - Q ≠ 0 := by omega
  have hc' : IsCoprime Q (P - Q) := by rw [show P - Q = P + Q * (-1) by ring]; exact hc.symm.add_mul_left_right (-1)
  have h1' : Q + (P - Q) ≠ 0 := by omega
  have nQ : (ℓ : ℤ) ∣ P → ¬ (ℓ : ℤ) ∣ Q := fun h h' => not_both hp hc h h'
  refine ⟨RH.SpinningTop.bkl_epoch hQ hQP |>.trans (if_neg (by omega)), fun hd => ⟨?_, ?_⟩, fun hd => ⟨?_, ?_⟩, fun hd => ⟨?_, fun hev => ?_⟩, fun hd => ⟨?_, fun hev => ?_⟩⟩
  · exact (epoch_ap hℓ2 hc hP h1 fun h => not_both hp hc (by rw [show P = (P + Q) - Q by ring]; exact dvd_sub hd h) h).2 hd
  · intro h
    rcases hpr.dvd_or_dvd h with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · exact not_both hp hc (by rw [show P = (P + Q) - Q by ring]; exact dvd_sub hd h) h
      · exact not_both hp hc h (by rw [show Q = (P + Q) - P by ring]; exact dvd_sub hd h)
    · exact not_both hp hc (odd_of_two hp hℓ2 (by rw [show 2 * P = (P + Q) + (P - Q) by ring]; exact dvd_add hd h))
        (odd_of_two hp hℓ2 (by rw [show 2 * Q = (P + Q) - (P - Q) by ring]; exact dvd_sub hd h))
  · exact (epoch_ap hℓ2 hc hP h1 (nQ hd)).1 hd
  · refine (epoch_ap hℓ2 hc' hQ.ne' h1' fun h => nQ hd (by rw [show Q = P - (P - Q) by ring]; exact dvd_sub hd h)).2 ?_
    rw [show Q + (P - Q) = P by ring]; exact hd
  · exact (epoch_ap hℓ2 hc' hQ.ne' h1' fun h => not_both hp hc (by rw [show P = (P - Q) + Q by ring]; exact dvd_add h hd) hd).1 hd
  · exact epoch_ap_even hℓ2 hc hP hQ.ne' h1 hd hev
  · intro h
    rcases hpr.dvd_or_dvd h with h | h
    · rcases hpr.dvd_or_dvd h with h | h
      · exact not_both hp hc (by rw [show P = (P - Q) + Q by ring]; exact dvd_add hd h) h
      · exact not_both hp hc h (by rw [show Q = P - (P - Q) by ring]; exact dvd_sub h hd)
    · exact not_both hp hc (odd_of_two hp hℓ2 (by rw [show 2 * P = (P + Q) + (P - Q) by ring]; exact dvd_add h hd))
        (odd_of_two hp hℓ2 (by rw [show 2 * Q = (P + Q) - (P - Q) by ring]; exact dvd_sub h hd))
  · exact epoch_ap_even hℓ2 hc' hQ.ne' hR h1' hd hev

end RH.SpinningTop
