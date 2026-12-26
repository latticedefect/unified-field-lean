import Vendor.Whole.Dec25.PositiveGeometry.LensFrobenius
import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven
import Vendor.Nov01.E8Arithmetic

/-!
# The tree's Frobenius lemmas are one rule

Tom, 2026-12-25: "try all 3" (the second: the CM and Frobenius rewiring).

`LensFrobenius.frob_root` is the rule for a root of `X² − PX + Q` at every odd prime: fixed when `P² − 4Q` is a square,
sent to the other root when it is not. Elsewhere in the tree the same fact was proved case by case, or computed by the
kernel. Here each is derived from the rule.

* **`sqrt_frob`**: the case `P = 0`. A square root `u` of a nonzero `d` in characteristic `p` has `uᵖ = u` when `d` is a
  square mod `p` and `uᵖ = −u` when it is not.
* **`frobenius_sqrt_of_not_isSquare_of_rule`**: the statement of `RH.OggShtuka.frobenius_sqrt_of_not_isSquare`
  (`DeuringBridge/CMReductionSeven`, the Frobenius of `√−7` for the curve with complex multiplication by `ℚ(√−7)`), from
  the rule. **`frobenius_sqrt_neg_two_of_rule`**: the statement of `RH.OggShtuka.frobenius_sqrt_neg_two`
  (`DeuringBridge/CMReduction`, `√−2`, supersingular at `p ≡ 5, 7 (mod 8)`), from the rule and Mathlib's value of
  `(−2/p)`. **`sqrt_neg_two_split`**: the other half, which the tree did not have: at `p ≡ 1, 3 (mod 8)`, `uᵖ = u`.
* **`fib_ranks_of_rule`**: `41 ∣ F(40)`, `83 ∣ F(84)`, `167 ∣ F(168)`, E8Arithmetic's `fib_ranks_chain_vendored` (proved
  there by the kernel), from `LensFrobenius.fib_frob`: the Fibonacci rank at a prime is `p ∓ 1` by `(5/p)`.
* **`hum167_of_rule`**: Hum167's three inert fields, `−1`, `−3` and `5` are not squares mod 167 (proved there by the
  kernel), from quadratic reciprocity (`ZMod.exists_sq_eq_neg_one_iff`, `LensFrobenius.isSquare_neg_three_iff`,
  `RH.GluedGenus.five_isSquare_iff_vendored`): `167 ≡ 3 (mod 4)`, `≡ 2 (mod 3)`, `≡ 2 (mod 5)`.

**Triviality check.** These are restatements of the tree's lemmas with new proofs; the content is that the five proofs
(two by Euler's criterion written out, three by kernel computation) are one rule. `sqrt_neg_two_split` is the one statement
the tree lacked. Nothing about the curves themselves is proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LensCM

open RH.LensFrobenius

/-- **A square root under Frobenius**: `uᵖ = u` when `d` is a square mod `p`, `uᵖ = −u` when it is not. -/
theorem sqrt_frob {κ : Type*} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2) {d : ℤ}
    (hd0 : (d : ZMod p) ≠ 0) {u : κ} (hu : u ^ 2 = d) :
    (IsSquare (d : ZMod p) → frobenius κ p u = u) ∧ (¬ IsSquare (d : ZMod p) → frobenius κ p u = -u) := by
  have hx : u ^ 2 = ((0 : ℤ) : κ) * u - ((-d : ℤ) : κ) := by push_cast; rw [hu]; ring
  have e : ((0 ^ 2 - 4 * (-d) : ℤ) : ZMod p) = ((4 * d : ℤ) : ZMod p) := by congr 1; ring
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast cast_ne_zero_of_prime Nat.prime_two hp2
  have h4 : ((4 : ℤ) : ZMod p) ≠ 0 := by
    have : ((4 : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) * ((2 : ℤ) : ZMod p) := by push_cast; norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hsq4 : IsSquare ((4 : ℤ) : ZMod p) := ⟨2, by push_cast; norm_num⟩
  have hsq : IsSquare ((4 * d : ℤ) : ZMod p) ↔ IsSquare (d : ZMod p) := by
    rw [isSquare_mul_iff h4 hd0]
    simp only [hsq4, true_iff]
  have hD : ((0 ^ 2 - 4 * (-d) : ℤ) : ZMod p) ≠ 0 := by
    rw [e]; push_cast
    exact mul_ne_zero (by exact_mod_cast h4) hd0
  obtain ⟨h1, h2'⟩ := frob_root hp2 0 (-d) hx hD
  rw [e, hsq] at h1 h2'
  refine ⟨fun h => by rw [frobenius_def]; exact h1 h, fun h => by rw [frobenius_def, h2' h]; simp⟩

/-- **`RH.OggShtuka.frobenius_sqrt_of_not_isSquare` from the rule.** -/
theorem frobenius_sqrt_of_not_isSquare_of_rule {κ : Type} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p] {d : ℤ}
    (hd : ¬ IsSquare (d : ZMod p)) {u : κ} (hu : u ^ 2 = d) : frobenius κ p u = -u := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hd
    exact ⟨(d : ZMod 2), by generalize (d : ZMod 2) = z; fin_cases z <;> rfl⟩
  have hne : (d : ZMod p) ≠ 0 := fun h0 => hd ⟨0, by rw [h0]; ring⟩
  exact (sqrt_frob hp2 hne hu).2 hd

/-- **`RH.OggShtuka.frobenius_sqrt_neg_two` from the rule**: `u² = −2`, `p ≡ 5, 7 (mod 8)`. -/
theorem frobenius_sqrt_neg_two_of_rule {κ : Type} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) {u : κ} (hu : u ^ 2 = -2) : frobenius κ p u = -u := by
  have hp2 : p ≠ 2 := by omega
  have hns : ¬ IsSquare ((-2 : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  exact frobenius_sqrt_of_not_isSquare_of_rule hns (by rw [hu]; push_cast; ring)

/-- **The other half, at `p ≡ 1, 3 (mod 8)`**: there `√−2` is fixed by Frobenius. -/
theorem sqrt_neg_two_split {κ : Type} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) {u : κ} (hu : u ^ 2 = -2) : frobenius κ p u = u := by
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]
    omega
  have hne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    have : ((2 : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast cast_ne_zero_of_prime Nat.prime_two hp2
    push_cast at this ⊢
    exact neg_ne_zero.2 this
  exact (sqrt_frob hp2 hne (by rw [hu]; push_cast; ring)).1 hsq

/-- **E8Arithmetic's Fibonacci ranks from the rule**: `41 ∣ F(40)`, `83 ∣ F(84)`, `167 ∣ F(168)`. -/
theorem fib_ranks_of_rule : 41 ∣ Nat.fib 40 ∧ 83 ∣ Nat.fib 84 ∧ 167 ∣ Nat.fib 168 := by
  refine ⟨?_, ?_, ?_⟩
  · haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    exact (fib_frob (p := 41) (by norm_num) (by norm_num)).1 (by norm_num)
  · haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
    exact (fib_frob (p := 83) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact (fib_frob (p := 167) (by norm_num) (by norm_num)).2 (by norm_num)

/-- **Hum167's three inert fields from quadratic reciprocity.** -/
theorem hum167_of_rule : (∀ y : ZMod 167, y ^ 2 ≠ -1) ∧ (∀ y : ZMod 167, y ^ 2 ≠ -3) ∧ (∀ y : ZMod 167, y ^ 2 ≠ 5) := by
  have of_not : ∀ a : ZMod 167, ¬ IsSquare a → ∀ y : ZMod 167, y ^ 2 ≠ a := fun a ha y hy => ha ⟨y, by rw [← hy, sq]⟩
  refine ⟨of_not _ ?_, of_not _ ?_, of_not _ ?_⟩
  · rw [ZMod.exists_sq_eq_neg_one_iff]; norm_num
  · have := (isSquare_neg_three_iff (p := 167) (by norm_num) (by norm_num)).not.2 (by norm_num)
    push_cast at this
    exact this
  · rw [RH.GluedGenus.five_isSquare_iff_vendored 167 (by norm_num) (by norm_num)]
    norm_num

end RH.LensCM

#print axioms RH.LensCM.sqrt_frob
#print axioms RH.LensCM.frobenius_sqrt_of_not_isSquare_of_rule
#print axioms RH.LensCM.frobenius_sqrt_neg_two_of_rule
#print axioms RH.LensCM.sqrt_neg_two_split
#print axioms RH.LensCM.fib_ranks_of_rule
#print axioms RH.LensCM.hum167_of_rule
