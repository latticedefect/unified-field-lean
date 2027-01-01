import Vendor.Whole.Jan01.TwinFq.Cyclotomy
import Vendor.Whole.Dec31.RootTriangle.RootTriangle

/-!
# The twin pair on the two twisting fields: the step, the Frobenius signs, the walk round the three fields

Tom, 2027-01-01: "it should be building not on bounds but the cyclootomic fields the two twisting feilds and the triality should
lik this to it"; the two twisting fields are `ℚ(√2)` and `ℚ(√−2)` ("Yes, those two"). With `ℚ(i)` they are the three quadratic
fields inside `ℚ(ζ₈)`, whose Galois group is the odd classes mod `8`.

## Used by name

* `RH.RootTriangle.exists_sq_sub_two_sq`, `three_forms`, `splits_and_adds` (`Dec31/RootTriangle`: "the Frobenius splits and lets
  it add"): every odd prime is `x² + y²`, `x² + 2y²` or `x² − 2y²`; `RH.CongruentNumber.exists_sq_add_two_sq`; Mathlib's
  `Nat.Prime.sq_add_sq`.
* `RH.TwinFq.twin_step_characters` (join 859), `RH.FreyChain.chi8_mul_chi8'`, `RH.TwinPrime.twin_reduce_alike`.
* Mathlib's `legendreSym.eq_pow` (Euler's criterion: Frobenius on a square root), `legendreSym.at_two`, `legendreSym.at_neg_two`.
* `RH.TwinPrime.TwinFrey.tf`, `tf_symm`, `RH.ChowlaMany.tripleQuad_twinFrey`.

## Here

1. **The step in the Galois group of `ℚ(ζ₈)`** (`twin_step_frobenius`): for `n ≡ 1 (mod 4)`, `n + 2 ≡ 3n (mod 8)`; for
   `n ≡ 3 (mod 4)`, `n + 2 ≡ −n (mod 8)`. At a twin prime pair the Frobenius of `p + 2` is the Frobenius of `p` times that of `3`,
   or times complex conjugation. On the three characters this is `twin_step_characters`: the two twisting fields are exchanged and
   `ℚ(i)` is kept, each with the sign of the character at `3`.
2. **The two Frobenius signs of a twin prime pair are one sign** (`twin_frobenius_signs`): for primes `p`, `p + 2`, `p` odd,
   `2^{(p−1)/2} ≡ χ₈(p) (mod p)` and `(−2)^{(p+1)/2} ≡ χ₈(p) (mod p + 2)`: Frobenius at `p` on `√2` and Frobenius at `p + 2` on
   `√−2` are the same sign.
3. **The pair walks the three fields** (`twin_pair_walks_fields`): for primes `p`, `p + 2`:
   `p ≡ 3 (mod 8)`: `p = x² + 2y²` and `p + 2 = u² + v²`; `p ≡ 5`: `p = x² + y²` and `p + 2 = u² − 2v²`;
   `p ≡ 7`: `p = x² − 2y²` and `p + 2 = u² + 2v²`; `p ≡ 1`: `p = x² + y²` and `p + 2 = u² + 2v²`.
   The field in which the prime is a norm moves in the order `√−2`, `√−1`, `√2`, and then all three.
4. **Over `𝔽_q`, exchanging the two nodes is exchanging the pair, and it costs the third field** (`tf_exchange`,
   `tripleQuad_exchange`): `tf(−2 − n) = χ(−1) tf(n)`. The map `n ↦ −2 − n` sends the pair `(n, n + 2)` to `(−(n + 2), −n)` and
   the node `n = 0` (twist by `2`) to the node `n = −2` (twist by `−2`); the three-point sum changes by the character of `ℚ(i)`.
   `tf_symm` is the case `χ(−1) = 1`.

## What it teaches

The three quadratic fields of `ℚ(ζ₈)` are the three places a twin pair lives: its two members are norms from two of them, fixed
by `p mod 8`, its Frobenius signs on `√2` and `√−2` agree, and exchanging the members exchanges the two twisting fields at the
price of a twist by the third, `ℚ(i)`. That exchange is one of the three transpositions of the three shifts (the triality of
`RH.ChowlaMany`), the one that fixes the cusp at infinity.

## What it is not

Each statement here takes a twin prime pair as given, or is about all odd `n`. None of them says that there are infinitely many
twin prime pairs; `RH.TwinPrime.TwinPrimeStatement` is not proved. `x² − 2y²` for `p ≡ 1 (mod 8)` is not in the tree and is not
used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace RH.TwinFq

/-! ## 1. The step in the Galois group of `ℚ(ζ₈)` -/

/-- **The twin step on the odd classes mod `8`**: `n + 2 ≡ 3n` when `n ≡ 1 (mod 4)`, and `n + 2 ≡ −n` when `n ≡ 3 (mod 4)`. In
`Gal(ℚ(ζ₈)/ℚ) = (ℤ/8)ˣ` the step is multiplication by the class of `3`, or by the class of `−1` (complex conjugation). -/
theorem twin_step_frobenius (n : ℕ) :
    (n % 4 = 1 → ((n + 2 : ℕ) : ZMod 8) = 3 * (n : ZMod 8)) ∧
    (n % 4 = 3 → ((n + 2 : ℕ) : ZMod 8) = -(n : ZMod 8)) := by
  have hc : ∀ m : ℕ, (m : ZMod 8) = ((m % 8 : ℕ) : ZMod 8) := fun m => (ZMod.natCast_mod m 8).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hc (n + 2), hc n]
    rcases (show n % 8 = 1 ∨ n % 8 = 5 by omega) with h8 | h8
    · rw [show (n + 2) % 8 = 3 by omega, h8]
      rfl
    · rw [show (n + 2) % 8 = 7 by omega, h8]
      rfl
  · rw [hc (n + 2), hc n]
    rcases (show n % 8 = 3 ∨ n % 8 = 7 by omega) with h8 | h8
    · rw [show (n + 2) % 8 = 5 by omega, h8]
      rfl
    · rw [show (n + 2) % 8 = 1 by omega, h8]
      rfl

/-! ## 2. The two Frobenius signs of a twin prime pair -/

/-- **The two Frobenius signs of a twin prime pair are one sign.** For primes `p`, `p + 2` with `p` odd: `2^{(p−1)/2} ≡ χ₈(p)`
modulo `p` and `(−2)^{(p+1)/2} ≡ χ₈(p)` modulo `p + 2` (Euler's criterion at the two twisting fields, with
`χ₈′(p + 2) = χ₈(p)`). -/
theorem twin_frobenius_signs {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h2 : p ≠ 2) :
    (2 : ZMod p) ^ (p / 2) = ((ZMod.χ₈ (p : ZMod 8) : ℤ) : ZMod p) ∧
    (-2 : ZMod (p + 2)) ^ ((p + 2) / 2) = ((ZMod.χ₈ (p : ZMod 8) : ℤ) : ZMod (p + 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p + 2).Prime := ⟨hq⟩
  have hodd : Odd p := hp.odd_of_ne_two h2
  have hpos : 0 < p := hp.pos
  constructor
  · have h := legendreSym.eq_pow p 2
    rw [legendreSym.at_two h2] at h
    push_cast at h
    exact h.symm
  · have h := legendreSym.eq_pow (p + 2) (-2)
    rw [legendreSym.at_neg_two (by omega : p + 2 ≠ 2), (twin_step_characters hodd).2.2] at h
    push_cast at h
    exact h.symm

/-! ## 3. The pair walks the three fields -/

/-- **A twin prime pair walks the three fields of `ℚ(ζ₈)`.** For primes `p`, `p + 2`: by the class of `p` mod `8`, the two members
are norms from `ℚ(√−2)` then `ℚ(i)`; from `ℚ(i)` then `ℚ(√2)`; from `ℚ(√2)` then `ℚ(√−2)`; from `ℚ(i)` then `ℚ(√−2)`. -/
theorem twin_pair_walks_fields {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) :
    (p % 8 = 3 → (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = p) ∧ (∃ u v : ℤ, u ^ 2 + v ^ 2 = ((p + 2 : ℕ) : ℤ))) ∧
    (p % 8 = 5 → (∃ x y : ℤ, x ^ 2 + y ^ 2 = p) ∧ (∃ u v : ℤ, u ^ 2 - 2 * v ^ 2 = ((p + 2 : ℕ) : ℤ))) ∧
    (p % 8 = 7 → (∃ x y : ℤ, x ^ 2 - 2 * y ^ 2 = p) ∧ (∃ u v : ℤ, u ^ 2 + 2 * v ^ 2 = ((p + 2 : ℕ) : ℤ))) ∧
    (p % 8 = 1 → (∃ x y : ℤ, x ^ 2 + y ^ 2 = p) ∧ (∃ u v : ℤ, u ^ 2 + 2 * v ^ 2 = ((p + 2 : ℕ) : ℤ))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p + 2).Prime := ⟨hq⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, y, -, -, hxy⟩ := RH.CongruentNumber.exists_sq_add_two_sq hp (Or.inr h)
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p + 2) (by omega)
    exact ⟨⟨x, y, hxy⟩, ⟨u, v, by exact_mod_cast huv⟩⟩
  · obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    obtain ⟨u, v, huv⟩ := RH.RootTriangle.exists_sq_sub_two_sq hq (by omega)
    exact ⟨⟨x, y, by exact_mod_cast hxy⟩, ⟨u, v, huv⟩⟩
  · obtain ⟨x, y, hxy⟩ := RH.RootTriangle.exists_sq_sub_two_sq hp h
    obtain ⟨u, v, -, -, huv⟩ := RH.CongruentNumber.exists_sq_add_two_sq hq (Or.inl (by omega))
    exact ⟨⟨x, y, hxy⟩, ⟨u, v, huv⟩⟩
  · obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    obtain ⟨u, v, -, -, huv⟩ := RH.CongruentNumber.exists_sq_add_two_sq hq (Or.inr (by omega))
    exact ⟨⟨x, y, by exact_mod_cast hxy⟩, ⟨u, v, huv⟩⟩

/-! ## 4. Over `𝔽_q`: exchanging the two nodes is exchanging the pair -/

section Frey

open RH.TwinPrime.TwinFrey RH.TwinPrime.Octic RH.ChowlaMany

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Exchanging the pair twists by the third field**: `tf(−2 − n) = χ(−1) tf(n)`. The map `n ↦ −2 − n` sends the pair
`(n, n + 2)` to `(−(n + 2), −n)` and exchanges the two nodes `n = 0`, `n = −2` of the twin Frey family. -/
theorem tf_exchange (n : F) : tf (-2 - n) = qc F (-1) * tf n := by
  unfold tf
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.neg F).trans (Equiv.subRight 2)) _ _ fun x => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  have e : (-x - 2) * (-x - 2 - n) * (-x - 2 + 2) = (-1) * (x * (x - (-2 - n)) * (x + 2)) := by ring
  have h1 : qc F (-1) * qc F (-1) = 1 := by
    rw [← map_mul]
    norm_num
  rw [e, map_mul (qc F) (-1), ← mul_assoc, h1, one_mul]

/-- **The three-point sum at the exchanged pair** is the same up to the character of `ℚ(i)`. -/
theorem tripleQuad_exchange (hF : ringChar F ≠ 2) (n : F) :
    ((tripleQuad 0 ((-2 - n) / 4) (-(1 / 2)) : ℤ) : ℂ) =
      qc F (-1) * ((tripleQuad 0 (n / 4) (-(1 / 2)) : ℤ) : ℂ) := by
  rw [tripleQuad_twinFrey hF, tripleQuad_twinFrey hF, tf_exchange]
  ring

end Frey

#print axioms RH.TwinFq.twin_step_frobenius
#print axioms RH.TwinFq.twin_frobenius_signs
#print axioms RH.TwinFq.twin_pair_walks_fields
#print axioms RH.TwinFq.tf_exchange
#print axioms RH.TwinFq.tripleQuad_exchange

end RH.TwinFq
