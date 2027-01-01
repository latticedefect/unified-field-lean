import Vendor.Whole.Dec31.RootTriangle.NodeUnits
import Vendor.Whole.Dec14.CdBalance.CdGammaThirteen
import Vendor.Whole.Dec15.CdData.RamifiedExactly

/-!
# The node's turns at all five silent levels: `24, 12, 6, 4, 2`

Tom, 2026-12-31: "Prove it" (the unit counts at `5` and `13`).

The five definite quaternion algebras of class number one are ramified exactly at `2, 3, 5, 7, 13` (`RH.CdData.isDefiniteRamifiedExactlyAt_two`, …,
`_thirteen`): `(−1, −1)`, `(−1, −3)`, `(−3, −5)`, `(−1, −7)`, `(−2, −13)`, the silent primes. `NodeUnits.lean` counted the units at `2, 3, 7`. Here the two
left:

* **`units_five`**: the units of `Lam0 1 = ℤ⟨1, (1 + i)/2, (j + k)/2, (i + k)/3⟩ ⊂ ℍ(−3, −5)` (the tree's maximal order at `5`, `RH.CdBalance.gamma_five`)
  are exactly six: `±1, ±(1 + i)/2, ±(1 − i)/2`, the sixth roots of unity.
* **`units_thirteen`**: the units of Pizer's order `O13 ⊂ ℍ(−2, −13)` (maximal, `RH.CdBalance.O13`) are exactly `±1`.
* **`all_turns`**: the unit counts at `2, 3, 5, 7, 13` are `24, 12, 6, 4, 2`, each `24/(p − 1)`.

**What it teaches.** At every silent level the one node's turns are counted by its quaternions, and the count is `24/(p − 1)`: the number of blocks
`A_{p−1}` in the Niemeier lattice with Coxeter number `p` (`prime_coxeter_classes`), and one over the node's share `(p − 1)/24` of the mass. At `5` the
turns are the sixth roots of unity: the third turn of `y² = x³ + 1` with `−1` (`node_five`).

**Not here.** That each order is the endomorphism ring of the node (Deuring, `DeuringEvery` a named input).
-/

set_option autoImplicit false

namespace RH.RootTriangle

open RH.Thesis.Ricci.CMOrders QuaternionAlgebra

/-! ## At `5`: `Lam0 1 ⊂ ℍ(−3, −5)` -/

/-- The element of `Lam0 1` with coordinates `a, b, c, d`. -/
def lam0Elt (a b c d : ℤ) : BA 1 := a • e0 1 + b • e1 1 + c • e2 1 + d • e3 1

theorem lam0_coords {x : BA 1} (hx : x ∈ Lam0 1) : ∃ a b c d, x = lam0Elt a b c d := mem_Lam0.1 hx

theorem nrd_lam0 (a b c d : ℤ) :
    nrd (lam0Elt a b c d) = ((9 * (2 * a + b) ^ 2 + 3 * (3 * b + 2 * d) ^ 2 + 45 * c ^ 2 + 15 * (3 * c + 2 * d) ^ 2 : ℤ) : ℚ) / 36 := by
  simp [lam0Elt, nrd, e0, e1, e2, e3]
  ring

/-- **The units of `Lam0 1` at `5`: six.** -/
theorem units_five (a b c d : ℤ) :
    nrd (lam0Elt a b c d) = 1 ↔
      (a, b, c, d) ∈ [(-1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)] := by
  rw [nrd_lam0, div_eq_one_iff_eq (by norm_num)]
  have cast : ∀ z : ℤ, ((z : ℚ) = 36 ↔ z = 36) := fun z => by exact_mod_cast Iff.rfl
  rw [show ((36 : ℚ)) = ((36 : ℤ) : ℚ) by norm_num, Int.cast_inj]
  constructor
  · intro h
    have hc : -1 < c ∧ c < 1 := ⟨by nlinarith [sq_nonneg (2 * a + b), sq_nonneg (3 * b + 2 * d), sq_nonneg (3 * c + 2 * d)],
      by nlinarith [sq_nonneg (2 * a + b), sq_nonneg (3 * b + 2 * d), sq_nonneg (3 * c + 2 * d)]⟩
    have hc0 : c = 0 := by omega
    subst hc0
    have hd : -1 < d ∧ d < 1 := ⟨by nlinarith [sq_nonneg (2 * a + b), sq_nonneg (3 * b + 2 * d)],
      by nlinarith [sq_nonneg (2 * a + b), sq_nonneg (3 * b + 2 * d)]⟩
    have hd0 : d = 0 := by omega
    subst hd0
    have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * a + b)], by nlinarith [sq_nonneg (2 * a + b)]⟩
    have hab : -2 ≤ 2 * a + b ∧ 2 * a + b ≤ 2 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    have ha : -1 ≤ a ∧ a ≤ 1 := by omega
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> simp_all
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

/-! ## At `13`: Pizer's `O13 ⊂ ℍ(−2, −13)` -/

open RH.CdBalance in
/-- The element of `O13` with coordinates `a, b, c, d`. -/
def o13Elt (a b c d : ℤ) : B13 := a • g13_0 + b • g13_1 + c • g13_2 + d • g13_3

open RH.CdBalance in
theorem o13_coords {x : B13} (hx : x ∈ O13) : ∃ a b c d, x = o13Elt a b c d := mem_O13.1 hx

open RH.CdBalance in
theorem nrd_o13 (a b c d : ℤ) :
    nrd (o13Elt a b c d) = ((4 * a ^ 2 + 2 * b ^ 2 + 52 * (a + b + 2 * c) ^ 2 + 26 * (2 * a + b + 4 * d) ^ 2 : ℤ) : ℚ) / 16 := by
  simp [o13Elt, nrd, g13_0, g13_1, g13_2, g13_3]
  ring

/-- **The units of Pizer's order at `13`: `±1`.** -/
theorem units_thirteen (a b c d : ℤ) : nrd (o13Elt a b c d) = 1 ↔ (a, b, c, d) ∈ [(-2, 0, 1, 1), (2, 0, -1, -1)] := by
  rw [nrd_o13, div_eq_one_iff_eq (by norm_num)]
  rw [show ((16 : ℚ)) = ((16 : ℤ) : ℚ) by norm_num, Int.cast_inj]
  constructor
  · intro h
    have hs : -1 < a + b + 2 * c ∧ a + b + 2 * c < 1 :=
      ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (2 * a + b + 4 * d)],
        by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (2 * a + b + 4 * d)]⟩
    have ht : -1 < 2 * a + b + 4 * d ∧ 2 * a + b + 4 * d < 1 :=
      ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b + 2 * c)],
        by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b + 2 * c)]⟩
    have hs0 : a + b + 2 * c = 0 := by omega
    have ht0 : 2 * a + b + 4 * d = 0 := by omega
    rw [hs0, ht0] at h
    have ha : -2 ≤ a ∧ a ≤ 2 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    have hb : -2 ≤ b ∧ b ≤ 2 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> (try (simp at h; done))
    · obtain rfl : c = 1 := by omega
      obtain rfl : d = 1 := by omega
      simp
    · obtain rfl : c = -1 := by omega
      obtain rfl : d = -1 := by omega
      simp
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

/-- **All five**: the unit counts at `2, 3, 5, 7, 13` are `24, 12, 6, 4, 2 = 24/(p − 1)`. -/
theorem all_turns :
    [RH.TwinLink.hurwitz.length, twelve_units.length,
        ([(-1, 0, 0, 0), (-1, 1, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)] : List (ℤ × ℤ × ℤ × ℤ)).length,
        ([(-1, 0, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0)] : List (ℤ × ℤ × ℤ × ℤ)).length,
        ([(-2, 0, 1, 1), (2, 0, -1, -1)] : List (ℤ × ℤ × ℤ × ℤ)).length] =
      [2, 3, 5, 7, 13].map fun p => 24 / (p - 1) := by
  rw [RH.TwinLink.hurwitz_length]; decide

end RH.RootTriangle
