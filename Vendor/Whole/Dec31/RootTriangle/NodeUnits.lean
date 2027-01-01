import Vendor.Whole.Dec31.RootTriangle.NiemeierSilent
import Vendor.Oct31.CMOrders
import Vendor.Whole.Dec30.TwinLink.HurwitzFrames
import Vendor.Whole.Dec14.CdBalance.CdClassOne

/-!
# The one node's turns, counted: `24`, `12`, `4` units at `2`, `3`, `7`

Tom, 2026-12-31: "Prove it" (the node's turns as quaternion units).

The one node of a silent level is a supersingular curve, and its ring of endomorphisms is a maximal order of the definite quaternion algebra ramified at
`p`. Its units are its turns. `NodeSymmetry.lean` could not count them (Mathlib has no automorphism group of a curve); the tree has the orders:

* at `2`, the Hurwitz order, with class number one (`RH.CdBalance.classNumberOne_two`) and `24` units (`RH.TwinLink.hurwitz_length`);
* at `3` and `7`, `Lam1 0 ⊂ ℍ(−1, −3)` and `Lam1 1 ⊂ ℍ(−1, −7)` (`RH.Thesis.Ricci.CMOrders.Lam1`, maximal at every `p = 4m + 3`,
  `isMaximalOrder_Lam1`), the first with class number one (`classNumberOne_three`).

Here:
* **`nrd_coords`**: an element `a + b i + c (1 + j)/2 + d (i + k)/2` of `Lam1 m` has reduced norm `((2a + c)² + (2b + d)² + (4m + 3)(c² + d²))/4`.
* **`units_three`**: the units of `Lam1 0` are exactly the twelve listed (`twelve_units`).
* **`units_seven`**: the units of `Lam1 1` are exactly `±1, ±i`.
* **`turns_match`**: `24, 12, 4` are `24/(p − 1)` at `p = 2, 3, 7`: the node's turns, the number of blocks of the Niemeier lattice `A_{p−1}^{24/(p−1)}`,
  and the weight `1/|O*| = (p − 1)/24` of the one node in Eichler's mass.

**What it teaches.** At `2`, `3`, `7` the node's turns are counted by its quaternions: `24` (the Hurwitz units, D₄'s roots), `12` (the Eisenstein
quaternions), `4` (`±1, ±i`), and each is `24/(p − 1)`. The mass of the network, `(p − 1)/24` in units of all turns, is one over the node's turns.

**Not here.** That these orders are the endomorphism rings of the nodes (Deuring; the tree has `RH.OggShtuka`'s `DeuringEvery` as a named input). The
levels `5` and `13` (`p ≡ 1 mod 4`, other orders).
-/

set_option autoImplicit false

namespace RH.RootTriangle

open RH.Thesis.Ricci.CMOrders QuaternionAlgebra

/-- The element of `Lam1 m` with coordinates `a, b, c, d`. -/
def lamElt (m a b c d : ℤ) : BB m := a • f0 m + b • f1 m + c • f2 m + d • f3 m

theorem lamElt_mem (m a b c d : ℤ) : lamElt m a b c d ∈ Lam1 m := mem_Lam1.2 ⟨a, b, c, d, rfl⟩

/-- **Every element of `Lam1 m` has coordinates.** -/
theorem lam1_coords {m : ℤ} {x : BB m} (hx : x ∈ Lam1 m) : ∃ a b c d, x = lamElt m a b c d := mem_Lam1.1 hx

/-- **The reduced norm in coordinates.** -/
theorem nrd_coords (m a b c d : ℤ) :
    nrd (lamElt m a b c d) = (((2 * a + c) ^ 2 + (2 * b + d) ^ 2 + (4 * m + 3) * (c ^ 2 + d ^ 2) : ℤ) : ℚ) / 4 := by
  simp [lamElt, nrd, f0, f1, f2, f3]
  ring

theorem nrd_one_iff (m a b c d : ℤ) :
    nrd (lamElt m a b c d) = 1 ↔ (2 * a + c) ^ 2 + (2 * b + d) ^ 2 + (4 * m + 3) * (c ^ 2 + d ^ 2) = 4 := by
  rw [nrd_coords, div_eq_one_iff_eq (by norm_num)]
  exact_mod_cast Iff.rfl

/-- The twelve units of `Lam1 0`, in coordinates. -/
def twelve_units : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-1, 0, 0, 0), (-1, 0, 1, 0), (0, -1, 0, 0), (0, -1, 0, 1), (0, 0, -1, 0), (0, 0, 0, -1), (0, 0, 0, 1), (0, 0, 1, 0),
    (0, 1, 0, -1), (0, 1, 0, 0), (1, 0, -1, 0), (1, 0, 0, 0)]

/-- **The units of `Lam1 0` at `3` are the twelve listed.** -/
theorem units_three (a b c d : ℤ) : nrd (lamElt 0 a b c d) = 1 ↔ (a, b, c, d) ∈ twelve_units := by
  rw [nrd_one_iff]
  constructor
  · intro h
    have hc : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg (2 * b + d), sq_nonneg d]
    have hd : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg (2 * b + d), sq_nonneg c]
    have hc' : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hd' : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have ha : (2 * a + c) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * b + d), sq_nonneg c, sq_nonneg d]
    have hb : (2 * b + d) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg c, sq_nonneg d]
    have ha' : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb' : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨ha1, ha2⟩ := ha'; obtain ⟨hb1, hb2⟩ := hb'; obtain ⟨hc1, hc2⟩ := hc'; obtain ⟨hd1, hd2⟩ := hd'
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> simp_all [twelve_units]
  · intro h
    simp only [twelve_units, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

/-- **The units of `Lam1 1` at `7` are `±1, ±i`.** -/
theorem units_seven (a b c d : ℤ) :
    nrd (lamElt 1 a b c d) = 1 ↔ (a, b, c, d) ∈ [(-1, 0, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0)] := by
  rw [nrd_one_iff]
  constructor
  · intro h
    have hc : c = 0 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg (2 * b + d), sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg (2 * a + c), sq_nonneg (2 * b + d), sq_nonneg c, sq_nonneg d]
    subst hc; subst hd
    have ha' : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    have hb' : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    obtain ⟨ha1, ha2⟩ := ha'; obtain ⟨hb1, hb2⟩ := hb'
    interval_cases a <;> interval_cases b <;> simp_all
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num

/-- **The counts match the turns**: `24, 12, 4` are `24/(p − 1)` at `2, 3, 7`, with the Hurwitz units of the tree. -/
theorem turns_match :
    RH.TwinLink.hurwitz.length = 24 / (2 - 1) ∧ twelve_units.length = 24 / (3 - 1) ∧ twelve_units.Nodup ∧
      ([(-1, 0, 0, 0), (0, -1, 0, 0), (0, 1, 0, 0), (1, 0, 0, 0)] : List (ℤ × ℤ × ℤ × ℤ)).length = 24 / (7 - 1) :=
  ⟨RH.TwinLink.hurwitz_length, by decide, by decide, by decide⟩

end RH.RootTriangle
