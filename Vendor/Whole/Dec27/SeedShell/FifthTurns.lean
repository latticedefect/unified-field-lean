import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Oct31.IcosianGroup

/-!
# The twelve fifth-turns modulo 11

The finite part of `ShellFiftyFive.lean`, checked by the kernel once. `fifths`: the twelve unit icosians that turn by a fifth, one for each vertex of
the icosahedron. `stepA`, `stepB`: the twelve `2 + ζ` and the twelve `2 + ζ²`, of squared lengths `3 + 2φ` and `5 − 2φ`, whose product is 11.

* `null_A`, `null_B`: modulo either prime above 11, every null vector of four numbers is killed by one of the twelve: all `11⁴` cases.
* `apart_A`, `apart_B`: two different steps of one kind never agree modulo their prime, also after a step of the other kind.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SeedShell

open GoldenIcosian RH.Connect.H4Fold Real Matrix CartanMatrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The twelve fifth-turns and the steps they make -/

/-- The unit icosians that turn by a fifth: `2 Re ζ = 1/φ`. One for each vertex of the icosahedron. -/
def fifths : List Q8 := units.filter fun u => u.x0 = phiInvH

/-- `p + c`. -/
def addInt (c : ℤ) (p : Q8) : Q8 := ⟨p.x0 + (2 * c, 0), p.x1, p.x2, p.x3⟩

/-- The twelve steps `2 + ζ`. -/
def stepA : List Q8 := fifths.map (addInt 2)

/-- The twelve steps `2 + ζ²`. -/
def stepB : List Q8 := fifths.map fun z => addInt 2 (z.mulRaw z).half

theorem fifths_twelve : fifths.length = 12 ∧ fifths.Nodup ∧ stepA.Nodup ∧ stepB.Nodup := by decide +kernel

/-- The squared lengths: `3 + 2φ` and `5 − 2φ`, stored four times. -/
theorem steps_norm : (∀ s ∈ stepA, s.nrdRaw = (12, 8)) ∧ ∀ s ∈ stepB, s.nrdRaw = (20, -8) := by decide +kernel

/-! ### Modulo 11 -/

/-- `a + bφ` read modulo 11 at a root `r` of `x² = x + 1`. -/
def rd (r : ZMod 11) (z : Z2) : ZMod 11 := z.1 + z.2 * r

theorem rd_add (r : ZMod 11) (x y : Z2) : rd r (x + y) = rd r x + rd r y := by
  simp only [rd, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem rd_sub (r : ZMod 11) (x y : Z2) : rd r (x - y) = rd r x - rd r y := by
  simp only [rd, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem rd_neg (r : ZMod 11) (x : Z2) : rd r (-x) = -rd r x := by
  simp only [rd, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem rd_cm {r : ZMod 11} (hr : r ^ 2 = r + 1) (x y : Z2) : rd r (cm x y) = rd r x * rd r y := by
  simp only [rd, cm]; push_cast; linear_combination (-(x.2 : ZMod 11) * y.2) * hr

/-- All four coordinates vanish modulo the prime of `r`. -/
def Dies (r : ZMod 11) (p : Q8) : Prop := rd r p.x0 = 0 ∧ rd r p.x1 = 0 ∧ rd r p.x2 = 0 ∧ rd r p.x3 = 0

instance (r : ZMod 11) (p : Q8) : Decidable (Dies r p) := by unfold Dies; infer_instance

/-- `s̄ x` vanishes, in coordinates modulo 11. -/
def Kills (s : ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11) (a b c d : ZMod 11) : Prop :=
  s.1 * a + s.2.1 * b + s.2.2.1 * c + s.2.2.2 * d = 0 ∧ s.1 * b - s.2.1 * a - s.2.2.1 * d + s.2.2.2 * c = 0 ∧
    s.1 * c + s.2.1 * d - s.2.2.1 * a - s.2.2.2 * b = 0 ∧ s.1 * d - s.2.1 * c + s.2.2.1 * b - s.2.2.2 * a = 0

instance (s : ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11) (a b c d : ZMod 11) : Decidable (Kills s a b c d) := by
  unfold Kills; infer_instance

/-- An icosian modulo 11. -/
def rdQ (r : ZMod 11) (p : Q8) : ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11 := (rd r p.x0, rd r p.x1, rd r p.x2, rd r p.x3)

set_option maxRecDepth 100000 in
/-- **Every null vector modulo 11 is on one of twelve lines**, the lines of the twelve `2 + ζ`. -/
theorem null_A : ∀ a b c d : ZMod 11, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ stepA.map (rdQ 4), Kills s a b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The same at the other prime above 11, for the twelve `2 + ζ²`. -/
theorem null_B : ∀ a b c d : ZMod 11, a * a + b * b + c * c + d * d = 0 → ∃ s ∈ stepB.map (rdQ 8), Kills s a b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Two different steps `2 + ζ` stay different modulo their prime, after any `2 + ξ²`. -/
theorem apart_A : ∀ a ∈ stepA, ∀ a' ∈ stepA, ∀ b ∈ stepB, Dies 4 ((a'.conj.mulRaw a).mulRaw b) → a = a' := by decide +kernel

set_option maxRecDepth 100000 in
/-- Two different steps `2 + ξ²` stay different modulo theirs. -/
theorem apart_B : ∀ b ∈ stepB, ∀ b' ∈ stepB, Dies 8 (b'.conj.mulRaw b) → b = b' := by decide +kernel

/-- `2 + ζ` is a sum of units: `1 + 1 + ζ`. -/
theorem step_sum : (∀ s ∈ stepA, ∃ z ∈ units, s = (one0.add one0).add z) ∧ ∀ s ∈ stepB, ∃ z ∈ units, s = (one0.add one0).add z := by
  decide +kernel

end RH.SeedShell

end
