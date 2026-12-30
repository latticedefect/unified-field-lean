import Vendor.Whole.Dec30.TwinLink.ChiralChain
import Vendor.Whole.Dec30.TwinLink.CoxeterStack
import Vendor.Whole.Dec25.AbcStacking.TimeCrystal
import Vendor.Whole.Dec25.AbcStacking.Stacking

/-!
# Chirality and ABC stacking: every twin pair stacks the same way, and its hand is the pentagram's

Tom, 2026-12-30: "chirality to abc stacking"; 2026-12-25: "yeah its a time crsytal and chirlaity abc stacking".

The AbcStacking folder (Dec25) has the stack's handedness: three layers `A, B, C` a third of a turn apart (`RH.AbcStacking.layer`), the order
`ABC` against `ACB` (`abc_ne_acb`), the handedness `hand p q r = (p − q)(q − r)(r − p)` that a swap of two layers reverses (`hand_swap`), and a
spinning hole that stacks `ABC` one way and `ACB` the other (`spin_stacks`, `spin_stacks_neg`). E8's Coxeter element splits as
`C = C¹⁵ · C¹⁰ · C⁶`, and the stack's three positions are `1, C¹⁰, C²⁰` on the Hurwitz side (`CoxeterStack.lean`), the pentagon turn `C⁶` on
the other.

* **Every twin pair stacks `C, A, B`** (`twin_stack`): the lower twin is in position `C` (`C^{10p} = C²⁰ = x ↦ x ω²`), the middle in `A`, the
  upper twin in `B` (`x ↦ x ω⁴`); as layers of the time crystal, `layer (−1), layer 0, layer 1`: the `ABC` order, the stack of the hole that
  spins the positive way. Its handedness in the layer indices is `hand (−1) 0 1 = 2` for every twin pair (`twin_stack_hand`).
* **The twin mirror keeps the stack and swaps the pentagram hand** (`mirror_stack_pentagram`): the mirror pair `p′ ≡ −(p + 2) (mod 30)` sits
  in the same stacking positions (lower twin at `C`), and on the other pentagram hand (`C¹² ↔ C¹⁸`). The mirror exchanges the two twins'
  layers, which reverses the stack (`hand_swap`), and reverses the axis, which reverses it back. The pentagram hand is read at the middle
  (`K ≡ ±2 mod 5`), which reversing the axis leaves in place, so there the mirror changes the hand once.
* **`chiral_stack_chain`**: for every table wave, the twin link with the Coxeter factors, the twin stack, the mirror, the hands of join 525,
  and the two stacks `ABC ≠ ACB`.

**What it teaches.** E8's Coxeter element carries two kinds of hand. The three-fold screw `C¹⁰` on the Hurwitz side is the `ABC` stacking of a
close packing, and every twin pair has the same stacking hand: lower twin, middle, upper twin in `C, A, B`, because `3` divides the middle.
The pentagon turn `C⁶` on the icosian side carries the pentagram hand, and there twin pairs come in both: `C¹²` with the lower twin split in
`ℤ[φ]`, `C¹⁸` with the upper. So the chirality of the twin chain is pentagonal; the stacking is achiral among twins, one `ABC` for all.

**What was there**, used by name: `RH.AbcStacking.layer`, `layer_eq_iff`, `abc_ne_acb`, `hand`, `hand_swap` (Dec25); `twin_hand`,
`chiral_twin_chain`'s pieces (join 525); `coxeter_three_factors`, `stack_readings`, `layer_A_of`, `layer_B_of`, `layer_C_of`
(`CoxeterStack.lean`); `wave_twin_link`.

**Triviality check.** `twin_stack` is `p ≡ 2 (mod 3)` for a lower twin past 3, read through the Coxeter screw and the time crystal's layers;
`mirror_stack_pentagram` is residue arithmetic mod 30. The content is the reading: the twin chain's hand lives in the pentagon factor of the
Coxeter element, and its stacking factor is the same for every twin pair.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **Every twin pair stacks `C, A, B`**: the lower twin in position `C`, the middle in `A`, the upper in `B`, in the Coxeter screw and in the
time crystal's layers. -/
theorem twin_stack {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p) :
    p % 3 = 2 ∧ LayerC p ∧ LayerA (p + 1) ∧ LayerB (p + 2) ∧
    RH.AbcStacking.layer (p : ℤ) = RH.AbcStacking.layer (-1) ∧ RH.AbcStacking.layer ((p + 1 : ℕ) : ℤ) = RH.AbcStacking.layer 0 ∧
    RH.AbcStacking.layer ((p + 2 : ℕ) : ℤ) = RH.AbcStacking.layer 1 := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3' : (p + 2) % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp3 : p % 3 = 2 := by omega
  refine ⟨hp3, layer_C_of hp3, layer_A_of (by omega), layer_B_of (by omega), ?_, ?_, ?_⟩
  · rw [RH.AbcStacking.layer_eq_iff]; omega
  · rw [RH.AbcStacking.layer_eq_iff]; push_cast; omega
  · rw [RH.AbcStacking.layer_eq_iff]; push_cast; omega

/-- **The twin stack's handedness**: `C, A, B` read as the layer indices `−1, 0, 1` has `hand = 2`; the swapped stack has `−2`. -/
theorem twin_stack_hand : RH.AbcStacking.hand (-1) 0 1 = 2 ∧ RH.AbcStacking.hand (-1) 1 0 = -RH.AbcStacking.hand (-1) 0 1 := by
  refine ⟨by unfold RH.AbcStacking.hand; norm_num, RH.AbcStacking.hand_swap _ _ _⟩

/-- **The twin mirror keeps the stack and swaps the pentagram hand**: if `p′ ≡ −(p + 2) (mod 30)`, the two pairs have their lower twins in the
same stacking position, and their middles on opposite pentagram hands (or both at the identity). -/
theorem mirror_stack_pentagram {p p' : ℕ} (hm : (p' + (p + 2)) % 30 = 0) (hp : p % 3 = 2) :
    p' % 3 = 2 ∧ ((p + 1) % 30 = 12 → (p' + 1) % 30 = 18) ∧ ((p + 1) % 30 = 18 → (p' + 1) % 30 = 12) ∧
      ((p + 1) % 30 = 0 → (p' + 1) % 30 = 0) := by
  refine ⟨by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- **Chirality and ABC stacking in the twin chain.** -/
theorem chiral_stack_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- the Coxeter element's three factors
    (RH.Connect.E8Fold.coxE8 = RH.Connect.E8Fold.coxE8 ^ 15 * RH.Connect.E8Fold.coxE8 ^ 10 * RH.Connect.E8Fold.coxE8 ^ 6 ∧
      RH.Connect.E8Fold.coxE8 ^ 15 = -1 ∧ (RH.Connect.E8Fold.coxE8 ^ 10) ^ 3 = 1 ∧
      RH.Connect.E8Fold.coxE8 ^ 10 + RH.Connect.E8Fold.coxE8 ^ 20 = -1) ∧
    -- every twin pair stacks C, A, B
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 5 ≤ p →
      LayerC p ∧ LayerA (p + 1) ∧ LayerB (p + 2) ∧
      RH.AbcStacking.layer (p : ℤ) = RH.AbcStacking.layer (-1) ∧ RH.AbcStacking.layer ((p + 1 : ℕ) : ℤ) = RH.AbcStacking.layer 0 ∧
      RH.AbcStacking.layer ((p + 2 : ℕ) : ℤ) = RH.AbcStacking.layer 1) ∧
    RH.AbcStacking.hand (-1) 0 1 = 2 ∧
    -- the two stacks differ
    (fun k : ℤ => RH.AbcStacking.layer k) ≠ (fun k => RH.AbcStacking.layer (-k)) ∧
    -- the pentagram hand decides which twin splits (join 525)
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p →
      ((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1) ∧ Splits p ∧ Inert (p + 2)) ∨
      ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1) ∧ Inert p ∧ Splits (p + 2)) ∨
      ((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1) ∧ Splits p ∧ Splits (p + 2))) ∧
    -- the mirror keeps the stack and swaps the pentagram hand
    (∀ p p' : ℕ, (p' + (p + 2)) % 30 = 0 → p % 3 = 2 →
      p' % 3 = 2 ∧ ((p + 1) % 30 = 12 → (p' + 1) % 30 = 18) ∧ ((p + 1) % 30 = 18 → (p' + 1) % 30 = 12)) := by
  obtain ⟨-, -, hhand, -, -, -, -⟩ := chiral_twin_chain hw
  refine ⟨wave_twin_link hw, coxeter_three_factors, fun p hp hq h5 => ?_, twin_stack_hand.1, RH.AbcStacking.abc_ne_acb, hhand,
    fun p p' hm h3 => ?_⟩
  · obtain ⟨-, a, b, c, d, e, f⟩ := twin_stack hp hq h5
    exact ⟨a, b, c, d, e, f⟩
  · obtain ⟨a, b, c, -⟩ := mirror_stack_pentagram hm h3
    exact ⟨a, b, c⟩

end RH.TwinLink
