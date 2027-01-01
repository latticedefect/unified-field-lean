import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# The group `B = 𝔽₃² ⋊ Q₈` of XXII, Example 3.6: free, doubly transitive, every element with a fixed line

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XXII ("Strict transfer and the
arithmetic multiplicity formula"), Example 3.6. For split `SO₈` two orientations of one absolutely irreducible
eight-dimensional orthogonal representation `A` are conjugate at every place but not globally, and give multiplicity
two. The representation is the permutation representation of `B = 𝔽₃² ⋊ Q₈` on the nine points of `𝔽₃²`, less the
constant line. `Q₈` is generated mod 3 by `[[0, 1], [−1, 0]]` and `[[1, 1], [1, −1]]`.

**What is proved here** (finite checks by the kernel, and short structural steps):
* **`gens`**: the generators `i`, `j` square to `−1` and anticommute: `i² = j² = −1`, `ij = −ji`.
* **`q8_closed`**, **`q8_card`**: `Q₈ = {±1, ±i, ±j, ±k}` (`k = ij`) is closed under products and has 8 elements; so `B`, the
  affine maps `x ↦ gx + t` with `g ∈ Q₈`, has `8 · 9 = 72` elements (`B_card`).
* **`q8_free`**: no element of `Q₈` other than `1` fixes a nonzero vector.
* **`q8_transitive`**: `Q₈` is transitive on the eight nonzero vectors.
* **`doubly_transitive`**: `B` is doubly transitive on the nine points.
* **`fixed_or_translation`**: every element of `B` is a translation or has a fixed point.
* **`two_orbits`**: every element of `B` has at least two orbits on the nine points: there are `p`, `q` with `fⁿ p ≠ q`
  for every `n`. So every cyclic subgroup fixes a nonzero vector of `A` (the indicator of an orbit, less its mean), which is
  the local conjugacy of the two orientations in Example 3.6.

**What it teaches.** Agreeing at every place does not decide the global class. Each cyclic subgroup of `B` fixes a vector of
`A`, so a reflection in it conjugates the two orientations locally. `B` itself fixes none, and its centraliser in `O(8)` is
`±1`, both of determinant one. So the discrete spectrum counts the orientation: two copies.

**Guess, not proved or used:** `Q₈ ⊂ SL₂(𝔽₃) ≅ 2T`, the 24 Hurwitz units of the tree
(`RH.ThesisCh8.hurw`, whose `q8` is this `Q₈`). `SL₂(𝔽₃)` is the automorphism group of the supersingular curve at 2, acting
on its 3-torsion `E[3] ≅ 𝔽₃²`. If so, `B = E[3] ⋊ Q₈` is a subgroup of the affine group of that curve.

**What is not proved here.** That the permutations are even (so `A` has determinant one), the irreducibility of `A`, the
Galois realisation, and XXII's multiplicity formula.
-/

set_option autoImplicit false

namespace RH.ExceptionalSplits

open Matrix

/-- Vectors and matrices over `𝔽₃`. -/
abbrev V := Fin 2 → ZMod 3
abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)

/-- The generators of `Q₈`. -/
def qi : M := !![0, 1; -1, 0]
def qj : M := !![1, 1; 1, -1]
def qk : M := qi * qj

/-- `Q₈ = {±1, ±i, ±j, ±k}`. -/
def q8 : Finset M := {1, -1, qi, -qi, qj, -qj, qk, -qk}

theorem gens : qi * qi = -1 ∧ qj * qj = -1 ∧ qi * qj = -(qj * qi) := by decide

theorem q8_card : q8.card = 8 := by decide

theorem q8_closed : ∀ a ∈ q8, ∀ b ∈ q8, a * b ∈ q8 := by decide +kernel

/-- **`Q₈` acts freely on the nonzero vectors.** -/
theorem q8_free : ∀ g ∈ q8, g ≠ 1 → ∀ v : V, v ≠ 0 → g *ᵥ v ≠ v := by decide

/-- **`Q₈` is transitive on the nonzero vectors.** -/
theorem q8_transitive : ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g ∈ q8, g *ᵥ v = w := by decide

/-- The affine map `x ↦ g x + t`. -/
def act (e : M × V) (x : V) : V := e.1 *ᵥ x + e.2

/-- `B = 𝔽₃² ⋊ Q₈` as the pairs `(g, t)`. -/
def B : Finset (M × V) := q8 ×ˢ Finset.univ

theorem B_card : B.card = 72 := by
  rw [B, Finset.card_product, q8_card, Finset.card_univ]
  simp

/-- **`B` is doubly transitive.** -/
theorem doubly_transitive (p₁ p₂ q₁ q₂ : V) (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂) :
    ∃ e ∈ B, act e p₁ = q₁ ∧ act e p₂ = q₂ := by
  obtain ⟨g, hg, hgv⟩ := q8_transitive (p₂ - p₁) (q₂ - q₁) (sub_ne_zero.2 hp.symm) (sub_ne_zero.2 hq.symm)
  refine ⟨(g, q₁ - g *ᵥ p₁), Finset.mem_product.2 ⟨hg, Finset.mem_univ _⟩, ?_, ?_⟩
  · simp [act]
  · simp only [act]
    rw [Matrix.mulVec_sub] at hgv
    have : g *ᵥ p₂ = q₂ - q₁ + g *ᵥ p₁ := by rw [← hgv]; abel
    rw [this]; abel

/-- **Every element of `B` is a translation or has a fixed point.** -/
theorem fixed_or_translation : ∀ e ∈ B, e.1 = 1 ∨ ∃ x : V, act e x = x := by
  unfold B act; decide +kernel

theorem iterate_translation (t p : V) (n : ℕ) : (fun x : V => x + t)^[n] p = p + (n : ZMod 3) • t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast; rw [add_smul, one_smul]; abel

theorem off_line : ∀ t : V, t ≠ 0 → ∃ s : V, ∀ c : ZMod 3, c • t ≠ s := by decide

/-- **Every element of `B` has at least two orbits on the nine points.** -/
theorem two_orbits : ∀ e ∈ B, ∃ p q : V, ∀ n : ℕ, (act e)^[n] p ≠ q := by
  intro e he
  rcases fixed_or_translation e he with h1 | ⟨x, hx⟩
  · by_cases ht : e.2 = 0
    · refine ⟨0, ![1, 0], fun n => ?_⟩
      have hid : act e = id := funext fun x => by simp [act, h1, ht]
      rw [hid, Function.iterate_id]; decide
    · obtain ⟨s, hs⟩ := off_line e.2 ht
      refine ⟨0, s, fun n => ?_⟩
      have hact : act e = fun x => x + e.2 := funext fun x => by simp [act, h1]
      rw [hact, iterate_translation, zero_add]
      exact hs _
  · have hfix : ∀ n : ℕ, (act e)^[n] x = x := fun n => Function.iterate_fixed hx n
    refine ⟨x, x + ![1, 0], fun n => ?_⟩
    rw [hfix n]
    intro h
    have : (![1, 0] : V) = 0 := by
      have := congrArg (fun y => y - x) h; simpa using this.symm
    exact absurd this (by decide)

end RH.ExceptionalSplits

#print axioms RH.ExceptionalSplits.gens
#print axioms RH.ExceptionalSplits.q8_card
#print axioms RH.ExceptionalSplits.q8_closed
#print axioms RH.ExceptionalSplits.q8_free
#print axioms RH.ExceptionalSplits.q8_transitive
#print axioms RH.ExceptionalSplits.B_card
#print axioms RH.ExceptionalSplits.doubly_transitive
#print axioms RH.ExceptionalSplits.fixed_or_translation
#print axioms RH.ExceptionalSplits.two_orbits
