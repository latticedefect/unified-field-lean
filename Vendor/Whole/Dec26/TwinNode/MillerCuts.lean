import Vendor.Whole.Dec26.TwinNode.NoMatching

/-!
# The Miller cut decides the prime

Tom, 2026-12-26: "so the seed is cubic, we get different shells and that is the field overlapping and resonating", "the miller planes cut up the crystal along those".

The seed is the cubic lattice, and the close-packed crystal `Fcc` inside it (`ColourStack.lean`). Cut it along a Miller plane and look along the normal: a shadow, and a stacking of layers.

* **The `(100)` cut.** `over100_iff`: over each place `(m, n)` of the square shadow the crystal has exactly the layers `k ≡ m + n (mod 2)`, the spin class of the place (`SpinCorner.lean`).
  `period_two`: the layers repeat after two, `AB`, and not after one. **`quarter_keeps`**: the quarter turn of the shadow, `S`, keeps the crystal: `(100)` is an axis of four.
* **The `(111)` cut.** `period_three`: the layers repeat after three, `ABC`, and not after one or two; the turn of the shadow, `ST`, takes the crystal to its twin (`TwinNode.lean`).
* **`cut_decides_prime`**: so the square cut carries the prime two and the corner `i` of the billiard table, where the turn keeps the crystal, and the hexagonal cut the prime three and the
  corner `ρ`, where it twins it. The mass and the spin are on the first, the colour and the time crystal on the second (`CornerWave.lean`, `SpinPrime.lean`).

**Triviality check.** The stackings `AB` along `[100]` and `ABC` along `[111]` of the face-centred cubic crystal, its axes of four and three, and its twin by a turn of 60° are crystallography.
New are the joins with the two corners of the table and the two primes with one kind of charge.

What is not here: the `(110)` cut, rectangular layers stacked `AB`; and the shells of the cube itself, counted by Gauss's class numbers rather than by a product over primes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.ColourStack RH.EisensteinCount RH.TwistedNode

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq

/-! ## 1. The (100) cut -/

/-- The crystal has a point over the place `v` of the square shadow along `(100)` in the layer `k`. -/
def Over100 (v : ℤ × ℤ) (k : ℤ) : Prop := ∃ x : Disp, Fcc x ∧ x 1 = v.1 ∧ x 2 = v.2 ∧ x 0 = k

/-- **Over each place of the square shadow the crystal has the layers of one spin class**: `k ≡ m + n (mod 2)`. -/
theorem over100_iff (v : ℤ × ℤ) (k : ℤ) : Over100 v k ↔ (k : ZMod 2) = spinClass v := by
  have e : ∀ a : ℤ, a % 2 = 0 ↔ ((a : ℤ) : ZMod 2) = 0 := fun a => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · rintro ⟨x, hx, h1, h2', rfl⟩
    unfold Fcc at hx
    have k := (e _).1 hx
    unfold spinClass
    rw [← h1, ← h2']
    push_cast at k ⊢
    linear_combination k - (x 1 + x 2 : ZMod 2) * h2
  · intro h
    refine ⟨![k, v.1, v.2], ?_, by simp, by simp, by simp⟩
    unfold Fcc
    rw [e]
    unfold spinClass at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast at h ⊢
    linear_combination h + (v.1 + v.2 : ZMod 2) * h2

/-- **The quarter turn of the square layer keeps the crystal**: `(100)` is an axis of four, and a node of the square shadow does not twin the crystal. -/
theorem quarter_keeps (v : ℤ × ℤ) (k : ℤ) : Over100 (sturn v) k ↔ Over100 v k := by
  rw [over100_iff, over100_iff, spin_sturn]

/-! ## 2. The periods -/

/-- **Along `(100)` the layers come in two kinds, `AB`**: the stacking has period two and not one. -/
theorem period_two (v : ℤ × ℤ) (k : ℤ) : (Over100 v k ↔ Over100 v (k + 2)) ∧ (Over100 v k → ¬Over100 v (k + 1)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [over100_iff, over100_iff, over100_iff]
  push_cast
  refine ⟨by rw [h2, add_zero], fun h q => ?_⟩
  rw [h] at q
  have : (1 : ZMod 2) = 0 := by linear_combination q
  exact absurd this (by decide)

/-- **Along `(111)` the layers come in three kinds, `ABC`**: the stacking has period three and not one or two. -/
theorem period_three (v : ℤ × ℤ) (h : ℤ) : (Over v h ↔ Over v (h + 3)) ∧ (Over v h → ¬Over v (h + 1)) ∧ (Over v h → ¬Over v (h + 2)) := by
  rw [over_iff_tint, over_iff_tint, over_iff_tint, over_iff_tint]
  push_cast
  refine ⟨by rw [three_zero, add_zero], fun p q => ?_, fun p q => ?_⟩
  · rw [p] at q
    have : (1 : ZMod 3) = 0 := by linear_combination q
    exact absurd this (by decide)
  · rw [p] at q
    have : (2 : ZMod 3) = 0 := by linear_combination q
    exact absurd this (by decide)

/-- **The cut decides the prime.** Cut along `(100)`: the shadow is the square lattice, the layers repeat after two, and the turn of the shadow keeps the crystal;
cut along `(111)`: the shadow is the hexagonal lattice, the layers repeat after three, and the turn of the shadow twins the crystal. -/
theorem cut_decides_prime : (∀ v k, (Over100 v k ↔ Over100 v (k + 2)) ∧ (Over100 v k → ¬Over100 v (k + 1))) ∧ (∀ v k, Over100 (sturn v) k ↔ Over100 v k) ∧
    (∀ v h, (Over v h ↔ Over v (h + 3)) ∧ (Over v h → ¬Over v (h + 1)) ∧ (Over v h → ¬Over v (h + 2))) ∧ (∀ v h, Over (rot v) h ↔ Over v (-h)) :=
  ⟨period_two, quarter_keeps, period_three, fun v h => by
    have := node_reverses 1 v h
    simpa using this⟩

end RH.TwinNode

#print axioms RH.TwinNode.over100_iff
#print axioms RH.TwinNode.quarter_keeps
#print axioms RH.TwinNode.period_two
#print axioms RH.TwinNode.period_three
#print axioms RH.TwinNode.cut_decides_prime
