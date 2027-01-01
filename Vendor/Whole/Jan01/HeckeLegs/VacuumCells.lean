import Vendor.Whole.Dec31.OnePrimeDecides.OnePrimeDecides

/-!
# The vacuum counts the cells: `q + 1` in rank two, `1 + q + ⋯ + q^(n−1)` in rank `n`

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, the Lean statement
`GrandRiemannHypothesis.lean`, `Hecke.eigen`: at a spherical place the `r`-th minuscule Hecke operator, a sum over the
cells `W` (the subspaces of codimension `r` of the residue space), acts by `q^(r(n−r)/2) e_r(roots)`. On a vector fixed
by every cell the sum is the number of cells. So at the vacuum roots `q^((n−1−2a)/2)`, `a < n`, the normalised
`q^(r(n−r)/2) e_r` must count the cells.

Proved here, with no hypothesis, writing `t = √q`, so the vacuum roots are `t^(n−1−2a)`:

* **`vacuum_one`** (`r = 1`, every `n`): `t^(n−1) ∑_{a<n} t^(n−1−2a) = ∑_{a<n} q^a`, the number of lines of `𝔽_qⁿ`.
* **`vacuum_two`** (`n = 2`): `t (t + t⁻¹) = q + 1`, and `t² · t⁰ = 1` for `r = 2`.
* **`vacuum_three`** (`n = 3`, `r = 2`): `t² e₂(t², 1, t⁻²) = 1 + q + q²`.
* **`vacuum_is_hole`**: horizons with product `q` in the ratio `q` have the hole `±(q + 1)`, by the tree's
  `RH.OnePrimeDecides.adjoint_test`; **`count_is_hole`**: the vacuum horizons `t·t`, `t·t⁻¹` are such a pair, and their
  sum is the count `t (t + t⁻¹)` of `vacuum_two`.

The general `r` (the Gaussian binomial `[n r]_q`) is not proved here: Alpöge's port has it in another form
(`satake_exponent`, `satake_qbinom` in `Ports/AlpogeRow0b/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/`), stated at a
place `v` of a number field, and was not instantiated for an abstract `q`.

**What it teaches.** The network's vacuum eigenvalue `q + 1`, the hole with horizons in the ratio `q`, is the number of
cells in OpenAI's Hecke clause at `n = 2`. In rank `n` the vacuum of the first operator is `1 + q + ⋯ + q^(n−1)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeLegs

open Finset

/-- **The first minuscule operator at the vacuum counts the lines**: `t^(n−1) ∑_{a<n} t^(n−1−2a) = ∑_{a<n} (t²)^a`. -/
theorem vacuum_one {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    t ^ ((n : ℤ) - 1) * ∑ a ∈ range n, t ^ ((n : ℤ) - 1 - 2 * a) = ∑ a ∈ range n, (t ^ 2) ^ a := by
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  rw [← zpow_add₀ ht]
  have : ((n : ℤ) - 1) + ((n : ℤ) - 1 - 2 * ((n - 1 - a : ℕ) : ℤ)) = ((2 * a : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [this, zpow_natCast, pow_mul]

/-- **Rank two**: `t (t + t⁻¹) = t² + 1`, i.e. `q + 1`; and the top operator is `1`. -/
theorem vacuum_two {t : ℝ} (ht : t ≠ 0) : t * (t + t⁻¹) = t ^ 2 + 1 ∧ t ^ 2 * (t * t⁻¹) = t ^ 2 := by
  constructor
  · field_simp
  · field_simp

/-- **Rank three, `r = 2`**: `t² e₂(t², 1, t⁻²) = 1 + q + q²`. -/
theorem vacuum_three {t : ℝ} (ht : t ≠ 0) :
    t ^ 2 * (t ^ 2 * 1 + t ^ 2 * (t ^ 2)⁻¹ + 1 * (t ^ 2)⁻¹) = 1 + t ^ 2 + (t ^ 2) ^ 2 := by
  field_simp
  ring

/-- **The vacuum is the hole `q + 1`**: horizons `q` and `1` are in the ratio `q`, so `adjoint_test` gives the hole
`±(q + 1)`, and it is `q + 1`. -/
theorem vacuum_is_hole {q α β : ℂ} (hq : q ≠ 0) (hp : α * β = q) (hr : α / β = q) :
    α + β = q + 1 ∨ α + β = -(q + 1) :=
  (RH.OnePrimeDecides.adjoint_test hq rfl hp).1 (Or.inl hr)

/-- **The count and the hole agree**: with `t = √q`, the normalised vacuum count `t (t + t⁻¹)` is the hole of the
horizons `t · t` and `t · t⁻¹`, which are in the ratio `q`. -/
theorem count_is_hole {t : ℝ} (ht : t ≠ 0) :
    ((t * t : ℝ) : ℂ) * ((t * t⁻¹ : ℝ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) ∧
      ((t * t : ℝ) : ℂ) / ((t * t⁻¹ : ℝ) : ℂ) = ((t ^ 2 : ℝ) : ℂ) ∧
      ((t * (t + t⁻¹) : ℝ) : ℂ) = ((t * t : ℝ) : ℂ) + ((t * t⁻¹ : ℝ) : ℂ) := by
  have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · rw [h1]; push_cast; ring
  · push_cast; ring

end RH.HeckeLegs

#print axioms RH.HeckeLegs.vacuum_one
#print axioms RH.HeckeLegs.vacuum_two
#print axioms RH.HeckeLegs.vacuum_three
#print axioms RH.HeckeLegs.vacuum_is_hole
#print axioms RH.HeckeLegs.count_is_hole
