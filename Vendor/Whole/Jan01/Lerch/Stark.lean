import Vendor.Whole.Jan01.Lerch.EvenPart

/-!
# Stark's values at `s = 0` for even characters: `L′(χ₅, 0) = log φ` and `L′(χ₈, 0) = log(1 + √2)`

Mined from OpenAI's release of 31 December 2026, paper XV.A ("Signed special values of Artin L-functions"), §2 (the example
`ℚ(√2)`, regulator `log(1 + √2)`, with its sign) and Theorem 1.1 at `h = 0` (Stark's conjecture, proved by Stark and Tate for
rational characters). For the quadratic characters of the real quadratic fields `ℚ(√5)`, `ℚ(√2)` the signed leading
coefficient at `s = 0` is the regulator, `h R` with `h = 1`.

**Proved here, no hypothesis**, with Mathlib's `ZMod.LFunction` (the continuation of `∑ Φ(n) n^(−s)` for `Φ` on `ℤ/N`):
* `hasDerivAt_LFunction_even`: for every even `Φ : ZMod N → ℂ` with `Φ 0 = 0`,
  `L′(Φ, 0) = −½ ∑_j Φ(j) log(2 sin(π j/N))`. This uses only the even half of Lerch's formula
  (`hasDerivAt_hurwitzZetaEven_zero`), which is why the full formula is not needed for even characters.
* `stark_five`: `L′(χ₅, 0) = log φ`, `χ₅ = (·/5)`, by `sin(2π/5) = 2 sin(π/5) cos(π/5)` and `2 cos(π/5) = φ`.
* `stark_eight`: `L′(χ₈, 0) = log(1 + √2)`, `χ₈ = (2/·)` (values `1, −1, −1, 1` at `1, 3, 5, 7`), by
  `sin(3π/8)/sin(π/8) = cot(π/8) = 1 + √2`.

Already in the tree at the other end of the strip: `L(χ₅, 1) = 2 log φ/√5` (`LFunction_chi5_one`,
`Vendor/Whole/Nov08/GoldenResidue.lean:1179`). `stark_five` is its partner at `s = 0`; the functional equation of `χ₅`
exchanges the two.

What it teaches: the golden ratio is the signed leading value at `s = 0` of the smallest real quadratic character, the
regulator `log φ` of `ℚ(√5)`; the signs XV.A insists on are the signs of `Φ(j)` against `log(2 sin πj/N)`.

**Not proved here:** the class number formula that identifies these values with `h R` for the fields (the values are proved
directly), and Lerch's formula for odd characters (the odd half, `OddLerch` in `EvenPart.lean`).
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology HurwitzZeta Finset
open scoped Real

namespace RH.Lerch

/-- **The derivative at `0` of the L-function of an even periodic function vanishing at `0`**:
`L′(Φ, 0) = −½ ∑_j Φ(j) log(2 sin(π j/N))`. -/
theorem hasDerivAt_LFunction_even {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) (hΦ : Φ.Even) (h0 : Φ 0 = 0) :
    HasDerivAt (ZMod.LFunction Φ)
      (∑ j : ZMod N, Φ j * (-(Real.log (2 * Real.sin (π * ((j.val : ℝ) / N))) : ℂ) / 2)) 0 := by
  have hfun : ZMod.LFunction Φ =
      fun s ↦ (N : ℂ) ^ (-s) * ∑ j : ZMod N, Φ j * hurwitzZetaEven (ZMod.toAddCircle j) s :=
    funext (ZMod.LFunction_def_even hΦ)
  rw [hfun]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hA : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s)) ((N : ℂ) ^ (-(0 : ℂ)) * Complex.log N * (-1)) 0 :=
    (hasDerivAt_neg (0 : ℂ)).const_cpow (Or.inl hN)
  have hT : HasDerivAt (fun s ↦ ∑ j : ZMod N, Φ j * hurwitzZetaEven (ZMod.toAddCircle j) s)
      (∑ j : ZMod N, Φ j * deriv (hurwitzZetaEven (ZMod.toAddCircle j)) 0) 0 :=
    HasDerivAt.fun_sum fun j _ ↦
      ((differentiableAt_hurwitzZetaEven _ zero_ne_one).hasDerivAt).const_mul (Φ j)
  have hT0 : ∑ j : ZMod N, Φ j * hurwitzZetaEven (ZMod.toAddCircle j) 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [hurwitzZetaEven_apply_zero, ZMod.toAddCircle_eq_zero]
    split_ifs with h
    · rw [h, h0, zero_mul]
    · rw [mul_zero]
  refine (hA.mul hT).congr_deriv ?_
  rw [hT0, mul_zero, zero_add, neg_zero, cpow_zero, one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j 0 with rfl | hj
  · rw [h0, zero_mul, zero_mul]
  · have hpos : 0 < j.val := ZMod.val_pos.mpr hj
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hmem : (j.val : ℝ) / N ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hpos) hNpos,
        (div_lt_one hNpos).mpr (Nat.cast_lt.mpr (ZMod.val_lt j))⟩
    rw [ZMod.toAddCircle_apply, (hasDerivAt_hurwitzZetaEven_zero hmem).deriv]

/-! ## The character mod 5 -/

/-- The table of `(·/5)`. -/
def tab5 : Fin 5 → ℤ := ![0, 1, -1, -1, 1]

/-- **The quadratic character mod 5**, `χ₅ = (·/5)`, the character of `ℚ(√5)`. -/
def chi5 : ZMod 5 → ℂ := fun j ↦ ((tab5 j : ℤ) : ℂ)

theorem tab5_neg : ∀ j : Fin 5, tab5 (-j) = tab5 j := by decide

theorem chi5_even : chi5.Even := fun j ↦ congrArg (fun z : ℤ ↦ (z : ℂ)) (tab5_neg j)

theorem sum_zmod5 (f : ZMod 5 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem two_sin_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < 2 * Real.sin (π * x) := by
  have := sin_pos_of_mem ⟨h0, h1⟩; positivity

/-- **`L′(χ₅, 0) = log φ`**: Stark's value for `ℚ(√5)`, the regulator `log φ`. -/
theorem stark_five : HasDerivAt (ZMod.LFunction chi5) (Real.log Real.goldenRatio : ℂ) 0 := by
  refine (hasDerivAt_LFunction_even chi5 chi5_even ?_).congr_deriv ?_
  · unfold chi5; rw [show tab5 (0 : ZMod 5) = 0 by decide]; simp
  rw [sum_zmod5]
  have v0 : chi5 0 = 0 := by
    unfold chi5; rw [show tab5 (0 : ZMod 5) = 0 by decide]; simp
  have v1 : chi5 1 = 1 := by
    unfold chi5; rw [show tab5 (1 : ZMod 5) = 1 by decide]; simp
  have v2 : chi5 2 = -1 := by
    unfold chi5; rw [show tab5 (2 : ZMod 5) = -1 by decide]; simp
  have v3 : chi5 3 = -1 := by
    unfold chi5; rw [show tab5 (3 : ZMod 5) = -1 by decide]; simp
  have v4 : chi5 4 = 1 := by
    unfold chi5; rw [show tab5 (4 : ZMod 5) = 1 by decide]; simp
  have w1 : (1 : ZMod 5).val = 1 := rfl
  have w2 : (2 : ZMod 5).val = 2 := rfl
  have w3 : (3 : ZMod 5).val = 3 := rfl
  have w4 : (4 : ZMod 5).val = 4 := rfl
  rw [v0, v1, v2, v3, v4, w1, w2, w3, w4]
  have e3 : Real.sin (π * ((3 : ℕ) / (5 : ℕ))) = Real.sin (π * ((2 : ℕ) / (5 : ℕ))) := by
    push_cast; rw [show π * (3 / 5) = π - π * (2 / 5) by ring, Real.sin_pi_sub]
  have e4 : Real.sin (π * ((4 : ℕ) / (5 : ℕ))) = Real.sin (π * ((1 : ℕ) / (5 : ℕ))) := by
    push_cast; rw [show π * (4 / 5) = π - π * (1 / 5) by ring, Real.sin_pi_sub]
  have hs1 : 0 < 2 * Real.sin (π * ((1 : ℕ) / (5 : ℕ))) := by push_cast; exact two_sin_pos (by norm_num) (by norm_num)
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ : Real.log (2 * Real.sin (π * ((2 : ℕ) / (5 : ℕ)))) =
      Real.log (2 * Real.sin (π * ((1 : ℕ) / (5 : ℕ)))) + Real.log Real.goldenRatio := by
    rw [← Real.log_mul hs1.ne' hφpos.ne']
    congr 1
    push_cast
    rw [show π * (2 / 5) = 2 * (π / 5) by ring, show π * (1 / 5) = π / 5 by ring, Real.sin_two_mul,
      Real.cos_pi_div_five, Real.goldenRatio]
    ring
  rw [e3, e4, hφ]
  push_cast
  ring

/-! ## The character mod 8 -/

/-- The table of `(2/·)`: `1, −1, −1, 1` at `1, 3, 5, 7`. -/
def tab8 : Fin 8 → ℤ := ![0, 1, 0, -1, 0, -1, 0, 1]

/-- **The quadratic character mod 8** of `ℚ(√2)`. -/
def chi8 : ZMod 8 → ℂ := fun j ↦ ((tab8 j : ℤ) : ℂ)

theorem tab8_neg : ∀ j : Fin 8, tab8 (-j) = tab8 j := by decide

theorem chi8_even : chi8.Even := fun j ↦ congrArg (fun z : ℤ ↦ (z : ℂ)) (tab8_neg j)

theorem sum_zmod8 (f : ZMod 8 → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem sqrt_two_add_sqrt_two : √(2 + √2) = (1 + √2) * √(2 - √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnn : 0 ≤ 2 - √2 := by linarith
  rw [show 2 + √2 = (1 + √2) ^ 2 * (2 - √2) by linear_combination √2 * h2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **`L′(χ₈, 0) = log(1 + √2)`**: Stark's value for `ℚ(√2)`, the regulator of XV.A's example. -/
theorem stark_eight : HasDerivAt (ZMod.LFunction chi8) (Real.log (1 + √2) : ℂ) 0 := by
  refine (hasDerivAt_LFunction_even chi8 chi8_even ?_).congr_deriv ?_
  · unfold chi8; rw [show tab8 (0 : ZMod 8) = 0 by decide]; simp
  rw [sum_zmod8]
  have v0 : chi8 0 = 0 := by
    unfold chi8; rw [show tab8 (0 : ZMod 8) = 0 by decide]; simp
  have v1 : chi8 1 = 1 := by
    unfold chi8; rw [show tab8 (1 : ZMod 8) = 1 by decide]; simp
  have v2 : chi8 2 = 0 := by
    unfold chi8; rw [show tab8 (2 : ZMod 8) = 0 by decide]; simp
  have v3 : chi8 3 = -1 := by
    unfold chi8; rw [show tab8 (3 : ZMod 8) = -1 by decide]; simp
  have v4 : chi8 4 = 0 := by
    unfold chi8; rw [show tab8 (4 : ZMod 8) = 0 by decide]; simp
  have v5 : chi8 5 = -1 := by
    unfold chi8; rw [show tab8 (5 : ZMod 8) = -1 by decide]; simp
  have v6 : chi8 6 = 0 := by
    unfold chi8; rw [show tab8 (6 : ZMod 8) = 0 by decide]; simp
  have v7 : chi8 7 = 1 := by
    unfold chi8; rw [show tab8 (7 : ZMod 8) = 1 by decide]; simp
  have w1 : (1 : ZMod 8).val = 1 := rfl
  have w3 : (3 : ZMod 8).val = 3 := rfl
  have w5 : (5 : ZMod 8).val = 5 := rfl
  have w7 : (7 : ZMod 8).val = 7 := rfl
  rw [v0, v1, v2, v3, v4, v5, v6, v7, w1, w3, w5, w7]
  have e5 : Real.sin (π * ((5 : ℕ) / (8 : ℕ))) = Real.sin (π * ((3 : ℕ) / (8 : ℕ))) := by
    push_cast; rw [show π * (5 / 8) = π - π * (3 / 8) by ring, Real.sin_pi_sub]
  have e7 : Real.sin (π * ((7 : ℕ) / (8 : ℕ))) = Real.sin (π * ((1 : ℕ) / (8 : ℕ))) := by
    push_cast; rw [show π * (7 / 8) = π - π * (1 / 8) by ring, Real.sin_pi_sub]
  have hs1 : 0 < 2 * Real.sin (π * ((1 : ℕ) / (8 : ℕ))) := by push_cast; exact two_sin_pos (by norm_num) (by norm_num)
  have hpos : 0 < 1 + √2 := by positivity
  have h3 : Real.log (2 * Real.sin (π * ((3 : ℕ) / (8 : ℕ)))) =
      Real.log (2 * Real.sin (π * ((1 : ℕ) / (8 : ℕ)))) + Real.log (1 + √2) := by
    rw [← Real.log_mul hs1.ne' hpos.ne']
    congr 1
    push_cast
    rw [show π * (3 / 8) = π / 2 - π / 8 by ring, Real.sin_pi_div_two_sub, show π * (1 / 8) = π / 8 by ring,
      Real.cos_pi_div_eight, Real.sin_pi_div_eight, sqrt_two_add_sqrt_two]
    ring
  rw [e5, e7, h3]
  push_cast
  ring

end RH.Lerch

end

#print axioms RH.Lerch.hasDerivAt_LFunction_even
#print axioms RH.Lerch.stark_five
#print axioms RH.Lerch.stark_eight
