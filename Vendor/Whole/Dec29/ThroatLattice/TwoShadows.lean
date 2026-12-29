import Vendor.Whole.Dec29.ThroatLattice.ThroatDuality
import Vendor.Whole.Dec25.AbcStacking.ColourFlip

/-!
# The two shadows of the seed: on each the modular flip is the Fourier transform of `ℤ/q`, with fixed point `1/(1 + √q)`

Tom, 2026-12-29: "this shape is a shadow", then "Join the two shadows. One Lean theorem: both flips are ℤ/q's Fourier transform, fixed points
1/(1+√q)".

The cubic seed's shadows along `(100)` and `(111)` are the square and the hexagonal lattices (`RH.TwinNode`, `SeedShells.lean`: their shells factor
over primes, the seed's do not). Each shadow has its own cells:
* **The square shadow** carries two colours: a coordinate even or odd, the throat's halves `cellE`, `cellO` at width `s` (`ThroatDuality`).
* **The hexagonal shadow** carries three: the colours of an `A₂` layer, their shares `RH.ColourStack.share a y` (`AbcStacking/ColourFlip`, 2026-12-25).

Both are summed with a Gaussian, and the modular flip `t ↦ 1/t` (Poisson summation) acts on each.

* `fourier q f b = Σ_a cos(2π a b/q) f(a)`: the Fourier transform of `ℤ/q` on a real class function. **`fourier_two`**: for `q = 2` it is the Hadamard
  transform. **`fourier_three`**: for `q = 3` the off-diagonal entries are `cos(2π/3) = cos(4π/3) = −1/2`.
* **`potts_fixed`**: for every `q > 1`, the odds `r` of one colour against none go to `(1 − r)/(1 + (q − 1) r)` under that transform, and the odds that
  equal their image are exactly `1/(1 + √q)`.
* **`two_shadows`**: the two joined in one statement.
  - Square shadow: `sqCell b (1/s) = √(s/2) · fourier 2 (sqCell · s) b`; the odds obey `r ↦ (1 − r)/(1 + r)`; at `s = 1` they are `1/(1 + √2)`.
  - Hexagonal shadow: `share b (1/y) = (y/√3) · fourier 3 (share · y) b`; the odds obey `r ↦ (1 − r)/(1 + 2r)`; at `y = 1` they are `1/(1 + √3)`.

**What it says.** One modular flip, read on each shadow of the seed, is the Fourier transform of that shadow's colours. The self-dual point is
`1/(1 + √q)`: `√2 − 1` on the square and `(√3 − 1)/2` on the hexagon. `1 + √q` is the self-dual point of the `q`-state Potts model (Ising at
`q = 2`), so the shadows are the Potts family at `q = 2, 3`. That is the reading of a number the theorem fixes; no spin lattice is modelled here.
Each shadow brings its own number theory: the shells counted by the prime gases `χ₋₄` and `χ₋₃` (`square_keeps`, `hex_keeps`), and the codes the flip
does not see, `E₈`'s and Golay's on the square (`throat_e8_selfdual`), the tetracode and the ternary Golay code on the hexagon (`tetracode_flip`,
`golay_flip`).

**What it does not say.** The seed itself, whose shells do not factor (`cube_breaks`), is not covered: nothing here says what the flip does on the cube
rather than on its shadows. The two widths `s` and `y` are separate variables. They are not identified with each other, nor with the time of a hole.

**Triviality check.** The two flips were proved separately (`cell_hadamard`, `flip_zero`, `flip_one`). New here: they are one map, the Fourier transform
of `ℤ/q`, and `potts_fixed` gives the fixed point for every `q > 1` at once. The specialisations reproduce `self_dual_odds` and `balanced_share` as
`1/(1 + √q)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatLattice

open Real Finset RH.ColourStack

/-- The Fourier transform of `ℤ/q` on a real class function: `b ↦ Σ_a cos(2π a b/q) f(a)`. -/
def fourier (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (b : ZMod q) : ℝ :=
  ∑ a : ZMod q, Real.cos (2 * π * ((a.val * b.val : ℕ) : ℝ) / q) * f a

/-- The two colours of a cell on the square shadow: even and odd. -/
def sqCell (a : ZMod 2) (s : ℝ) : ℝ := if a = 0 then cellE s else cellO s

/-- **The duality map of `q` colours and its fixed point.** For every `q > 1` the odds `r` of one colour against none go to `(1 − r)/(1 + (q − 1) r)`
under the Fourier transform of `ℤ/q`, and the odds equal to their image are exactly `1/(1 + √q)`. -/
theorem potts_fixed {q r : ℝ} (hq : 1 < q) (hr : 0 < r) : (1 - r) / (1 + (q - 1) * r) = r ↔ r = 1 / (1 + √q) := by
  have hsq : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have hqq : √q * √q = q := Real.mul_self_sqrt (by linarith)
  have hd : 0 < 1 + (q - 1) * r := by nlinarith
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have h2 : ((q - 1) * r + 1) ^ 2 = q := by nlinarith
    have h3 : (q - 1) * r + 1 = √q := by
      calc (q - 1) * r + 1 = √(((q - 1) * r + 1) ^ 2) := (Real.sqrt_sq (by nlinarith)).symm
        _ = √q := by rw [h2]
    have h1 : 0 < 1 + √q := by linarith
    rw [eq_div_iff h1.ne']
    have h4 : (q - 1) = (√q - 1) * (√q + 1) := by nlinarith
    rw [h4] at h3
    nlinarith
  · intro h
    have h1 : 0 < 1 + √q := by linarith
    rw [h]
    field_simp
    nlinarith

theorem cos_pi_mul_nat (n : ℕ) : Real.cos (2 * π * (n : ℝ) / 2) = if n % 2 = 0 then 1 else -1 := by
  have e : 2 * π * (n : ℝ) / 2 = (n : ℝ) * π := by ring
  rw [e]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp only [Nat.mul_mod_right, if_true]
    push_cast
    rw [show (2 * (k : ℝ)) * π = (k : ℝ) * (2 * π) by ring, Real.cos_nat_mul_two_pi]
  · rw [if_neg (by omega)]
    push_cast
    rw [show (2 * (k : ℝ) + 1) * π = π + (k : ℝ) * (2 * π) by ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

theorem sum_zmod2 (g : ZMod 2 → ℝ) : ∑ a : ZMod 2, g a = g 0 + g 1 := Fin.sum_univ_two g

theorem sum_zmod3 (g : ZMod 3 → ℝ) : ∑ a : ZMod 3, g a = g 0 + g 1 + g 2 := Fin.sum_univ_three g

theorem zmod3_cases (b : ZMod 3) : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide

theorem sqCell_zero (s : ℝ) : sqCell 0 s = cellE s := if_pos rfl

theorem sqCell_one (s : ℝ) : sqCell 1 s = cellO s := if_neg (by decide)

/-- The Fourier transform of `ℤ/2` is the Hadamard transform. -/
theorem fourier_two (f : ZMod 2 → ℝ) : fourier 2 f 0 = f 0 + f 1 ∧ fourier 2 f 1 = f 0 - f 1 := by
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have c1 : Real.cos (2 * π * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -1 := by
    have := cos_pi_mul_nat 1
    norm_num at this ⊢
  unfold fourier
  rw [sum_zmod2, sum_zmod2, v0, v1]
  refine ⟨?_, ?_⟩
  · simp
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.mul_one, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]
    rw [c1]
    ring

/-- The Fourier transform of `ℤ/3`: `cos(2π/3) = cos(4π/3) = −1/2`. -/
theorem fourier_three (f : ZMod 3 → ℝ) :
    fourier 3 f 0 = f 0 + f 1 + f 2 ∧ fourier 3 f 1 = f 0 - f 1 / 2 - f 2 / 2 ∧ fourier 3 f 2 = f 0 - f 1 / 2 - f 2 / 2 := by
  have hc : ∀ n : ℕ, (n : ZMod 3) ≠ 0 → Real.cos (2 * π * ((n : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -1 / 2 := fun n hn => by
    have := cos_third (n : ℤ)
    push_cast at this ⊢
    rw [this, if_neg (by exact_mod_cast hn)]
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide)
  have c4 := hc 4 (by decide)
  unfold fourier
  rw [sum_zmod3, sum_zmod3, sum_zmod3, v0, v1, v2]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul,
      show (1 * 1 : ℕ) = 1 from rfl, show (2 * 1 : ℕ) = 2 from rfl]
    rw [c1, c2]
    ring
  · simp only [Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul,
      show (1 * 2 : ℕ) = 2 from rfl, show (2 * 2 : ℕ) = 4 from rfl]
    rw [c2, c4]
    ring

/-- **The two shadows joined.** On the square shadow (the throat's cells, two colours) and on the hexagonal shadow (an `A₂` layer's three
colours, `RH.ColourStack.share`), the modular flip `t ↦ 1/t` acts on the colours by the Fourier transform of `ℤ/q`, `q = 2` and `q = 3`. In both
the odds of a colour go to `(1 − r)/(1 + (q − 1) r)`, and at the self-dual point they are `1/(1 + √q)`. -/
theorem two_shadows :
    ((∀ s : ℝ, 0 < s → ∀ b : ZMod 2, sqCell b (1 / s) = √(s / 2) * fourier 2 (fun a => sqCell a s) b) ∧
      (∀ s : ℝ, 0 < s → sqCell 1 (1 / s) / sqCell 0 (1 / s) = (1 - sqCell 1 s / sqCell 0 s) / (1 + (2 - 1) * (sqCell 1 s / sqCell 0 s))) ∧
      sqCell 1 1 / sqCell 0 1 = 1 / (1 + √2)) ∧
    ((∀ y : ℝ, 0 < y → ∀ b : ZMod 3, share b (1 / y) = y / √3 * fourier 3 (fun a => share a y) b) ∧
      (∀ y : ℝ, 0 < y → share 1 (1 / y) / share 0 (1 / y) = (1 - share 1 y / share 0 y) / (1 + (3 - 1) * (share 1 y / share 0 y))) ∧
      share 1 1 / share 0 1 = 1 / (1 + √3)) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨fun s hs b => ?_, fun s hs => ?_, ?_⟩, ⟨fun y hy b => ?_, fun y hy => ?_, ?_⟩⟩
  · obtain ⟨e1, e2⟩ := cell_hadamard hs
    rcases z2_cases b with rfl | rfl
    · rw [(fourier_two _).1]; simp only [sqCell_zero, sqCell_one]; exact e1
    · rw [(fourier_two _).2]; simp only [sqCell_zero, sqCell_one]; exact e2
  · rw [sqCell_zero, sqCell_one, sqCell_zero, sqCell_one, kramers_wannier hs]
    norm_num
  · rw [sqCell_zero, sqCell_one, self_dual_odds]
    field_simp
    nlinarith
  · have hs2 := share_two y
    have hs2' := share_two (1 / y)
    rcases zmod3_cases b with rfl | rfl | rfl
    · rw [(fourier_three _).1, flip_zero hy, hs2]; ring
    · rw [(fourier_three _).2.1, flip_one hy, hs2]; ring
    · rw [hs2', (fourier_three _).2.2, flip_one hy, hs2]; ring
  · rw [ratio_flip hy]
    norm_num
  · rw [balanced_share]
    field_simp
    nlinarith

end RH.ThroatLattice

end
