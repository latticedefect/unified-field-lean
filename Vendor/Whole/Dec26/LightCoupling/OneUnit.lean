import Vendor.Whole.Dec26.LightCoupling.DressedLight
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# One unit shared among the modes: which inputs of the level-167 equation come out, and which do not

Tom, 2026-12-26: "go for it", to the three things `RH.DressedLight` says are put in: the `137`, the `1/240`, and why each step costs `α`. The equation is `β = 137 + 1/240 + Tr[B (β − B)⁻¹]`, `B = B₂(167)`, `α = 1/β`.

**1. Why a step costs `α`: this one comes out of a principle.** Share one unit among the modes, as evenly as it will go. A mode that weighs its content `x` by `e^{−cx}` holds `1/c` on average (`share_of_mode`).
Let 15 of the modes hop by `B` and the others stand still: a still mode holds `1/β`, a hopping one `1/(β − λ)`.
* `one_unit`: the equation says exactly that the shares add up to one, `(bare − 15)/β + ∑ 1/(β − λᵢ) = 1`. So `α` is the share of one still mode, and `β` is the multiplier that holds the total at one.
* `step_costs_alpha`: a hopping mode holds `α (1 + αλ + α²λ² + …)`. The cost of a step is `α` because `α` is the share.
* `coupling_is_minimum`: the coupling is the one place where `β − ∑ log(…)`, the unit's price less the modes' room, is least. It is the saddle-point condition of the spherical model of Berlin and Kac.

**2. The `137`: the seven comes from one rule, the eleven is still put in.** The thesis (`SevenElevenHarmonicCap`) counts the harmonics of a cell up to the eleventh, `144`, and takes away six blocked by the walls and a seventh added for the
time axis. One rule gives all seven: the modes that every one of the cube's 48 moves sends to themselves or to minus themselves, not always to themselves.
* `seven_signed`: up to the eleventh there are seven, at 3, 6, 7, 9, 9, 10, 11, by the character formula; `left_137`: `144 − 7 = 137`. The seventh is the second one at 9, the mode that flips in every mirror: handedness.
* `signed_zero_at_contact`: each of them is zero at every contact with a neighbour, because two kinds of mirror pass through a contact and one of the two flips the mode.
* The reason given in the thesis does not hold for all six. It has them flip in the mirrors parallel to the cell's faces; the two at 6 and 10 do, the four at 3, 7, 9, 11 flip in the other three mirrors (`mult` with its two signs).
* Being zero at the contacts does not by itself pick out the seven: the two- and three-fold types `E_u` and `T₁g` are zero there too, and with them the count is 35 modes, not 7 (character table, run outside Lean). Why only the
  one-fold modes are left out, and why the count stops at the eleventh, is not derived. The stop is looked at in
  `RH.TwelveRound`: below twelve is one full round of the cube's turns, and `12 × 12` contacts give the same `137` with no stop.

**3. The `1/240`: it does not come out.** It is the zero-point energy of a scalar field on the three-sphere, `½ ∑ n²·n` read as `½ ζ(−3)` (`scalar_zero_point`). Light on the same sphere has `½ ∑ 2(n² − 1)·n`, read as
`ζ(−3) − ζ(−1) = 11/120`, twenty-two times as much (`light_zero_point`), and that would move the answer by `0.09`. And the measured number does not ask for `1/240`: with `137` and the walks kept, it leaves between `1/242` and `1/241`
(`left_for_measured`).

**The level.** The same equation was solved at every prime level from 11 to 6000 (Gross's trace formula, which returns the tree's `4, 50, 34, 278, 284, 1844, 2440, 13342, 21454` at 167; below 67 the matrices themselves). Two levels come within
`3.4·10⁻⁵` of the measured number: 167, at `3.35·10⁻⁵`, and 2377, at `2.27·10⁻⁵`, which is nearer. 167 is the nearest of the 97 levels between 67 and 6000 whose one-step count is 4, the largest there is. Every count is `≥ 0` and the two-step
count is at least `(p − 1)/4`, so no level above 2500 comes back. The equation does not single out 167.

**What is a reading and not a theorem**: that the modes are light's, that the unit is the electron's charge, and that 15 of the 137 hop by `B₂(167)`. The answer stays `3.35·10⁻⁵` from the measured number (`RH.DressedLight.not_measured`).

**Triviality check.** `one_unit` is one line of algebra, `Σ λ/(β − λ) = β Σ 1/(β − λ) − 15`; what is new is the reading. `coupling_is_minimum` is `log x ≤ x − 1`. `seven_signed` is a finite count from the character formula, whose use here is not
proved from the representations. `scalar_zero_point` and `light_zero_point` are values of `ζ` from `RH.ZetaLadder` with names on them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneUnit

open RH.GapSurvival RH.AlphaDigits RH.DressedLight MeasureTheory Finset

/-! ### One unit, shared -/

/-- **What one mode holds**: a mode that weighs its content `x ≥ 0` by `e^{−cx}` holds `1/c` on average. -/
theorem share_of_mode {c : ℝ} (hc : 0 < c) : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(c * x)) = 1 / c * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := c) one_pos hc
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := c) two_pos hc
  have e1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) = 1 / c := by simpa using h1
  have e2 : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(c * x)) = (1 / c) ^ 2 := by
    have h : (2 : ℝ) - 1 = 1 := by norm_num
    simpa [h, Real.Gamma_two] using h2
  rw [e1, e2, pow_two]

lemma hop_pos {β : ℝ} (hβ : 3 < β) (i : Fin 15) : 0 < β - spec167 i := by linarith [spec167_le i]

/-- The steps, counted by shares: `Tr[B (β − B)⁻¹]` is `β` times what the fifteen hold, less fifteen. -/
lemma steps_eq_shares {β : ℝ} (hβ : 3 < β) : steps β = β * ∑ i, 1 / (β - spec167 i) - 15 := by
  have h : ∀ i, spec167 i / (β - spec167 i) = β * (1 / (β - spec167 i)) - 1 := fun i => by have := (hop_pos hβ i).ne'; field_simp; ring
  rw [steps, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const_fin15]; ring

/-- **The equation is one unit shared among the modes**: `bare − 15` of them stand still and hold `1/β = α` each, fifteen hop by `B₂(167)` and hold `1/(β − λᵢ)`, and the total is one. -/
theorem one_unit {bare β : ℝ} (hβ : 3 < β) : Dressed bare β ↔ (bare - 15) / β + ∑ i, 1 / (β - spec167 i) = 1 := by
  have hb : β ≠ 0 := by linarith
  have e : (bare - 15) / β + ∑ i, 1 / (β - spec167 i) = (bare + steps β) / β := by rw [steps_eq_shares hβ]; field_simp; ring
  rw [e, div_eq_one_iff_eq hb]
  exact ⟨fun h => h.2.symm, fun h => ⟨hβ, h.symm⟩⟩

/-- With the numbers of Chapter 6: `122 + 1/240` still modes and fifteen that hop share one unit. -/
theorem one_unit_167 {β : ℝ} (hβ : 3 < β) : Dressed bare167 β ↔ (122 + 1 / 240) / β + ∑ i, 1 / (β - spec167 i) = 1 := by
  rw [one_unit hβ, bare167]; norm_num

/-- **Every step costs `α` because `α` is the share**: a hopping mode holds `α (1 + αλ + α²λ² + …)`, with `α = 1/β` what a still mode holds. -/
theorem step_costs_alpha {β : ℝ} (hβ : 3 < β) (i : Fin 15) : HasSum (fun k : ℕ => (1 / β) * (1 / β * spec167 i) ^ k) (1 / (β - spec167 i)) := by
  have hb : 0 < β := by linarith
  have hr : |1 / β * spec167 i| < 1 := by
    rw [one_div_mul_eq_div, abs_div, abs_of_pos hb, div_lt_one hb]; linarith [abs_spec167_le i]
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (1 / β)
  have e : 1 / β * (1 - 1 / β * spec167 i)⁻¹ = 1 / (β - spec167 i) := by
    have h1 := (hop_pos hβ i).ne'
    have h2 : 1 - 1 / β * spec167 i = (β - spec167 i) / β := by field_simp
    rw [h2]; field_simp
  rwa [e] at h

/-- The price of the unit less the room the modes have for it: `b − (bare − 15) log b − ∑ log(b − λᵢ)`. -/
def free (bare b : ℝ) : ℝ := b - (bare - 15) * Real.log b - ∑ i, Real.log (b - spec167 i)

/-- **The coupling is where the sharing is best**: the dressed coupling is the one minimum of `free` above `3`. -/
theorem coupling_is_minimum {bare β b : ℝ} (hbare : 15 ≤ bare) (h : Dressed bare β) (hb : 3 < b) (hne : b ≠ β) : free bare β < free bare b := by
  have hβ := h.1
  have h1 := (one_unit hβ).1 h
  have hβ0 : 0 < β := by linarith
  have hb0 : 0 < b := by linarith
  have key : ∀ x y : ℝ, 0 < x → 0 < y → Real.log y - Real.log x ≤ (y - x) * (1 / x) := fun x y hx hy => by
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have e : y / x - 1 = (y - x) * (1 / x) := by field_simp
    rwa [e] at h
  have strict : ∀ i, Real.log (b - spec167 i) - Real.log (β - spec167 i) < (b - β) * (1 / (β - spec167 i)) := fun i => by
    have hx := hop_pos hβ i
    have hy := hop_pos hb i
    have hq : (b - spec167 i) / (β - spec167 i) ≠ 1 := fun hq => hne (by rw [div_eq_one_iff_eq hx.ne'] at hq; linarith)
    have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hq
    rw [Real.log_div hy.ne' hx.ne'] at h
    have e : (b - spec167 i) / (β - spec167 i) - 1 = (b - β) * (1 / (β - spec167 i)) := by field_simp; ring
    rwa [e] at h
  have s1 : ∑ i, (Real.log (b - spec167 i) - Real.log (β - spec167 i)) < ∑ i, (b - β) * (1 / (β - spec167 i)) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => strict i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at s1
  have s2 : (bare - 15) * (Real.log b - Real.log β) ≤ (bare - 15) * ((b - β) * (1 / β)) := mul_le_mul_of_nonneg_left (key β b hβ0 hb0) (by linarith)
  have s3 : (bare - 15) * ((b - β) * (1 / β)) + (b - β) * ∑ i, 1 / (β - spec167 i) = b - β := by
    calc _ = (b - β) * ((bare - 15) / β + ∑ i, 1 / (β - spec167 i)) := by ring
      _ = b - β := by rw [h1, mul_one]
  unfold free
  nlinarith [s1, s2, s3]

/-! ### The seven -/

/-- Twice the cosine of `m` turns by `1/k`, for the turns a cube has: `k = 1, 2, 3, 4`. -/
def twoCos : ℕ → ℤ → ℤ
  | 1, _ => 2
  | 2, m => if m % 2 = 0 then 2 else -2
  | 3, m => if m % 3 = 0 then 2 else -1
  | 4, m => if m % 4 = 0 then 2 else if m % 4 = 2 then -2 else 0
  | _, _ => 0

/-- Twice the trace of a turn by `1/k` on the `2ℓ + 1` harmonics of degree `ℓ`. -/
def turn (k ℓ : ℕ) : ℤ := ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, twoCos k m

/-- 96 times the number of modes of degree `ℓ` that take the sign `ε` in the mirrors `z → −z` and the sign `δ` in the mirrors `x ↔ y`, by the character formula over the cube's 48 moves: the turns are 1 by nothing, 8 by a third,
3 and 6 by a half, 6 by a quarter, and each comes once more with the inversion. -/
def count96 (ε δ : ℤ) (ℓ : ℕ) : ℤ := (1 + ε * (-1) ^ ℓ) * (turn 1 ℓ + 8 * turn 3 ℓ + 3 * turn 2 ℓ + 6 * (ε * δ) * (turn 2 ℓ + turn 4 ℓ))

/-- How many modes of degree `ℓ` take the signs `ε`, `δ` in the cube's two kinds of mirror. -/
def mult (ε δ : ℤ) (ℓ : ℕ) : ℤ := count96 ε δ ℓ / 96

/-- The table is the cosine. -/
lemma twoCos_eq (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) (m : ℤ) : (twoCos k m : ℝ) = 2 * Real.cos (2 * Real.pi * m / k) := by
  have red : ∀ n : ℕ, 0 < n → Real.cos (2 * Real.pi * m / n) = Real.cos (2 * Real.pi * ((m % n : ℤ) : ℝ) / n) := fun n hn => by
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h : (m : ℝ) = ((m % n : ℤ) : ℝ) + n * ((m / n : ℤ) : ℝ) := by exact_mod_cast (Int.emod_add_mul_ediv m n).symm
    have e : 2 * Real.pi * m / n = 2 * Real.pi * ((m % n : ℤ) : ℝ) / n + ((m / n : ℤ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [h]
      field_simp
    rw [e, Real.cos_add_int_mul_two_pi]
  have c3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rcases hk with rfl | rfl | rfl | rfl
  · have h := red 1 one_pos
    rw [h]; simp [twoCos]
  · rw [red 2 two_pos]
    have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases h with h | h
    · simp [twoCos, h]
    · push_cast [h]; simp [twoCos, h]
  · rw [red 3 three_pos]
    have h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h with h | h | h
    · simp [twoCos, h]
    · push_cast [h]; simp only [twoCos, h]; norm_num [c3]
    · push_cast [h]; simp only [twoCos, h]
      have : 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
      rw [this, Real.cos_two_pi_sub, c3]; norm_num
  · rw [red 4 four_pos]
    have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases h with h | h | h | h
    · simp [twoCos, h]
    · push_cast [h]; simp only [twoCos, h]
      rw [show 2 * Real.pi * 1 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
    · push_cast [h]; simp only [twoCos, h]
      rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi]; norm_num
    · push_cast [h]; simp only [twoCos, h]
      rw [show 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num

/-- Up to the eleventh harmonic the character formula divides evenly, for all four pairs of signs. -/
lemma count_divides : ∀ ℓ ∈ Finset.range 12, 96 ∣ count96 1 1 ℓ ∧ 96 ∣ count96 1 (-1) ℓ ∧ 96 ∣ count96 (-1) 1 ℓ ∧ 96 ∣ count96 (-1) (-1) ℓ := by decide +kernel

/-- **Seven modes carry a sign.** Up to the eleventh harmonic: two that flip in the `x ↔ y` mirrors only (at 6 and 10), four that flip in the `z → −z` mirrors only (at 3, 7, 9, 11), one that flips in every mirror (at 9). Five carry none. -/
theorem seven_signed :
    (∀ ℓ ∈ Finset.range 12, mult 1 (-1) ℓ = if ℓ = 6 ∨ ℓ = 10 then 1 else 0) ∧
    (∀ ℓ ∈ Finset.range 12, mult (-1) 1 ℓ = if ℓ = 3 ∨ ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 then 1 else 0) ∧
    (∀ ℓ ∈ Finset.range 12, mult (-1) (-1) ℓ = if ℓ = 9 then 1 else 0) ∧
    ∑ ℓ ∈ Finset.range 12, (mult 1 (-1) ℓ + mult (-1) 1 ℓ + mult (-1) (-1) ℓ) = 7 ∧ ∑ ℓ ∈ Finset.range 12, mult 1 1 ℓ = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`137`**: the harmonics up to the eleventh, less the seven that carry a sign. -/
theorem left_137 : ∑ ℓ ∈ Finset.range 12, ((2 * ℓ + 1 : ℤ) - (mult 1 (-1) ℓ + mult (-1) 1 ℓ + mult (-1) (-1) ℓ)) = 137 := by decide +kernel

/-- **A mode that carries a sign is zero at every contact.** The contact `(r, r, 0)` lies in the mirror `z → −z` and in the mirror `x ↔ y`; if either flips the mode, the mode is its own negative there. The other eleven contacts are images of this
one under moves that change the mode by a sign at most. -/
theorem signed_zero_at_contact (f : ℝ → ℝ → ℝ → ℝ) (ε δ : ℝ) (hz : ∀ x y z, f x y (-z) = ε * f x y z) (hs : ∀ x y z, f y x z = δ * f x y z) (h : ε = -1 ∨ δ = -1) (r : ℝ) : f r r 0 = 0 := by
  rcases h with rfl | rfl
  · have := hz r r 0
    rw [neg_zero] at this; linarith
  · have := hs r r 0
    linarith

/-! ### The `1/240` -/

/-- **A scalar's zero-point energy on the three-sphere is `1/240`**: `n²` modes of frequency `n`, half a quantum each, read as `½ ζ(−3)`. -/
theorem scalar_zero_point : riemannZeta (-3) / 2 = 1 / 240 := by
  rw [RH.ZetaLadder.riemannZeta_neg_odd_values.2.1]; norm_num

/-- **Light's is not**: `2(n² − 1)` modes of frequency `n`, half a quantum each, read as `ζ(−3) − ζ(−1)`, give `11/120`, twenty-two times the scalar's. -/
theorem light_zero_point : riemannZeta (-3) - riemannZeta (-1) = 11 / 120 ∧ riemannZeta (-3) - riemannZeta (-1) = 22 * (riemannZeta (-3) / 2) := by
  obtain ⟨h1, h3, -⟩ := RH.ZetaLadder.riemannZeta_neg_odd_values
  rw [h1, h3]; constructor <;> norm_num

/-- **What the measured number leaves for this term**: with `137` and the walks at 167 kept, the measured inverse coupling `137.035999177` leaves more than `1/242` and less than `1/241`. -/
theorem left_for_measured {x : ℝ} (h : Dressed (137 + x) 137.035999177) : 1 / 242 < x ∧ x < 1 / 241 := by
  have h2 := h.2
  have h3 := steps_shift 137.035999177
  have hl := alphaFull_lower (β := (137.035999177 : ℝ)) (by norm_num) (N := 3) (by decide)
  have hu := alphaFull_upper (β := (137.035999177 : ℝ)) (by norm_num) (N := 3) (by decide)
  obtain ⟨s1, s2, s3, s4, -, -⟩ := counts
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s1, s2, s3, s4] at hl hu
  have a : (1 : ℝ) / 242 < 137.035999177 - 137 - (((4 : ℤ) : ℝ) / 137.035999177 ^ 1 + ((50 : ℤ) : ℝ) / 137.035999177 ^ 2 + ((34 : ℤ) : ℝ) / 137.035999177 ^ 3 +
      ((278 : ℤ) : ℝ) / (137.035999177 ^ 3 * (137.035999177 - 3))) := by norm_num
  have b : (137.035999177 : ℝ) - 137 - (((4 : ℤ) : ℝ) / 137.035999177 ^ 1 + ((50 : ℤ) : ℝ) / 137.035999177 ^ 2 + ((34 : ℤ) : ℝ) / 137.035999177 ^ 3) < 1 / 241 := by norm_num
  constructor <;> linarith

end RH.OneUnit

end
