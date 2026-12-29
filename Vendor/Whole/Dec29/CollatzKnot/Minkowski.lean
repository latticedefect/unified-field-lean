import Vendor.Whole.Dec29.CollatzKnot.Length

/-!
# Minkowski's question-mark function from the continued fraction, and `one_family` with no assumption

Tom, 2026-12-29: "Minkowski in Lean. Define ? from continued fractions and prove MinkowskiEq, so one_family holds with no
assumption".

**What was there.** `MinkowskiEq`, `minkowski_loop`, `one_family` with Minkowski's functional equations as a named statement
(`RH.CollatzKnot`, `Length.lean`); the tree's Gauss map `gaussMap x = fract (1/x)` and BKL map `bkl u = u − 1` for `u ≥ 2`,
`1/(u − 1)` below (`RH.BilliardBound`), with `epochs u = ⌊u⌋` and `era u = 1/fract u` (`RH.GravityLaw.GaussErgodic.epochs_eq`,
`era_eq`). Minkowski's function: in neither the tree nor Mathlib.

**1. The definition.** The additive continued fraction of `x ≥ 0` reads one letter at a time: if `x ≥ 1` the digit is `1` and
`x` becomes `x − 1` (the shear `T` undone), otherwise the digit is `0` and `x` becomes `x/(1 − x)` (the shear `R` undone).
Its digits are `⌊x⌋` ones, then as many zeros as the next partial quotient, and so on. `mink x = Σ dₙ 2^{−(n+1)}`, the digits read
as a binary number, is `?(x/(1 + x))`; `question y = mink (y/(1 − y))`, with `question 1 = 1`, is `?` on `[0, 1]`.
* `farey`, `fdig`, `mink`; `summable_mink`, **`mink_step`**: `mink x = (fdig x + mink (farey x))/2`; `mink_nonneg`, `mink_le_one`.
* **`minkowskiEq_mink`**: `MinkowskiEq mink`. `mink_zero`, `mink_one`: `0`, `½`.

**2. It is Minkowski's function.**
* **`mink_add_nat`**, **`mink_floor`**: `mink x = 1 − (1 − mink (fract x))/2^{⌊x⌋}`: the integer part of the continued fraction.
* `mink_R_pow`, **`mink_inv`**: `mink (1/x) = 1 − mink x` for `x > 0`: inverting the point complements the binary digits.
* **`mink_gauss`**: for `0 < r < 1`, `mink r = (1 − mink (gaussMap r))/2^{⌊1/r⌋}`, one partial quotient at a time on the tree's Gauss
  map. Iterated, `mink r = 2^{−a₁} − 2^{−a₁−a₂} + 2^{−a₁−a₂−a₃} − …`, Minkowski's definition of `?` from the partial quotients.
* **`mink_bkl`**: for `u > 1`, `mink (u − 1) = (1 + mink (bkl u − 1))/2` within an era and `(1 − mink (bkl u − 1))/2` at an era
  change: on the billiard, each Kasner epoch writes a binary `1` and each change of era complements what follows.
* `question`, `mink_eq_question`, **`question_half`**, **`question_flip`**: `?(y/(y + 1)) = ?(y)/2` and `?(1 − y) = 1 − ?(y)` on
  `[0, 1]`, the two equations of Minkowski's function, and `question_values`: `?(0) = 0`, `?(1/3) = 1/4`, `?(1/2) = 1/2`,
  `?(2/3) = 3/4`, `?(1) = 1`.

**3. With no assumption.** **`minkowski_loop_mink`**: `mink (fixPt W_ε) = bin/(2^K − 1)`; **`one_family_mink`**: the same with the
loop point of the pattern read backwards at `q = 3`, `C₁/(2^K − 1)` and `C₃/(2^K − 3^m)`, both proved.

**What it teaches.** Minkowski's function is the binary record of the billiard. Read along the Farey letters it writes the
shears `T` and `R` as `1` and `0`; read along the BKL map it writes each Kasner epoch as a `1` and complements at each change of
era, which is why the partial quotients enter with alternating signs. So `one_family` says, with nothing assumed: the fixed
point of a pattern's billiard orbit, written in binary, is the pattern's loop point at `q = 1`, and the Collatz loop point is the
same corner at `q = 3`.

**Triviality check.** `minkowskiEq_mink` is `mink_step` at `x + 1` and at `x/(x + 1)`: the equations hold by the definition, and the
content of §2 is that the definition is Minkowski's, through the continued fraction (`mink_floor`, `mink_gauss`), the inversion
(`mink_inv`, by halving the defect along the orbit) and the classical equations and values of `?`. **Not here:** the continuity of
`?` and its uniqueness among continuous solutions; the alternating sum written out to `n` terms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzKnot

open Filter Topology RH.BilliardBound RH.Collatz

/-! ## 1. The definition -/

/-- One letter of the additive continued fraction: `x − 1` if `x ≥ 1`, else `x/(1 − x)`. -/
def farey (x : ℝ) : ℝ := if 1 ≤ x then x - 1 else x / (1 - x)

/-- Its digit: `1` if `x ≥ 1`, else `0`. -/
def fdig (x : ℝ) : ℝ := if 1 ≤ x then 1 else 0

/-- **Minkowski's function**, `?(x/(1 + x))`: the digits of the additive continued fraction read as a binary number. -/
def mink (x : ℝ) : ℝ := ∑' n : ℕ, fdig (farey^[n] x) / 2 ^ (n + 1)

theorem fdig_nonneg (x : ℝ) : 0 ≤ fdig x := by unfold fdig; split_ifs <;> norm_num
theorem fdig_le_one (x : ℝ) : fdig x ≤ 1 := by unfold fdig; split_ifs <;> norm_num

theorem term_le (x : ℝ) (n : ℕ) : fdig (farey^[n] x) / 2 ^ (n + 1) ≤ 1 / 2 / 2 ^ n := by
  rw [pow_succ, div_div, mul_comm (2 ^ n) 2]
  exact div_le_div_of_nonneg_right (fdig_le_one _) (by positivity)

theorem summable_mink (x : ℝ) : Summable fun n : ℕ => fdig (farey^[n] x) / 2 ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (fdig_nonneg _) (by positivity)) (term_le x) ?_
  simpa [div_eq_mul_inv, ← inv_pow] using (summable_geometric_two.mul_left (1 / 2 : ℝ))

/-- **One letter at a time**: `mink x = (fdig x + mink (farey x))/2`. -/
theorem mink_step (x : ℝ) : mink x = (fdig x + mink (farey x)) / 2 := by
  rw [mink, (summable_mink x).tsum_eq_zero_add, mink]
  have e : ∀ n : ℕ, fdig (farey^[n + 1] x) / 2 ^ (n + 1 + 1) = (fdig (farey^[n] (farey x)) / 2 ^ (n + 1)) / 2 := by
    intro n; rw [Function.iterate_succ_apply, pow_succ, div_div]
  simp only [e, tsum_div_const, Function.iterate_zero, id]
  ring

theorem mink_nonneg (x : ℝ) : 0 ≤ mink x := tsum_nonneg fun n => div_nonneg (fdig_nonneg _) (by positivity)

theorem mink_le_one (x : ℝ) : mink x ≤ 1 := by
  have h := (summable_mink x).tsum_le_tsum (term_le x) (summable_geometric_two' 1)
  rw [tsum_geometric_two'] at h
  exact h

theorem farey_add_one {x : ℝ} (hx : 0 ≤ x) : farey (x + 1) = x ∧ fdig (x + 1) = 1 := by
  have h : (1 : ℝ) ≤ x + 1 := by linarith
  exact ⟨by simp [farey, h], by simp [fdig, h]⟩

theorem farey_R {x : ℝ} (hx : 0 ≤ x) : farey (x / (x + 1)) = x ∧ fdig (x / (x + 1)) = 0 := by
  have hp : 0 < x + 1 := by linarith
  have h : ¬ (1 : ℝ) ≤ x / (x + 1) := by rw [le_div_iff₀ hp]; linarith
  refine ⟨?_, by simp [fdig, h]⟩
  simp only [farey, h, if_false]
  field_simp
  ring_nf

/-- **Minkowski's functional equations hold**: `MinkowskiEq mink`. -/
theorem minkowskiEq_mink : MinkowskiEq mink := fun x hx => by
  obtain ⟨f1, d1⟩ := farey_add_one hx
  obtain ⟨f2, d2⟩ := farey_R hx
  exact ⟨by rw [mink_step, f1, d1]; ring, by rw [mink_step, f2, d2]; ring⟩

theorem mink_zero : mink 0 = 0 := by
  have := (minkowskiEq_mink 0 le_rfl).2
  simp at this
  linarith

theorem mink_one : mink 1 = 1 / 2 := by
  have := (minkowskiEq_mink 0 le_rfl).1
  rw [zero_add, mink_zero] at this
  linarith

/-! ## 2. It is Minkowski's function -/

/-- The integer part: `mink (x + n) = 1 − (1 − mink x)/2^n`. -/
theorem mink_add_nat {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, mink (x + n) = 1 - (1 - mink x) / 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have h := (minkowskiEq_mink (x + n) (by positivity)).1
    push_cast
    rw [← add_assoc, h, mink_add_nat hx n, pow_succ]
    field_simp
    ring

/-- **The integer part of the continued fraction**: `mink x = 1 − (1 − mink (fract x))/2^{⌊x⌋}`. -/
theorem mink_floor {x : ℝ} (hx : 0 ≤ x) : mink x = 1 - (1 - mink (Int.fract x)) / 2 ^ ⌊x⌋₊ := by
  have e : x = Int.fract x + (⌊x⌋₊ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hx]; push_cast; ring
  conv_lhs => rw [e]
  exact mink_add_nat (Int.fract_nonneg x) _

/-- `n` letters `R`: `mink (y/(n y + 1)) = mink y/2^n`. -/
theorem mink_R_pow {y : ℝ} (hy : 0 ≤ y) : ∀ n : ℕ, mink (y / (n * y + 1)) = mink y / 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have hp : 0 < (n : ℝ) * y + 1 := by positivity
    have h := (minkowskiEq_mink (y / (n * y + 1)) (by positivity)).2
    have e : y / (n * y + 1) / (y / (n * y + 1) + 1) = y / (((n + 1 : ℕ) : ℝ) * y + 1) := by
      push_cast; field_simp; ring
    rw [e] at h
    rw [h, mink_R_pow hy n, pow_succ]
    ring

/-- **Inverting the point complements its binary digits**: `mink (1/x) = 1 − mink x` for `x > 0`. -/
theorem mink_inv {x : ℝ} (hx : 0 < x) : mink x⁻¹ = 1 - mink x := by
  set G : ℝ → ℝ := fun z => mink z⁻¹ + mink z - 1 with hG
  -- the defect halves along the orbit
  have half : ∀ n : ℕ, ∀ z : ℝ, 0 < z → |G z| ≤ (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro z _
      simp only [hG, pow_zero]
      rw [abs_le]
      constructor <;> linarith [mink_nonneg z, mink_le_one z, mink_nonneg z⁻¹, mink_le_one z⁻¹]
    | succ n ih =>
      intro z hz
      rcases lt_trichotomy z 1 with h | h | h
      · -- `z = R y`, `y = z/(1 − z)`
        set y := z / (1 - z) with hy
        have h1 : 0 < 1 - z := by linarith
        have y0 : 0 < y := div_pos hz h1
        have ez : z = y / (y + 1) := by rw [hy]; field_simp; ring
        have ezi : z⁻¹ = y⁻¹ + 1 := by rw [ez]; field_simp; ring
        have a := (minkowskiEq_mink y y0.le).2
        have b := (minkowskiEq_mink y⁻¹ (inv_nonneg.2 y0.le)).1
        have g : G z = G y / 2 := by
          simp only [hG]; rw [ezi, b]; conv_lhs => rw [show mink z = mink (y / (y + 1)) by rw [← ez]]
          rw [a]; ring
        rw [g, abs_div, abs_two, pow_succ]
        have := ih y y0
        linarith
      · subst h; simp only [hG, inv_one, mink_one]; norm_num
      · -- `z = T w`, `w = z − 1`
        have w0 : 0 < z - 1 := by linarith
        have a := (minkowskiEq_mink (z - 1) w0.le).1
        have ezi : z⁻¹ = (z - 1)⁻¹ / ((z - 1)⁻¹ + 1) := by
          have : z - 1 ≠ 0 := w0.ne'
          field_simp; ring
        have b := (minkowskiEq_mink (z - 1)⁻¹ (inv_nonneg.2 w0.le)).2
        have g : G z = G (z - 1) / 2 := by
          simp only [hG]; rw [ezi, b]
          conv_lhs => rw [show mink z = mink (z - 1 + 1) by ring_nf]
          rw [a]; ring
        rw [g, abs_div, abs_two, pow_succ]
        have := ih (z - 1) w0
        linarith
  have lim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0 : |G x| ≤ 0 := ge_of_tendsto' lim fun n => half n x hx
  have : G x = 0 := abs_nonpos_iff.1 h0
  simp only [hG] at this
  linarith

/-- **One partial quotient at a time, on the tree's Gauss map**: `mink r = (1 − mink (gaussMap r))/2^{⌊1/r⌋}` for `0 < r < 1`. -/
theorem mink_gauss {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : mink r = (1 - mink (gaussMap r)) / 2 ^ ⌊r⁻¹⌋₊ := by
  set u := r⁻¹ with hu
  have u1 : 1 < u := by rw [hu]; exact one_lt_inv₀ h0 |>.2 h1
  set a := ⌊u⌋₊ with ha
  have a1 : 1 ≤ a := Nat.le_floor (by exact_mod_cast u1.le)
  set t := Int.fract u with ht
  have g : gaussMap r = t := rfl
  have eu : u = a + t := by
    rw [ht, Int.fract, ha, ← Int.natCast_floor_eq_floor (by linarith)]; push_cast; ring
  have er : r = u⁻¹ := by rw [hu, inv_inv]
  rw [g]
  rcases (Int.fract_nonneg u).lt_or_eq with tp | tz
  · -- `r = (1/t)/(a/t + 1)`
    have tne : t ≠ 0 := by rw [ht]; exact tp.ne'
    have e : r = t⁻¹ / ((a : ℝ) * t⁻¹ + 1) := by
      rw [er, eu]; field_simp
    rw [e, mink_R_pow (inv_nonneg.2 tp.le), mink_inv tp]
  · -- `r = 1/a = 1/((a − 1)·1 + 1)`
    have t0 : t = 0 := tz.symm
    rw [t0, mink_zero]
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have e : r = (1 : ℝ) / ((b : ℝ) * 1 + 1) := by
      rw [er, eu, t0, hb]; push_cast; ring
    rw [e, mink_R_pow zero_le_one, mink_one, hb, pow_succ]
    ring

/-- **On the billiard**: for `u > 1`, a Kasner epoch within an era writes a binary `1`, a change of era complements what follows. -/
theorem mink_bkl {u : ℝ} (hu : 1 < u) :
    mink (u - 1) = if 2 ≤ u then (1 + mink (bkl u - 1)) / 2 else (1 - mink (bkl u - 1)) / 2 := by
  split_ifs with h
  · rw [bkl_of_two_le h]
    have := (minkowskiEq_mink (u - 1 - 1) (by linarith)).1
    rw [show u - 1 - 1 + 1 = u - 1 by ring] at this
    rw [this]; ring_nf
  · push Not at h
    rw [bkl_of_lt_two h]
    set x := u - 1 with hx
    have x0 : 0 < x := by linarith
    have x1 : x < 1 := by linarith
    set y := x / (1 - x) with hy
    have y0 : 0 < y := div_pos x0 (by linarith)
    have h1x : (1 : ℝ) - x ≠ 0 := by linarith
    have ex : x = y / (y + 1) := by rw [hy]; field_simp; ring
    have eyi : y⁻¹ = x⁻¹ - 1 := by rw [hy]; field_simp
    have a := (minkowskiEq_mink y y0.le).2
    rw [← ex] at a
    rw [a, ← eyi, mink_inv y0]; ring

/-- **Minkowski's function on `[0, 1]`.** -/
def question (y : ℝ) : ℝ := if y = 1 then 1 else mink (y / (1 - y))

theorem mink_eq_question {x : ℝ} (hx : 0 ≤ x) : mink x = question (x / (1 + x)) := by
  have hp : 0 < 1 + x := by linarith
  have h : x / (1 + x) ≠ 1 := by
    intro e; rw [div_eq_one_iff_eq hp.ne'] at e; linarith
  rw [question, if_neg h]
  congr 1
  field_simp
  ring

/-- **`?(y/(y + 1)) = ?(y)/2`** on `[0, 1]`. -/
theorem question_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : question (y / (y + 1)) = question y / 2 := by
  have hp : 0 < y + 1 := by linarith
  have hne : y / (y + 1) ≠ 1 := by intro e; rw [div_eq_one_iff_eq hp.ne'] at e; linarith
  rw [question, if_neg hne]
  have e1 : y / (y + 1) / (1 - y / (y + 1)) = y := by field_simp; ring
  rw [e1]
  rcases h1.lt_or_eq with hl | he
  · rw [question, if_neg hl.ne]
    have x0 : 0 ≤ y / (1 - y) := div_nonneg h0 (by linarith)
    have := (minkowskiEq_mink (y / (1 - y)) x0).2
    have e2 : y / (1 - y) / (y / (1 - y) + 1) = y := by
      have : (1 : ℝ) - y ≠ 0 := by linarith
      field_simp; ring
    rw [e2] at this
    exact this
  · subst he; rw [question, if_pos rfl, mink_one]

/-- **`?(1 − y) = 1 − ?(y)`** on `[0, 1]`. -/
theorem question_flip {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : question (1 - y) = 1 - question y := by
  rcases h0.lt_or_eq with hp | hz
  · rcases h1.lt_or_eq with hl | he
    · have n1 : 1 - y ≠ 1 := by linarith
      rw [question, if_neg n1, question, if_neg hl.ne]
      have x0 : 0 < y / (1 - y) := div_pos hp (by linarith)
      have e : (1 - y) / (1 - (1 - y)) = (y / (1 - y))⁻¹ := by
        have : (1 : ℝ) - y ≠ 0 := by linarith
        field_simp; ring
      rw [e, mink_inv x0]
    · subst he; simp [question, mink_zero]
  · subst hz; simp [question, mink_zero]

theorem question_values : question 0 = 0 ∧ question (1 / 3) = 1 / 4 ∧ question (1 / 2) = 1 / 2 ∧ question (2 / 3) = 3 / 4 ∧
    question 1 = 1 := by
  have h12 : question (1 / 2) = 1 / 2 := by
    have := question_half (y := 1) (by norm_num) le_rfl
    norm_num [question] at this ⊢
    exact mink_one
  have h13 : question (1 / 3) = 1 / 4 := by
    have := question_half (y := 1 / 2) (by norm_num) (by norm_num)
    rw [h12] at this
    norm_num at this ⊢
    linarith
  refine ⟨by simp [question, mink_zero], h13, h12, ?_, by simp [question]⟩
  have := question_flip (y := 1 / 3) (by norm_num) (by norm_num)
  rw [h13] at this
  norm_num at this ⊢
  linarith

/-! ## 3. With no assumption -/

/-- **The fixed point of a pattern's billiard orbit, written in binary, is `bin/(2^K − 1)`.** -/
theorem minkowski_loop_mink (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false) :
    mink (fixPt (bword ε K)) = bin ε K / (2 ^ K - 1) :=
  minkowski_loop minkowskiEq_mink ε K hT hR

/-- **`one_family`, proved**: Minkowski's function takes the billiard orbit's fixed point to the corner at `q = 1` over
`2^K − 1`, and the loop point of the pattern read backwards is the corner at `q = 3` over `2^K − 3^m`. -/
theorem one_family_mink (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false) :
    mink (fixPt (bword ε K)) = (corner 1 ε K : ℝ) / (2 ^ K - 1) ∧
      patLoopPt (fun i => ε (K - 1 - i)) K = (corner 3 ε K : ℚ) / (2 ^ K - 3 ^ patOdd ε K) :=
  one_family minkowskiEq_mink ε K hT hR

/-- **Near the orbit Minkowski's function contracts by `2^{−K}`**, with no assumption. -/
theorem minkowski_scaling_mink (ε : ℕ → Bool) (K : ℕ) (hT : ∃ i < K, ε i = true) (hR : ∃ i < K, ε i = false) {x : ℝ}
    (hx : 0 ≤ x) : mink (mobR (bword ε K) x) - mink (fixPt (bword ε K)) = (mink x - mink (fixPt (bword ε K))) / 2 ^ K :=
  minkowski_scaling minkowskiEq_mink ε K hT hR hx

end RH.CollatzKnot
