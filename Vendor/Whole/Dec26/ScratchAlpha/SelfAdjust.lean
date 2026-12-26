import Vendor.Whole.Dec26.LightCoupling.DressedLight

/-!
# The coupling that adjusts itself

Tom, 2026-12-26: "it should actually sort of self adjust alpha is pretty stable the more it compresses but still ossiclated up until spacetime breaks".

`OneCoupling.lean` ends on this: gluing leaves the coupling free, and what could hold it must change when every triangle gets heavier. A coupling that has to agree with itself does. The tree's equation of that kind is `RH.DressedLight.Dressed`: `β = 1/α` is a
bare value and the mean number of steps of walkers who pay `α` itself for every step. `adjust` is one round of it: take `β`, let the walkers pay `1/β`, read off the new `β`.

* **`swings`**: a value below the self-consistent one is adjusted to above it, and one above it to below it.
* **`shrinks`**, **`settles`**: near `137` every swing is at most a 387th of the one before, so it settles on the self-consistent value from both sides in turn.
* **`gives_less`**: press the bare value down, and `β` goes down by less.
* **`holds`**: every bare value, as low as one likes, has exactly one self-consistent coupling, and `α` stays below `1/3`.
* **`breaks`**: at `α = 1/3` the number of steps has no bound. `3` is the number of ways out of a place on the level-167 graph (`three_is_value`): there the three ways make up for the price `1/3` of a step.

**What it teaches.** The four things in the sentence are one property, that the stronger the coupling is, the more the walkers walk, and their walking makes it weaker. So it corrects itself, and
each correction goes a little too far: it adjusts, it swings, it hardly moves. And it has an end, where the walks no longer die out.

**What it does not do.** It holds `α`, it does not choose it. `RH.DressedLight.every_coupling`: every value above `3` is the self-consistent one of some bare value. The `137` is still the bare value put in.

**Numbers** (run outside Lean, from the fifteen values of the graph). At `β = 137.036033` a swing is one part in 3965 of the one before, with the sign turned: starting from `137`, the misses are `−0.036`, `+9·10⁻⁶`, `−2·10⁻⁹`. A bare value of 50 gives
`50.10`, 10 gives `10.84`, 0 gives `4.64`, −100 gives `3.03`. The adjusting stops settling at `β = 5.83`, `α = 0.17`: below that the swings grow, though the self-consistent value is still there.

**Triviality check.** `swings` and `gives_less` are the walk series being decreasing (`resolvent_strictAnti`), `shrinks` is the tree's contraction bound. New are the existence for every bare value and the end at `1/3`. That pressing the bare value down is what
compression does is a reading. The measured `α` does grow slowly with energy, from `1/137` at rest to about `1/128` at the mass of the `Z`; no swing in it has been seen, and this file does not compute that growth.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix RH.GapSurvival RH.AlphaDigits RH.DressedLight Set

/-- One adjustment: take the coupling `1/β`, let every step cost it, and read off the new `β`. -/
def adjust (bare β : ℝ) : ℝ := bare + steps β

/-- **It swings**: a value below the self-consistent one is adjusted to above it, and one above it to below it. -/
theorem swings {bare x β : ℝ} (hx : Dressed bare x) (hβ : 3 < β) : (β < x → x < adjust bare β) ∧ (x < β → adjust bare β < x) := by
  have e := hx.2
  constructor <;> intro h
  · have := resolvent_strictAnti hβ h; unfold adjust; unfold steps at e ⊢; linarith
  · have := resolvent_strictAnti hx.1 h; unfold adjust; unfold steps at e ⊢; linarith

/-- **Every swing is at most a 387th of the one before.** -/
theorem shrinks {bare x β : ℝ} (hx : Dressed bare x) (h1 : 135 ≤ x) (h2 : 135 ≤ β) : |adjust bare β - x| ≤ 5 / 1936 * |β - x| := by
  have h := alphaMap_lipschitz bare spec167 (x₀ := 135) (fun i => by linarith [spec167_le i]) h2 h1
  have e : alphaMap bare spec167 x = x := hx.2.symm
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right contraction167_le (abs_nonneg _))

/-- **It settles**: after `n` adjustments what is left of a start within `1` is less than `(1/387)ⁿ`. -/
theorem settles {bare x β : ℝ} (hx : Dressed bare x) (h1 : 136 ≤ x) (h2 : |β - x| ≤ 1) (n : ℕ) : |(adjust bare)^[n] β - x| ≤ (5 / 1936) ^ n := by
  induction n with
  | zero => simpa using h2
  | succ n ih =>
    have h3 : ((5 : ℝ) / 1936) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 := (abs_le.1 (ih.trans h3)).1
    rw [Function.iterate_succ_apply']
    refine (shrinks hx (by linarith) (by linarith)).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-- **It gives less than it is pushed**: when the bare value is pressed down, the coupling moves the same way, by less. -/
theorem gives_less {b b' x y : ℝ} (hx : Dressed b x) (hy : Dressed b' y) (h : b < b') : x < y ∧ y - x < b' - b := by
  have ex := hx.2
  have ey := hy.2
  have hxy : x < y := by
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have := resolvent_strictAnti hy.1 h1; unfold steps at ex ey; linarith
    · rw [h1] at ey; linarith
  refine ⟨hxy, ?_⟩
  have := resolvent_strictAnti hx.1 hxy
  unfold steps at ex ey
  linarith

/-- Every row of the level-167 step has three ways out, so `3` is one of its values. -/
theorem three_is_value : ∃ i, spec167 i = 3 := by
  have h0 : ((1 : Matrix (Fin 15) (Fin 15) ℝ) - (1 / 3 : ℝ) • BR).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
    have hr : ∀ i, ∑ j, RH.Thesis.Framework.Brandt.B167 i j = 3 := by decide +kernel
    funext i
    have hi : ∑ j, BR i j = 3 := by simp only [BR, Matrix.map_apply]; exact_mod_cast hr i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, mul_one, hi, smul_eq_mul, Pi.zero_apply]
    norm_num
  rw [det_eq, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  exact ⟨i, by linarith⟩

/-- Near `3` the walks take over. -/
theorem steps_near {β : ℝ} (hβ : 3 < β) : 3 / (β - 3) - 14 ≤ steps β := by
  obtain ⟨i, hi⟩ := three_is_value
  have h : ∀ j ∈ Finset.univ, 0 ≤ spec167 j / (β - spec167 j) + 1 := fun j _ => by
    have hj : 0 < β - spec167 j := by linarith [spec167_le j]
    rw [div_add_one hj.ne']
    exact div_nonneg (by linarith) hj.le
  have h1 := Finset.single_le_sum h (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, sum_const_fin15, hi] at h1
  unfold steps
  linarith

/-- **It holds however hard it is pressed**: every bare value, as low as one likes, has its self-consistent coupling, just one, and `α` stays below `1/3`. -/
theorem holds (bare : ℝ) : ∃! β, Dressed bare β ∧ 1 / β < 1 / 3 := by
  have hc : ContinuousOn (fun β => β - steps β) (Ioi 3) := continuousOn_id.sub steps_continuousOn
  set N : ℝ := |bare| + 20 with hN
  have hb := abs_nonneg bare
  have hN0 : 0 < N := by linarith
  have hd0 : 0 < 3 / N := by positivity
  have hd1 : 3 / N < 1 := by rw [div_lt_one hN0]; linarith
  set u : ℝ := 3 + 3 / N with hu
  set v : ℝ := 5 + |bare| + |steps 4| with hv
  have hu3 : 3 < u := by linarith
  have huv : u ≤ v := by linarith [abs_nonneg (steps 4)]
  have h1 : u - steps u ≤ bare := by
    have h := steps_near hu3
    have e : 3 / (u - 3) = N := by rw [hu, add_sub_cancel_left]; field_simp
    rw [e] at h
    linarith [neg_abs_le bare]
  have h2 : bare ≤ v - steps v := by
    have h : steps v < steps 4 := resolvent_strictAnti (by norm_num) (by linarith [abs_nonneg (steps 4)])
    linarith [le_abs_self bare, le_abs_self (steps 4)]
  obtain ⟨β, hβ, e⟩ := intermediate_value_Icc huv (hc.mono fun x hx => hu3.trans_le hx.1) ⟨h1, h2⟩
  have hβ3 : 3 < β := hu3.trans_le hβ.1
  have hD : Dressed bare β := ⟨hβ3, by have e : β - steps β = bare := e; linarith⟩
  exact ⟨β, ⟨hD, one_div_lt_one_div_of_lt (by norm_num) hβ3⟩, fun y hy => dressed_unique hy.1 hD⟩

/-- **Where it breaks**: at `α = 1/3` the number of steps has no bound. -/
theorem breaks (K : ℝ) : ∃ d > 0, ∀ β, 3 < β → β < 3 + d → K < steps β := by
  refine ⟨3 / (|K| + 15), by positivity, fun β h1 h2 => lt_of_lt_of_le ?_ (steps_near h1)⟩
  have h3 : 0 < β - 3 := by linarith
  have h4 : 0 < |K| + 15 := by positivity
  have h5 : |K| + 15 < 3 / (β - 3) := by
    rw [lt_div_iff₀ h3]
    have := (lt_div_iff₀ h4).1 (by linarith : β - 3 < 3 / (|K| + 15))
    linarith
  linarith [le_abs_self K]

end RH.JitterbugPhase
