import Vendor.Whole.Dec26.RunningElectron.RunningElectron

/-!
# The electron's wobble, and the partition function that makes `α` run

Tom, 2026-12-26: "and I'm assuming the that the zeta function is a partiion function here, like feynmann diagram"; "and the electron g2 wobble".

`g` is the strength of the electron's magnet over what its spin alone would give. Dirac's equation gives `g = 2`; the light around the electron adds a little, `g − 2`, and that little makes the spin turn slowly against the path: the wobble.

**The partition function.**
* **`dirac_square`**: across a magnetic field the square of Dirac's operator is the motion, and on the two spins plus and minus the same step that spaces the motion. That is `g = 2`.
* **`partition`**: the sum over the electron's levels in the field, `2n + 1 ∓ g/2`, is `cosh(g x/2)/sinh x`. At `g = 2` it is `coth x`, the function in `loop_eq`.
* **`answers`**: to a weak field it answers with `g²/8 − 1/6`: the spin gives `g²/8`, the orbit `−1/6`.
* **`rate_is_answer`**: at `g = 2` that is `1/3`, and over `π` it is the rate at which `α` runs (`rate`). `spin_wins`: with `g² < 4/3` the sign would be the other.

**The wobble.**
* **`wobble_at_rest`**: half of `g − 2` is `α/2π` for an electron at rest. **`wobble`**: with a change of rapidity `η` it is `(α/2π) · η/sinh η`. **`wobble_less`**: a kick only weakens it.

**What it teaches.** One expression, `1 + 4x(1 − x) sinh²φ`, is inside both loops: its logarithm makes `α` run, one over it makes the electron wobble. The harder the kick, the stronger the coupling and the weaker the wobble. And the running is a contest inside
the partition function: the orbit screens one way with `1/6`, the spin the other way with `1/2`, and the spin wins three to one. So `α` grows because the electron is a magnet with `g = 2`.

**Against experiment** (run outside Lean). `α/2π = 0.0011614`; measured is `0.00115965218059(13)` (Fan, Myers, Sukra and Gabrielse, arXiv:2209.13084): 0.15 % apart, and the known next loop, `−0.3285 (α/π)²`, brings it to `0.00115964`. In a ring the spin gains
`(g − 2)/2 · γ` turns on the path in each round, one whole turn at 440.65 MeV.

**Triviality check.** `partition` is a geometric series over the levels; that the orbit's levels are `2n + 1` is the oscillator's spectrum, put in. That the answer to a weak field, over `π`, is the rate is the standard reading of the logarithm of the determinant;
proved is that the two numbers, each worked out on its own, are the same. `wob` is the one-loop vertex of quantum electrodynamics with the easy integral done (Schwinger, 1948), put in.

What is not here: the determinant itself, on the tree's own Dirac operator in space; the second loop; the wobble on the lattice; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology intervalIntegral

/-! ## `g = 2` from Dirac's equation -/

/-- **Dirac's equation squared**: across a magnetic field, where the two momenta do not commute, the square of Dirac's operator is the motion `p² + q²` and, on the two spins, plus and minus the same `i[p, q]` that spaces the motion. -/
theorem dirac_square {R : Type*} [Ring R] [Algebra ℂ R] (p q : R) :
    !![0, p - Complex.I • q; p + Complex.I • q, 0] * !![0, p - Complex.I • q; p + Complex.I • q, 0] =
      !![p * p + q * q + Complex.I • (p * q - q * p), 0; 0, p * p + q * q - Complex.I • (p * q - q * p)] := by
  have h1 : (p - Complex.I • q) * (p + Complex.I • q) = p * p + q * q + Complex.I • (p * q - q * p) := by
    rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]; abel
  have h2 : (p + Complex.I • q) * (p - Complex.I • q) = p * p + q * q - Complex.I • (p * q - q * p) := by
    rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub]; abel
  rw [Matrix.mul_fin_two, h1, h2]
  simp only [zero_mul, mul_zero, zero_add, add_zero]

/-! ## The partition function -/

/-- **The electron's partition function in a magnetic field**: the sum over its levels `2n + 1 ∓ g/2`, orbit and spin, is `cosh(g x/2)/sinh x`. -/
theorem partition (g : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-x * (2 * n + 1 - g / 2)) + exp (-x * (2 * n + 1 + g / 2))) (cosh (g * x / 2) / sinh x) := by
  have hq : exp (-(2 * x)) < 1 := by have := exp_lt_exp.2 (show -(2 * x) < 0 by linarith); rwa [exp_zero] at this
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le hq).mul_left (2 * cosh (g * x / 2) * exp (-x))
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  have hf : (fun n : ℕ => exp (-x * (2 * n + 1 - g / 2)) + exp (-x * (2 * n + 1 + g / 2))) = fun n : ℕ => 2 * cosh (g * x / 2) * exp (-x) * exp (-(2 * x)) ^ n := by
    funext n
    rw [← exp_nat_mul, cosh_eq, show ((n : ℝ) * -(2 * x)) = -x * (2 * n) by ring]
    have e1 : exp (-x * (2 * n + 1 - g / 2)) = exp (g * x / 2) * exp (-x) * exp (-x * (2 * n)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    have e2 : exp (-x * (2 * n + 1 + g / 2)) = exp (-(g * x / 2)) * exp (-x) * exp (-x * (2 * n)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have hv : cosh (g * x / 2) / sinh x = 2 * cosh (g * x / 2) * exp (-x) * (1 - exp (-(2 * x)))⁻¹ := by
    have e3 : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
    have e4 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h1 : 1 - exp (-(2 * x)) ≠ 0 := by linarith
    have e5 : 1 - exp (-(2 * x)) = 2 * exp (-x) * sinh x := by rw [e3, sinh_eq]; linear_combination -e4
    have e6 := (exp_pos (-x)).ne'
    rw [e5]; field_simp
  rw [hf, hv]; exact h

/-- How much of the partition function answers to the field: the orbit gives `−1/6`, the spin `g²/8`. -/
def answer (g : ℝ) : ℝ := g ^ 2 / 8 - 1 / 6

theorem sinh_ratio (k : ℝ) : Tendsto (fun x : ℝ => sinh (k * x) / x) (𝓝[>] 0) (𝓝 k) := by
  have h : HasDerivAt (fun x : ℝ => sinh (k * x)) k 0 := by simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul k).sinh)
  refine ((hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun x hx => (ne_of_gt hx : x ≠ 0))).congr fun x => ?_
  simp [slope_def_field]

theorem cosh_ratio (k : ℝ) : Tendsto (fun x : ℝ => (cosh (k * x) - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (k ^ 2 / 2)) := by
  have h := ((sinh_ratio (k / 2)).pow 2).const_mul 2
  refine (h.congr fun x => ?_).trans (by ring_nf; exact le_rfl)
  have : cosh (k * x) = 1 + 2 * sinh (k / 2 * x) ^ 2 := by
    have h2 := cosh_two_mul (k / 2 * x)
    rw [show 2 * (k / 2 * x) = k * x by ring, cosh_sq] at h2; linarith
  rw [this]; ring

theorem sinh_third : Tendsto (fun x : ℝ => (sinh x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => cosh x - 1) (g' := fun x => 3 * x ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => (hasDerivAt_sinh x).sub (hasDerivAt_id' x)
  · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 3 x
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : (0 : ℝ) < x := hx
    positivity
  · have : ContinuousAt (fun x : ℝ => sinh x - x) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · have : ContinuousAt (fun x : ℝ => x ^ 3) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · refine (((cosh_ratio 1).div_const 3).congr fun x => ?_).trans (by norm_num)
    rw [one_mul]; field_simp

/-- **The partition function's answer to a weak field** is `g²/8 − 1/6`. -/
theorem answers (g : ℝ) : Tendsto (fun x : ℝ => (x * (cosh (g * x / 2) / sinh x) - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (answer g)) := by
  have h1 : Tendsto (fun x : ℝ => (sinh x / x)⁻¹) (𝓝[>] 0) (𝓝 1) := by simpa using (sinh_ratio 1).inv₀ one_ne_zero
  have h := h1.mul ((cosh_ratio (g / 2)).sub sinh_third)
  refine (h.congr' ?_).trans (by rw [answer]; ring_nf; exact le_rfl)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : (0 : ℝ) < x := hx
  have hs : sinh x ≠ 0 := (sinh_pos_iff.2 hx).ne'
  rw [show g / 2 * x = g * x / 2 by ring]
  field_simp
  ring

/-- **The rate at which `α` runs is the partition function's answer at `g = 2`, over `π`.** -/
theorem rate_is_answer (a : ℝ) : Tendsto (fun η => invAlpha a η + answer 2 / π * η) atTop (𝓝 (a + 5 / (9 * π))) := by
  refine (rate a).congr fun η => ?_
  rw [answer]; field_simp; ring

/-- **It is the spin that makes `α` grow**: without enough of it, `g² < 4/3`, the sign would be the other. -/
theorem spin_wins (g : ℝ) : 0 < answer g ↔ 4 / 3 < g ^ 2 := by
  rw [answer]; constructor <;> intro h <;> linarith

/-! ## The wobble -/

/-- The loop that makes the electron wobble: the same inside as the loop that makes `α` run, one over it in place of its logarithm. -/
def wob (φ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, 1 / (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)

/-- What is left of `g − 2`, halved, when the electron's rapidity is changed by `η`. -/
def anomaly (α η : ℝ) : ℝ := α / (2 * π) * wob (η / 2)

theorem wob_eq {φ : ℝ} (hφ : 0 < φ) : wob φ = 2 * φ / sinh (2 * φ) := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hs := sinh_pos_iff.2 hφ
  have hc := cosh_pos φ
  let P : ℝ → ℝ := fun x => (log (cosh φ + (2 * x - 1) * sinh φ) - log (cosh φ - (2 * x - 1) * sinh φ)) / (4 * sinh φ * cosh φ)
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt P (1 / (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)) x := fun x hx => by
    obtain ⟨h1, h2⟩ := both_pos hφ (h01 ▸ hx)
    have u : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by simpa using ((hasDerivAt_id' x).const_mul 2).sub_const 1
    have lp : HasDerivAt (fun y : ℝ => log (cosh φ + (2 * y - 1) * sinh φ)) (2 * sinh φ / (cosh φ + (2 * x - 1) * sinh φ)) x := ((u.mul_const (sinh φ)).const_add (cosh φ)).log h1.ne'
    have lm : HasDerivAt (fun y : ℝ => log (cosh φ - (2 * y - 1) * sinh φ)) (-(2 * sinh φ) / (cosh φ - (2 * x - 1) * sinh φ)) x := ((u.mul_const (sinh φ)).const_sub (cosh φ)).log h2.ne'
    refine ((lp.fun_sub lm).div_const _).congr_deriv ?_
    rw [inside]
    have hsum : cosh φ = ((cosh φ + (2 * x - 1) * sinh φ) + (cosh φ - (2 * x - 1) * sinh φ)) / 2 := by ring
    have hc' := hc.ne'
    generalize cosh φ + (2 * x - 1) * sinh φ = A at *
    generalize cosh φ - (2 * x - 1) * sinh φ = D at *
    have h1' := h1.ne'
    have h2' := h2.ne'
    rw [hsum] at hc' ⊢
    have hAD : A + D ≠ 0 := fun h => hc' (by rw [h, zero_div])
    field_simp
    ring
  have hi : IntervalIntegrable (fun x : ℝ => 1 / (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (h01 ▸ ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_)
    have : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    positivity
  rw [wob, integral_eq_sub_of_hasDerivAt hd hi]
  have e1 : cosh φ + (2 * 1 - 1) * sinh φ = exp φ := by rw [← cosh_add_sinh]; ring
  have e2 : cosh φ - (2 * 1 - 1) * sinh φ = exp (-φ) := by rw [← cosh_sub_sinh]; ring
  have e3 : cosh φ + (2 * 0 - 1) * sinh φ = exp (-φ) := by rw [← cosh_sub_sinh]; ring
  have e4 : cosh φ - (2 * 0 - 1) * sinh φ = exp φ := by rw [← cosh_add_sinh]; ring
  show (log (cosh φ + (2 * 1 - 1) * sinh φ) - log (cosh φ - (2 * 1 - 1) * sinh φ)) / (4 * sinh φ * cosh φ) - (log (cosh φ + (2 * 0 - 1) * sinh φ) - log (cosh φ - (2 * 0 - 1) * sinh φ)) / (4 * sinh φ * cosh φ) = _
  rw [e1, e2, e3, e4, log_exp, log_exp, sinh_two_mul]
  field_simp
  ring

/-- **The electron at rest wobbles by `α/2π`.** -/
theorem wobble_at_rest (α : ℝ) : anomaly α 0 = α / (2 * π) := by simp [anomaly, wob]

/-- **The wobble against the kick**: `(α/2π) · η/sinh η`. -/
theorem wobble (α : ℝ) {η : ℝ} (hη : 0 < η) : anomaly α η = α / (2 * π) * (η / sinh η) := by
  rw [anomaly, wob_eq (by linarith), mul_div_cancel₀ η two_ne_zero]

/-- **A kick only weakens it.** -/
theorem wobble_less {α η : ℝ} (hα : 0 < α) (hη : 0 < η) : 0 < anomaly α η ∧ anomaly α η < α / (2 * π) := by
  have hs := self_lt_sinh_iff.2 hη
  have h0 : 0 < sinh η := hη.trans hs
  have h2 : 0 < α / (2 * π) := by positivity
  rw [wobble α hη]
  exact ⟨by positivity, mul_lt_of_lt_one_right h2 ((div_lt_one h0).2 hs)⟩

end RH.RunningElectron
