import Vendor.Whole.Dec29.SpinSlip.SeaRunning

/-!
# What the sea says about the value of `α` at rest: every value is allowed, and none below the sea's own share

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "prove the value at rest so it's not put in".

**The answer is that it does not follow from what is here, and that is a theorem.** What there is: Dirac's matrices, the filled sea, light, a cut in the pairs' rest energy, the strength read from the field's energy less the sea's.
* `Stands m b a`: with the strength `b P` that `1/α` has without the sea at the cut `P`, the one seen at rest is `a` at every cut, and with the cut taken away the running is the tree's from `a`.
* **`every_value`**: for every number `a` there is such a `b`. **`no_value_follows`**: so there is no number that `a` must be. `1/137` cannot be proved from these premises, nor can any other value.

**What does follow.**
* **`rest_is_bare_and_sea`**: the value at rest is the strength without the sea and the sea's share: `a = b P + restShift m P`, at every cut. To prove a value at rest is to prove the strength without the sea at one cut.
* `restShift_closed`: the sea's share in closed form, `(2/3π)(arsinh(P/m) − β) + β³/9π`, `β = P/√(m² + P²)`; `restShift_mono`: it grows with the cut.
* **`sea_bound`**: if the field without the sea has no negative energy, `0 ≤ b P`, then `1/α` at rest is at least the sea's share: `α ≤ 1/restShift m P`.
* **`cut_needed`**: for every value at rest there is a cut past which the field without the sea has negative energy: the electron and light alone cannot go on to all short distances.
* **`one_cut`**: if all of light's strength came from the sea, `b P = 0`, there is for each value at rest one cut and only one. That is one number for another.

**In numbers, outside Lean.** At Planck's energy the electron's sea has the share `10.8`, the three leptons' `29.4`, with a rough count of the quarks `74`, the W left out, which answers the other way: the measured `137.04` is above, as `sea_bound` asks. With `b = 0` the electron alone would need a cut of `10²⁷⁷ GeV`, where the tree has the running
reach zero (`RH.RunningElectron.ends`).

**What it teaches.** The tree has what a selection would need (`RH.RunningElectron.smooth_selects_nothing`, `meeting_selects`, `three_fates` in `Dec26/ScratchAlpha/Selects.lean`): a corner, where two phases meet, or a point of rest of the running. The sea at one loop is smooth in the strength without it, and gives neither. What is
missing is a reason for the strength at the cut.

**Triviality check.** `every_value` is `running_proved` read for all `a`; what is said is that its premises hold for all `a` at once, so nothing in them selects one. `sea_bound` takes `0 ≤ b P` as given. The share is infinite as the cut is taken away (`rest_infinite`), and that gives `cut_needed`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

variable {m a : ℝ} {b : ℝ → ℝ}

/-! ## Every value is allowed -/

/-- All that has been proved of light with Dirac's sea, for the strength `b P` without the sea and the value `a` at rest. -/
structure Stands (m : ℝ) (b : ℝ → ℝ) (a : ℝ) : Prop where
  rest : ∀ P, 0 ≤ P → Tendsto (seen (b P) m P) (𝓝[≠] 0) (𝓝 a)
  run : ∀ η, 0 < η → Tendsto (fun P => seen (b P) m P (2 * m * sinh (η / 2))) atTop (𝓝 (invAlpha a η))

/-- **Every value at rest is allowed.** -/
theorem every_value (hm : 0 < m) (a : ℝ) : Stands m (fun P => a - restShift m P) a :=
  ⟨fun P hP => by have h := seen_rest hm hP (a - restShift m P); rwa [sub_add_cancel] at h, fun _ hη => (running_proved hm a hη).2⟩

/-- **No value follows**: there is no number that the value at rest has to be. -/
theorem no_value_follows (hm : 0 < m) : ¬∃ a₀ : ℝ, ∀ b a, Stands m b a → a = a₀ := by
  rintro ⟨a₀, h⟩
  have h1 := h _ _ (every_value hm (a₀ + 1))
  linarith

/-- **The value at rest is the strength without the sea and the sea's share**, at every cut. -/
theorem rest_is_bare_and_sea (hm : 0 < m) (h : Stands m b a) {P : ℝ} (hP : 0 ≤ P) : a = b P + restShift m P :=
  tendsto_nhds_unique (h.rest P hP) (seen_rest hm hP (b P))

/-! ## The sea's share -/

theorem arsinh_deriv (hm : 0 < m) (r : ℝ) : HasDerivAt (fun r : ℝ => arsinh (r / m)) (1 / en m r) r := by
  refine ((hasDerivAt_id' r).div_const m).arsinh.congr_deriv ?_
  have e : en m r = m * √(1 + (r / m) ^ 2) := by
    rw [en, show m ^ 2 + r ^ 2 = m ^ 2 * (1 + (r / m) ^ 2) by field_simp, sqrt_mul (sq_nonneg m), sqrt_sq hm.le]
  have h3 : √(1 + (r / m) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [e, smul_eq_mul]; field_simp

theorem core_rest_int (hm : 0 < m) (P P' : ℝ) : IntervalIntegrable (core m 0) volume P P' :=
  ((core_cont hm).comp (continuous_const.prodMk continuous_id)).intervalIntegrable P P'

/-- **The sea's share in closed form.** -/
theorem restShift_closed (hm : 0 < m) (P : ℝ) : restShift m P = 2 / (3 * π) * (arsinh (P / m) - quick m P) + quick m P ^ 3 / (9 * π) := by
  have hd : ∀ r ∈ uIcc 0 P, HasDerivAt (fun r => (arsinh (r / m) - quick m r) / 6 + quick m r ^ 3 / 36) (core m 0 r) r := fun r _ => by
    have he := (en_pos hm r).ne'
    have hs := en_sq hm r
    refine ((((arsinh_deriv hm r).fun_sub (quick_deriv hm r)).div_const 6).fun_add (((quick_deriv hm r).fun_pow 3).div_const 36)).congr_deriv ?_
    have hm2 : m ^ 2 = en m r ^ 2 - r ^ 2 := by linarith
    rw [core, quick, hm2]
    push_cast
    field_simp
    ring
  rw [restShift, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (core_rest_int hm 0 P)]
  have := pi_pos.ne'
  simp only [quick, zero_div, arsinh_zero]
  field_simp
  ring

theorem restShift_zero (m : ℝ) : restShift m 0 = 0 := by rw [restShift, intervalIntegral.integral_same, mul_zero]

theorem core_rest_pos (hm : 0 < m) {r : ℝ} (hr : 0 < r) : 0 < core m 0 r := by
  have he := en_pos hm r
  have h1 : r ^ 2 / (3 * en m r ^ 2) < 1 := by rw [div_lt_one (by positivity), en_sq hm]; nlinarith [sq_nonneg r, sq_pos_of_pos hm]
  have h2 : 0 < 1 - r ^ 2 / (3 * en m r ^ 2) := by linarith
  unfold core; positivity

/-- **It grows with the cut.** -/
theorem restShift_mono (hm : 0 < m) : StrictMonoOn (restShift m) (Ici 0) := fun P hP P' _ h => by
  have hP : 0 ≤ P := hP
  have h1 := intervalIntegral.integral_add_adjacent_intervals (core_rest_int hm 0 P) (core_rest_int hm P P')
  have h2 : 0 < ∫ r in P..P', core m 0 r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (core_rest_int hm P P') (fun r hr => core_rest_pos hm (hP.trans_lt hr.1)) h
  rw [restShift, restShift, ← h1]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem restShift_cont (hm : 0 < m) : Continuous (restShift m) :=
  continuous_const.mul (intervalIntegral.continuous_primitive (fun P P' => core_rest_int hm P P') 0)

/-! ## What does follow -/

/-- **The bound.** If the field without the sea has no negative energy, `1/α` at rest is at least the sea's share, and `α` at most one over it. -/
theorem sea_bound (hm : 0 < m) (h : Stands m b a) {P : ℝ} (hP : 0 < P) (hb : 0 ≤ b P) : restShift m P ≤ a ∧ 1 / a ≤ 1 / restShift m P := by
  have h1 := rest_is_bare_and_sea hm h hP.le
  have h2 : 0 < restShift m P := by rw [← restShift_zero m]; exact restShift_mono hm (mem_Ici.2 le_rfl) (mem_Ici.2 hP.le) hP
  have h3 : restShift m P ≤ a := by linarith
  exact ⟨h3, one_div_le_one_div_of_le h2 h3⟩

/-- **A cut is needed**: whatever the value at rest, past some cut the field without the sea has negative energy. -/
theorem cut_needed (hm : 0 < m) (h : Stands m b a) : ∃ P₀, 0 ≤ P₀ ∧ ∀ P, P₀ ≤ P → b P < 0 := by
  obtain ⟨P₁, hP⟩ := eventually_atTop.1 ((rest_infinite hm).eventually_gt_atTop a)
  refine ⟨max P₁ 0, le_max_right _ _, fun P h1 => ?_⟩
  have h2 := hP P ((le_max_left _ _).trans h1)
  have h3 := rest_is_bare_and_sea hm h ((le_max_right P₁ 0).trans h1)
  linarith

/-- **One number for another**: if all of light's strength came from the sea, each value at rest would belong to one cut, and only one. -/
theorem one_cut (hm : 0 < m) {a : ℝ} (ha : 0 < a) : ∃! P, 0 < P ∧ restShift m P = a := by
  obtain ⟨P₁, hP⟩ := eventually_atTop.1 ((rest_infinite hm).eventually_gt_atTop a)
  have h1 : a < restShift m (max P₁ 0) := hP _ (le_max_left _ _)
  obtain ⟨P, hPm, hPa⟩ := intermediate_value_Icc (le_max_right P₁ 0) (restShift_cont hm).continuousOn (show a ∈ Icc (restShift m 0) (restShift m (max P₁ 0)) from ⟨by rw [restShift_zero]; exact ha.le, h1.le⟩)
  have hP0 : 0 < P := lt_of_le_of_ne hPm.1 fun h0 => by rw [← h0, restShift_zero] at hPa; exact ha.ne hPa
  exact ⟨P, ⟨hP0, hPa⟩, fun P' h' => (restShift_mono hm).injOn (mem_Ici.2 h'.1.le) (mem_Ici.2 hP0.le) (h'.2.trans hPa.symm)⟩

end RH.SpinSlip

end
