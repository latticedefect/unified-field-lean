import Vendor.Whole.Dec29.SpinSlip.SeaLimit
import Vendor.Whole.Dec29.SpinSlip.Running

/-!
# `α` runs because Dirac's sea sinks in a field: the one-loop running, proved

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics; the value of `α` at rest is put in.

Tom, 2026-12-29: "prove the one-loop running so it's not put in"; "electronc accelrated give off light, UV/IR divergence is".

**What the tree had**, used here by name: the running after a kick `η`, `invAlpha a η = a − (2/π) loop(η/2)`, where `loop`, the vacuum polarisation of Uehling and Serber, was put in; its closed form (`loop_eq`); the frame where a kick only turns the electron
round, so that light brings it momentum `2m sinh(η/2)` and no energy (`half_frame`), and a static field is all that is needed; Dirac's matrices (`RH.DiracTwistor.gam`); `chance`, `never_dark`, `given_pos`.

**What goes in now.** A static field `v e^{iqx}` and its conjugate has the energy `q²|v|²/e²` for each volume, `1/e² = (1/α)/4π`. Dirac's sea of full states answers it: `SeaMixing.lean` has how far a full and an empty state are pushed apart, `SeaSum.lean`
the sum over all the pairs with rest energy up to `2√(m² + P²)`: the sea sinks by `seaSum |v|²`. The action of a static field is its own energy less the sea's, so the two add, and their sum is that of a field with the strength that is seen: `seen b m P q`, `b` the `1/α` with no sea.

* `seen_eq`: `1/α` seen at `q` is `b + 4π seaSum/q²`. **`seen_rest`**: at rest, `q → 0`, it is `b + restShift m P`.
* `cut_running`: the difference between rest and `q = 2m sinh φ` in closed form, for every cut.
* **`rest_infinite`**: with the cut taken away `restShift` is infinite: the ultraviolet divergence.
* **`any_bare`**: and it is the same for every kick: between two kicks the difference has a limit, and it is the running.
* **`running_proved`**: hold the value at rest at `a`; then, with the cut taken away, `1/α` seen after the kick `η` is `invAlpha a η`. The loop is no longer put in. The mass has dropped out.
* **`running_whole`**: the same from the energy of the whole sea in a box, the sum of all its negative energies, with nothing between them.
* **`two_ends`**: the infrared and the ultraviolet side by side. At low frequencies the mean number of photons given off is infinite and the chance of light is `1`; at high ones the strength's shift is infinite and the running is finite.

**What it teaches.** The sea's answer screens the charge, and it screens less at a short wavelength, so there the charge is seen stronger. In each divergence an infinite amount is spread over all kicks alike, and what can be measured is what is left when it
is taken off.

**Triviality check.** The result is in every book on quantum electrodynamics. What is proved is the whole way from Dirac's matrices: the trace, the three-dimensional integral with a sharp cut in the pairs' rest energy, its reduction by a boost, the closed form and the limit. That the energy of the
whole sea is the sum over the pairs is proved too (`SeaEnergy.lean`, `SeaBox.lean`, `SeaLimit.lean`). **Put in**: that every state of negative energy is full, and no other (Dirac's vacuum); that the strength seen is read from the field's own energy less the sea's; the order of the
limits, the field to nothing in a box, the box to all of space, then the cut away; the value at rest.

What is not here: the field's own quantum nature beyond one loop; the muon's, the tau's and the quarks' seas; a value for `α`, which this cannot give: the infinite part is exactly where a value at rest would have to come from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

/-! ## One integral -/

/-- What is summed over the size of the momentum. -/
def core (m q r : ℝ) : ℝ := r ^ 2 * ((1 - r ^ 2 / (3 * en m r ^ 2)) / (en m r * (q ^ 2 + 4 * en m r ^ 2)))

theorem core_cont {m : ℝ} (hm : 0 < m) : Continuous fun x : ℝ × ℝ => core m x.1 x.2 := by
  have he := en_cont m
  have h0 : ∀ r, en m r ≠ 0 := fun r => (en_pos hm r).ne'
  unfold core
  refine (continuous_snd.pow 2).mul (Continuous.div (continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)) (by fun_prop) fun x => ?_)
  · have := h0 x.2; positivity
  · have := en_pos hm x.2; positivity

/-- The shift of `1/α` at rest, for the cut `P`. -/
def restShift (m P : ℝ) : ℝ := 4 / π * ∫ r in (0 : ℝ)..P, core m 0 r

/-- `1/α` as the field with the wave vector `q` sees it: `4π/q²` times the field's own energy, `q² (b/4π)`, and what the sea sinks by, for each `|v|²`. -/
def seen (b m P q : ℝ) : ℝ := 4 * π / q ^ 2 * (q ^ 2 * (b / (4 * π)) + seaSum m P q)

theorem seen_eq {m : ℝ} (hm : 0 < m) {P q : ℝ} (hP : 0 ≤ P) (hq : q ≠ 0) (b : ℝ) : seen b m P q = b + 4 / π * ∫ r in (0 : ℝ)..P, core m q r := by
  have := pi_pos.ne'
  rw [seen, seaSum_radial hm hP]
  change 4 * π / q ^ 2 * (q ^ 2 * (b / (4 * π)) + q ^ 2 / π ^ 2 * ∫ r in (0 : ℝ)..P, core m q r) = _
  field_simp

/-- **At rest**: `1/α` seen by a field with a very long wavelength. -/
theorem seen_rest {m : ℝ} (hm : 0 < m) {P : ℝ} (hP : 0 ≤ P) (b : ℝ) : Tendsto (seen b m P) (𝓝[≠] 0) (𝓝 (b + restShift m P)) := by
  have hc : Continuous fun q : ℝ => ∫ r in (0 : ℝ)..P, core m q r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (core_cont hm) 0 P
  have h := (((hc.tendsto 0).const_mul (4 / π)).const_add b).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [seen_eq hm hP hq]

/-! ## The closed form -/

/-- The integral in the speed `β` that an electron of the pair has in the pair's rest frame. -/
def swing (κ β : ℝ) : ℝ := β ^ 3 / 3 - (3 - κ ^ 2) * β + (3 - κ ^ 2) * κ * ((log (κ + β) - log (κ - β)) / 2)

theorem swing_deriv {κ β : ℝ} (h1 : 0 < κ + β) (h2 : 0 < κ - β) : HasDerivAt (swing κ) (β ^ 2 * (3 - β ^ 2) / (κ ^ 2 - β ^ 2)) β := by
  have d1 := ((hasDerivAt_id' β).const_add κ).log h1.ne'
  have d2 := ((hasDerivAt_id' β).const_sub κ).log h2.ne'
  have h := (((hasDerivAt_pow 3 β).div_const 3).sub ((hasDerivAt_id' β).const_mul (3 - κ ^ 2))).add (((d1.sub d2).div_const 2).const_mul ((3 - κ ^ 2) * κ))
  refine h.congr_deriv ?_
  have h3 := h1.ne'
  have h4 := h2.ne'
  have h5 : κ ^ 2 - β ^ 2 ≠ 0 := by rw [show κ ^ 2 - β ^ 2 = (κ + β) * (κ - β) by ring]; exact mul_ne_zero h3 h4
  push_cast
  rw [eq_div_iff h5]
  field_simp
  ring

theorem swing_zero (κ : ℝ) : swing κ 0 = 0 := by simp [swing]

/-- The speed at the momentum `r`. -/
def quick (m r : ℝ) : ℝ := r / en m r

theorem quick_mem {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ quick m r ∧ quick m r < 1 := by
  have he := en_pos hm r
  refine ⟨div_nonneg hr he.le, (div_lt_one he).2 (lt_sqrt_of_sq_lt (by nlinarith))⟩

theorem en_deriv {m : ℝ} (hm : 0 < m) (r : ℝ) : HasDerivAt (en m) (r / en m r) r := by
  have hp : HasDerivAt (fun r : ℝ => m ^ 2 + r ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).const_add (m ^ 2)
  refine (hp.sqrt (by positivity)).congr_deriv ?_
  have := (en_pos hm r).ne'
  rw [← en]; field_simp

theorem quick_deriv {m : ℝ} (hm : 0 < m) (r : ℝ) : HasDerivAt (quick m) (m ^ 2 / en m r ^ 3) r := by
  have he := (en_pos hm r).ne'
  refine ((hasDerivAt_id' r).div (en_deriv hm r) he).congr_deriv ?_
  field_simp
  linear_combination en_sq hm r

theorem coth_gt {φ : ℝ} (hφ : 0 < φ) : 1 < coth φ := by
  rw [coth, one_lt_div (sinh_pos_iff.2 hφ)]; exact sinh_lt_cosh φ

/-- **Between rest and the kick `2φ`, in closed form, for every cut.** -/
theorem cut_running {m : ℝ} (hm : 0 < m) {φ : ℝ} (hφ : 0 < φ) {P : ℝ} (hP : 0 ≤ P) :
    (∫ r in (0 : ℝ)..P, core m 0 r) - ∫ r in (0 : ℝ)..P, core m (2 * m * sinh φ) r = swing (coth φ) (quick m P) / 12 := by
  have hs := sinh_pos_iff.2 hφ
  have hκ := coth_gt hφ
  have hi : ∀ q, IntervalIntegrable (core m q) volume 0 P := fun q => ((core_cont hm).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 P
  rw [← intervalIntegral.integral_sub (hi _) (hi _)]
  have hd : ∀ r ∈ uIcc 0 P, HasDerivAt (fun r => swing (coth φ) (quick m r) / 12) (core m 0 r - core m (2 * m * sinh φ) r) r := fun r hr => by
    rw [uIcc_of_le hP] at hr
    obtain ⟨h0, h1⟩ := quick_mem hm hr.1
    refine (((swing_deriv (by linarith) (by linarith)).comp r (quick_deriv hm r)).div_const 12).congr_deriv ?_
    have he := en_pos hm r
    have he2 := en_sq hm r
    have hc := cosh_sq φ
    have e1 : coth φ ^ 2 - quick m r ^ 2 = (en m r ^ 2 + sinh φ ^ 2 * m ^ 2) / (sinh φ ^ 2 * en m r ^ 2) := by
      rw [coth, quick, div_pow, div_pow, div_sub_div _ _ (by positivity) (by positivity)]
      congr 1
      rw [hc]; linear_combination sinh φ ^ 2 * he2
    have h3 : en m r ^ 2 + sinh φ ^ 2 * m ^ 2 ≠ 0 := by positivity
    have h4 : (2 * m * sinh φ) ^ 2 + 4 * en m r ^ 2 = 4 * (en m r ^ 2 + sinh φ ^ 2 * m ^ 2) := by ring
    rw [e1, core, core, h4, quick]
    have h5 := he.ne'
    have h6 := hs.ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hi _).sub (hi _))]
  simp [quick, swing_zero]

theorem quick_top {m : ℝ} (hm : 0 < m) : Tendsto (quick m) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => √((m / r) ^ 2 + 1)) atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := m)).div_atTop tendsto_id).pow 2).add_const (1 : ℝ)
    rw [zero_pow two_ne_zero, zero_add] at h
    simpa using h.sqrt
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have e : en m r = r * √((m / r) ^ 2 + 1) := by
    rw [en, show m ^ 2 + r ^ 2 = r ^ 2 * ((m / r) ^ 2 + 1) by field_simp, sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
  have h3 : √((m / r) ^ 2 + 1) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [quick, e]; field_simp

/-- **At the end of the integral stands the tree's loop.** -/
theorem swing_loop {φ : ℝ} (hφ : 0 < φ) : swing (coth φ) 1 = 6 * loop φ := by
  have hs := sinh_pos_iff.2 hφ
  have e1 : coth φ + 1 = exp φ / sinh φ := by rw [coth, ← cosh_add_sinh]; field_simp
  have e2 : coth φ - 1 = exp (-φ) / sinh φ := by rw [coth, ← cosh_sub_sinh]; field_simp
  rw [swing, e1, e2, log_div (exp_pos _).ne' hs.ne', log_div (exp_pos _).ne' hs.ne', log_exp, log_exp, loop_eq hφ]
  ring

theorem cut_limit {m : ℝ} (hm : 0 < m) {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun P => 4 / π * (∫ r in (0 : ℝ)..P, core m 0 r) - 4 / π * ∫ r in (0 : ℝ)..P, core m (2 * m * sinh φ) r) atTop (𝓝 (2 / π * loop φ)) := by
  have hκ := coth_gt hφ
  have h1 := ((swing_deriv (κ := coth φ) (β := 1) (by linarith) (by linarith)).continuousAt.tendsto.comp (quick_top hm)).const_mul (4 / π / 12)
  rw [swing_loop hφ, show 4 / π / 12 * (6 * loop φ) = 2 / π * loop φ by ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with P hP
  rw [← mul_sub, cut_running hm hφ hP]
  simp only [Function.comp]; ring

/-! ## The infinite part -/

/-- **The ultraviolet divergence**: with the cut taken away the shift at rest is infinite. -/
theorem rest_infinite {m : ℝ} (hm : 0 < m) : Tendsto (restShift m) atTop atTop := by
  have hd : ∀ r : ℝ, HasDerivAt (fun r => (arsinh (r / m) - quick m r) / 6) (r ^ 2 / en m r ^ 3 / 6) r := fun r => by
    have he := en_pos hm r
    have h1 : HasDerivAt (fun r : ℝ => arsinh (r / m)) (1 / en m r) r := by
      refine ((hasDerivAt_id' r).div_const m).arsinh.congr_deriv ?_
      have e : en m r = m * √(1 + (r / m) ^ 2) := by
        rw [en, show m ^ 2 + r ^ 2 = m ^ 2 * (1 + (r / m) ^ 2) by field_simp, sqrt_mul (sq_nonneg m), sqrt_sq hm.le]
      have h3 : √(1 + (r / m) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      rw [e, smul_eq_mul]; field_simp
    refine ((h1.sub (quick_deriv hm r)).div_const 6).congr_deriv ?_
    have h2 := he.ne'
    field_simp
    linear_combination en_sq hm r
  have hc : Continuous fun r => r ^ 2 / en m r ^ 3 / 6 := by
    have := en_cont m
    exact ((continuous_pow 2).div (by fun_prop) fun r => (pow_pos (en_pos hm r) 3).ne').div_const 6
  have hlow : ∀ P, 0 ≤ P → 4 / π * ((arsinh (P / m) - 1) / 6) ≤ restShift m P := fun P hP => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ∫ r in (0 : ℝ)..P, r ^ 2 / en m r ^ 3 / 6 = (arsinh (P / m) - quick m P) / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable 0 P)]; simp [quick]
    have h2 : ∫ r in (0 : ℝ)..P, r ^ 2 / en m r ^ 3 / 6 ≤ ∫ r in (0 : ℝ)..P, core m 0 r := by
      refine intervalIntegral.integral_mono_on hP (hc.intervalIntegrable 0 P) (((core_cont hm).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 P) fun r _ => ?_
      have he := en_pos hm r
      have h3 : r ^ 2 ≤ en m r ^ 2 := by rw [en_sq hm]; nlinarith
      rw [core, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (2 : ℝ) / 3 ≤ 1 - r ^ 2 / (3 * en m r ^ 2) := by
        have : r ^ 2 / (3 * en m r ^ 2) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h5 : 0 ≤ r ^ 2 * en m r ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 h5]
    rw [h1] at h2
    have := (quick_mem hm hP).2
    linarith
  have h3 : Tendsto (fun P => 4 / π * ((arsinh (P / m) - 1) / 6)) atTop atTop := by
    have h4 : Tendsto (fun P : ℝ => arsinh (P / m)) atTop atTop := by
      have h5 : Tendsto arsinh atTop atTop := Filter.tendsto_atTop_atTop.2 fun b => ⟨sinh b, fun x hx => by rw [← arsinh_sinh b]; exact arsinh_le_arsinh.2 hx⟩
      exact h5.comp (tendsto_id.atTop_div_const hm)
    exact ((h4.atTop_add tendsto_const_nhds (C := -1)).atTop_div_const (by norm_num : (0 : ℝ) < 6)).const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono hlow) h3

/-! ## The running -/

/-- **The one-loop running of `α`, from Dirac's sea.** Choose the strength without the sea so that the one seen at rest is `a`; then, with the cut taken away, the one seen after the kick `η` is the tree's `invAlpha a η`. -/
theorem running_proved {m : ℝ} (hm : 0 < m) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    (∀ P, 0 ≤ P → Tendsto (seen (a - restShift m P) m P) (𝓝[≠] 0) (𝓝 a)) ∧
      Tendsto (fun P => seen (a - restShift m P) m P (2 * m * sinh (η / 2))) atTop (𝓝 (invAlpha a η)) := by
  have hφ : 0 < η / 2 := by linarith
  constructor
  · intro P hP
    have h := seen_rest hm hP (a - restShift m P)
    rwa [sub_add_cancel] at h
  · have h := (cut_limit hm hφ).const_sub a
    rw [← invAlpha] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with P hP
    have hq : 2 * m * sinh (η / 2) ≠ 0 := by have := sinh_pos_iff.2 hφ; positivity
    rw [seen_eq hm hP hq, restShift]; ring

/-- **The running of `α` from the energy of the whole of Dirac's sea.** For each cut `P` and each box `n` the energy of all the full states, for each volume and each `t²`, goes down by `drop P n` as the field goes to nothing; as the box grows that goes to some `answer P`;
and with the strength without the sea chosen so that the one at rest is `a`, the strength seen at the momentum `2m sinh(η/2)` that the kick brings goes to `invAlpha a η` as the cut is taken away. -/
theorem running_whole {m : ℝ} (hm : 0 < m) (a : ℝ) {η : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ = 1) (hq : 0 < 2 * m * sinh (η / 2)) :
    ∃ (drop : ℝ → ℕ → ℝ) (answer : ℝ → ℝ),
      (∀ P n, Tendsto (fun t : ℝ => (seaEnergy (seaH_herm m (boxK hq m P n) (2 * m * sinh (η / 2)) w 0) - seaEnergy (seaH_herm m (boxK hq m P n) (2 * m * sinh (η / 2)) w t)) / t ^ 2 / boxVol (2 * m * sinh (η / 2)) n) (𝓝[≠] 0) (𝓝 (drop P n))) ∧
      (∀ P, Tendsto (drop P) atTop (𝓝 (answer P))) ∧
      Tendsto (fun P => 4 * π / (2 * m * sinh (η / 2)) ^ 2 * ((2 * m * sinh (η / 2)) ^ 2 * ((a - restShift m P) / (4 * π)) + answer P)) atTop (𝓝 (invAlpha a η)) := by
  choose drop h1 h2 using fun P => whole_sea hm hq P hw
  exact ⟨drop, fun P => seaSum m P (2 * m * sinh (η / 2)), h1, h2, (running_proved hm a hη).2⟩

/-- **The infinite part is the same for every kick**: whatever the strength without the sea, between two kicks the difference has a limit, and it is the running. -/
theorem any_bare {m : ℝ} (hm : 0 < m) (a b : ℝ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    Tendsto (fun P => seen b m P (2 * m * sinh (η / 2)) - seen b m P (2 * m * sinh (η' / 2))) atTop (𝓝 (invAlpha a η - invAlpha a η')) := by
  have h := ((running_proved hm a hη).2).sub (running_proved hm a hη').2
  refine h.congr fun P => ?_
  have e : ∀ q b', q ≠ 0 → seen b' m P q = b' + 4 * π / q ^ 2 * seaSum m P q := fun q b' hq => by
    have := pi_pos.ne'
    rw [seen]; field_simp
  have h1 : 2 * m * sinh (η / 2) ≠ 0 := by have := sinh_pos_iff.2 (show 0 < η / 2 by linarith); positivity
  have h2 : 2 * m * sinh (η' / 2) ≠ 0 := by have := sinh_pos_iff.2 (show 0 < η' / 2 by linarith); positivity
  rw [e _ _ h1, e _ _ h2, e _ _ h1, e _ _ h2]; ring

/-- **The two divergences side by side.** Infrared: the mean number of photons goes to infinity and the chance of light to 1. Ultraviolet: the shift of `1/α` at rest goes to infinity and what is seen after a kick to the running. -/
theorem two_ends {m α η : ℝ} (hm : 0 < m) (hα : 0 < α) (hη : 0 < η) (a : ℝ) :
    (Tendsto (fun L => given α η * L) atTop atTop ∧ Tendsto (chance α η) atTop (𝓝 1)) ∧
      (Tendsto (restShift m) atTop atTop ∧ Tendsto (fun P => seen (a - restShift m P) m P (2 * m * sinh (η / 2))) atTop (𝓝 (invAlpha a η))) :=
  ⟨⟨tendsto_id.const_mul_atTop (given_pos hα hη), never_dark hα hη⟩, rest_infinite hm, (running_proved hm a hη).2⟩

end RH.SpinSlip

end
