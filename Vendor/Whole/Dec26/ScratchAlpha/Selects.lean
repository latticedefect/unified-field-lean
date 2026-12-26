import Vendor.Whole.Dec26.JitterbugPhase.ThreeCopies

/-!
# What can select a coupling, and what cannot

Tom, 2026-12-26: "firgure out what forces and selects them".

**What cannot.** Let a total be fixed, `E`, and let the coupling `b` be what answers to it: the one that makes `F(b) − E b` least, `F` the free energy (`Answers`).
* **`smooth_selects_nothing`**: where `F` is smooth, a coupling answers to one total only. Another total gives another coupling, so nothing is singled out.
* **`light_smooth`**, **`torus_selects_nothing`**: light's torus is smooth, so it selects no coupling. That is why every one of the tree's equations took every `α`.

**What can.**
* **`meeting_selects`**: where two phases meet, with the slopes `l < r`, one and the same coupling answers to every total between `l` and `r`. Ice water is at `0°` however much of it is ice.
* **`three_fates`**: a running that is also pulled back, `u' = −c + f u` for `u = 1/α`: below `c/f` it breaks at a finite scale, above it `α` dies away, and `1/α = c/f` is the only value that does neither.
* **`balance`**, `balance_alpha`: charge and flux change places on light's torus at one area only, `A = π`, which ties `α` to a number of plaquettes, `α = 1/(2N)`. It selects the product, not `α`.

**What it teaches.** A value is forced by a corner or by a point of rest, never by a smooth law. Light in two dimensions has neither. In four dimensions light's lattice has two phases, one where light is free and one where charges are confined (proved on paper: Guth 1980; Fröhlich and Spencer
1982), so there is a place for a corner, and it is at the lattice's own scale. So the number to be explained is not `137`. At the lattice's scale, if that is Planck's, the measured couplings run to `1/α_Y = 55.5` and `1/α₂ = 49.5`, together `105`
(one loop, the known particles, run outside Lean). The other `32` are the running down to rest, and depend on the masses of all charged particles: with a heavier muon it would not be `137`. A count that gives `137` at rest cannot be what selects it.

**What is known.** Bennett and Nielsen (arXiv:hep-ph/9607278; with Froggatt hep-ph/9707234) take the first way: a lattice at Planck's scale, three copies of the gauge group, all phases meeting. They find `1/α = 137 ± 9` with no `α` put in. It has choices in it: the factor for three copies of
light is `6` to `8` and not `3`, on a hexagonal lattice of phases, and they say the cubic one does not agree with experiment and that a factor of about `6` was known to be needed. Eichhorn and Versteegen (arXiv:1709.07252) take the second, with gravity as the pull, and get an upper bound
about a third above the measured coupling. Neither is a proof.

**Triviality check.** `smooth_selects_nothing` is Fermat's rule, `meeting_selects` two tangent lines, `three_fates` a linear equation solved. What they give is the test that any proposal must pass: show the corner or the point of rest. `meeting_selects` needs a corner, `l < r`: whether light's lattice in four
dimensions has one with Wilson's weight alone is disputed, and with a second order meeting `smooth_selects_nothing` holds there too.

What is not here: the four-dimensional lattice; why a total should be fixed; the value of `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology RH.YangMillsTheta

/-! ## A fixed total and its coupling -/

/-- **A smooth law selects nothing**: where the free energy is smooth, a coupling answers to one total only. Another total, another coupling. -/
theorem smooth_selects_nothing {F : ℝ → ℝ} {b d E E' : ℝ} (hd : HasDerivAt F d b) (h : Answers F E b) (h' : Answers F E' b) : E = E' := by
  have key : ∀ e, Answers F e b → e = d := fun e he => by
    have hm : IsLocalMin (fun c => F c - e * c) b := Eventually.of_forall he
    have h1 := hm.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' b).const_mul e))
    linarith
  rw [key E h, key E' h']

/-- Light's torus has no such meeting: it is smooth in the area, so in the coupling. -/
theorem light_smooth {A : ℝ} (hA : 0 < A) : DifferentiableAt ℝ (light 0) A := by
  have him : 0 < (Complex.I * A / π : ℂ).im := by
    rw [show (Complex.I * A / π : ℂ) = ((A / π : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    positivity
  have h1 := (differentiableAt_jacobiTheta him).restrictScalars ℝ
  have h2 : DifferentiableAt ℝ (fun B : ℝ => (Complex.I * B / π : ℂ)) A := by fun_prop
  have h3 := Complex.reCLM.differentiableAt.comp A (h1.comp A h2)
  refine h3.congr_of_eventuallyEq ((lt_mem_nhds hA).mono fun B hB => ?_)
  show light 0 B = (jacobiTheta (Complex.I * B / π)).re
  have e : jacobiTheta (Complex.I * B / π) = ((light 0 B : ℝ) : ℂ) := by
    rw [jacobiTheta, light, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [mul_zero, cos_zero, one_mul, Complex.ofReal_exp]
    congr 1
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    push_cast; field_simp; rw [Complex.I_sq]; ring
  rw [e, Complex.ofReal_re]

/-- **So light's torus selects no coupling**: a coupling answers to one total only. -/
theorem torus_selects_nothing {A E E' : ℝ} (hA : 0 < A) (h : Answers (fun a => log (light 0 a)) E A) (h' : Answers (fun a => log (light 0 a)) E' A) : E = E' := by
  have hp : 0 < light 0 A := by
    rw [light_eq hA]
    have := (hasSum_heatTrace hA).nonneg fun k => (exp_pos _).le
    linarith
  exact smooth_selects_nothing ((light_smooth hA).log hp.ne').hasDerivAt h h'

/-! ## A running that is pulled back -/

/-- `1/α` against the scale `η`, when the electron's loop pulls it down at the rate `c` and something else pulls it up in proportion, `f`: the solution of `u' = −c + f u` from `u₀`. -/
def pulled (c f u₀ η : ℝ) : ℝ := c / f + (u₀ - c / f) * exp (f * η)

theorem pulled_law {c f : ℝ} (hf : f ≠ 0) (u₀ η : ℝ) : HasDerivAt (pulled c f u₀) (-c + f * pulled c f u₀ η) η ∧ pulled c f u₀ 0 = u₀ := by
  constructor
  · have h : HasDerivAt (fun η : ℝ => f * η) f η := by simpa using (hasDerivAt_id' η).const_mul f
    refine ((h.exp.const_mul (u₀ - c / f)).const_add (c / f)).congr_deriv ?_
    rw [pulled]; field_simp; ring
  · simp [pulled]

/-- **Three fates, one value**: below `c/f` the running breaks at a finite scale, above it `α` dies away, and only `1/α = c/f` neither breaks nor dies. -/
theorem three_fates {c f : ℝ} (hc : 0 < c) (hf : 0 < f) (u₀ : ℝ) :
    (0 < u₀ → u₀ < c / f → ∃ η > 0, pulled c f u₀ η = 0) ∧ (u₀ = c / f → ∀ η, pulled c f u₀ η = u₀) ∧ (c / f < u₀ → Tendsto (pulled c f u₀) atTop atTop) := by
  have hcf : 0 < c / f := div_pos hc hf
  refine ⟨fun h0 h => ?_, fun h η => by rw [pulled, h, sub_self, zero_mul, add_zero], fun h => ?_⟩
  · have hd : 0 < c / f - u₀ := by linarith
    have hq : 1 < (c / f) / (c / f - u₀) := by rw [one_lt_div hd]; linarith
    refine ⟨log ((c / f) / (c / f - u₀)) / f, div_pos (log_pos hq) hf, ?_⟩
    rw [pulled, mul_div_cancel₀ _ hf.ne', exp_log (by linarith)]
    have h2 := hd.ne'
    generalize c / f = q at *
    field_simp
    ring
  · have h1 : Tendsto (fun η : ℝ => exp (f * η)) atTop atTop := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hf)
    exact tendsto_atTop_add_const_left _ _ (h1.const_mul_atTop (by linarith))

/-! ## Charge against flux -/

/-- **Light's torus is balanced at one area only**: exchanging charge and flux takes the area `A` to `π²/A`, and `A = π` is the only one it keeps. -/
theorem balance {A : ℝ} (hA : 0 < A) : light 0 A = √(π / A) * light 0 (π ^ 2 / A) ∧ (π ^ 2 / A = A ↔ A = π) := by
  constructor
  · rw [light_flux 0 hA]
    congr 1
    rw [light]
    refine tsum_congr fun m => ?_
    rw [mul_zero, cos_zero, one_mul, zero_div, add_zero]; congr 1; ring
  · rw [div_eq_iff hA.ne', ← sq, eq_comm, sq_eq_sq₀ hA.le pi_pos.le]

/-- **So the balance ties `α` to a number of plaquettes**: with the area `2πα N`, it is balanced exactly at `α = 1/(2N)`. -/
theorem balance_alpha {α N : ℝ} (hN : 0 < N) : 2 * π * α * N = π ↔ α = 1 / (2 * N) := by
  have := pi_pos.ne'
  constructor
  · intro h; field_simp; nlinarith [mul_left_cancel₀ this (show π * (2 * α * N) = π * 1 by linarith)]
  · rintro rfl; field_simp

end RH.RunningElectron
