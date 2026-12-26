import Mathlib

/-!
# Kick the electron and `α` runs

Tom, 2026-12-26: "we just di dthe electron right.. the different between that and the lattice should have it absorbding or emitting and electron, alpha also runs.. so accelerate that electron kinetically e.g. speed it starts to run".

* **`free_cannot`**: a free electron can neither absorb nor emit light. Something has to take up the difference: a charge, or the lattice.
* **`kick`**: what light sees is not the speed but the change of it: from the rapidity `a` to `b` along a line the momentum taken up is `Q = 2m sinh((b − a)/2)`. An electron that only moves fast has the same `α` as one at rest.
* `loop`: while it carries that momentum, light turns for a moment into an electron and its opposite and back. This is what makes `α` run.
* **`loop_eq`**: with `φ` half the change of rapidity, the loop is `½[(φ coth φ − 1)(1 − coth²φ/3) + 1/9]`. The electron's mass is gone: only the change of rapidity is left.
* `invAlpha a η = a − (2/π) loop(η/2)`: `1/α` for a change of rapidity `η`, `a` its value at rest. **`at_rest`**, **`runs`**: it is `a` with no kick, and falls with every harder one.
* **`rate`**: for a hard kick it falls by `1/(3π)` for each unit of rapidity, a straight line, whatever `a` is. **`ends`**: and it reaches zero.

**What it teaches.** The value at rest is an input, but the running is not: its rate, `1/(3π)`, belongs to the electron and does not know `α`. In rapidity it is a straight line. And the end is part of it: the same line that starts at `137` runs to zero.

**Against the measured running** (run outside Lean). At the mass of the `Z`, a kick of 24.2 units of rapidity, the electron's loop alone takes `1/α` from 137.04 to 134.65; the muon's and the tau's loops take it to 132.73. Measured is `128.940 ± 0.048` (LEP,
arXiv:hep-ex/0610037); the rest are quarks. At Planck's energy the electron alone gives 126.3. It reaches zero at about `10^277 GeV`, far beyond Planck's energy, so space and time end first.

**Triviality check.** `loop` is put in: it is the one-loop vacuum polarisation of quantum electrodynamics (Uehling and Serber, 1935), not derived here from the tree's Dirac operator. Proved are its closed form, its growth, its line and its end. `free_cannot` and `kick` are
the kinematics of flat space. In a lattice the first does not hold as it stands, since the lattice takes up momentum.

`Wobble.lean` gets the rate `1/(3π)` a second time, from the electron's partition function in a magnetic field, and has the electron's `g − 2`.

What is not here: the loop from the tree's own Dirac operator; two loops and more; the loop on the lattice, which would tie the running to the lattice's own scale; the value `a` at rest.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology intervalIntegral
open scoped InnerProductSpace

/-! ## The kick -/

/-- **A free electron can neither absorb nor emit light**: if it keeps its rest mass, the light has no momentum. -/
theorem free_cannot {E m ω : ℝ} {p k : EuclideanSpace ℝ (Fin 3)} (hE : 0 < E) (hm : m ≠ 0) (h : E ^ 2 - ‖p‖ ^ 2 = m ^ 2) (hω : ω = ‖k‖ ∨ ω = -‖k‖)
    (h' : (E + ω) ^ 2 - ‖p + k‖ ^ 2 = m ^ 2) : k = 0 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hp : ‖p‖ < E := by nlinarith [norm_nonneg p]
  have h1 : ‖p + k‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, k⟫_ℝ + ‖k‖ ^ 2 := norm_add_sq_real p k
  have h2 := abs_le.1 (abs_real_inner_le_norm p k)
  by_contra hk
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
  have h3 : ‖p‖ * ‖k‖ < E * ‖k‖ := mul_lt_mul_of_pos_right hp hk'
  rcases hω with rfl | rfl <;> nlinarith

/-- **What light sees is the change of speed only**: from the rapidity `a` to `b`, along a line, the momentum taken up is `Q = 2m sinh((b − a)/2)`. -/
theorem kick (m a b : ℝ) : (m * sinh b - m * sinh a) ^ 2 - (m * cosh b - m * cosh a) ^ 2 = (2 * m * sinh ((b - a) / 2)) ^ 2 := by
  have h1 : cosh (b - a) = 1 + 2 * sinh ((b - a) / 2) ^ 2 := by
    have := cosh_two_mul ((b - a) / 2)
    rw [mul_div_cancel₀ (b - a) two_ne_zero, cosh_sq] at this
    linarith
  rw [cosh_sub] at h1
  have ha := cosh_sq a
  have hb := cosh_sq b
  linear_combination m ^ 2 * (2 * h1 - ha - hb)

/-! ## The running -/

/-- The loop: light turns for a moment into an electron and its opposite, sharing its momentum as `x` and `1 − x`. `φ` is half the change of rapidity. -/
def loop (φ : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * (1 - x) * log (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)

/-- `coth φ`. -/
def coth (φ : ℝ) : ℝ := cosh φ / sinh φ

theorem inside {φ x : ℝ} : 1 + 4 * (x * (1 - x)) * sinh φ ^ 2 = (cosh φ + (2 * x - 1) * sinh φ) * (cosh φ - (2 * x - 1) * sinh φ) := by
  linear_combination -cosh_sq φ

theorem both_pos {φ x : ℝ} (hφ : 0 < φ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < cosh φ + (2 * x - 1) * sinh φ ∧ 0 < cosh φ - (2 * x - 1) * sinh φ := by
  have hs := sinh_pos_iff.2 hφ
  have hc := sinh_lt_cosh φ
  constructor <;> nlinarith [hx.1, hx.2]

theorem loop_cont (φ : ℝ) : ContinuousOn (fun x : ℝ => x * (1 - x) * log (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)) (Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => ?_)
  have : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  positivity

/-- What the loop is the derivative of. -/
def prim (φ x : ℝ) : ℝ :=
  ((2 * x - 1) - (2 * x - 1) ^ 3 / 3) / 8 * (log (cosh φ + (2 * x - 1) * sinh φ) + log (cosh φ - (2 * x - 1) * sinh φ)) +
    (1 / 4) * (-(2 * x - 1) + (2 * x - 1) ^ 3 / 9 + coth φ ^ 2 * (2 * x - 1) / 3 + (coth φ - coth φ ^ 3 / 3) * ((log (cosh φ + (2 * x - 1) * sinh φ) - log (cosh φ - (2 * x - 1) * sinh φ)) / 2))

theorem prim_deriv {φ x : ℝ} (hφ : 0 < φ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt (prim φ) (x * (1 - x) * log (1 + 4 * (x * (1 - x)) * sinh φ ^ 2)) x := by
  obtain ⟨h1, h2⟩ := both_pos hφ hx
  have hs := sinh_pos_iff.2 hφ
  have u : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by simpa using ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have lp : HasDerivAt (fun y : ℝ => log (cosh φ + (2 * y - 1) * sinh φ)) (2 * sinh φ / (cosh φ + (2 * x - 1) * sinh φ)) x := ((u.mul_const (sinh φ)).const_add (cosh φ)).log h1.ne'
  have lm : HasDerivAt (fun y : ℝ => log (cosh φ - (2 * y - 1) * sinh φ)) (-(2 * sinh φ) / (cosh φ - (2 * x - 1) * sinh φ)) x := ((u.mul_const (sinh φ)).const_sub (cosh φ)).log h2.ne'
  have c3 : HasDerivAt (fun y : ℝ => (2 * y - 1) ^ 3) (3 * (2 * x - 1) ^ 2 * 2) x := by simpa using u.fun_pow 3
  have d := (((u.fun_sub (c3.div_const 3)).div_const 8).fun_mul (lp.fun_add lm)).fun_add
    ((((u.fun_neg.fun_add (c3.div_const 9)).fun_add ((u.const_mul (coth φ ^ 2)).div_const 3)).fun_add (((lp.fun_sub lm).div_const 2).const_mul (coth φ - coth φ ^ 3 / 3))).const_mul (1 / 4))
  refine d.congr_deriv ?_
  rw [inside, log_mul h1.ne' h2.ne', coth]
  field_simp
  ring

/-- **The running in closed form**: with `φ` half the change of the electron's rapidity, the loop is `½[(φ coth φ − 1)(1 − coth²φ/3) + 1/9]`. -/
theorem loop_eq {φ : ℝ} (hφ : 0 < φ) : loop φ = ((φ * coth φ - 1) * (1 - coth φ ^ 2 / 3) + 1 / 9) / 2 := by
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [loop, integral_eq_sub_of_hasDerivAt (f := prim φ) (fun x hx => prim_deriv hφ (h01 ▸ hx)) ((h01 ▸ loop_cont φ).intervalIntegrable)]
  have e1 : cosh φ + (2 * 1 - 1) * sinh φ = exp φ := by rw [← cosh_add_sinh]; ring
  have e2 : cosh φ - (2 * 1 - 1) * sinh φ = exp (-φ) := by rw [← cosh_sub_sinh]; ring
  have e3 : cosh φ + (2 * 0 - 1) * sinh φ = exp (-φ) := by rw [← cosh_sub_sinh]; ring
  have e4 : cosh φ - (2 * 0 - 1) * sinh φ = exp φ := by rw [← cosh_add_sinh]; ring
  rw [prim, prim, e1, e2, e3, e4, log_exp, log_exp]
  ring

/-- With no kick there is no running. -/
theorem loop_zero : loop 0 = 0 := by simp [loop]

/-- **A harder kick runs further.** -/
theorem loop_strictMono : StrictMonoOn loop (Ici 0) := fun φ hφ ψ _ h => by
  have hφ : 0 ≤ φ := hφ
  have hs : sinh φ ^ 2 < sinh ψ ^ 2 := pow_lt_pow_left₀ (sinh_lt_sinh.2 h) (sinh_nonneg_iff.2 hφ) two_ne_zero
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one (loop_cont φ) (loop_cont ψ) (fun x hx => ?_) ⟨1 / 2, by constructor <;> norm_num, ?_⟩
  · have hp : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by nlinarith)) hp
  · have h1 : log (1 + 4 * (1 / 2 * (1 - 1 / 2)) * sinh φ ^ 2) < log (1 + 4 * (1 / 2 * (1 - 1 / 2)) * sinh ψ ^ 2) := log_lt_log (by positivity) (by linarith)
    show (1 / 2 : ℝ) * (1 - 1 / 2) * _ < 1 / 2 * (1 - 1 / 2) * _
    linarith

/-- **For a hard kick the running is a straight line in the rapidity**: `φ/3 − 5/18`. -/
theorem loop_linear : Tendsto (fun φ => loop φ - φ / 3) atTop (𝓝 (-(5 / 18))) := by
  have hs : Tendsto (fun φ : ℝ => (sinh φ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun x hx => self_le_sinh_iff.2 hx) tendsto_id)
  have he : Tendsto (fun φ : ℝ => exp (-φ)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have hy : Tendsto (fun φ : ℝ => φ ^ 1 * exp (-φ)) atTop (𝓝 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hd := he.mul hs
  have hz := hy.mul hs
  rw [mul_zero] at hd hz
  have h := (((((hz.const_mul 2).add (hz.mul hd)).neg.div_const 3).add ((((hd.const_mul 2).add (hd.pow 2)).div_const 3).sub_const (2 / 3))).add
    (hz.mul (((hd.const_mul 2).add (hd.pow 2)).div_const 3 |>.const_sub (2 / 3)))).add_const (1 / 9) |>.div_const 2
  refine (h.congr' ?_).trans (by norm_num)
  filter_upwards [eventually_gt_atTop 0] with φ hφ
  have hs0 := (sinh_pos_iff.2 hφ).ne'
  have hc : coth φ = 1 + exp (-φ) * (sinh φ)⁻¹ := by rw [coth, ← cosh_sub_sinh]; field_simp; ring
  rw [loop_eq hφ, hc]
  ring

/-! ## `α` -/

/-- `1/α` as seen by an electron whose rapidity is changed by `η`, `a` its value at rest: one loop of the electron. -/
def invAlpha (a η : ℝ) : ℝ := a - 2 / π * loop (η / 2)

theorem at_rest (a : ℝ) : invAlpha a 0 = a := by rw [invAlpha, zero_div, loop_zero, mul_zero, sub_zero]

/-- **`α` grows with the kick.** -/
theorem runs (a : ℝ) {η η' : ℝ} (h0 : 0 ≤ η) (h : η < η') : invAlpha a η' < invAlpha a η := by
  have h1 := loop_strictMono (show η / 2 ∈ Ici 0 from by show 0 ≤ η / 2; linarith) (show η' / 2 ∈ Ici 0 from by show 0 ≤ η' / 2; linarith) (by linarith)
  have h2 : 0 < 2 / π := by positivity
  unfold invAlpha
  nlinarith [mul_lt_mul_of_pos_left h1 h2]

/-- **The rate of the running is the electron's own**: for a hard kick `1/α` falls by `1/(3π)` for each unit of rapidity, whatever `α` is at rest. -/
theorem rate (a : ℝ) : Tendsto (fun η => invAlpha a η + η / (3 * π)) atTop (𝓝 (a + 5 / (9 * π))) := by
  have h2 : Tendsto (fun η : ℝ => η / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h := ((loop_linear.comp h2).const_mul (2 / π)).const_sub a
  have hp := pi_pos.ne'
  convert h using 1
  · funext η; simp only [Function.comp, invAlpha]; field_simp; ring
  · congr 1; field_simp; ring

/-- **And it has an end**: hard enough a kick takes `1/α` below any number, so to zero. -/
theorem ends (a : ℝ) : Tendsto (invAlpha a) atTop atBot := by
  have h1 : Tendsto (fun η : ℝ => -(η / (3 * π))) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
  have h := (rate a).add_atBot h1
  refine h.congr fun η => by ring

end RH.RunningElectron
