import Vendor.Whole.Jan01.OneLagrangian.Charge
import Vendor.Whole.Dec29.SpinSlip.PhotonCount

/-!
# One standing wave of light, pushed by a charge: the energy it takes is its mean number of photons

Tom, 2027-01-02: "what does this tell us about alpha and alpha is similar squred probability of electron emitting or capturing a photon"; "Write that join".

**In plain words.** `RH.SpinSlip` counts the photons that a kicked electron gives off, with the size of `α` put in, and with the mean number in each cell put in. `RH.OneLagrangian` has the `α` of the action, where it is the strength in Maxwell's equation. This folder joins them: the count is made from Maxwell's equation with that `α`. This file is one wave.

* `standing k ε a`: the wave `a(t) ε (cos k·x + sin k·x)`. On a box closed on itself these, one for each `k` that fits and each of two directions `ε` across it, are the real standing waves of light.
* **`mode_maxwell`**: such a wave, pushed by the part `J(t)` of a current along it, obeys Maxwell's equation with `4πα` exactly if its height obeys `a″ + |k|² a = 4πα J`.
* **`energy_taken`**: started at rest, it has at the time `T` the energy `ω |∫₀ᵀ j|²`, where `j` is `√(2πα/ω) J(t) e^{iωt}` (`drive`). That is the drive of the ladder of `RH.SpinSlip.photon_law`, whose mean number of photons is `|∫ j|²`. So the mean number is the energy over `ω`; `PhotonCount.lean` had this put in.

**Put in**: that the wave is quantised as an oscillator, so that `drive` is what moves its ladder; real time, by the signs `−, +, +, +` of `RH.ThesisCh12.Maxwell.e`, as in `coulomb`.

**Triviality check.** All of it is in the books. What is new here is only that the drive, which had any size one liked, is now fixed by Maxwell's equation and `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlphaEmission

open Real Filter Topology MeasureTheory RH.GravityLaw RH.OneLagrangian
open RH.ThesisCh12.Maxwell (e)

/-! ## 1. The wave and Maxwell's equation -/

/-- `k·x`, over the three directions of space. -/
def along (k : Fin 3 → ℝ) (x : Coord 4) : ℝ := ∑ j, k j * x j.succ

/-- The shape of a real standing wave. -/
def cas (s : ℝ) : ℝ := cos s + sin s

theorem cas_deriv (s : ℝ) : HasDerivAt cas (cos s - sin s) s := by
  refine ((hasDerivAt_cos s).add (hasDerivAt_sin s)).congr_deriv ?_; ring

theorem cas_deriv2 (s : ℝ) : HasDerivAt (fun s => cos s - sin s) (-cas s) s := by
  refine ((hasDerivAt_cos s).fun_sub (hasDerivAt_sin s)).congr_deriv ?_; rw [cas]; ring

/-- The direction `ε` of space, as a direction of space-time. -/
def lift (ε : Fin 3 → ℝ) : Coord 4 := Fin.cons 0 ε

/-- **A standing wave of light**, of height `a(t)`. -/
def standing (k ε : Fin 3 → ℝ) (a : ℝ → ℝ) (x : Coord 4) : Coord 4 := fun μ => lift ε μ * (a (x 0) * cas (along k x))

theorem part (k : Fin 3 → ℝ) {g h : ℝ → ℝ} {g' h' : ℝ} {x : Coord 4} (hg : HasDerivAt g g' (x 0)) (hh : HasDerivAt h h' (along k x)) (μ : Fin 4) :
    coordPartial μ (fun z : Coord 4 => g (z 0) * h (along k z)) x = (Fin.cons (g' * h (along k x)) (fun j => g (x 0) * h' * k j) : Coord 4) μ := by
  let K : Coord 4 →L[ℝ] ℝ := ∑ j : Fin 3, k j • ContinuousLinearMap.proj j.succ
  have hK : ∀ z, K z = along k z := fun z => by simp [K, along]
  have h1 : HasFDerivAt (fun z : Coord 4 => g (z 0)) (g' • (ContinuousLinearMap.proj 0 : Coord 4 →L[ℝ] ℝ)) x := hg.comp_hasFDerivAt x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have h2 : HasFDerivAt (fun z : Coord 4 => h (along k z)) (h' • K) x := by
    have hh' : HasDerivAt h h' (K x) := by rw [hK]; exact hh
    exact (hh'.comp_hasFDerivAt x K.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [Function.comp, hK])
  rw [coordPartial, (h1.fun_mul h2).fderiv]
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp [hK, along, Pi.single_apply, Fin.succ_ne_zero]; ring
  · simp [hK, along, Pi.single_apply, (Fin.succ_ne_zero _).symm]; ring

theorem part_mul (c : ℝ) {f : Coord 4 → ℝ} (μ : Fin 4) (x : Coord 4) : coordPartial μ (fun z => c * f z) x = c * coordPartial μ f x := by
  simp only [coordPartial]
  rw [show (fun z => c * f z) = c • f from rfl, fderiv_const_smul_field]; simp

section wave
variable {k ε : Fin 3 → ℝ} {a p f : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (p t) t) (hp : ∀ t, HasDerivAt p (f t) t)
include ha

/-- The slopes of the wave. -/
theorem slope (μ : Fin 4) (x : Coord 4) : coordPartial μ (fun z : Coord 4 => a (z 0) * cas (along k z)) x =
    (Fin.cons (p (x 0) * cas (along k x)) (fun j => a (x 0) * (cos (along k x) - sin (along k x)) * k j) : Coord 4) μ := part k (ha _) (cas_deriv _) μ

include hp

/-- The slopes of its slopes. -/
theorem slope2 (μ ν : Fin 4) (x : Coord 4) : coordPartial ν (fun z => coordPartial μ (fun z : Coord 4 => a (z 0) * cas (along k z)) z) x =
    (Fin.cons ((Fin.cons (f (x 0) * cas (along k x)) (fun j => p (x 0) * (cos (along k x) - sin (along k x)) * k j) : Coord 4) ν)
      (fun i => k i * (Fin.cons (p (x 0) * (cos (along k x) - sin (along k x))) (fun j => -(a (x 0) * cas (along k x) * k j)) : Coord 4) ν) : Coord 4) μ := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · have h : (fun z => coordPartial 0 (fun z : Coord 4 => a (z 0) * cas (along k z)) z) = fun z => p (z 0) * cas (along k z) := funext fun z => by rw [slope ha]; rfl
    rw [h, part k (hp _) (cas_deriv _)]; rfl
  · have h : (fun z => coordPartial i.succ (fun z : Coord 4 => a (z 0) * cas (along k z)) z) = fun z => k i * (a (z 0) * (fun s => cos s - sin s) (along k z)) := funext fun z => by rw [slope ha]; simp; ring
    rw [h, part_mul, part k (ha _) (cas_deriv2 _), Fin.cons_succ]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) ν
    · rfl
    · simp only [Fin.cons_succ]; ring

theorem smooth2 (μ : Fin 4) (x : Coord 4) : DifferentiableAt ℝ (fun z => coordPartial μ (fun z : Coord 4 => a (z 0) * cas (along k z)) z) x := by
  have hl : DifferentiableAt ℝ (along k) x := by unfold along; fun_prop
  have h0 : DifferentiableAt ℝ (fun z : Coord 4 => z 0) x := by fun_prop
  have hc : DifferentiableAt ℝ (fun z => cas (along k z)) x := (cas_deriv _).differentiableAt.comp x hl
  have hc2 : DifferentiableAt ℝ (fun z => cos (along k z) - sin (along k z)) x := (cas_deriv2 _).differentiableAt.comp x hl
  refine Fin.cases ?_ (fun i => ?_) μ
  · have h : (fun z => coordPartial 0 (fun z : Coord 4 => a (z 0) * cas (along k z)) z) = fun z => p (z 0) * cas (along k z) := funext fun z => by rw [slope ha]; rfl
    rw [h]; exact ((hp _).differentiableAt.comp x h0).mul hc
  · have h : (fun z => coordPartial i.succ (fun z : Coord 4 => a (z 0) * cas (along k z)) z) = fun z => a (z 0) * (cos (along k z) - sin (along k z)) * k i := funext fun z => by rw [slope ha]; rfl
    rw [h]; exact (((ha _).differentiableAt.comp x h0).mul hc2).mul_const _

/-- **What Maxwell's equation says of a standing wave** across `k`: `−(a″ + |k|² a)` times its shape. -/
theorem wave_maxwell (hk : ∑ j, k j * ε j = 0) (x : Coord 4) (μ : Fin 4) :
    ∑ ν, e ν * coordPartial ν (field (standing k ε a) ν μ) x = -(f (x 0) + (∑ j, k j ^ 2) * a (x 0)) * (lift ε μ * cas (along k x)) := by
  have F : ∀ ν, field (standing k ε a) ν μ = fun z => lift ε μ * coordPartial ν (fun z : Coord 4 => a (z 0) * cas (along k z)) z - lift ε ν * coordPartial μ (fun z : Coord 4 => a (z 0) * cas (along k z)) z := fun ν => by
    funext z; rw [field]; simp only [standing]; rw [part_mul, part_mul]
  have D : ∀ ν, coordPartial ν (field (standing k ε a) ν μ) x = lift ε μ * coordPartial ν (fun z => coordPartial ν (fun z : Coord 4 => a (z 0) * cas (along k z)) z) x -
      lift ε ν * coordPartial ν (fun z => coordPartial μ (fun z : Coord 4 => a (z 0) * cas (along k z)) z) x := fun ν => by
    rw [F, Calculus.coordPartial_sub ((smooth2 ha hp ν x).const_mul _) ((smooth2 ha hp μ x).const_mul _), part_mul, part_mul]
  simp only [D, slope2 ha hp]
  have e0 : e 0 = -1 := rfl
  have es : ∀ j : Fin 3, e j.succ = 1 := fun j => by fin_cases j <;> rfl
  rw [Fin.sum_univ_three] at hk
  rw [Fin.sum_univ_succ, Fin.sum_univ_three, Fin.sum_univ_three]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [lift, Fin.cons_zero, Fin.cons_succ, e0, es]; linear_combination -(p (x 0) * (cos (along k x) - sin (along k x))) * hk
  · simp only [lift, Fin.cons_zero, Fin.cons_succ, e0, es]; linear_combination (k i * a (x 0) * cas (along k x)) * hk

/-- **Maxwell's equation with `4πα` for a standing wave is the equation of one oscillator**: pushed by the part `J(t)` of a current along it, its height obeys `a″ + |k|² a = 4πα J`. -/
theorem mode_maxwell (hk : ∑ j, k j * ε j = 0) (hε : ε ≠ 0) (α : ℝ) (J : ℝ → ℝ) :
    (∀ x μ, ∑ ν, e ν * coordPartial ν (field (standing k ε a) ν μ) x = -(4 * π * α) * (J (x 0) * (lift ε μ * cas (along k x)))) ↔ ∀ t, f t + (∑ j, k j ^ 2) * a t = 4 * π * α * J t := by
  simp only [wave_maxwell ha hp hk]
  constructor
  · intro h t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hε
    have z : along k (Pi.single 0 t) = 0 := by simp [along, Fin.succ_ne_zero]
    have := h (Pi.single 0 t) i.succ
    rw [z] at this
    simp only [cas, cos_zero, sin_zero, add_zero, mul_one, lift, Fin.cons_succ, Pi.single_eq_same] at this
    have hi' : ε i ≠ 0 := hi
    exact mul_right_cancel₀ hi' (by linear_combination -this)
  · intro h x μ
    rw [h]; ring

end wave

/-! ## 2. The energy it takes -/

/-- **What moves the ladder of photons of a wave** of frequency `ω` pushed by `J`. -/
def drive (α ω : ℝ) (J : ℝ → ℝ) (t : ℝ) : ℂ := ((√(2 * π * α / ω) * J t : ℝ) : ℂ) * Complex.exp (Complex.I * (ω * t : ℝ))

theorem drive_cont (α ω : ℝ) {J : ℝ → ℝ} (hJ : Continuous J) : Continuous (drive α ω J) := by unfold drive; fun_prop

/-- The energy of a wave of height `a` and speed `p`, `1/(8πα)` of its two fields squared. -/
def has (α ω a p : ℝ) : ℝ := (p ^ 2 + ω ^ 2 * a ^ 2) / (8 * π * α)

/-- **The energy that a wave at rest has taken** at the time `T` is `ω` times `|∫₀ᵀ j|²`. -/
theorem energy_taken {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) {a p J : ℝ → ℝ} (hJ : Continuous J) (ha : ∀ t, HasDerivAt a (p t) t) (hp : ∀ t, HasDerivAt p (4 * π * α * J t - ω ^ 2 * a t) t)
    (a0 : a 0 = 0) (p0 : p 0 = 0) (T : ℝ) : has α ω (a T) (p T) = ω * ‖∫ s in (0 : ℝ)..T, drive α ω J s‖ ^ 2 := by
  have hπ := pi_pos
  have hs : 0 < √(2 * π * α / ω) := sqrt_pos.2 (by positivity)
  let w : ℝ → ℂ := fun t => Complex.exp (Complex.I * (ω * t : ℝ)) * ((p t : ℂ) - Complex.I * ω * a t)
  have hw : ∀ t, HasDerivAt w (((4 * π * α / √(2 * π * α / ω) : ℝ) : ℂ) * drive α ω J t) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (ω * t : ℝ))) (Complex.exp (Complex.I * (ω * t : ℝ)) * (Complex.I * ω)) t := by
      have := (((hasDerivAt_id' t).const_mul ω).ofReal_comp.const_mul Complex.I).cexp
      simpa using this
    have h2 := (hp t).ofReal_comp.fun_sub ((ha t).ofReal_comp.const_mul (Complex.I * ω))
    refine (h1.mul h2).congr_deriv ?_
    have hs' : ((√(2 * π * α / ω) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [drive]; push_cast at hs' ⊢; field_simp
    linear_combination (-(ω : ℂ) ^ 2 * a t) * Complex.I_sq
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hw t) ((continuous_const.mul (drive_cont α ω hJ)).intervalIntegrable _ _)
  have w0 : w 0 = 0 := by simp [w, a0, p0]
  rw [intervalIntegral.integral_const_mul, w0, sub_zero] at hi
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) hi
  have e1 : ‖w T‖ ^ 2 = p T ^ 2 + ω ^ 2 * a T ^ 2 := by
    have : ((p T : ℂ) - Complex.I * ω * a T) = ⟨p T, -(ω * a T)⟩ := by apply Complex.ext <;> simp
    simp only [w]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, this, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, e1, div_pow, sq_sqrt (by positivity : 0 ≤ 2 * π * α / ω)] at hn
  rw [has, ← hn]; field_simp; ring

/-- **So the photons of a pushed wave are counted by Poisson's law, with its energy over `ω` for the mean.** -/
theorem photons_of_wave {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) {a p J : ℝ → ℝ} (hJ : Continuous J) (ha : ∀ t, HasDerivAt a (p t) t) (hp : ∀ t, HasDerivAt p (4 * π * α * J t - ω ^ 2 * a t) t)
    (a0 : a 0 = 0) (p0 : p 0 = 0) {ψ : ℝ → ℕ → ℂ} (h : RH.SpinSlip.Driven (drive α ω J) ψ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ‖ψ T n‖ ^ 2 = exp (-(has α ω (a T) (p T) / ω)) * (has α ω (a T) (p T) / ω) ^ n / n.factorial := by
  rw [energy_taken hα hω hJ ha hp a0 p0, mul_div_cancel_left₀ _ hω.ne']; exact RH.SpinSlip.photon_law (drive_cont α ω hJ) h hT n

end RH.AlphaEmission

end

#print axioms RH.AlphaEmission.mode_maxwell
#print axioms RH.AlphaEmission.energy_taken
#print axioms RH.AlphaEmission.photons_of_wave
