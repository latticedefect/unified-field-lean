import Vendor.Whole.Dec31.LatticeWork.Clock
import Vendor.Whole.Dec26.LongWaveFricke.LongWaveFricke

/-!
# The clock's step is Penrose's boost of the sky

Tom, 2026-12-31: "this should connect to penrose", "Prove it".

**Penrose** (1959): an observer who starts to move sees every star `w` go to another point of the sky by a Möbius map; a boost along an axis is a zoom, `w ↦ e^z w` (`RH.PenroseSky.boost_sky`).

**What the tree had**, used by name. Over the time `t` the long waves of the linear Gowdy lattice make the matrix `longBench t` (`RH.LongWaveFricke.bench_tendsto`), at one touch the vacuum's boost (`longBench_touch`, `RH.TreeStitch.HoleJoins.longBench_touch_eq_boostMat`);
that matrix followed by Penrose's crossover is Fricke's (`longBench_mul_crossM`). The light cones narrow by `e^{−t}` in the time `t` (`cone_step`; `cone_zoom` in `HoleLimit.lean`), and `one_clock` (join 673). `vacuum_sky`: `q + 1` is `√q` times a boost's trace.

* **`step_is_boost`**: for every `t` the matrix `longBench t` is Penrose's boost with the rapidity `−t`. `waves_tend_to_boost`: so the long waves of the linear lattice tend to it. `step_add`: two steps are one.
* **`sky_follows_cone`**: over any time the sky shrinks by the factor by which gravity's light cones narrow.
* `interval_zoom`: in the conformal time `e^{−τ}` the crystal's step divides time and space by one number, and the interval of two events by its square: `light_kept`, what light joins stays joined.
* **`penrose_clock`**: for every `N ≥ 1`, over the time `log N`: the sky goes to `w/N` and the light of each star gains the factor `N`; the cones narrow by `N`; `√N` times the trace of the boost is `N + 1`, the vacuum's Hecke value at a prime; and the step followed by
  Penrose's crossover is Fricke's matrix over `√N`, `w ↦ −1/(N w)` on the sky.

**What it teaches.** The step of the clock is a change of observer. Going toward the singularity for the time `log N` is, for the long waves, what setting off at the rapidity `log N` is for the eye: the sky closes by `N`, as the light cone does. Turning round at the end, by Penrose's
crossover, is Fricke's involution of level `N`.

**Triviality check.** `step_is_boost` compares two diagonal matrices, and the rest are exponentials of `log N`. The content is in the theorems used: that the lattice's long waves make this matrix, and Penrose's that it is a zoom of the sky.

**What it is not.** The whole lattice: it is the limit of long waves of the linear one. That one aeon follows another: the crossover is put in after the step, the lattice does not make it. The sky here is that of flat space on which the matrix acts; no observer of the Gowdy metric and
no light travel in it is computed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.PenroseSky (boost sky move light boost_sky boost_trace sky_moebius)
open RH.LongWaveFricke (longBench bench_tendsto)
open RH.HalfTurns (crossM frickeM)
open RH.GravityLaw.RootIILimit.Free (Mode)
open RH.GravityLaw.RootIILimit.Heat (modeBench)

/-! ## 1. The step -/

/-- The long-wave step of the lattice over the time `t`, as a matrix that acts on the sky. -/
def step (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (longBench t).map (fun x : ℝ => (x : ℂ))

/-- **The step of the clock is Penrose's boost**, with the rapidity `−t`. -/
theorem step_is_boost (t : ℝ) : step t = boost (-(t : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, longBench, boost, neg_div]

/-- Two steps are one: the times add. -/
theorem step_add (s t : ℝ) : step (s + t) = step s * step t := by
  simp only [step_is_boost, boost]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- **The long waves of the linear Gowdy lattice tend to Penrose's boost**, over any time, uniformly in the mode. -/
theorem waves_tend_to_boost {t : ℝ} (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ ω, 0 < ω → ω < r → ∀ a b p q : ℝ → ℝ, Mode ω a b p q → ∀ i j, ‖((modeBench ω a b p q t i j : ℝ) : ℂ) - boost (-(t : ℂ)) i j‖ < δ := by
  obtain ⟨r, hr, h⟩ := bench_tendsto ht hδ
  refine ⟨r, hr, fun ω h0 h1 a b p q H i j => ?_⟩
  rw [← step_is_boost]
  change ‖((modeBench ω a b p q t i j : ℝ) : ℂ) - ((longBench t i j : ℝ) : ℂ)‖ < δ
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact h ω h0 h1 a b p q H i j

/-! ## 2. The sky and the cone -/

theorem sky_step (t : ℝ) (w : ℂ) : sky (step t) w = ((Real.exp (-t) : ℝ) : ℂ) * w := by
  rw [step_is_boost, boost_sky]; push_cast; rfl

/-- In the time `t` every light cone of the Gowdy metric narrows by `e^{−t}`. -/
theorem cone_time (t τ σ : ℝ) : GowdyField.cone (τ + t) (σ + t) = Real.exp (-t) * GowdyField.cone τ σ := by
  have h := cone_step (Real.exp_pos t) τ σ
  rw [Real.log_exp] at h
  rw [h, Real.exp_neg, div_eq_inv_mul]

/-- **Penrose's sky follows gravity's light cone**: over any time, the step multiplies every star by the factor by which the cones narrow. -/
theorem sky_follows_cone (t : ℝ) {τ σ : ℝ} (h : τ ≠ σ) (w : ℂ) :
    sky (step t) w = ((GowdyField.cone (τ + t) (σ + t) / GowdyField.cone τ σ : ℝ) : ℂ) * w := by
  rw [sky_step, cone_time, mul_div_cancel_right₀ _ (cone_ne_zero h)]

/-- The light of a star under the step: it moves on the sky, and gains the factor `e^t`. -/
theorem light_step (t : ℝ) (w : ℂ) : move (step t) (light w) = ((Real.exp t : ℝ) : ℂ) • light (((Real.exp (-t) : ℝ) : ℂ) * w) := by
  have e0 : boost (-(t : ℂ)) 1 0 = 0 := rfl
  have e1 : boost (-(t : ℂ)) 1 1 = ((Real.exp (t / 2) : ℝ) : ℂ) := by
    change Complex.exp (-(-(t : ℂ) / 2)) = _
    push_cast; congr 1; ring
  have h := sky_moebius (step t) (w := w) (by
    rw [step_is_boost, e0, e1, zero_mul, zero_add]; exact_mod_cast (Real.exp_pos _).ne')
  rw [sky_step, step_is_boost, e0, e1, zero_mul, zero_add, Complex.normSq_ofReal, ← Real.exp_add, add_halves, ← step_is_boost] at h
  exact h

/-! ## 3. The conformal time -/

/-- The interval of two events in the time `e^{−τ}`, in which the Gowdy metric is a multiple of `−dt² + dθ²` (`RH.GravityLaw.GowdyArea.pullback_gowdy`). -/
def interval (r s : Coord 2) : ℝ := (r 1 - s 1) ^ 2 - (Real.exp (-r 0) - Real.exp (-s 0)) ^ 2

/-- **The crystal's step is a change of scale**: it divides the conformal time and the circle by one number, and every interval by its square. -/
theorem interval_zoom (c : ℝ) (r s : Coord 2) : interval (HoleLattice.zoom c r) (HoleLattice.zoom c s) = Real.exp (-c) ^ 2 * interval r s := by
  simp only [interval, HoleLattice.zoom_zero, HoleLattice.zoom_one, neg_add, Real.exp_add]
  ring

/-- So two events that light joins are joined by light after the step, and only those. -/
theorem light_kept (c : ℝ) (r s : Coord 2) : interval (HoleLattice.zoom c r) (HoleLattice.zoom c s) = 0 ↔ interval r s = 0 := by
  rw [interval_zoom, mul_eq_zero, or_iff_right (pow_ne_zero 2 (Real.exp_pos _).ne')]

/-! ## 4. At a whole number -/

/-- **Penrose's sky keeps the clock.** For every whole number `N ≥ 1`, over the time `log N`:
* every star `w` goes to `w/N`, and its light gains the factor `N`;
* every light cone of gravity narrows by `N`;
* `√N` times the trace of the step is `N + 1`, the Hecke value of the vacuum where `N` is prime;
* the step followed by Penrose's crossover is Fricke's matrix of level `N` over `√N`, which on the sky is `w ↦ −1/(N w)`. -/
theorem penrose_clock {N : ℕ} (hN : 0 < N) :
    (∀ w : ℂ, sky (step (Real.log N)) w = w / N) ∧
    (∀ w : ℂ, move (step (Real.log N)) (light w) = (N : ℂ) • light (w / N)) ∧
    (∀ τ σ, GowdyField.cone (τ + Real.log N) (σ + Real.log N) = GowdyField.cone τ σ / N) ∧
    ((√(N : ℝ) : ℝ) : ℂ) * (step (Real.log N)).trace = N + 1 ∧
    ((√(N : ℝ) : ℝ) : ℂ) • (step (Real.log N) * crossM) = frickeM (N : ℂ) ∧
    (∀ w : ℂ, w ≠ 0 → sky (step (Real.log N) * crossM) w = -1 / (N * w)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((Real.exp (-Real.log N) : ℝ) : ℂ) = (N : ℂ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]; push_cast; rfl
  have es : Real.exp (Real.log N / 2) = √(N : ℝ) := by rw [Real.exp_half, Real.exp_log hN0]
  have sq0 : (√(N : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
  have ss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  have m00 : step (Real.log N) 0 0 = (((√(N : ℝ))⁻¹ : ℝ) : ℂ) := by
    change ((Real.exp (-(Real.log N / 2)) : ℝ) : ℂ) = _
    rw [Real.exp_neg, es]
  have m11 : step (Real.log N) 1 1 = ((√(N : ℝ) : ℝ) : ℂ) := by
    change ((Real.exp (Real.log N / 2) : ℝ) : ℂ) = _
    rw [es]
  have m01 : step (Real.log N) 0 1 = 0 := by change ((0 : ℝ) : ℂ) = 0; simp
  have m10 : step (Real.log N) 1 0 = 0 := by change ((0 : ℝ) : ℂ) = 0; simp
  have sc : ((√(N : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sq0
  have ssc : ((√(N : ℝ) : ℝ) : ℂ) * ((√(N : ℝ) : ℝ) : ℂ) = N := by rw [← Complex.ofReal_mul, ss]; simp
  refine ⟨fun w => ?_, fun w => ?_, cone_step hN0, ?_, ?_, fun w hw => ?_⟩
  · rw [sky_step, e1, div_eq_inv_mul]
  · rw [light_step, e1, Real.exp_log hN0, div_eq_inv_mul]; simp
  · rw [Matrix.trace_fin_two, m00, m11, mul_add, ssc, Complex.ofReal_inv, mul_inv_cancel₀ sc, add_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, m00, m01, m10, m11, crossM, frickeM, sc, ssc]
  · have h1 : (step (Real.log N) * crossM) = !![0, -((√(N : ℝ) : ℝ) : ℂ)⁻¹; ((√(N : ℝ) : ℝ) : ℂ), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, m00, m01, m10, m11, crossM]
    rw [h1, sky]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
    rw [← ssc]; field_simp

end RH.LatticeWork

#print axioms RH.LatticeWork.step_is_boost
#print axioms RH.LatticeWork.step_add
#print axioms RH.LatticeWork.waves_tend_to_boost
#print axioms RH.LatticeWork.sky_follows_cone
#print axioms RH.LatticeWork.light_step
#print axioms RH.LatticeWork.interval_zoom
#print axioms RH.LatticeWork.light_kept
#print axioms RH.LatticeWork.penrose_clock
