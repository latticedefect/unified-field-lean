import Vendor.Whole.Dec25.RootIILimit.TouchHeat
import Vendor.Whole.Dec25.PenroseFocusing.Lens
import Vendor.Whole.Dec25.PenroseFocusing.Focusing

/-!
# The mode of the lattice is one of Penrose's benches: its flips measure its defect from a rotation, they bound the boost of its trace, and the vacuum's boost bounds them

Tom, 2026-12-25: "sure you're not stuck in your own thinking", "why don't we look at penrose and amplitude work into the work".

The mode of `SpeedFree.lean`, `u = a + ib`, `u'' = −W(t)² u`, `W = ω e^{−t}`, in its lowest state at the time `0`, and Bogoliubov's `α`, `β` of `HeatMode.lean`, `occ = |β|²`. **Linear lattice only: statements about the
solutions of this ordinary differential equation.** `modeBench` is the matrix of its real and imaginary part, heights times `√W` and slopes over `√W`: the matrix that carries a ray `(x, x')` of the equation from the time `0` to
the time `t`, each end measured by its own frequency. `W` always means `freq ω t`.

**Two uses of the word heat.** In `BoundGivesHeat.lean` the heat of a zero is `sinh²` of the real part of `(ρ − ½) log q`. In this namespace `heat` is the frequency times the number of flips. What is compared here is the number
of FLIPS, `occ`.

## The theorems

* **`det_modeBench`**, `benchSL`: the determinant is `1`, so the mode is an element of `SL(2, ℝ)`, where Penrose's `flight` and `lens` are. `modeBench_zero`: at the time `0` it is the identity.
* **`trace_modeBench`**: the trace is `2 Re α`. **`frob_modeBench`**: half the sum of the squares of the entries is `1 + 2 occ`. **`defect_modeBench`**: `(m₀₀ − m₁₁)² + (m₀₁ + m₁₀)² = 4 occ`, and
  **`occ_eq_zero_iff_rotation`**: there are no flips exactly when the bench is a rotation.
* **`boost_eq_occ_sub`**: `(tr/2)² − 1 = occ − (Im α)²`. **`boost_le_occ`**: so `(tr/2)² − 1 ≤ occ`, at every time; `boost_trace_le_occ`: in the notation of `TouchHeat.lean`, `boost (√Q · tr) Q ≤ occ` for every `Q > 0`.
* **`bench_chain`**, for `t ≥ 0` and `Q = e^t`: `boost (√Q · tr) Q ≤ occ ≤ boost (Q + 1) Q`, `|√Q · tr| ≤ Q + 1`, and `0 ≤ Q + 1 − √Q · tr`.
* `band_of_no_flips`: without flips `√Q · tr` is in the band `λ² ≤ 4Q`. **`flips_of_scale`**: outside the band the boost is positive and the mode has flipped at least that much.
* **`bench_evolves`**: for every real solution `x' = y`, `y' = −W² x`, the bench carries `(√ω x(0), y(0)/√ω)` to `(√W x(t), y(t)/√W)`. So the matrix is the evolution and not only a table of four numbers.
* `al_im_sq_le`, **`boost_trace_ge`**: for `ω ≤ 1` and `t ≥ 0`, `sinh²(t/2) − ω² (t sinh t + t² (1 + e^t (1 + t)²)) ≤ (tr/2)² − 1`. **`boost_trace_isLUB`**: over all frequencies the least upper bound of the boost of the trace
  is the boost of the vacuum's value, the same as for the flips (`occ_isLUB`). **`exists_scale`**: at every `t > 0` some mode is outside the band.
* **`mode_focuses`**: Penrose's focusing (`penrose_focusing`, no shear, `R = 2W²`): a real solution that starts converging, `x(0) y(0) < 0`, vanishes within the length `|x(0)/y(0)|`. `mode_focuses_from`: the same from any time.
* **`mode_step`**: at every time the ray of the equation and the ray sent through a length `h` of empty space and then a lens of power `W² h` have the same derivative at `h = 0`.

## How thin each is

The determinant, the trace, the sum of squares, the defect, `boost_le_occ`, `bench_evolves` and `mode_step` use nothing about the frequency but that it is positive; only the bound by `sinh²` and the long-wave estimates use
`W = ω e^{−t}`. `band_of_no_flips` and the direction 'no flips' of `occ_eq_zero_iff_rotation` have the hypothesis `occ = 0`, which holds at `t = 0`, where the bench is the identity, and as far as is known at no `t > 0` (the
checker's computation found none, and gave an argument by the curvature of the bench's path that is not in Lean): they are statements about the start. `defect_modeBench` is the form with content at every time.

`det_modeBench`, `modeBench_zero`, `trace_modeBench`, `frob_modeBench`, `defect_modeBench` and `occ_eq_zero_iff_rotation` are algebra on top of `wronskian` and the starting values. `boost_eq_occ_sub` is `|α|² = 1 + occ` written in real and
imaginary parts, and `boost_le_occ` is `|Re α| ≤ |α|`. The upper half of `bench_chain` is `occ_le_sinh`; its last two clauses follow from the first two. `√Q` cancels in `boost (√Q · tr) Q`: `Q` is a name for `e^t`, put there so that the
numbers can be read beside a Hecke value. `bench_evolves` is variation of constants. `mode_focuses` can also be seen from concavity (`x'' ≤ 0` where `x > 0`); it uses nothing about `W` but that it is real, so it holds for every real `ω`,
and is weak where `W` is large. `mode_step` is the equation itself, read as a flight and a lens. The estimate with content is `boost_trace_ge`: it is what makes the chain sharp at both ends, and it shows that the hypothesis of
`flips_of_scale` is met. At `t = 0` every bound is `0 ≤ 0 ≤ 0`.

**Modes are not always in the band.** By a computation (Runge–Kutta, not a proof): at `ω = 5`, `t = 1` the boost of the trace is `+0.0058` with `occ = 0.0063` and `sinh²(½) = 0.2715`; at `ω = 2`, `t = 1` it is `−0.84` with
`occ = 0.158`. That some mode leaves the band at every `t > 0` is the theorem `exists_scale`. A bench in the band may well have flips: the converse of `band_of_no_flips` is false (the second pair of numbers).

## The reading, which is not a theorem

The tree classifies a step of `SL(2)` by its trace in four places: Penrose's bench turns the light or scales it (`LensFrobenius.lean`: turns when `τ² < 4`, scales when `τ² > 4`; `conj_root`); Frobenius turns or scales a lens by a
Legendre symbol (`frob_root`); a Hecke value is in the band or has a boost (`Band`, `band_iff_boost`, and `band_iff_no_trapped` in `Focusing.lean`); a zero is on the line or has heat (`pairWithin_iff`). The mode of the lattice over
the time `t` is such a step. Its flips measure how far it is from a rotation, they bound the boost of its trace, and they are bounded by the boost of the vacuum's value. In `boost_heckePair` the boost of the modulus of `q^ρ + q^{1−ρ}`, for a complex `ρ`, is a `sinh²` less the
squared sine of a turn; here the boost of the trace is the flips less the square of `Im α`. The two formulas have the same shape; no map between a zero and a mode is given.

**The amplitude side is cited and not used.** `LadderGap.rotEnergy q θ = q + 1 − 2√q cos θ` is the energy of a step in the band below the vacuum's value, and its `n`-th moment against the Sato–Tate measure is the count of the faces of an
associahedron, a face of dimension `d` with the weight `(q − 1)^d` (`faces_weight_eq_moment`, `AssociahedronHecke.lean`); the last clause of `bench_chain` says that the same expression with `√Q · tr` for `2√q cos θ` is not negative. The residue of the wavefunction at total energy zero is the amplitude
(`residue_eq_amp`, `residue_tendsto`, `Wavefunction.lean`). No theorem here uses either, and no amplitude is computed from a mode.

**Not claimed**: that a mode is a Hecke wave, or that the trace of its bench is a Hecke value; that modes are in the band; anything about the table, the interacting lattice; that Raychaudhuri's equation of a space-time is behind
`mode_focuses` (the ray is a solution of the mode's equation, `t` is the Gowdy time and not a length along light); any progress on Ramanujan–Petersson. No input of Root I or Root II is discharged.

Used by name: `Mode`, `freq`, `wronskian`, `mode_velocity` (`SpeedFree.lean`); `al`, `occ`, `freq_pos` (`HeatMode.lean`); `exists_mode` (`HeatLattice.lean`); `pump_eq`, `al_sq` (which is `bogoliubov`), `occ_le_sinh`, `occ_ge_sinh`
(`HeatHecke.lean`); `boost`, `band_iff_boost`, `boost_vacuum`, `boost_vacuum_pos` (`TouchHeat.lean`); `Band` (`WaveDoors/Band.lean`); `flight`, `lens`, `flight_ray`, `lens_ray` (`PenroseFocusing/Lens.lean`); `penrose_focusing`
(`PenroseFocusing/Focusing.lean`). New: the statements above.
-/

set_option autoImplicit false

-- As in `TouchHeat.lean`: two global instances of an imported port that would change the `1` of `Matrix (Fin 2) (Fin 2) ℝ`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit.Heat

open Set Matrix RH.GravityLaw.RootIILimit.Free
open RH.PenroseFocusing (flight lens flight_ray lens_ray penrose_focusing)
open RH.WaveDoors (Band)
open scoped MatrixGroups

/-! ## 1. The mode as a bench -/

/-- **The bench of the mode**: the real and the imaginary part of `(u, u')` as columns, in the frame of the frequency `W = freq ω t` (heights times `√W`, slopes over `√W`), normalised by `√2`. -/
def modeBench (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![√2 * (√(freq ω t) * a t), -(√2 * (√(freq ω t) * b t)); √2 * (p t / √(freq ω t)), -(√2 * (q t / √(freq ω t)))]

theorem exists_root {ω : ℝ} (hω : 0 < ω) (t : ℝ) : ∃ r, 0 < r ∧ freq ω t = r ^ 2 :=
  ⟨√(freq ω t), Real.sqrt_pos.2 (freq_pos hω t), (Real.sq_sqrt (freq_pos hω t).le).symm⟩

theorem al_re (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : (al ω a b p q t).re = √(freq ω t / 2) * (a t - q t / freq ω t) := by
  simp [al, -mul_eq_mul_left_iff]
  ring

theorem al_im (ω : ℝ) (a b p q : ℝ → ℝ) (t : ℝ) : (al ω a b p q t).im = √(freq ω t / 2) * (b t + p t / freq ω t) := by
  simp [al, -mul_eq_mul_left_iff]
  ring

theorem sqrt_half_sq {r : ℝ} (hr : 0 < r) : √(r ^ 2 / 2) = √2 * r / 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination -(r ^ 2 / 4) * this

/-- **The boost of `√Q` times a trace is `(tr/2)² − 1`**, for every `Q > 0`. -/
theorem boost_sqrt_mul {Q : ℝ} (hQ : 0 < Q) (x : ℝ) : boost (√Q * x) Q = (x / 2) ^ 2 - 1 := by
  rw [boost, mul_pow, Real.sq_sqrt hQ.le]
  field_simp
  ring

section mode

variable {ω : ℝ} (hω : 0 < ω) {a b p q : ℝ → ℝ} (H : Mode ω a b p q)
include hω H

/-- **The bench has determinant `1`**: the conservation of `Im(ū u')`. -/
theorem det_modeBench (t : ℝ) : (modeBench ω a b p q t).det = 1 := by
  obtain ⟨r, hr, e⟩ := exists_root hω t
  have k := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have w := wronskian hω H t
  have c := mul_inv_cancel₀ hr.ne'
  rw [modeBench, Matrix.det_fin_two_of, e, Real.sqrt_sq hr.le, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(√2 ^ 2) * (a t * q t - b t * p t)) * c - √2 ^ 2 * w + 1 / 2 * k

/-- The bench of the mode as an element of `SL(2, ℝ)`, beside `flight` and `lens`. -/
def benchSL (t : ℝ) : SL(2, ℝ) := ⟨modeBench ω a b p q t, det_modeBench hω H t⟩

/-- At the start the bench is empty. -/
theorem modeBench_zero : modeBench ω a b p q 0 = 1 := by
  have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
  have ha : √2 * (√ω * a 0) = 1 := by
    rw [H.a0, Real.sqrt_mul (by norm_num)]
    have := (Real.sqrt_pos.2 hω).ne'
    field_simp
  have e : freq ω 0 = ω := by simp [freq]
  have d : ω / √ω = √ω := Real.div_sqrt
  rw [modeBench, e, H.b0, H.p0, H.q0, show -ω * a 0 / √ω = -(ω / √ω * a 0) by ring, d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha]

omit H in
/-- **The trace of the bench is twice the real part of `α`.** -/
theorem trace_modeBench (t : ℝ) : (modeBench ω a b p q t).trace = 2 * (al ω a b p q t).re := by
  obtain ⟨r, hr, e⟩ := exists_root hω t
  rw [modeBench, Matrix.trace_fin_two_of, al_re, e, Real.sqrt_sq hr.le, sqrt_half_sq hr]
  field_simp
  ring

/-- **Half the sum of the squares of the entries is `1 + 2 occ`.** -/
theorem frob_modeBench (t : ℝ) : (∑ i, ∑ j, modeBench ω a b p q t i j ^ 2) / 2 = 1 + 2 * occ ω a b p q t := by
  obtain ⟨r, hr, e⟩ := exists_root hω t
  have k := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [pump_eq hω H, modeBench, e, Real.sqrt_sq hr.le]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [neg_sq, neg_sq, mul_pow, mul_pow, mul_pow, mul_pow]
  field_simp
  linear_combination (r ^ 4 * a t ^ 2 + r ^ 4 * b t ^ 2 + p t ^ 2 + q t ^ 2) * k

/-- **The flips measure the defect from a rotation**: a matrix `(m₀₀, m₀₁; m₁₀, m₁₁)` of determinant `1` is a rotation when `m₀₀ = m₁₁` and `m₀₁ = −m₁₀`; the squares of the two defects add up to `4 occ`. -/
theorem defect_modeBench (t : ℝ) :
    (modeBench ω a b p q t 0 0 - modeBench ω a b p q t 1 1) ^ 2 + (modeBench ω a b p q t 0 1 + modeBench ω a b p q t 1 0) ^ 2 = 4 * occ ω a b p q t := by
  have h1 := frob_modeBench hω H t
  have h2 := det_modeBench hω H t
  rw [Matrix.det_fin_two] at h2
  simp only [Fin.sum_univ_two] at h1
  linear_combination 2 * h1 - 2 * h2

/-- **No flips exactly when the bench is a rotation.** -/
theorem occ_eq_zero_iff_rotation (t : ℝ) : occ ω a b p q t = 0 ↔ (modeBench ω a b p q t)ᵀ * modeBench ω a b p q t = 1 := by
  have h1 := frob_modeBench hω H t
  have h2 := det_modeBench hω H t
  have h3 := defect_modeBench hω H t
  rw [Matrix.det_fin_two] at h2
  simp only [Fin.sum_univ_two] at h1
  constructor
  · intro h
    rw [h] at h1 h3
    have d1 : modeBench ω a b p q t 0 0 = modeBench ω a b p q t 1 1 := by nlinarith [sq_nonneg (modeBench ω a b p q t 0 0 - modeBench ω a b p q t 1 1), sq_nonneg (modeBench ω a b p q t 0 1 + modeBench ω a b p q t 1 0)]
    have d2 : modeBench ω a b p q t 0 1 = -modeBench ω a b p q t 1 0 := by nlinarith [sq_nonneg (modeBench ω a b p q t 0 0 - modeBench ω a b p q t 1 1), sq_nonneg (modeBench ω a b p q t 0 1 + modeBench ω a b p q t 1 0)]
    rw [d1, d2] at h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, d1, d2] <;> linarith
  · intro h
    have e0 := congrFun (congrFun h 0) 0
    have e1 := congrFun (congrFun h 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
    linarith

/-! ## 2. The flips bound the boost of the trace -/

/-- **The boost of the trace is the flips less a turn**: `(tr/2)² − 1 = occ − (Im α)²`. Beside `boost_heckePair`: there `sinh²` of the real part less `sin²` of the turn. -/
theorem boost_eq_occ_sub (t : ℝ) : ((modeBench ω a b p q t).trace / 2) ^ 2 - 1 = occ ω a b p q t - (al ω a b p q t).im ^ 2 := by
  have h := al_sq hω H t
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  rw [trace_modeBench hω]
  linear_combination h

/-- **The boost of the trace is at most the number of flips**: `(tr/2)² − 1 ≤ occ`, at every time. -/
theorem boost_le_occ (t : ℝ) : ((modeBench ω a b p q t).trace / 2) ^ 2 - 1 ≤ occ ω a b p q t := by
  rw [boost_eq_occ_sub hω H]
  linarith [sq_nonneg (al ω a b p q t).im]

/-- The same with the `boost` of `TouchHeat.lean`, at every `Q > 0`. -/
theorem boost_trace_le_occ (t : ℝ) {Q : ℝ} (hQ : 0 < Q) : boost (√Q * (modeBench ω a b p q t).trace) Q ≤ occ ω a b p q t := by
  rw [boost_sqrt_mul hQ]
  exact boost_le_occ hω H t

/-- **The chain at `Q = e^t`**: the boost of the trace, the flips, the boost of the vacuum's value `Q + 1`; hence Hecke's trivial bound for `√Q · tr`, and its energy below `Q + 1` is not negative. -/
theorem bench_chain {t : ℝ} (ht : 0 ≤ t) :
    boost (√(Real.exp t) * (modeBench ω a b p q t).trace) (Real.exp t) ≤ occ ω a b p q t ∧
    occ ω a b p q t ≤ boost (Real.exp t + 1) (Real.exp t) ∧
    |√(Real.exp t) * (modeBench ω a b p q t).trace| ≤ Real.exp t + 1 ∧
    0 ≤ Real.exp t + 1 - √(Real.exp t) * (modeBench ω a b p q t).trace := by
  have hQ := Real.exp_pos t
  have h1 := boost_trace_le_occ hω H t hQ
  have h2 : occ ω a b p q t ≤ boost (Real.exp t + 1) (Real.exp t) := by
    rw [(boost_vacuum hQ).1, Real.log_exp]
    exact occ_le_sinh hω H ht
  have h3 : |√(Real.exp t) * (modeBench ω a b p q t).trace| ≤ Real.exp t + 1 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h := h1.trans h2
    rw [boost, boost, sub_le_sub_iff_right] at h
    exact (div_le_div_iff_of_pos_right (by positivity)).1 h
  exact ⟨h1, h2, h3, by linarith [le_abs_self (√(Real.exp t) * (modeBench ω a b p q t).trace)]⟩

/-- **A bench without flips is in the band.** -/
theorem band_of_no_flips {t : ℝ} (h : occ ω a b p q t = 0) {Q : ℝ} (hQ : 0 < Q) : Band (√Q * (modeBench ω a b p q t).trace) Q :=
  (band_iff_boost hQ).2 (h ▸ boost_trace_le_occ hω H t hQ)

/-- **A bench that scales has flipped at least by its boost.** -/
theorem flips_of_scale (t : ℝ) {Q : ℝ} (hQ : 0 < Q) (h : ¬ Band (√Q * (modeBench ω a b p q t).trace) Q) :
    0 < boost (√Q * (modeBench ω a b p q t).trace) Q ∧ boost (√Q * (modeBench ω a b p q t).trace) Q ≤ occ ω a b p q t :=
  ⟨not_le.1 fun k => h ((band_iff_boost hQ).2 k), boost_trace_le_occ hω H t hQ⟩

/-! ## 3. The bench is the evolution -/

/-- **The bench carries every real solution of the mode's equation** from its data at the time `0` to its data at the time `t`, each in the frame of its own frequency. -/
theorem bench_evolves {x y : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (y t) t) (hy : ∀ t, HasDerivAt y (-(freq ω t) ^ 2 * x t) t) (t : ℝ) :
    ![√(freq ω t) * x t, y t / √(freq ω t)] = modeBench ω a b p q t *ᵥ ![√ω * x 0, y 0 / √ω] := by
  have h1 : ∀ s, HasDerivAt (fun s => a s * y s - p s * x s) 0 s := fun s =>
    (((H.da s).mul (hy s)).sub ((H.dp s).mul (hx s))).congr_deriv (by ring)
  have h2 : ∀ s, HasDerivAt (fun s => b s * y s - q s * x s) 0 s := fun s =>
    (((H.db s).mul (hy s)).sub ((H.dq s).mul (hx s))).congr_deriv (by ring)
  have c1 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
  have c2 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) t 0
  beta_reduce at c1 c2
  rw [H.p0] at c1
  rw [H.b0, H.q0] at c2
  have w := wronskian hω H t
  obtain ⟨g, hg, eg⟩ : ∃ g, 0 < g ∧ ω = g ^ 2 := ⟨√ω, Real.sqrt_pos.2 hω, (Real.sq_sqrt hω.le).symm⟩
  have ha : √2 * (g * a 0) = 1 := by
    rw [H.a0, eg, Real.sqrt_mul (by norm_num), Real.sqrt_sq hg.le]
    field_simp
  have k := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha2 : 2 * (g * a 0) = √2 := by linear_combination √2 * ha - g * a 0 * k
  have hs : √ω = g := by rw [eg, Real.sqrt_sq hg.le]
  -- the two components in the fixed frame
  have X : x t = √2 * (a t * (g * x 0) - b t * (y 0 / g)) := by
    have : x t = 2 * (g * a 0) * (a t * (g * x 0) - b t * (y 0 / g)) := by
      have e : 2 * (g * a 0) * (a t * (g * x 0) - b t * (y 0 / g)) = 2 * (a t * (ω * a 0 * x 0) - b t * (a 0 * y 0)) := by
        rw [eg]; field_simp
      rw [e]
      linear_combination (2 * x t) * w - 2 * b t * c1 + 2 * a t * c2
    rw [this, ha2]
  have Y : y t = √2 * (p t * (g * x 0) - q t * (y 0 / g)) := by
    have : y t = 2 * (g * a 0) * (p t * (g * x 0) - q t * (y 0 / g)) := by
      have e : 2 * (g * a 0) * (p t * (g * x 0) - q t * (y 0 / g)) = 2 * (p t * (ω * a 0 * x 0) - q t * (a 0 * y 0)) := by
        rw [eg]; field_simp
      rw [e]
      linear_combination (2 * y t) * w - 2 * q t * c1 + 2 * p t * c2
    rw [this, ha2]
  rw [hs]
  ext i
  fin_cases i
  · simp only [modeBench, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta]
    rw [X]; ring
  · simp only [modeBench, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
    rw [Y]; ring

/-! ## 4. The long waves: the bounds are the best ones, and the band is left -/

/-- **For a long wave the turn is small**: for `ω ≤ 1`, `(Im α)² ≤ ω² t² (1 + e^t (1 + t)²)`. -/
theorem al_im_sq_le (h1 : ω ≤ 1) {t : ℝ} (ht : 0 ≤ t) : (al ω a b p q t).im ^ 2 ≤ ω ^ 2 * (t ^ 2 * (1 + Real.exp t * (1 + t) ^ 2)) := by
  obtain ⟨g, hg, eg⟩ : ∃ g, 0 < g ∧ ω = g ^ 2 := ⟨√ω, Real.sqrt_pos.2 hω, (Real.sq_sqrt hω.le).symm⟩
  have grow : ∀ {f f' : ℝ → ℝ} {C : ℝ}, (∀ s, HasDerivAt f (f' s) s) → (∀ s ∈ Icc 0 t, |f' s| ≤ C) → ∀ s ∈ Icc 0 t, |f s - f 0| ≤ C * s := by
    intro f f' C hf hC s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun u _ => (hf u).hasDerivWithinAt) (fun u hu => by
      rw [Real.norm_eq_abs]; exact hC u (Ico_subset_Icc_self hu)) s hs
    simpa using this
  have vp : ∀ s ∈ Icc 0 t, |p s| ≤ g := fun s hs => abs_le_of_sq_le_sq (by nlinarith [mode_velocity hω H hs.1, sq_nonneg (q s)]) hg.le
  have vq : ∀ s ∈ Icc 0 t, |q s| ≤ g := fun s hs => abs_le_of_sq_le_sq (by nlinarith [mode_velocity hω H hs.1, sq_nonneg (p s)]) hg.le
  have tt : t ∈ Icc 0 t := right_mem_Icc.2 ht
  have hb : |b t| ≤ g * t := by simpa [H.b0] using grow H.db vq t tt
  have a00 : 0 ≤ a 0 := by rw [H.a0]; positivity
  have a01 : ω * a 0 ≤ g := by
    have h : a 0 ^ 2 = 1 / (2 * ω) := by rw [H.a0, div_pow, Real.sq_sqrt (by positivity), one_pow]
    refine le_of_sq_le_sq ?_ hg.le
    rw [mul_pow, h, ← eg]
    field_simp
    linarith
  have ha : ∀ s ∈ Icc 0 t, ω * |a s| ≤ g * (1 + t) := fun s hs => by
    have k := grow H.da vp s hs
    have k2 : |a s| ≤ a 0 + g * s := by
      have := abs_add_le (a s - a 0) (a 0)
      rw [sub_add_cancel, abs_of_nonneg a00] at this
      linarith
    calc ω * |a s| ≤ ω * (a 0 + g * s) := by gcongr
      _ = ω * a 0 + ω * (g * s) := by ring
      _ ≤ g + 1 * (g * t) := by
        have h0 := hs.1
        have h2 := hs.2
        gcongr
      _ = g * (1 + t) := by ring
  have hp : |p t| ≤ ω * (g * (1 + t)) * t := by
    have := grow H.dp (C := ω * (g * (1 + t))) (fun s hs => by
      have f0 := freq_pos hω s
      have f1 : freq ω s ≤ ω := by
        have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
        rw [freq]; nlinarith
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc freq ω s ^ 2 * |a s| ≤ ω ^ 2 * |a s| := by gcongr
        _ = ω * (ω * |a s|) := by ring
        _ ≤ ω * (g * (1 + t)) := mul_le_mul_of_nonneg_left (ha s hs) hω.le) t tt
    simpa [H.p0] using this
  have hb2 : b t ^ 2 ≤ ω * t ^ 2 := by
    rw [← sq_abs]
    calc |b t| ^ 2 ≤ (g * t) ^ 2 := by gcongr
      _ = ω * t ^ 2 := by rw [eg]; ring
  have hp2 : p t ^ 2 ≤ ω ^ 3 * ((1 + t) ^ 2 * t ^ 2) := by
    rw [← sq_abs]
    calc |p t| ^ 2 ≤ (ω * (g * (1 + t)) * t) ^ 2 := by gcongr
      _ = ω ^ 3 * ((1 + t) ^ 2 * t ^ 2) := by
        have : g ^ 2 = ω := eg.symm
        linear_combination ω ^ 2 * (1 + t) ^ 2 * t ^ 2 * this
  have hW := freq_pos hω t
  have f1 : freq ω t ≤ ω := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [freq]; nlinarith
  rw [al_im, mul_pow, Real.sq_sqrt (by positivity)]
  calc freq ω t / 2 * (b t + p t / freq ω t) ^ 2 ≤ freq ω t * b t ^ 2 + p t ^ 2 / freq ω t := by
        have e : freq ω t * b t ^ 2 + p t ^ 2 / freq ω t - freq ω t / 2 * (b t + p t / freq ω t) ^ 2 = freq ω t / 2 * (b t - p t / freq ω t) ^ 2 := by
          field_simp; ring
        have : 0 ≤ freq ω t / 2 * (b t - p t / freq ω t) ^ 2 := by positivity
        linarith
    _ ≤ ω * (ω * t ^ 2) + ω ^ 3 * ((1 + t) ^ 2 * t ^ 2) / freq ω t := by gcongr
    _ = ω ^ 2 * (t ^ 2 * (1 + Real.exp t * (1 + t) ^ 2)) := by
        rw [freq, Real.exp_neg]; field_simp

/-- **The long-wave side for the trace**: for `ω ≤ 1` its boost is `sinh²(t/2)` up to `ω²` times a function of the time. -/
theorem boost_trace_ge (h1 : ω ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh (t / 2) ^ 2 - ω ^ 2 * (t * Real.sinh t + t ^ 2 * (1 + Real.exp t * (1 + t) ^ 2)) ≤ ((modeBench ω a b p q t).trace / 2) ^ 2 - 1 := by
  rw [boost_eq_occ_sub hω H]
  linarith [al_im_sq_le hω H h1 ht, occ_ge_sinh hω H ht]

end mode

/-- **The chain is sharp at both ends**: over all frequencies the least upper bound of the boost of the trace is the boost of the vacuum's value, as it is for the flips (`occ_isLUB`). -/
theorem boost_trace_isLUB {t : ℝ} (ht : 0 ≤ t) :
    IsLUB {B | ∃ ω a b p q, 0 < ω ∧ Mode ω a b p q ∧ boost (√(Real.exp t) * (modeBench ω a b p q t).trace) (Real.exp t) = B} (boost (Real.exp t + 1) (Real.exp t)) := by
  constructor
  · rintro B ⟨ω, a, b, p, q, hω, H, rfl⟩
    exact (bench_chain hω H ht).1.trans (bench_chain hω H ht).2.1
  · intro B hB
    rw [(boost_vacuum (Real.exp_pos t)).1, Real.log_exp]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c := t * Real.sinh t + t ^ 2 * (1 + Real.exp t * (1 + t) ^ 2) with hc
    have c0 : 0 ≤ c := by
      have := mul_nonneg ht (Real.sinh_nonneg_iff.2 ht)
      positivity
    have hm : 0 < min 1 (ε / (c + 1)) := lt_min one_pos (by positivity)
    have hω : 0 < √(min 1 (ε / (c + 1))) := Real.sqrt_pos.2 hm
    obtain ⟨a, b, p, q, H⟩ := exists_mode hω
    have h1 := boost_trace_ge hω H (Real.sqrt_le_one.2 (min_le_left _ _)) ht
    have h2 := hB ⟨_, a, b, p, q, hω, H, rfl⟩
    rw [boost_sqrt_mul (Real.exp_pos t)] at h2
    rw [Real.sq_sqrt hm.le, ← hc] at h1
    have h3 : min 1 (ε / (c + 1)) * c ≤ ε := by
      calc min 1 (ε / (c + 1)) * c ≤ ε / (c + 1) * c := by gcongr; exact min_le_right _ _
        _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- **Modes are not always in the band**: at every time `t > 0` some mode's bench scales. So the hypothesis of `flips_of_scale` is met. -/
theorem exists_scale {t : ℝ} (ht : 0 < t) :
    ∃ ω a b p q, 0 < ω ∧ Mode ω a b p q ∧ ¬ Band (√(Real.exp t) * (modeBench ω a b p q t).trace) (Real.exp t) := by
  by_contra h
  push Not at h
  have h1 := (boost_trace_isLUB ht.le).2 (show (0 : ℝ) ∈ _ by
    rintro B ⟨ω, a, b, p, q, hω, H, rfl⟩
    exact (band_iff_boost (Real.exp_pos t)).1 (h ω a b p q hω H))
  exact absurd h1 (not_le.2 (boost_vacuum_pos (Real.one_lt_exp_iff.2 ht)))

/-! ## 5. Penrose's focusing and Penrose's step on the lattice -/

section ray

variable {ω : ℝ} {x y : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (y t) t) (hy : ∀ t, HasDerivAt y (-(freq ω t) ^ 2 * x t) t)
include hx hy

/-- **Focusing from any time**: a real solution that converges at the time `s` (`x s · y s < 0`) vanishes within the length `|x s / y s|`. `penrose_focusing` with no shear and `R = 2W²`. -/
theorem mode_focuses_from {s : ℝ} (h0 : x s * y s < 0) : ∃ r ∈ Ioc s (s + |x s / y s|), x r = 0 := by
  have x0 : x s ≠ 0 := fun h => by simp [h] at h0
  have y0 : y s ≠ 0 := fun h => by simp [h] at h0
  by_contra h
  push Not at h
  have hL : 0 ≤ |x s / y s| := abs_nonneg _
  have ne : ∀ u ∈ Icc 0 |x s / y s|, x (s + u) ≠ 0 := fun u hu => by
    rcases hu.1.eq_or_lt with e | e
    · rw [← e, add_zero]; exact x0
    · exact h _ ⟨by linarith, by linarith [hu.2]⟩
  have key := penrose_focusing (θ := fun u => 2 * y (s + u) / x (s + u)) (σ := fun _ => 0) (R := fun u => 2 * freq ω (s + u) ^ 2) hL
    (fun u hu => by
      have n := ne u hu
      refine ((((hy (s + u)).comp_const_add s u).const_mul 2).fun_div ((hx (s + u)).comp_const_add s u) n).congr_deriv ?_
      field_simp
      ring)
    (fun u _ => by positivity)
    (by
      rw [add_zero, div_neg_iff]
      rcases mul_neg_iff.1 h0 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inr ⟨by linarith, k1⟩
      · exact Or.inl ⟨by linarith, k1⟩)
  beta_reduce at key
  rw [add_zero] at key
  have e : 2 / |2 * y s / x s| = |x s / y s| := by
    rw [mul_div_assoc, abs_mul, abs_two, abs_div, abs_div]
    have := abs_ne_zero.2 x0
    have := abs_ne_zero.2 y0
    field_simp
  rw [e] at key
  exact lt_irrefl _ key

/-- **Penrose's focusing on the lattice**: a real solution that starts converging vanishes within the length `|x 0 / y 0|`. -/
theorem mode_focuses (h0 : x 0 * y 0 < 0) : ∃ r ∈ Ioc 0 |x 0 / y 0|, x r = 0 := by
  simpa using mode_focuses_from hx hy h0

/-- **The step of the lattice is a flight and a lens**: at the time `t` the ray `(x, y)` of the mode's equation and the ray sent through a length `h` and a lens of power `W² h` have the same derivative at `h = 0`. -/
theorem mode_step (t : ℝ) :
    HasDerivAt (fun h => ![x (t + h), y (t + h)]) ![y t, -(freq ω t) ^ 2 * x t] 0 ∧
    HasDerivAt (fun h => (lens (freq ω t ^ 2 * h) * flight h).1 *ᵥ ![x t, y t]) ![y t, -(freq ω t) ^ 2 * x t] 0 := by
  constructor
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (show HasDerivAt x (y t) (t + 0) by simpa using hx t).comp_const_add t 0
    · simpa using (show HasDerivAt y (-(freq ω t) ^ 2 * x t) (t + 0) by simpa using hy t).comp_const_add t 0
  · have e : (fun h => (lens (freq ω t ^ 2 * h) * flight h).1 *ᵥ ![x t, y t]) = fun h => ![x t + h * y t, y t - freq ω t ^ 2 * h * (x t + h * y t)] := by
      funext h
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, flight_ray, lens_ray]
    have d1 : HasDerivAt (fun h => x t + h * y t) (y t) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y t)).const_add (x t)
    have d2 : HasDerivAt (fun h : ℝ => freq ω t ^ 2 * h) (freq ω t ^ 2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (freq ω t ^ 2)
    rw [e, hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using d1
    · simpa using (d2.mul d1).const_sub (y t)

end ray

end RH.GravityLaw.RootIILimit.Heat

#print axioms RH.GravityLaw.RootIILimit.Heat.det_modeBench
#print axioms RH.GravityLaw.RootIILimit.Heat.benchSL
#print axioms RH.GravityLaw.RootIILimit.Heat.modeBench_zero
#print axioms RH.GravityLaw.RootIILimit.Heat.trace_modeBench
#print axioms RH.GravityLaw.RootIILimit.Heat.frob_modeBench
#print axioms RH.GravityLaw.RootIILimit.Heat.defect_modeBench
#print axioms RH.GravityLaw.RootIILimit.Heat.occ_eq_zero_iff_rotation
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_eq_occ_sub
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_le_occ
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_trace_le_occ
#print axioms RH.GravityLaw.RootIILimit.Heat.bench_chain
#print axioms RH.GravityLaw.RootIILimit.Heat.band_of_no_flips
#print axioms RH.GravityLaw.RootIILimit.Heat.flips_of_scale
#print axioms RH.GravityLaw.RootIILimit.Heat.bench_evolves
#print axioms RH.GravityLaw.RootIILimit.Heat.al_im_sq_le
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_trace_ge
#print axioms RH.GravityLaw.RootIILimit.Heat.boost_trace_isLUB
#print axioms RH.GravityLaw.RootIILimit.Heat.exists_scale
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_focuses_from
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_focuses
#print axioms RH.GravityLaw.RootIILimit.Heat.mode_step
