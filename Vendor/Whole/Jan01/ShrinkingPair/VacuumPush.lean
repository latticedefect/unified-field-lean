import Vendor.Whole.Jan01.ShrinkingPair.Einstein
import Vendor.Whole.Dec31.DeSitterHole.Horizons
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Mathlib.Analysis.ODE.Gronwall

/-!
# The vacuum's push: Kepler's law with the energy of empty space

Tom, 2027-01-01: "anything on vaccume correcitons", "Join it". The tree has the static hole in a universe with `Λ = 3H² > 0`, an exact solution of Einstein's equations (`RH.DeSitterHole.isEinstein_four`), with `F = 1 − 2M/r − H²r²`. Nothing said how things move in it. Half the slope of `F` is Newton's pull less a push that grows with the distance: `M/r² − H²r` (`half_slope`).

**In the exact hole, no hypothesis.**
* **`circle_iff`**, **`kepler_exact`**: a circle of radius `r` round the hole, turning at the rate `Ω` by the hole's own time, is a free fall exactly when `(Ω² + H²) r³ = M`. With `H = 0` this is Kepler's third law, in Einstein's theory and without an approximation.
* **`speed_on_circle`**: on such a circle the metric on the velocity is `−(1 − 3M/r)`, with no `H` in it: bodies follow the circles outside `3M`, and light the one at `3M` (**`light_circles`**), vacuum energy or not.
* **`rest_iff`**: a body can hang at rest, in free fall, exactly where `H² r³ = M`. There the pull and the push are equal. **`no_circle_beyond`**: farther out there is no circle at all.
* **`balance_in_the_open`**: when there is room between the two horizons (`27 M²H² < 1`), that place lies in it, outside `3M`.

**In the N-body problem, with the push `H² x` added to every body.**
* **`kepler_push`**: two bodies circle each other for ever exactly when `(Ω² + H²) r³ = m₀ + m₁`: the same law as in the exact hole.
* **`push_needs_the_pair`**: if all pairs keep a least distance, nobody gets to infinity in a finite time, push or no push. The energy of empty space spreads things without end, but never in a finite time: a flight still has to be paid for by a pair that closes.

**What it teaches.** The correction by the vacuum's energy is felt far out, where the six-body flight is going; the flight is decided close in, by the pair, where that correction is nothing.

**Triviality check.** `circle_iff` is the radial component of the geodesic equation; the other three hold for every circle. `push_needs_the_pair` is Gronwall's inequality. The law `Ω² = M/r³ − Λ/3` is known.

**Not here.** That circles are stable (with `Λ` only out to a largest radius); the N-body equations with the push derived from Einstein's equations; corrections from the quantum nature of gravity; the correction by the vacuum to the force between charges (`RH.SpinSlip.running_proved` has it as a running strength and not as a force).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair

open Set Filter Topology Matrix RH.ColeyProblems RH.SixBodies RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.AdsHole RH.GravityLaw.KerrGeodesic RH.DeSitterHole

/-! ## 1. The exact hole -/

/-- The hole of mass `M` in a universe with `Λ = 3H²`. -/
abbrev holeH (M H : ℝ) : MetricField 4 := holeC 1 1 (2 * M) (H ^ 2)

/-- **Half the slope of `F`**: Newton's pull less the vacuum's push. -/
theorem half_slope (M H : ℝ) {r : ℝ} (hr : r ≠ 0) : deriv (F4 M H) r / 2 = M / r ^ 2 - H ^ 2 * r := by
  unfold F4; rw [deriv_lapseC _ _ _ hr]; push_cast; ring

/-- A circle round the hole on the equator of the chart: `α` is the rate of the hole's time, `β` that of the angle. -/
def circ (r₀ α β : ℝ) : ℝ → Coord 4 := fun s => ![α * s, r₀, 2 * Real.cos (β * s), 2 * Real.sin (β * s)]

theorem vel_circ (r₀ α β s : ℝ) : vel (circ r₀ α β) s = ![α, 0, -(2 * β * Real.sin (β * s)), 2 * β * Real.cos (β * s)] := by
  have h : HasDerivAt (fun s : ℝ => β * s) β s := by simpa using (hasDerivAt_id s).const_mul β
  funext i
  fin_cases i
  · show deriv (fun s => α * s) s = α
    simp
  · show deriv (fun _ => r₀) s = 0
    simp
  · show deriv (fun s => 2 * Real.cos (β * s)) s = -(2 * β * Real.sin (β * s))
    rw [(h.cos.const_mul 2).deriv]; ring
  · show deriv (fun s => 2 * Real.sin (β * s)) s = 2 * β * Real.cos (β * s)
    rw [(h.sin.const_mul 2).deriv]; ring

theorem conf_four (q : Coord 4) : conf (n := 1) 1 q = 1 + (q 2 ^ 2 + q 3 ^ 2) / 4 := by
  unfold conf; rw [Fin.sum_univ_two]; show 1 + 1 / 4 * (q 2 ^ 2 + q 3 ^ 2) = _; ring

theorem conf_circ (r₀ α β s : ℝ) : conf (n := 1) 1 (circ r₀ α β s) = 2 := by
  rw [conf_four]
  show 1 + ((2 * Real.cos (β * s)) ^ 2 + (2 * Real.sin (β * s)) ^ 2) / 4 = 2
  linear_combination Real.sin_sq_add_cos_sq (β * s)

/-- The metric on a velocity. -/
theorem quad_hole (M H : ℝ) (q v : Coord 4) : quad (holeH M H) q v = -(F4 M H (q 1)) * v 0 ^ 2 + (F4 M H (q 1))⁻¹ * v 1 ^ 2 + (q 1 / conf (n := 1) 1 q) ^ 2 * (v 2 ^ 2 + v 3 ^ 2) := by
  simp only [quad, holeH, holeC, stat, Fin.sum_univ_four, Matrix.diagonal_apply, dotProduct, mulVec]
  simp [statDiag, F4]
  ring

theorem twice_circ (r₀ α β s : ℝ) : TwiceDiffAt (circ r₀ α β) s := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> simp only [circ] <;> simp <;> fun_prop
  · have : (fun u => vel (circ r₀ α β) u i) = fun u => (![α, 0, -(2 * β * Real.sin (β * u)), 2 * β * Real.cos (β * u)] : Coord 4) i := funext fun u => by rw [vel_circ]
    rw [this]
    fin_cases i <;> simp <;> fun_prop

theorem regular_hole {M H r₀ : ℝ} (hr : 0 < r₀) (hF : F4 M H r₀ ≠ 0) (α β s : ℝ) : RegularAt (holeH M H) (circ r₀ α β s) := by
  have h1 : circ r₀ α β s 1 = r₀ := rfl
  have hc := conf_circ r₀ α β s
  refine ⟨fun q => Matrix.isSymm_diagonal _, ?_, fun i j => ?_⟩
  · show (Matrix.diagonal (statDiag (n := 1) (-1) 1 (F4 M H) (circ r₀ α β s))).det ≠ 0
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    fin_cases i
    · show -1 * F4 M H r₀ ≠ 0
      exact mul_ne_zero (by norm_num) hF
    · show (F4 M H r₀)⁻¹ ≠ 0
      exact inv_ne_zero hF
    · show (r₀ / conf (n := 1) 1 (circ r₀ α β s)) ^ 2 ≠ 0
      rw [hc]; positivity
    · show (r₀ / conf (n := 1) 1 (circ r₀ α β s)) ^ 2 ≠ 0
      rw [hc]; positivity
  · have hd : DifferentiableAt ℝ (fun q : Coord 4 => F4 M H (q 1)) (circ r₀ α β s) := by
      have h2 : DifferentiableAt ℝ (F4 M H) (circ r₀ α β s 1) := (hasDerivAt_lapseC 1 (2 * M) (H ^ 2) hr.ne').differentiableAt
      exact DifferentiableAt.comp (g := F4 M H) (f := fun q : Coord 4 => q 1) _ h2 (differentiableAt_apply 1 _)
    have h3 : DifferentiableAt ℝ (fun q : Coord 4 => q 1) (circ r₀ α β s) := differentiableAt_apply 1 _
    have h4 : DifferentiableAt ℝ (conf (n := 1) 1) (circ r₀ α β s) := (contDiff_conf (n := 1) 1 (m := 1)).differentiable (by norm_num) _
    have h5 : conf (n := 1) 1 (circ r₀ α β s) ≠ 0 := by rw [hc]; norm_num
    have hcd : DifferentiableAt ℝ (fun q : Coord 4 => (q 1 / conf (n := 1) 1 q) ^ 2) (circ r₀ α β s) := by
      simpa only [div_eq_mul_inv] using (h3.fun_mul (h4.fun_inv h5)).fun_pow 2
    by_cases hij : i = j
    · subst hij
      have e : (fun q => holeH M H q i i) = fun q => statDiag (n := 1) (-1) 1 (F4 M H) q i := funext fun q => Matrix.diagonal_apply_eq _ _
      rw [e]
      fin_cases i
      · exact hd.const_mul (-1)
      · exact hd.inv hF
      · exact hcd
      · exact hcd
    · have e : (fun q => holeH M H q i j) = fun _ => 0 := funext fun q => Matrix.diagonal_apply_ne _ hij
      rw [e]; exact differentiableAt_const _

/-- The momentum on the circle. -/
theorem mom_circ (M H r₀ α β s : ℝ) : mom (holeH M H) (circ r₀ α β) s = ![-(F4 M H r₀ * α), 0, -((r₀ / 2) ^ 2 * (2 * β) * Real.sin (β * s)), (r₀ / 2) ^ 2 * (2 * β) * Real.cos (β * s)] := by
  have hc := conf_circ r₀ α β s
  funext i
  show (Matrix.diagonal (statDiag (n := 1) (-1) 1 (F4 M H) (circ r₀ α β s)) *ᵥ vel (circ r₀ α β) s) i = _
  rw [Matrix.mulVec_diagonal, vel_circ]
  fin_cases i
  · show -1 * F4 M H r₀ * α = -(F4 M H r₀ * α)
    ring
  · show (F4 M H r₀)⁻¹ * 0 = 0
    ring
  · show (r₀ / conf (n := 1) 1 (circ r₀ α β s)) ^ 2 * -(2 * β * Real.sin (β * s)) = -((r₀ / 2) ^ 2 * (2 * β) * Real.sin (β * s))
    rw [hc]; ring
  · show (r₀ / conf (n := 1) 1 (circ r₀ α β s)) ^ 2 * (2 * β * Real.cos (β * s)) = (r₀ / 2) ^ 2 * (2 * β) * Real.cos (β * s)
    rw [hc]; ring

/-- The gradient of the metric on the velocity of the circle. -/
theorem grad_circ {M H r₀ : ℝ} (hr : 0 < r₀) (α β s : ℝ) (l : Fin 4) :
    coordPartial l (fun q => quad (holeH M H) q (vel (circ r₀ α β) s)) (circ r₀ α β s) =
      (if l = 1 then -(α ^ 2) * deriv (F4 M H) r₀ + 2 * r₀ * β ^ 2 else 0) - r₀ ^ 2 * β ^ 2 * coordPartial l (conf (n := 1) 1) (circ r₀ α β s) := by
  set p := circ r₀ α β s with hp
  have h1 : p 1 = r₀ := rfl
  have hc : conf (n := 1) 1 p = 2 := conf_circ r₀ α β s
  have hb : (2 * β * Real.sin (β * s)) ^ 2 + (2 * β * Real.cos (β * s)) ^ 2 = 4 * β ^ 2 := by linear_combination 4 * β ^ 2 * Real.sin_sq_add_cos_sq (β * s)
  have e : (fun q => quad (holeH M H) q (vel (circ r₀ α β) s)) = fun q : Coord 4 => -(α ^ 2) * F4 M H (q 1) + 4 * β ^ 2 * (q 1 ^ 2 * (conf (n := 1) 1 q ^ 2)⁻¹) := by
    funext q
    rw [quad_hole, vel_circ]
    show -(F4 M H (q 1)) * α ^ 2 + (F4 M H (q 1))⁻¹ * 0 ^ 2 + (q 1 / conf (n := 1) 1 q) ^ 2 * ((-(2 * β * Real.sin (β * s))) ^ 2 + (2 * β * Real.cos (β * s)) ^ 2) = _
    rw [neg_sq, hb, div_pow, div_eq_mul_inv]; ring
  have dF : DifferentiableAt ℝ (F4 M H) (p 1) := (hasDerivAt_lapseC 1 (2 * M) (H ^ 2) (by rw [h1]; exact hr.ne')).differentiableAt
  have d1 : DifferentiableAt ℝ (fun q : Coord 4 => F4 M H (q 1)) p := DifferentiableAt.comp (g := F4 M H) (f := fun q : Coord 4 => q 1) p dF (differentiableAt_apply 1 _)
  have d2 : DifferentiableAt ℝ (fun q : Coord 4 => q 1 ^ 2) p := (differentiableAt_apply 1 _).pow 2
  have d3 : DifferentiableAt ℝ (conf (n := 1) 1) p := (contDiff_conf (n := 1) 1 (m := 1)).differentiable (by norm_num) _
  have hφ : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(1 / 4)) (conf (n := 1) 1 p) := by
    rw [hc]
    refine ((hasDerivAt_pow 2 (2 : ℝ)).fun_inv (by norm_num)).congr_deriv ?_
    norm_num
  have d4 : DifferentiableAt ℝ (fun q : Coord 4 => (conf (n := 1) 1 q ^ 2)⁻¹) p := hφ.differentiableAt.comp p d3
  rw [e, coordPartial_add (d1.const_mul _) ((d2.fun_mul d4).const_mul _), coordPartial_const_mul, coordPartial_const_mul, coordPartial_mul d2 d4, coordPartial_real_comp hφ.differentiableAt d3, hφ.deriv, hc]
  have r1 := congrFun (coordPartial_r_fun (n := 1) (F4 M H) l) p
  have r2 := congrFun (coordPartial_r_fun (n := 1) (fun x => x ^ 2) l) p
  rw [r1, r2, h1]
  have r3 : deriv (fun x : ℝ => x ^ 2) r₀ = 2 * r₀ := by simp
  rw [r3]
  split_ifs <;> ring

/-- **A circle round the hole is a free fall** exactly when `2 r β² = F′(r) α²`. -/
theorem circle_iff {M H r₀ : ℝ} (hr : 0 < r₀) (hF : F4 M H r₀ ≠ 0) (α β : ℝ) : IsGeodesic (holeH M H) (circ r₀ α β) ↔ 2 * r₀ * β ^ 2 = deriv (F4 M H) r₀ * α ^ 2 := by
  have key := fun s => isGeodesicAt_iff_momentum (regular_hole hr hF α β s) (twice_circ r₀ α β s)
  have hm : ∀ l, (fun u => mom (holeH M H) (circ r₀ α β) u l) = fun u => (![-(F4 M H r₀ * α), 0, -((r₀ / 2) ^ 2 * (2 * β) * Real.sin (β * u)), (r₀ / 2) ^ 2 * (2 * β) * Real.cos (β * u)] : Coord 4) l := fun l => funext fun u => by rw [mom_circ]
  have h1 : ∀ s, coordPartial 1 (conf (n := 1) 1) (circ r₀ α β s) = 0 := fun s => coordPartial_conf_one (n := 1) 1 _
  constructor
  · intro h
    have h2 := (key 0).1 (h 0) 1
    rw [hm, grad_circ hr, h1] at h2
    have h3 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
    have h4 := h3.unique h2
    simp only [if_true] at h4
    linarith
  · intro h s
    refine (key s).2 fun l => ?_
    have hl : HasDerivAt (fun s : ℝ => β * s) β s := by simpa using (hasDerivAt_id s).const_mul β
    rw [hm, grad_circ hr]
    fin_cases l
    · show HasDerivAt (fun _ : ℝ => -(F4 M H r₀ * α)) _ s
      refine (hasDerivAt_const s _).congr_deriv ?_
      have : coordPartial 0 (conf (n := 1) 1) (circ r₀ α β s) = 0 := coordPartial_conf_zero (n := 1) 1 _
      show (0 : ℝ) = 1 / 2 * ((if (0 : Fin 4) = 1 then _ else 0) - r₀ ^ 2 * β ^ 2 * coordPartial 0 (conf (n := 1) 1) (circ r₀ α β s))
      rw [this]; simp
    · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) _ s
      refine (hasDerivAt_const s _).congr_deriv ?_
      show (0 : ℝ) = 1 / 2 * ((if (1 : Fin 4) = 1 then _ else 0) - r₀ ^ 2 * β ^ 2 * coordPartial 1 (conf (n := 1) 1) (circ r₀ α β s))
      rw [h1, if_pos rfl]; linarith
    · show HasDerivAt (fun u : ℝ => -((r₀ / 2) ^ 2 * (2 * β) * Real.sin (β * u))) _ s
      refine ((hl.sin.const_mul _).neg).congr_deriv ?_
      have : coordPartial 2 (conf (n := 1) 1) (circ r₀ α β s) = 1 / 2 * (2 * Real.cos (β * s)) := coordPartial_conf_ss (n := 1) 1 0 _
      show _ = 1 / 2 * ((if (2 : Fin 4) = 1 then _ else 0) - r₀ ^ 2 * β ^ 2 * coordPartial 2 (conf (n := 1) 1) (circ r₀ α β s))
      rw [this, if_neg (by decide)]; ring
    · show HasDerivAt (fun u : ℝ => (r₀ / 2) ^ 2 * (2 * β) * Real.cos (β * u)) _ s
      refine (hl.cos.const_mul _).congr_deriv ?_
      have : coordPartial 3 (conf (n := 1) 1) (circ r₀ α β s) = 1 / 2 * (2 * Real.sin (β * s)) := coordPartial_conf_ss (n := 1) 1 1 _
      show _ = 1 / 2 * ((if (3 : Fin 4) = 1 then _ else 0) - r₀ ^ 2 * β ^ 2 * coordPartial 3 (conf (n := 1) 1) (circ r₀ α β s))
      rw [this, if_neg (by decide)]; ring

/-- **Kepler's third law with the vacuum's energy, exact**: by the hole's own time a circle turns at the rate `Ω` in free fall exactly when `(Ω² + H²) r³ = M`. -/
theorem kepler_exact {M H r₀ : ℝ} (hr : 0 < r₀) (hF : F4 M H r₀ ≠ 0) (Ω : ℝ) : IsGeodesic (holeH M H) (circ r₀ 1 Ω) ↔ (Ω ^ 2 + H ^ 2) * r₀ ^ 3 = M := by
  have h := half_slope M H hr.ne'
  have e : deriv (F4 M H) r₀ = 2 * (M / r₀ ^ 2 - H ^ 2 * r₀) := by linarith
  rw [circle_iff hr hF, e]
  constructor
  · intro h1
    field_simp at h1
    nlinarith
  · intro h1
    rw [← h1]; field_simp; ring

/-- **Where the pull and the push are equal**: a body at rest by the hole's time is in free fall exactly at `H² r³ = M`. -/
theorem rest_iff {M H r₀ : ℝ} (hr : 0 < r₀) (hF : F4 M H r₀ ≠ 0) : IsGeodesic (holeH M H) (circ r₀ 1 0) ↔ H ^ 2 * r₀ ^ 3 = M := by
  rw [kepler_exact hr hF]; simp

/-- **Farther out than that there is no circle.** -/
theorem no_circle_beyond {M H r₀ : ℝ} (hr : 0 < r₀) (hF : F4 M H r₀ ≠ 0) (hb : M < H ^ 2 * r₀ ^ 3) (Ω : ℝ) : ¬ IsGeodesic (holeH M H) (circ r₀ 1 Ω) := fun h => by
  have h1 := (kepler_exact hr hF Ω).1 h
  have h2 : 0 ≤ Ω ^ 2 * r₀ ^ 3 := by positivity
  nlinarith

/-- **On these circles the vacuum drops out of the speed**: the metric on the velocity is `−(1 − 3M/r)`, whatever `H`. So a body can follow the circle exactly outside `3M`, and light exactly at `3M`. -/
theorem speed_on_circle {M H r₀ Ω : ℝ} (h : (Ω ^ 2 + H ^ 2) * r₀ ^ 3 = M) (s : ℝ) : quad (holeH M H) (circ r₀ 1 Ω s) (vel (circ r₀ 1 Ω) s) = -(1 - 3 * M / r₀) := by
  have hc := conf_circ r₀ 1 Ω s
  rw [quad_hole, vel_circ, hc]
  show -(F4 M H r₀) * 1 ^ 2 + (F4 M H r₀)⁻¹ * 0 ^ 2 + (r₀ / 2) ^ 2 * ((-(2 * Ω * Real.sin (Ω * s))) ^ 2 + (2 * Ω * Real.cos (Ω * s)) ^ 2) = _
  have hb : (-(2 * Ω * Real.sin (Ω * s))) ^ 2 + (2 * Ω * Real.cos (Ω * s)) ^ 2 = 4 * Ω ^ 2 := by linear_combination 4 * Ω ^ 2 * Real.sin_sq_add_cos_sq (Ω * s)
  have hF : F4 M H r₀ = 1 - 2 * M / r₀ - H ^ 2 * r₀ ^ 2 := by unfold F4 lapseC; rw [pow_one]
  have h0 : (F4 M H r₀)⁻¹ * (0 : ℝ) ^ 2 = 0 := by ring
  rw [h0, hb, hF, ← h]; field_simp; ring

/-- **Light circles the hole at `3M`, with the vacuum's energy as without it**, as long as there is room between the horizons. -/
theorem light_circles {M H : ℝ} (hM : 0 < M) (h : 27 * M ^ 2 * H ^ 2 < 1) : ∃ Ω, IsGeodesic (holeH M H) (circ (3 * M) 1 Ω) ∧ ∀ s, quad (holeH M H) (circ (3 * M) 1 Ω s) (vel (circ (3 * M) 1 Ω) s) = 0 := by
  have h3 : 0 < 3 * M := by positivity
  have h1 : 0 ≤ 1 / (27 * M ^ 2) - H ^ 2 := by rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  have h2 : (√(1 / (27 * M ^ 2) - H ^ 2) ^ 2 + H ^ 2) * (3 * M) ^ 3 = M := by rw [Real.sq_sqrt h1]; field_simp; ring
  have h4 : 0 < F4 M H (3 * M) := by
    rw [F4_pos_iff M H h3]
    nlinarith [mul_pos hM (sub_pos.2 h)]
  refine ⟨√(1 / (27 * M ^ 2) - H ^ 2), (kepler_exact h3 h4.ne' _).2 h2, fun s => ?_⟩
  rw [speed_on_circle h2, div_self h3.ne']; ring

/-- **The place of balance lies in the open, between the two horizons and outside `3M`**, as soon as there is room between them. -/
theorem balance_in_the_open {M H r₀ : ℝ} (hr : 0 < r₀) (h : 27 * M ^ 2 * H ^ 2 < 1) (hb : H ^ 2 * r₀ ^ 3 = M) : 3 * M < r₀ ∧ 0 < F4 M H r₀ := by
  have h1 : 3 * M < r₀ := by
    have h2 : (3 * M) ^ 3 < r₀ ^ 3 := by
      have h3 : 0 < r₀ ^ 3 := by positivity
      have h4 : 27 * M ^ 2 * H ^ 2 * r₀ ^ 3 < 1 * r₀ ^ 3 := mul_lt_mul_of_pos_right h h3
      have h5 : 27 * M ^ 2 * H ^ 2 * r₀ ^ 3 = (3 * M) ^ 3 := by rw [mul_assoc, hb]; ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 3 hr.le h2
  refine ⟨h1, (F4_pos_iff M H hr).2 ?_⟩
  rw [hb]; linarith

/-! ## 2. The N-body problem with the push -/

/-- Newton's equations with the vacuum's push `H² x` on every body, seen from the centre of mass. -/
def IsPushedSolution {N : ℕ} (m : Fin N → ℝ) (H T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3) : Prop :=
  q 0 = x₀ ∧ v 0 = v₀ ∧ ∀ t ∈ Ico 0 T, (∀ i j, i ≠ j → q t i ≠ q t j) ∧
    HasDerivWithinAt q (v t) (Ici 0) t ∧ HasDerivWithinAt v (fun i => accel m (q t) i + H ^ 2 • q t i) (Ici 0) t

/-- Without it they are Newton's. -/
theorem pushed_zero {N : ℕ} (m : Fin N → ℝ) (T : ℝ) (x₀ v₀ : Fin N → E3) (q v : ℝ → Fin N → E3) : IsPushedSolution m 0 T x₀ v₀ q v ↔ IsNBodySolution m T x₀ v₀ q v := by
  simp [IsPushedSolution, IsNBodySolution]

/-- **Two bodies with the push obey the law of the exact hole**: `(Ω² + H²) r³ = m₀ + m₁`. -/
theorem kepler_push {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω H : ℝ) :
    (∀ T, IsPushedSolution m H T (fun i => arm m r i • dir Ω 0) (fun i => arm m r i • dir' Ω 0) (fun t i => arm m r i • dir Ω t) fun t i => arm m r i • dir' Ω t) ↔ (Ω ^ 2 + H ^ 2) * r ^ 3 = m 0 + m 1 := by
  have hM : 0 < m 0 + m 1 := add_pos (hm 0) (hm 1)
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  have hv : ∀ t i, HasDerivAt (fun t => arm m r i • dir' Ω t) (arm m r i • (-(Ω ^ 2) • dir Ω t)) t := fun t i => (hasDerivAt_dir' Ω t).fun_const_smul _
  have ha : ∀ t i, accel m (fun i => arm m r i • dir Ω t) i + H ^ 2 • arm m r i • dir Ω t = (-((m 0 + m 1) / r ^ 3) * arm m r i + H ^ 2 * arm m r i) • dir Ω t := fun t i => by rw [accel_circle hm hr, smul_smul, ← add_smul]
  constructor
  · intro h
    have h1 := hasDerivWithinAt_pi.1 ((h 2).2.2 1 ⟨zero_le_one, one_lt_two⟩).2.2 0
    have h2 := (h1.hasDerivAt (Ici_mem_nhds one_pos)).unique (hv 1 0)
    rw [ha, smul_smul] at h2
    have h3 : dir Ω 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero)
    have h4 := smul_left_injective ℝ h3 h2
    have h5 : arm m r 0 ≠ 0 := by
      simp only [arm, Matrix.cons_val_zero]; exact (mul_pos (div_pos (hm 1) hM) hr).ne'
    have h6 : (m 0 + m 1) / r ^ 3 = Ω ^ 2 + H ^ 2 := mul_right_cancel₀ h5 (by linarith)
    rw [← h6, div_mul_cancel₀ _ hr3]
  · intro h T
    refine ⟨rfl, rfl, fun t _ => ⟨fun i j hij he => hij ?_, hasDerivWithinAt_pi.2 fun i => ((hasDerivAt_dir Ω t).fun_const_smul _).hasDerivWithinAt, hasDerivWithinAt_pi.2 fun i => ?_⟩⟩
    · have h3 : dir Ω t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_dir]; exact one_ne_zero)
      have h4 := smul_left_injective ℝ h3 he
      have h1 := arm_sub hm r
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h4; linarith)
    · refine ((hv t i).hasDerivWithinAt).congr_deriv ?_
      rw [ha, smul_smul]
      congr 1
      rw [← h]; field_simp; ring

/-- At a least distance the pull is bounded. -/
theorem accel_le {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {x : Fin N → E3} {r : ℝ} (hr : 0 < r) (h : ∀ i j, i ≠ j → r ≤ ‖x i - x j‖) (i : Fin N) : ‖accel m x i‖ ≤ (∑ j, m j) * r⁻¹ ^ 2 := by
  unfold accel
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  have hp : 0 ≤ m j * r⁻¹ ^ 2 := mul_nonneg (hm j).le (by positivity)
  split_ifs with hj
  · rw [norm_zero]; exact hp
  · have hn := hr.trans_le (h j i hj)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hm j).le (by positivity)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hm j).le
    have e : ‖x j - x i‖⁻¹ ^ 3 * ‖x j - x i‖ = ‖x j - x i‖⁻¹ ^ 2 := by field_simp
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr (h j i hj)) 2

/-- **The push alone sends nobody to infinity in a finite time**: while all pairs keep a least distance, the bodies stay bounded up to any finite time. -/
theorem push_needs_the_pair {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) {H T : ℝ} (hT : 0 < T) {x₀ v₀ : Fin N → E3} {q v : ℝ → Fin N → E3} (h : IsPushedSolution m H T x₀ v₀ q v) {r : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ t in 𝓝[<] T, ∀ i j, i ≠ j → r ≤ ‖q t i - q t j‖) : ¬ Tendsto (fun t => Metric.diam (range (q t))) (𝓝[<] T) atTop := by
  obtain ⟨s, hs0, hs1⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 hs
  set a := (s + T) / 2
  have has : s < a := by simp only [a]; linarith [hs0.2]
  have haT : a < T := by simp only [a]; linarith [hs0.2]
  have ha0 : 0 ≤ a := hs0.1.trans has.le
  set C := (∑ j, m j) * r⁻¹ ^ 2
  have hC : 0 ≤ C := mul_nonneg (Finset.sum_nonneg fun j _ => (hm j).le) (by positivity)
  let w : ℝ → (Fin N → E3) × (Fin N → E3) := fun t => (q t, v t)
  let w' : ℝ → (Fin N → E3) × (Fin N → E3) := fun t => (v t, fun i => accel m (q t) i + H ^ 2 • q t i)
  have hw : ∀ t ∈ Ico 0 T, HasDerivWithinAt w (w' t) (Ici 0) t := fun t ht => (h.2.2 t ht).2.1.prodMk (h.2.2 t ht).2.2
  have hb : ∀ t ∈ Ico a T, ‖w' t‖ ≤ (1 + H ^ 2) * ‖w t‖ + C := fun t ht => by
    have h1 : ‖q t‖ ≤ ‖w t‖ := norm_fst_le (w t)
    have h2 : ‖v t‖ ≤ ‖w t‖ := norm_snd_le (w t)
    have h3 : 0 ≤ H ^ 2 * ‖w t‖ := by positivity
    refine max_le (by show ‖v t‖ ≤ _; linarith) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    have h4 := accel_le hm hr (hs1 ⟨has.trans_le ht.1, ht.2⟩) i
    have h5 : ‖H ^ 2 • q t i‖ ≤ H ^ 2 * ‖w t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg H)]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (q t) i).trans h1) (sq_nonneg H)
    have h6 := norm_add_le (accel m (q t) i) (H ^ 2 • q t i)
    have h7 := norm_nonneg (w t)
    show ‖accel m (q t) i + H ^ 2 • q t i‖ ≤ _
    linarith
  have hg : Continuous (gronwallBound ‖w a‖ (1 + H ^ 2) C) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_gronwallBound _ _ _ x).continuousAt
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := T - a)).exists_bound_of_continuousOn hg.continuousOn
  refine fun hd => not_bounded hd (C := D) ?_
  filter_upwards [Ico_mem_nhdsLT haT] with t ht
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (f' := w') (δ := ‖w a‖) (K := 1 + H ^ 2) (ε := C) (a := a) (b := t)
    (fun x hx => (hw x ⟨ha0.trans hx.1, hx.2.trans_lt ht.2⟩).continuousWithinAt.mono fun y hy => ha0.trans hy.1) (fun x hx => (hw x ⟨ha0.trans hx.1, hx.2.trans ht.2⟩).mono (Ici_subset_Ici.2 (ha0.trans hx.1))) le_rfl
    (fun x hx => hb x ⟨hx.1, hx.2.trans ht.2⟩) t (right_mem_Icc.2 ht.1)
  exact ((norm_fst_le (w t)).trans h1).trans ((le_abs_self _).trans (hD (t - a) ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩))

end RH.ShrinkingPair

end

#print axioms RH.ShrinkingPair.circle_iff
#print axioms RH.ShrinkingPair.kepler_exact
#print axioms RH.ShrinkingPair.speed_on_circle
#print axioms RH.ShrinkingPair.light_circles
#print axioms RH.ShrinkingPair.rest_iff
#print axioms RH.ShrinkingPair.no_circle_beyond
#print axioms RH.ShrinkingPair.balance_in_the_open
#print axioms RH.ShrinkingPair.kepler_push
#print axioms RH.ShrinkingPair.push_needs_the_pair
