import Vendor.Whole.Dec24.GravityLaw.Gowdy
import Vendor.Whole.Dec24.GravityLaw.WallCrossing
import Vendor.Whole.Dec25.ColeyProblems.Families
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Spikes in vacuum Gowdy space-times (Coley's P15)

A. A. Coley, *Open problems in mathematical physics* (arXiv:1710.02105), P15: "Prove the existence of spikes and determine their
effect on any eventual generic singularity proofs."

A **spike** is a point `θ₀` of space at which the asymptotic velocity of the singularity, `θ ↦ lim_{τ→∞}` of the velocity of
the point `(Q, e^(−P))` of the half-plane, is discontinuous. It is **false** if the jump is only in `lim P_τ`, which changes sign
under an isometry of the half-plane (a relabelling of the two Killing cycles of the torus), and **true** if the jump is in the
hyperbolic speed `√(P_τ² + e^(2P) Q_τ²)`, which no isometry changes (`speedSq_mob`, `speedSq_rel`).

1. **The Gowdy-to-Ernst transformation**, for every solution on every open set (`ernst_equations`, `ernst_isVacuum`): if
   `R_θ = e^(2P) Q_τ` and `R_τ = e^(2P−2τ) Q_θ`, then `(τ − P, R, λ + τ − 2P)` is again vacuum; it sends the velocity `v` to
   `1 − v` and exchanges the velocity term `e^P Q_τ` with the gradient term `e^(P−τ) Q_θ` (`ernst_velocity`). Such an `R`
   exists on every convex open set, by Mathlib's Poincaré lemma (`exists_ernstPotential`), and is periodic when `P` is periodic
   and even and `Q` periodic and odd (`ernstPotential_periodic`).
2. **The speed is invariant** under `z ↦ (az + b)/(cz + d)` and its reflections, `(ad − bc)² = 1` (`speedSq_mob`), hence under
   every relabelling `WallCrossing.relP B` of the torus (`speedSq_rel`).
3. **An explicit true spike** on `ℝ⁴`. Kasner `(vτ, 1, v²τ)` → exchange of the cycles (`WallCrossing.swapZ`) → Gowdy-to-Ernst
   with the potential `2vθ`: the Taub solution (`taubP`, `taubQ`), velocity `1 − v` at every `θ` (`taub_velocity`) → exchange:
   the false spike (`falseP`, `falseQ`; `false_eq_pullback`: the same space-time, the cycles exchanged) → Gowdy-to-Ernst with the
   potential `spikeQ`: the true spike (`spikeP`, `spikeQ`, `spikeL`). All four are vacuum for every `v` (`taub_isVacuum`,
   `false_isVacuum`, `spike_isVacuum`). For `0 < v < 1`: **`spike_velocity`**: at `θ = 0` the velocity tends to `2 − v` and
   everywhere else to `v`, with `e^P Q_τ → 0` and the speed squared tending to the square; **`spike_true`**, `spike_true_rel`:
   the same speeds for every isometry and every relabelling; **`false_spike`**: `lim P_τ` of the false spike jumps from `1 − v` to
   `v − 1`, its speed tends to `(1 − v)²` at every `θ`, and exchanging the cycles back gives the Taub solution;
   **`spike_not_uniform`**: no uniform convergence on any interval around the spike; **`spike_profile`**: along
   `θ = c e^(−(1−v)τ)` the velocity tends to `v + 2(1 − v)/(1 + 4v²c²)`; **`spike_decoupling_time`**: the point `θ` is still a
   fixed distance from its velocity at the time `log(1/|θ|)/(1 − v)`, which tends to `∞` as `θ → 0`.
4. **A true spike on the circle** (`periodic_spike`). The second mode `Y = mode · ∫₁^τ mode⁻²` of the tree's `mode`
   (`Gowdy/Example.lean`) solves `Y'' = −e^(−2τ) Y` with `Y' → 1/(2π)` (`tendsto_modeYD`). The same chain from the polarised seed
   `a Y(τ) cos θ`, `0 < a < 2π`, gives `pFourP a`, `pFourQ a`, `pFourL a`: `C³`, `2π`-periodic, vacuum on `τ > 0`
   (`pFour_isGowdySolution`, `pFour_isVacuum`), so `bkl_locality_gowdy` (the tree's `points_decouple`) applies and gives the
   asymptotic velocity `v(θ)` at every point of the circle; `v(0) = 2 − a/(2π)` and `v(θ) = a cos θ/(2π)` for `0 < |θ| < π/2`:
   `v` and `v²` are discontinuous at `0`. `periodic_spike_true`: the same speeds in every chart of the torus.

Used by name: `Gowdy.{gowdy_isVacuum_iff, FieldEquations, LambdaEquations, waveP, waveQ, density, flux, IsGowdySolution,
FreeLimit, coneF, tendsto_center, late, isOpen_late, pt, hasDerivAt_tau, hasDerivAt_theta, coordPartial_of_lines, mode, modeD,
hasDerivAt_mode, hasDerivAt_modeD, contDiff_mode, contDiff_time, coordPartial_time, exp_two, exp_neg_two}`,
`WallCrossing.{relP, relQ, relN, swapZ, cycleChart, pullback_cycleChart, flip_swapZ, rel_equations_iff, contDiffAt_relP,
contDiffAt_relQ, real_det_sq}` (the exchange of the cycles is the tree's inversion), `RH.ColeyProblems.bkl_locality_gowdy`,
Mathlib's `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`. New: everything else.

**Triviality check.** Not true by construction: the vacuum equations are derived from Kasner's through `rel_equations_iff` and
`ernst_equations`, and each Ernst potential is checked from the derivatives (or obtained from the Poincaré lemma, with its
closedness proved from the second field equation); the limits are limits of explicit functions, and the discontinuity is two
different limits, `2 − v` against `v`. Not vacuous: `0 < v < 1` and `0 < a < 2π` are satisfiable, the vacuum theorems hold for
every `v`, and the periodic `v(θ)` comes from the tree's theorem. Not the same expression twice: the false spike's speed equals
the Taub speed by `speedSq_rel` (that identity is the point: the false spike is a relabelling); the true spike's speed is a
different function. What was put in: the construction is chosen to make spikes (Rendall and Weaver's transformations; the
explicit one is Lim's family); the explicit spike lives on `θ ∈ ℝ`, not on a circle; the periodic one has its last potential by
existence only; only the spike at `θ = 0` is stated (by the same computation there is one at `θ = π`). Not here: open sets of
initial data and Ringström's theorem that generic T³ Gowdy data have finitely many spikes; curvature blow-up at the spike.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- as in `WallCrossing.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColeyProblems

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy
open Filter Set Topology

/-! ## 1. The Gowdy-to-Ernst transformation -/

/-- The field `P` of the Gowdy-to-Ernst transform: `τ − P`. -/
def ernstP (P : Coord 2 → ℝ) : Coord 2 → ℝ := fun r => r 0 - P r

/-- `R` is an Ernst potential of `(P, Q)` on `V`: `R_θ = e^(2P) Q_τ` and `R_τ = e^(2P − 2τ) Q_θ` there. -/
def IsErnstPotential (P Q R : Coord 2 → ℝ) (V : Set (Coord 2)) : Prop :=
  ∀ r ∈ V, coordPartial 1 R r = Real.exp (2 * P r) * coordPartial 0 Q r ∧
    coordPartial 0 R r = Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r

theorem ernstP_partial {P : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r) (i : Fin 2) :
    coordPartial i (ernstP P) r = (if i = 0 then 1 else 0) - coordPartial i P r := by
  unfold ernstP
  rw [coordPartial_sub (differentiableAt_apply 0 r) hP, coordPartial_coord]

theorem ernstP_partial2 {P : Coord 2 → ℝ} {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (i : Fin 2) :
    coordPartial i (coordPartial i (ernstP P)) r = -coordPartial i (coordPartial i P) r := by
  have hev : coordPartial i (ernstP P) =ᶠ[𝓝 r] fun q => (if i = 0 then (1 : ℝ) else 0) - coordPartial i P q :=
    (eventually_differentiableAt hP).mono fun q hq => ernstP_partial hq i
  rw [coordPartial_congr hev i, coordPartial_sub (differentiableAt_const _) (differentiableAt_coordPartial hP i),
    coordPartial_const]
  ring

theorem exp_two_sub (x t : ℝ) : Real.exp (2 * x - 2 * t) = Real.exp x ^ 2 * Real.exp (-t) ^ 2 := by
  rw [show 2 * x - 2 * t = x + x + (-t) + (-t) by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring

theorem exp_two_ernst (x t : ℝ) : Real.exp (2 * (t - x)) = (Real.exp x ^ 2 * Real.exp (-t) ^ 2)⁻¹ := by
  rw [← exp_two_sub, ← Real.exp_neg]; congr 1; ring

/-- **The first field equation of the Gowdy-to-Ernst transform is minus that of the space-time.** -/
theorem waveP_ernst {P Q R : Coord 2 → ℝ} {r : Coord 2} (hP : ContDiffAt ℝ 2 P r)
    (h1 : coordPartial 1 R r = Real.exp (2 * P r) * coordPartial 0 Q r)
    (h0 : coordPartial 0 R r = Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r) :
    waveP (ernstP P) R r = -waveP P Q r := by
  simp only [waveP, ernstP_partial2 hP, h0, h1]
  have e : ernstP P r = r 0 - P r := rfl
  rw [e, exp_two_ernst, exp_two_sub, exp_two, exp_neg_two]
  have hE := Real.exp_pos (P r)
  have hS := Real.exp_pos (-r 0)
  field_simp
  ring

theorem coordPartial_expLin {P : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r) (c : ℝ) (i : Fin 2) :
    coordPartial i (fun q => Real.exp (2 * P q - c * q 0)) r =
      Real.exp (2 * P r - c * r 0) * (2 * coordPartial i P r - c * (if i = 0 then 1 else 0)) := by
  have hd : DifferentiableAt ℝ (fun q : Coord 2 => 2 * P q - c * q 0) r :=
    (hP.const_mul 2).sub ((differentiableAt_apply 0 r).const_mul c)
  rw [coordPartial_exp hd, coordPartial_sub (hP.const_mul 2) ((differentiableAt_apply 0 r).const_mul c),
    coordPartial_const_mul, coordPartial_const_mul, coordPartial_coord]

/-- **The second field equation of the Gowdy-to-Ernst transform holds identically**, by the symmetry of the second
derivatives of `Q`. -/
theorem waveQ_ernst {P Q R : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V) {r : Coord 2} (hr : r ∈ V)
    (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) (hR : IsErnstPotential P Q R V) :
    waveQ (ernstP P) R r = 0 := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have r00 : coordPartial 0 (coordPartial 0 R) r =
      coordPartial 0 (fun q => Real.exp (2 * P q - 2 * q 0) * coordPartial 1 Q q) r :=
    coordPartial_congr_of_isOpen hV (fun q hq => (hR q hq).2) hr 0
  have r11 : coordPartial 1 (coordPartial 1 R) r =
      coordPartial 1 (fun q => Real.exp (2 * P q - 0 * q 0) * coordPartial 0 Q q) r :=
    coordPartial_congr_of_isOpen hV (fun q hq => by rw [(hR q hq).1]; simp) hr 1
  have dE : ∀ c : ℝ, DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (2 * P q - c * q 0)) r := fun c =>
    ((dP.const_mul 2).sub ((differentiableAt_apply 0 r).const_mul c)).exp
  rw [coordPartial_mul (dE 2) (differentiableAt_coordPartial hQ 1), coordPartial_expLin dP] at r00
  rw [coordPartial_mul (dE 0) (differentiableAt_coordPartial hQ 0), coordPartial_expLin dP] at r11
  have hc := coordPartial_comm hQ 0 1
  obtain ⟨h1, h0⟩ := hR r hr
  simp only [waveQ, r00, r11, ernstP_partial dP, h0, h1, hc]
  simp only [if_true, show ((1 : Fin 2) = 0) = False by decide, if_false, zero_mul, sub_zero, mul_one]
  rw [exp_two_sub, exp_neg_two, exp_two]
  ring

/-- The density of the Gowdy-to-Ernst transform. -/
theorem density_ernst {P Q R : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r)
    (h1 : coordPartial 1 R r = Real.exp (2 * P r) * coordPartial 0 Q r)
    (h0 : coordPartial 0 R r = Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r) :
    density (ernstP P) R r = density P Q r + 1 - 2 * coordPartial 0 P r := by
  simp only [density, ernstP_partial hP, h0, h1, if_true, show ((1 : Fin 2) = 0) = False by decide, if_false]
  have e : ernstP P r = r 0 - P r := rfl
  rw [e, exp_two_ernst, exp_two_sub, exp_two, exp_neg_two]
  have hE := Real.exp_pos (P r)
  have hS := Real.exp_pos (-r 0)
  field_simp
  ring

/-- The flux of the Gowdy-to-Ernst transform. -/
theorem flux_ernst {P Q R : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r)
    (h1 : coordPartial 1 R r = Real.exp (2 * P r) * coordPartial 0 Q r)
    (h0 : coordPartial 0 R r = Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r) :
    flux (ernstP P) R r = flux P Q r - 2 * coordPartial 1 P r := by
  simp only [flux, ernstP_partial hP, h0, h1, if_true, show ((1 : Fin 2) = 0) = False by decide, if_false]
  have e : ernstP P r = r 0 - P r := rfl
  rw [e, exp_two_ernst, exp_two_sub, exp_two]
  have hE := Real.exp_pos (P r)
  have hS := Real.exp_pos (-r 0)
  field_simp
  ring

/-- **The Gowdy-to-Ernst transformation.** On an open set `V` where `P`, `Q` are `C²` and `R` is an Ernst potential of
`(P, Q)`: if `(P, Q, λ)` solves the field equations and the equations for `λ`, so does `(τ − P, R, λ + τ − 2P)`. -/
theorem ernst_equations {P Q R lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V)
    (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hl : ∀ r ∈ V, DifferentiableAt ℝ lam r)
    (hR : IsErnstPotential P Q R V) (hF : FieldEquations P Q V) (hL : LambdaEquations P Q lam V) :
    FieldEquations (ernstP P) R V ∧ LambdaEquations (ernstP P) R (fun r => lam r + r 0 - 2 * P r) V := by
  refine ⟨fun r hr => ⟨?_, waveQ_ernst hV hr (hP r hr) (hQ r hr) hR⟩, fun r hr => ?_⟩
  · rw [waveP_ernst (hP r hr) (hR r hr).1 (hR r hr).2, (hF r hr).1, neg_zero]
  · have dP : DifferentiableAt ℝ P r := (hP r hr).differentiableAt (by norm_num)
    have d1 : DifferentiableAt ℝ (fun q : Coord 2 => lam q + q 0) r := (hl r hr).add (differentiableAt_apply 0 r)
    have k : ∀ i : Fin 2, coordPartial i (fun q => lam q + q 0 - 2 * P q) r =
        coordPartial i lam r + (if i = 0 then 1 else 0) - 2 * coordPartial i P r := fun i => by
      rw [coordPartial_sub d1 (dP.const_mul 2), coordPartial_add (hl r hr) (differentiableAt_apply 0 r),
        coordPartial_coord, coordPartial_const_mul]
    refine ⟨?_, ?_⟩
    · rw [k, density_ernst dP (hR r hr).1 (hR r hr).2, (hL r hr).1]; simp
    · rw [k, flux_ernst dP (hR r hr).1 (hR r hr).2, (hL r hr).2]; simp

/-- **The Gowdy-to-Ernst transform of a vacuum space-time is vacuum.** -/
theorem ernst_isVacuum {P Q R lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V)
    (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hRc : ∀ r ∈ V, ContDiffAt ℝ 2 R r)
    (hl : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) (hR : IsErnstPotential P Q R V)
    (hvac : IsVacuum (gowdy P Q lam) (base ⁻¹' V)) :
    IsVacuum (gowdy (ernstP P) R (fun r => lam r + r 0 - 2 * P r)) (base ⁻¹' V) := by
  obtain ⟨hF, hL⟩ := (gowdy_isVacuum_iff hV hP hQ hl).1 hvac
  have hE : ∀ r ∈ V, ContDiffAt ℝ 2 (ernstP P) r := fun r hr => (contDiffAt_apply ℝ ℝ 0 r).sub (hP r hr)
  have hlam' : ∀ r ∈ V, ContDiffAt ℝ 2 (fun r => lam r + r 0 - 2 * P r) r := fun r hr =>
    ((hl r hr).add (contDiffAt_apply ℝ ℝ 0 r)).sub (contDiffAt_const.mul (hP r hr))
  exact (gowdy_isVacuum_iff hV hE hRc hlam').2
    (ernst_equations hV hP hQ (fun r hr => (hl r hr).differentiableAt (by norm_num)) hR hF hL)

/-- **The Gowdy-to-Ernst transformation exchanges the velocity with the gradient**: the new `P_τ` is `1 − P_τ`, and the new
`e^P Q_τ` is the old `e^P e^(−τ) Q_θ`. -/
theorem ernst_velocity {P Q R : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r)
    (h0 : coordPartial 0 R r = Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r) :
    coordPartial 0 (ernstP P) r = 1 - coordPartial 0 P r ∧
      Real.exp (ernstP P r) * coordPartial 0 R r = Real.exp (P r) * (Real.exp (-r 0) * coordPartial 1 Q r) := by
  refine ⟨by rw [ernstP_partial hP]; simp, ?_⟩
  rw [h0, exp_two_sub, show ernstP P r = -P r + -(-r 0) from by simp [ernstP]; ring, Real.exp_add, Real.exp_neg,
    Real.exp_neg (-r 0)]
  have hE := Real.exp_pos (P r)
  have hS := Real.exp_pos (-r 0)
  field_simp

/-! ## 2. The speed, and the isometries of the half-plane -/

/-- **The hyperbolic speed squared along `τ`**: `P_τ² + e^(2P) Q_τ²`, the length squared of the velocity of the point
`(Q, e^(−P))` in the metric `(dx² + dy²)/y²`. -/
def speedSq (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  coordPartial 0 P r ^ 2 + Real.exp (2 * P r) * coordPartial 0 Q r ^ 2

/-- `|cz + d|²` at the point `z = Q + i e^(−P)`. -/
def mobN (c d : ℝ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := (c * Q r + d) ^ 2 + (c * Real.exp (-P r)) ^ 2

/-- The field `P` of the image of `(P, Q)` under `z ↦ (az + b)/(cz + d)` (`ad − bc = 1`) or `z ↦ (a z̄ + b)/(c z̄ + d)`
(`ad − bc = −1`): `P + log |cz + d|²`. -/
def mobP (c d : ℝ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := P r + Real.log (mobN c d P Q r)

/-- The field `Q` of the image: `((aQ + b)(cQ + d) + ac e^(−2P))/|cz + d|²`. -/
def mobQ (a b c d : ℝ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  ((a * Q r + b) * (c * Q r + d) + a * c * Real.exp (-P r) ^ 2) / mobN c d P Q r

theorem mobN_pos {a b c d : ℝ} (h : (a * d - b * c) ^ 2 = 1) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    0 < mobN c d P Q r := by
  unfold mobN
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; norm_num at h
    simpa using sq_pos_of_ne_zero hd
  · have := Real.exp_pos (-P r)
    positivity

/-- **The relabellings of the torus are isometries of this kind**: `WallCrossing.relP`, `relQ` are `mobP`, `mobQ` of the
entries of the matrix. -/
theorem relP_eq_mob (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) :
    WallCrossing.relP B P Q = mobP (B.val 1 0) (B.val 1 1) P Q := rfl

theorem relQ_eq_mob (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) :
    WallCrossing.relQ B P Q = mobQ (B.val 0 0) (B.val 0 1) (B.val 1 0) (B.val 1 1) P Q := rfl

/-- The speed in the coordinates `x = Q`, `y = e^(−P)`: `(x_τ² + y_τ²)/y²`. -/
theorem speedSq_eq {P Q : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r) :
    speedSq P Q r = (coordPartial 0 Q r ^ 2 + coordPartial 0 (fun q => Real.exp (-P q)) r ^ 2) /
      Real.exp (-P r) ^ 2 := by
  have hn : DifferentiableAt ℝ (fun q => -P q) r := hP.neg
  rw [coordPartial_exp hn, coordPartial_neg, speedSq, exp_two, Real.exp_neg]
  have := Real.exp_pos (P r)
  field_simp
  ring

/-- The polynomial identity behind the invariance: `|w'|² |cz + d|⁴ = |z'|² |cz + d|²` for `w = (az + b)/(cz + d)`, written
with `N = |cz + d|²` and the numerator of `Re w`. -/
theorem mob_core (a b c d x y x' y' : ℝ) (h : (a * d - b * c) ^ 2 = 1) :
    ((a * x' * (c * x + d) + (a * x + b) * (c * x') + a * c * (2 * y * y')) * ((c * x + d) ^ 2 + (c * y) ^ 2) -
        ((a * x + b) * (c * x + d) + a * c * y ^ 2) * (2 * (c * x + d) * (c * x') + 2 * (c * y) * (c * y'))) ^ 2 +
      (y' * ((c * x + d) ^ 2 + (c * y) ^ 2) - y * (2 * (c * x + d) * (c * x') + 2 * (c * y) * (c * y'))) ^ 2 =
    ((c * x + d) ^ 2 + (c * y) ^ 2) ^ 2 * (x' ^ 2 + y' ^ 2) := by
  linear_combination (((c * x + d) ^ 2 + (c * y) ^ 2) ^ 2 * (x' ^ 2 + y' ^ 2) -
    (2 * c ^ 2 * x * y * x' - c ^ 2 * x ^ 2 * y' + c ^ 2 * y ^ 2 * y' + 2 * c * d * y * x' - 2 * c * d * x * y' -
      d ^ 2 * y') ^ 2) * h

/-- **The speed is unchanged by every isometry of the half-plane.** For `(ad − bc)² = 1`, the image of `(P, Q)` under
`z ↦ (az + b)/(cz + d)` (or its reflection when `ad − bc = −1`) has the same `P_τ² + e^(2P) Q_τ²` at every point where
`P`, `Q` are differentiable. -/
theorem speedSq_mob {a b c d : ℝ} (h : (a * d - b * c) ^ 2 = 1) {P Q : Coord 2 → ℝ} {r : Coord 2}
    (hP : DifferentiableAt ℝ P r) (hQ : DifferentiableAt ℝ Q r) :
    speedSq (mobP c d P Q) (mobQ a b c d P Q) r = speedSq P Q r := by
  have hy : DifferentiableAt ℝ (fun q => Real.exp (-P q)) r := hP.neg.exp
  have hN : DifferentiableAt ℝ (mobN c d P Q) r :=
    (((hQ.const_mul c).add_const d).pow 2).add ((hy.const_mul c).pow 2)
  have Npos := mobN_pos h P Q
  have hnum : DifferentiableAt ℝ (fun q => (a * Q q + b) * (c * Q q + d) + a * c * Real.exp (-P q) ^ 2) r :=
    (((hQ.const_mul a).add_const b).mul ((hQ.const_mul c).add_const d)).add ((hy.pow 2).const_mul (a * c))
  have hmP : DifferentiableAt ℝ (mobP c d P Q) r := hP.add (hN.log (Npos r).ne')
  have e1 : (fun q => Real.exp (-mobP c d P Q q)) = fun q => Real.exp (-P q) / mobN c d P Q q := by
    funext q
    rw [mobP, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (Npos q), div_eq_mul_inv]
  have e2 : Real.exp (-mobP c d P Q r) = Real.exp (-P r) / mobN c d P Q r := congrFun e1 r
  have d1 : DifferentiableAt ℝ (fun q => c * Q q + d) r := (hQ.const_mul c).add_const d
  have d2 : DifferentiableAt ℝ (fun q => c * Real.exp (-P q)) r := hy.const_mul c
  have d1s : DifferentiableAt ℝ (fun q => (c * Q q + d) ^ 2) r := d1.pow 2
  have d2s : DifferentiableAt ℝ (fun q => (c * Real.exp (-P q)) ^ 2) r := d2.pow 2
  have d3 : DifferentiableAt ℝ (fun q => a * Q q + b) r := (hQ.const_mul a).add_const b
  have d4 : DifferentiableAt ℝ (fun q => (a * Q q + b) * (c * Q q + d)) r := d3.mul d1
  have d5 : DifferentiableAt ℝ (fun q => Real.exp (-P q) ^ 2) r := hy.pow 2
  have d6 : DifferentiableAt ℝ (fun q => a * c * Real.exp (-P q) ^ 2) r := d5.const_mul (a * c)
  have dQc : DifferentiableAt ℝ (fun q => c * Q q) r := hQ.const_mul c
  have dQa : DifferentiableAt ℝ (fun q => a * Q q) r := hQ.const_mul a
  have pN : coordPartial 0 (mobN c d P Q) r = 2 * (c * Q r + d) * (c * coordPartial 0 Q r) +
      2 * (c * Real.exp (-P r)) * (c * coordPartial 0 (fun q => Real.exp (-P q)) r) := by
    unfold mobN
    rw [coordPartial_add d1s d2s, coordPartial_pow d1, coordPartial_pow d2,
      coordPartial_add dQc (differentiableAt_const _), coordPartial_const, coordPartial_const_mul,
      coordPartial_const_mul]
    push_cast; ring
  have pnum : coordPartial 0 (fun q => (a * Q q + b) * (c * Q q + d) + a * c * Real.exp (-P q) ^ 2) r =
      a * coordPartial 0 Q r * (c * Q r + d) + (a * Q r + b) * (c * coordPartial 0 Q r) +
        a * c * (2 * Real.exp (-P r) * coordPartial 0 (fun q => Real.exp (-P q)) r) := by
    rw [coordPartial_add d4 d6, coordPartial_mul d3 d1, coordPartial_const_mul, coordPartial_pow hy,
      coordPartial_add dQa (differentiableAt_const _), coordPartial_add dQc (differentiableAt_const _),
      coordPartial_const, coordPartial_const_mul, coordPartial_const_mul]
    simp only [coordPartial_const]; push_cast; ring
  rw [speedSq_eq hmP, speedSq_eq hP, e1, e2, coordPartial_div hy hN (Npos r).ne']
  unfold mobQ
  rw [coordPartial_div hnum hN (Npos r).ne', pN, pnum]
  have hc := mob_core a b c d (Q r) (Real.exp (-P r)) (coordPartial 0 Q r)
    (coordPartial 0 (fun q => Real.exp (-P q)) r) h
  have hN' : mobN c d P Q r = (c * Q r + d) ^ 2 + (c * Real.exp (-P r)) ^ 2 := rfl
  have hy0 := Real.exp_pos (-P r)
  have hN0 := Npos r
  rw [hN'] at hN0
  rw [hN']
  generalize (c * Q r + d) ^ 2 + (c * Real.exp (-P r)) ^ 2 = N at hc hN0 ⊢
  generalize Real.exp (-P r) = y at hc hy0 ⊢
  generalize coordPartial 0 Q r = x' at hc ⊢
  generalize coordPartial 0 (fun q => Real.exp (-P q)) r = y' at hc ⊢
  have key : ((((a * x' * (c * Q r + d) + (a * Q r + b) * (c * x') + a * c * (2 * y * y')) * N -
        ((a * Q r + b) * (c * Q r + d) + a * c * y ^ 2) * (2 * (c * Q r + d) * (c * x') + 2 * (c * y) * (c * y'))) /
          N ^ 2) ^ 2 + ((y' * N - y * (2 * (c * Q r + d) * (c * x') + 2 * (c * y) * (c * y'))) / N ^ 2) ^ 2) /
        (y / N) ^ 2 = (N ^ 2 * (x' ^ 2 + y' ^ 2)) / (N ^ 2 * y ^ 2) := by
    rw [← hc]; field_simp
  rw [key]
  field_simp

/-- **Every relabelling of the two cycles of the torus keeps the speed.** -/
theorem speedSq_rel (B : GL (Fin 2) ℤ) {P Q : Coord 2 → ℝ} {r : Coord 2} (hP : DifferentiableAt ℝ P r)
    (hQ : DifferentiableAt ℝ Q r) :
    speedSq (WallCrossing.relP B P Q) (WallCrossing.relQ B P Q) r = speedSq P Q r := by
  rw [relP_eq_mob, relQ_eq_mob]
  exact speedSq_mob (WallCrossing.real_det_sq B) hP hQ

/-- The exchange of the two cycles, `z ↦ 1/z̄`, on the fields. -/
theorem relP_swap (P Q : Coord 2 → ℝ) (r : Coord 2) :
    WallCrossing.relP WallCrossing.swapZ P Q r = P r + Real.log (Q r ^ 2 + Real.exp (-P r) ^ 2) := by
  simp [WallCrossing.relP, WallCrossing.relN, WallCrossing.swapZ]

theorem relQ_swap (P Q : Coord 2 → ℝ) (r : Coord 2) :
    WallCrossing.relQ WallCrossing.swapZ P Q r = Q r / (Q r ^ 2 + Real.exp (-P r) ^ 2) := by
  simp [WallCrossing.relQ, WallCrossing.relN, WallCrossing.swapZ]

/-- **The exchange is an involution**: exchanging the cycles twice gives back the fields. -/
theorem swap_swap (P Q : Coord 2 → ℝ) :
    WallCrossing.relP WallCrossing.swapZ (WallCrossing.relP WallCrossing.swapZ P Q)
        (WallCrossing.relQ WallCrossing.swapZ P Q) = P ∧
      WallCrossing.relQ WallCrossing.swapZ (WallCrossing.relP WallCrossing.swapZ P Q)
        (WallCrossing.relQ WallCrossing.swapZ P Q) = Q := by
  have key : ∀ r, (WallCrossing.relQ WallCrossing.swapZ P Q r) ^ 2 +
      Real.exp (-WallCrossing.relP WallCrossing.swapZ P Q r) ^ 2 = (Q r ^ 2 + Real.exp (-P r) ^ 2)⁻¹ := by
    intro r
    have hN : 0 < Q r ^ 2 + Real.exp (-P r) ^ 2 := by have := Real.exp_pos (-P r); positivity
    rw [relQ_swap, relP_swap, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hN]
    field_simp
  refine ⟨funext fun r => ?_, funext fun r => ?_⟩
  · rw [relP_swap, key, Real.log_inv, relP_swap]; ring
  · have hN : 0 < Q r ^ 2 + Real.exp (-P r) ^ 2 := by have := Real.exp_pos (-P r); positivity
    rw [relQ_swap, key, relQ_swap]
    field_simp

/-! ## 3. From Kasner to a spike: two exchanges and two Gowdy-to-Ernst steps -/

section chain

variable (v : ℝ)

/-- `e^(−vτ)`. -/
def ea (t : ℝ) : ℝ := Real.exp (-(v * t))

/-- `e^(−(1−v)τ)`. -/
def eb (t : ℝ) : ℝ := Real.exp (-((1 - v) * t))

theorem ea_pos (t : ℝ) : 0 < ea v t := Real.exp_pos _
theorem eb_pos (t : ℝ) : 0 < eb v t := Real.exp_pos _

theorem hasDerivAt_ea (t : ℝ) : HasDerivAt (ea v) (-v * ea v t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(v * s)) (-v) t :=
    (((hasDerivAt_id' t).const_mul v).fun_neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by rw [ea]; ring)

theorem hasDerivAt_eb (t : ℝ) : HasDerivAt (eb v) (-(1 - v) * eb v t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -((1 - v) * s)) (-(1 - v)) t :=
    (((hasDerivAt_id' t).const_mul (1 - v)).fun_neg).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by rw [eb]; ring)

theorem contDiff_ea {m : WithTop ℕ∞} : ContDiff ℝ m (ea v) := (contDiff_const.mul contDiff_id).neg.exp
theorem contDiff_eb {m : WithTop ℕ∞} : ContDiff ℝ m (eb v) := (contDiff_const.mul contDiff_id).neg.exp

/-- `e^(−τ) = e^(−vτ) e^(−(1−v)τ)`. -/
theorem ea_mul_eb (t : ℝ) : ea v t * eb v t = Real.exp (-t) := by
  rw [ea, eb, ← Real.exp_add]; congr 1; ring

/-- **Kasner**, with `Q` moved to `1`: `P = vτ`, `Q = 1`, `λ = v²τ`. -/
def kasP : Coord 2 → ℝ := fun r => v * r 0
/-- The field `Q = 1`. -/
def kasQ : Coord 2 → ℝ := fun _ => 1
/-- The field `λ = v²τ`. -/
def kasL : Coord 2 → ℝ := fun r => v ^ 2 * r 0

/-- Step 1, the exchange of the cycles of Kasner. -/
def oneP : Coord 2 → ℝ := WallCrossing.relP WallCrossing.swapZ (kasP v) kasQ
/-- Step 1, its `Q`. -/
def oneQ : Coord 2 → ℝ := WallCrossing.relQ WallCrossing.swapZ (kasP v) kasQ

/-- **Step 2, the Taub solution**: the Gowdy-to-Ernst transform of step 1, with the potential `2vθ`. -/
def taubP : Coord 2 → ℝ := ernstP (oneP v)
/-- The Ernst potential `2vθ`. -/
def taubQ : Coord 2 → ℝ := fun r => 2 * v * r 1
/-- The `λ` of the Taub solution. -/
def taubL : Coord 2 → ℝ := fun r => kasL v r + r 0 - 2 * oneP v r

/-- **Step 3, the false spike**: the Taub solution with its two cycles exchanged. -/
def falseP : Coord 2 → ℝ := WallCrossing.relP WallCrossing.swapZ (taubP v) (taubQ v)
/-- The false spike's `Q`. -/
def falseQ : Coord 2 → ℝ := WallCrossing.relQ WallCrossing.swapZ (taubP v) (taubQ v)

/-- **The spike's `Q`**: the Ernst potential of the false spike, `2vθ²((1−v) + (1+v)e^(−2vτ))/(1 + e^(−2vτ)) − v e^(−2τ)`. -/
def spikeQ : Coord 2 → ℝ := fun r =>
  2 * v * r 1 ^ 2 * ((1 - v) + (1 + v) * ea v (r 0) ^ 2) / (1 + ea v (r 0) ^ 2) - v * (ea v (r 0) * eb v (r 0)) ^ 2

/-- **Step 4, the true spike**: the Gowdy-to-Ernst transform of the false spike. -/
def spikeP : Coord 2 → ℝ := ernstP (falseP v)
/-- The spike's `λ`. -/
def spikeL : Coord 2 → ℝ := fun r => taubL v r + r 0 - 2 * falseP v r

/-- `4v²θ² + e^(−2(1−v)τ)(1 + e^(−2vτ))²`, the `|z|²` of the Taub solution. -/
def sN (r : Coord 2) : ℝ := (2 * v * r 1) ^ 2 + (eb v (r 0) * (1 + ea v (r 0) ^ 2)) ^ 2

theorem sN_pos (r : Coord 2) : 0 < sN v r := by
  have := eb_pos v (r 0); unfold sN; positivity

/-! ### Closed forms -/

theorem oneP_eq (r : Coord 2) : oneP v r = v * r 0 + Real.log (1 + ea v (r 0) ^ 2) := by
  simp only [oneP, relP_swap, kasP, kasQ, one_pow, ea]

theorem oneQ_eq (r : Coord 2) : oneQ v r = 1 / (1 + ea v (r 0) ^ 2) := by
  simp only [oneQ, relQ_swap, kasP, kasQ, one_pow, ea]

theorem taubP_eq (r : Coord 2) : taubP v r = r 0 - (v * r 0 + Real.log (1 + ea v (r 0) ^ 2)) := by
  simp only [taubP, ernstP, oneP_eq]

theorem exp_neg_taubP (r : Coord 2) : Real.exp (-taubP v r) = eb v (r 0) * (1 + ea v (r 0) ^ 2) := by
  have h : 0 < 1 + ea v (r 0) ^ 2 := by positivity
  rw [taubP_eq, show -(r 0 - (v * r 0 + Real.log (1 + ea v (r 0) ^ 2))) =
    -((1 - v) * r 0) + Real.log (1 + ea v (r 0) ^ 2) by ring, Real.exp_add, Real.exp_log h, eb]

theorem falseP_eq (r : Coord 2) : falseP v r = taubP v r + Real.log (sN v r) := by
  simp only [falseP, relP_swap, exp_neg_taubP, sN, taubQ]

theorem falseQ_eq (r : Coord 2) : falseQ v r = 2 * v * r 1 / sN v r := by
  simp only [falseQ, relQ_swap, exp_neg_taubP, sN, taubQ]

theorem spikeP_eq (r : Coord 2) :
    spikeP v r = v * r 0 + Real.log (1 + ea v (r 0) ^ 2) - Real.log (sN v r) := by
  simp only [spikeP, ernstP, falseP_eq, taubP_eq]; ring

/-! ### Smoothness -/

theorem contDiff_kasP {m : WithTop ℕ∞} : ContDiff ℝ m (kasP v) := contDiff_const.mul (contDiff_apply ℝ ℝ 0)
theorem contDiff_kasL {m : WithTop ℕ∞} : ContDiff ℝ m (kasL v) := contDiff_const.mul (contDiff_apply ℝ ℝ 0)
theorem contDiff_taubQ {m : WithTop ℕ∞} : ContDiff ℝ m (taubQ v) := contDiff_const.mul (contDiff_apply ℝ ℝ 1)

theorem contDiffAt_oneP {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (oneP v) r :=
  WallCrossing.contDiffAt_relP _ (contDiff_kasP v).contDiffAt contDiffAt_const
theorem contDiffAt_oneQ {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (oneQ v) r :=
  WallCrossing.contDiffAt_relQ _ (contDiff_kasP v).contDiffAt contDiffAt_const
theorem contDiffAt_taubP {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (taubP v) r :=
  (contDiffAt_apply ℝ ℝ 0 r).sub (contDiffAt_oneP v r)
theorem contDiffAt_taubL {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (taubL v) r :=
  (((contDiff_kasL v).contDiffAt).add (contDiffAt_apply ℝ ℝ 0 r)).sub (contDiffAt_const.mul (contDiffAt_oneP v r))
theorem contDiffAt_falseP {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (falseP v) r :=
  WallCrossing.contDiffAt_relP _ (contDiffAt_taubP v r) (contDiff_taubQ v).contDiffAt
theorem contDiffAt_falseQ {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (falseQ v) r :=
  WallCrossing.contDiffAt_relQ _ (contDiffAt_taubP v r) (contDiff_taubQ v).contDiffAt
theorem contDiff_spikeQ {m : WithTop ℕ∞} : ContDiff ℝ m (spikeQ v) := by
  have ha : ContDiff ℝ m fun r : Coord 2 => ea v (r 0) := contDiff_time (contDiff_ea v)
  have hb : ContDiff ℝ m fun r : Coord 2 => eb v (r 0) := contDiff_time (contDiff_eb v)
  exact (((contDiff_const.mul ((contDiff_apply ℝ ℝ 1).pow 2)).mul (contDiff_const.add (contDiff_const.mul (ha.pow 2)))).div
    (contDiff_const.add (ha.pow 2)) fun r => by positivity).sub (contDiff_const.mul ((ha.mul hb).pow 2))
theorem contDiffAt_spikeP {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (spikeP v) r :=
  (contDiffAt_apply ℝ ℝ 0 r).sub (contDiffAt_falseP v r)
theorem contDiffAt_spikeL {m : WithTop ℕ∞} (r : Coord 2) : ContDiffAt ℝ m (spikeL v) r :=
  ((contDiffAt_taubL v r).add (contDiffAt_apply ℝ ℝ 0 r)).sub (contDiffAt_const.mul (contDiffAt_falseP v r))

/-! ### Kasner -/

theorem kas_equations : FieldEquations (kasP v) kasQ univ ∧ LambdaEquations (kasP v) kasQ (kasL v) univ := by
  have d : ∀ (c : ℝ), deriv (fun t : ℝ => c * t) = fun _ => c := fun c => funext fun t => by simp
  have e0 : ∀ c : ℝ, ∀ i, coordPartial i (fun r : Coord 2 => c * r 0) = fun _ => if i = 0 then c else 0 :=
    fun c i => by rw [Gowdy.coordPartial_time (fun t => c * t) i, d]
  have e1 : ∀ i, coordPartial i (fun _ : Coord 2 => (1 : ℝ)) = fun _ => 0 := fun i => funext fun r => coordPartial_const _ _ _
  have kP : kasP v = fun r : Coord 2 => v * r 0 := rfl
  have kQ : kasQ = fun _ : Coord 2 => (1 : ℝ) := rfl
  have kL : kasL v = fun r : Coord 2 => v ^ 2 * r 0 := rfl
  refine ⟨fun r _ => ?_, fun r _ => ?_⟩
  · simp only [waveP, waveQ, kP, kQ, e0, e1, coordPartial_const]; simp
  · simp only [density, flux, kP, kQ, kL, e0, e1]; simp

/-! ### The first Ernst potential, `2vθ` -/

theorem exp_mul_ea (t : ℝ) : Real.exp (v * t) * ea v t = 1 := by
  rw [ea, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem exp_two_oneP (r : Coord 2) :
    Real.exp (2 * oneP v r) = (Real.exp (v * r 0) * (1 + ea v (r 0) ^ 2)) ^ 2 := by
  have h : 0 < 1 + ea v (r 0) ^ 2 := by positivity
  rw [oneP_eq, exp_two, Real.exp_add, Real.exp_log h]

theorem pot_one : IsErnstPotential (oneP v) (oneQ v) (taubQ v) univ := by
  intro r _
  have eQ : oneQ v = fun r => (fun t => 1 / (1 + ea v t ^ 2)) (r 0) := funext (oneQ_eq v)
  have hpos : 1 + ea v (r 0) ^ 2 ≠ 0 := by positivity
  have hg : HasDerivAt (fun t => 1 / (1 + ea v t ^ 2)) (2 * v * ea v (r 0) ^ 2 / (1 + ea v (r 0) ^ 2) ^ 2) (r 0) := by
    have h := ((hasDerivAt_ea v (r 0)).pow 2).const_add 1
    exact ((hasDerivAt_const (r 0) (1 : ℝ)).div h hpos).congr_deriv (by
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, pow_one]
      field_simp; ring)
  have d0 : coordPartial 0 (oneQ v) r = 2 * v * ea v (r 0) ^ 2 / (1 + ea v (r 0) ^ 2) ^ 2 := by
    rw [eQ, Gowdy.coordPartial_time (fun t => 1 / (1 + ea v t ^ 2))]; exact (if_pos rfl).trans hg.deriv
  have d1 : coordPartial 1 (oneQ v) r = 0 := by rw [eQ, Gowdy.coordPartial_time (fun t => 1 / (1 + ea v t ^ 2))]; simp
  have eT : taubQ v = fun q : Coord 2 => 2 * v * q 1 := rfl
  have t1 : coordPartial 1 (taubQ v) r = 2 * v := by
    rw [eT, coordPartial_const_mul (2 * v) (fun q : Coord 2 => q 1), coordPartial_coord]; simp
  have t0 : coordPartial 0 (taubQ v) r = 0 := by
    rw [eT, coordPartial_const_mul (2 * v) (fun q : Coord 2 => q 1), coordPartial_coord]; simp
  refine ⟨?_, ?_⟩
  · rw [t1, d0, exp_two_oneP]
    have hE := exp_mul_ea v (r 0)
    have : (Real.exp (v * r 0) * (1 + ea v (r 0) ^ 2)) ^ 2 * (2 * v * ea v (r 0) ^ 2 / (1 + ea v (r 0) ^ 2) ^ 2) =
        2 * v * (Real.exp (v * r 0) * ea v (r 0)) ^ 2 := by field_simp
    rw [this, hE]; ring
  · rw [t0, d1, mul_zero]

/-! ### The second Ernst potential, the spike's `Q` -/

theorem exp_two_falseP (r : Coord 2) :
    Real.exp (2 * falseP v r) = sN v r ^ 2 / (eb v (r 0) * (1 + ea v (r 0) ^ 2)) ^ 2 := by
  rw [falseP_eq, show 2 * (taubP v r + Real.log (sN v r)) = -(2 * -taubP v r) + 2 * Real.log (sN v r) by ring,
    Real.exp_add, Real.exp_neg, exp_two, exp_two, Real.exp_log (sN_pos v r), exp_neg_taubP, div_eq_mul_inv]
  ring

theorem falseQ_line_tau (θ t : ℝ) :
    HasDerivAt (fun s => falseQ v (pt s θ))
      (4 * v * θ * eb v t ^ 2 * (1 + ea v t ^ 2) * ((1 - v) * (1 + ea v t ^ 2) + 2 * v * ea v t ^ 2) /
        sN v (pt t θ) ^ 2) t := by
  have e : (fun s => falseQ v (pt s θ)) =
      fun s => 2 * v * θ / ((2 * v * θ) ^ 2 + (eb v s * (1 + ea v s ^ 2)) ^ 2) := by
    funext s; rw [falseQ_eq]; simp [sN]
  rw [e]
  have hD : (2 * v * θ) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2 ≠ 0 := by
    have := sN_pos v (pt t θ); simp [sN] at this; exact this.ne'
  have h1 := ((hasDerivAt_eb v t).mul (((hasDerivAt_ea v t).pow 2).const_add 1)).pow 2
  have h2 := (hasDerivAt_const t (2 * v * θ)).div (h1.const_add ((2 * v * θ) ^ 2)) hD
  refine h2.congr_deriv ?_
  simp only [sN, pt_zero, pt_one, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem falseQ_line_theta (θ t : ℝ) :
    HasDerivAt (fun y => falseQ v (pt t y))
      (2 * v * (sN v (pt t θ) - 8 * v ^ 2 * θ ^ 2) / sN v (pt t θ) ^ 2) θ := by
  have e : (fun y => falseQ v (pt t y)) =
      fun y => 2 * v * y / ((2 * v * y) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2) := by
    funext y; rw [falseQ_eq]; simp [sN]
  rw [e]
  have hD : (2 * v * θ) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2 ≠ 0 := by
    have := sN_pos v (pt t θ); simp [sN] at this; exact this.ne'
  have h1 := (((hasDerivAt_id' θ).const_mul (2 * v)).pow 2).add_const ((eb v t * (1 + ea v t ^ 2)) ^ 2)
  have h2 := ((hasDerivAt_id' θ).const_mul (2 * v)).div h1 hD
  refine h2.congr_deriv ?_
  simp only [sN, pt_zero, pt_one, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem spikeQ_line_tau (θ t : ℝ) :
    HasDerivAt (fun s => spikeQ v (pt s θ))
      (-(8 * v ^ 3 * θ ^ 2 * ea v t ^ 2) / (1 + ea v t ^ 2) ^ 2 + 2 * v * (ea v t * eb v t) ^ 2) t := by
  have e : (fun s => spikeQ v (pt s θ)) = fun s =>
      2 * v * θ ^ 2 * ((1 - v) + (1 + v) * ea v s ^ 2) / (1 + ea v s ^ 2) - v * (ea v s * eb v s) ^ 2 := by
    funext s; simp [spikeQ]
  rw [e]
  have hpos : 1 + ea v t ^ 2 ≠ 0 := by positivity
  have ha2 := (hasDerivAt_ea v t).pow 2
  have h1 := ((ha2.const_mul (1 + v)).const_add (1 - v)).const_mul (2 * v * θ ^ 2)
  have h2 := h1.div (ha2.const_add 1) hpos
  have h3 := (((hasDerivAt_ea v t).mul (hasDerivAt_eb v t)).pow 2).const_mul v
  refine (h2.sub h3).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem spikeQ_line_theta (θ t : ℝ) :
    HasDerivAt (fun y => spikeQ v (pt t y))
      (4 * v * θ * ((1 - v) + (1 + v) * ea v t ^ 2) / (1 + ea v t ^ 2)) θ := by
  have e : (fun y => spikeQ v (pt t y)) = fun y =>
      2 * v * y ^ 2 * ((1 - v) + (1 + v) * ea v t ^ 2) / (1 + ea v t ^ 2) - v * (ea v t * eb v t) ^ 2 := by
    funext y; simp [spikeQ]
  rw [e]
  have h1 := ((((hasDerivAt_id' θ).pow 2).const_mul (2 * v)).mul_const ((1 - v) + (1 + v) * ea v t ^ 2)).div_const
    (1 + ea v t ^ 2)
  refine (h1.sub_const (v * (ea v t * eb v t) ^ 2)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem partials_of_lines {F : Coord 2 → ℝ} {r : Coord 2} {a b : ℝ} (hF : DifferentiableAt ℝ F r)
    (h0 : ∀ θ t, r = pt t θ → HasDerivAt (fun s => F (pt s θ)) a t)
    (h1 : ∀ θ t, r = pt t θ → HasDerivAt (fun y => F (pt t y)) b θ) :
    coordPartial 0 F r = a ∧ coordPartial 1 F r = b :=
  coordPartial_of_lines hF (h0 (r 1) (r 0) (pt_eta r).symm) (h1 (r 1) (r 0) (pt_eta r).symm)

theorem pot_three : IsErnstPotential (falseP v) (falseQ v) (spikeQ v) univ := by
  intro r _
  obtain ⟨q0, q1⟩ := coordPartial_of_lines ((contDiffAt_falseQ (m := 1) v r).differentiableAt (by norm_num))
    (falseQ_line_tau v (r 1) (r 0)) (falseQ_line_theta v (r 1) (r 0))
  obtain ⟨s0, s1⟩ := coordPartial_of_lines ((contDiff_spikeQ (m := 1) v).contDiffAt.differentiableAt (by norm_num))
    (spikeQ_line_tau v (r 1) (r 0)) (spikeQ_line_theta v (r 1) (r 0))
  rw [pt_eta] at q0 q1
  have hb := eb_pos v (r 0)
  have ha := ea_pos v (r 0)
  have hN := sN_pos v r
  have hab := ea_mul_eb v (r 0)
  have hsN : sN v r = (2 * v * r 1) ^ 2 + (eb v (r 0) * (1 + ea v (r 0) ^ 2)) ^ 2 := rfl
  refine ⟨?_, ?_⟩
  · rw [s1, q0, exp_two_falseP]
    field_simp
    ring
  · have hx : Real.exp (2 * falseP v r - 2 * r 0) = Real.exp (2 * falseP v r) * (ea v (r 0) * eb v (r 0)) ^ 2 := by
      rw [show 2 * falseP v r - 2 * r 0 = 2 * falseP v r + -2 * r 0 by ring, Real.exp_add, hab, exp_neg_two]
    rw [s0, q1, hx, exp_two_falseP, hsN]
    field_simp
    ring

/-! ### The four space-times are vacuum -/

theorem one_equations : FieldEquations (oneP v) (oneQ v) univ ∧ LambdaEquations (oneP v) (oneQ v) (kasL v) univ :=
  (WallCrossing.rel_equations_iff _ isOpen_univ (fun _ _ => (contDiff_kasP v).contDiffAt)
    (fun _ _ => contDiffAt_const) (fun _ _ => (contDiff_kasL v).contDiffAt)).2 (kas_equations v)

theorem taub_equations :
    FieldEquations (taubP v) (taubQ v) univ ∧ LambdaEquations (taubP v) (taubQ v) (taubL v) univ :=
  ernst_equations isOpen_univ (fun r _ => contDiffAt_oneP v r) (fun r _ => contDiffAt_oneQ v r)
    (fun r _ => (contDiff_kasL (m := 1) v).differentiable one_ne_zero r) (pot_one v) (one_equations v).1 (one_equations v).2

theorem false_equations :
    FieldEquations (falseP v) (falseQ v) univ ∧ LambdaEquations (falseP v) (falseQ v) (taubL v) univ :=
  (WallCrossing.rel_equations_iff _ isOpen_univ (fun r _ => contDiffAt_taubP v r)
    (fun _ _ => (contDiff_taubQ v).contDiffAt) (fun r _ => contDiffAt_taubL v r)).2 (taub_equations v)

theorem spike_equations :
    FieldEquations (spikeP v) (spikeQ v) univ ∧ LambdaEquations (spikeP v) (spikeQ v) (spikeL v) univ :=
  ernst_equations isOpen_univ (fun r _ => contDiffAt_falseP v r) (fun r _ => contDiffAt_falseQ v r)
    (fun r _ => (contDiffAt_taubL (m := 1) v r).differentiableAt (by norm_num)) (pot_three v)
    (false_equations v).1 (false_equations v).2

/-- **The Taub solution in the Gowdy chart is vacuum**, for every `v`, on all of `ℝ⁴`. -/
theorem taub_isVacuum : IsVacuum (gowdy (taubP v) (taubQ v) (taubL v)) univ := by
  simpa using (gowdy_isVacuum_iff isOpen_univ (fun r _ => contDiffAt_taubP v r) (fun r _ => (contDiff_taubQ v).contDiffAt)
    (fun r _ => contDiffAt_taubL v r)).2 (taub_equations v)

/-- **The false spike is vacuum**, for every `v`, on all of `ℝ⁴`. -/
theorem false_isVacuum : IsVacuum (gowdy (falseP v) (falseQ v) (taubL v)) univ := by
  simpa using (gowdy_isVacuum_iff isOpen_univ (fun r _ => contDiffAt_falseP v r) (fun r _ => contDiffAt_falseQ v r)
    (fun r _ => contDiffAt_taubL v r)).2 (false_equations v)

/-- **The spike space-time solves Einstein's vacuum equations**, for every `v`, on all of `ℝ⁴`. -/
theorem spike_isVacuum : IsVacuum (gowdy (spikeP v) (spikeQ v) (spikeL v)) univ := by
  simpa using (gowdy_isVacuum_iff isOpen_univ (fun r _ => contDiffAt_spikeP v r)
    (fun r _ => (contDiff_spikeQ v).contDiffAt) (fun r _ => contDiffAt_spikeL v r)).2 (spike_equations v)

/-- **The false spike is the Taub space-time with its two cycles exchanged**: its metric is the pullback of the Taub metric
through `(τ, θ, σ, δ) ↦ (τ, θ, δ, σ)`. -/
theorem false_eq_pullback :
    pullback (WallCrossing.cycleChart WallCrossing.swapZ) (gowdy (taubP v) (taubQ v) (taubL v)) =
      gowdy (falseP v) (falseQ v) (taubL v) := by
  rw [WallCrossing.pullback_cycleChart, WallCrossing.flip_swapZ]; rfl

end chain

/-! ## 4. The velocity of the spike, the false spike, and the Taub solution -/

section limits

variable (v : ℝ)

/-- The spike's `P_τ` in the variables `a = e^(−vτ)`, `b = e^(−(1−v)τ)`. -/
def velF (a b θ : ℝ) : ℝ :=
  v - 2 * v * a ^ 2 / (1 + a ^ 2) +
    2 * b ^ 2 * (1 + a ^ 2) * ((1 - v) * (1 + a ^ 2) + 2 * v * a ^ 2) / ((2 * v * θ) ^ 2 + (b * (1 + a ^ 2)) ^ 2)

/-- The spike's `e^P Q_τ` in the same variables. -/
def velQF (a b θ : ℝ) : ℝ :=
  (-(8 * v ^ 3 * θ ^ 2 * a) / (1 + a ^ 2) + 2 * v * a * b ^ 2 * (1 + a ^ 2)) / ((2 * v * θ) ^ 2 + (b * (1 + a ^ 2)) ^ 2)

theorem spikeP_line_tau (θ t : ℝ) :
    HasDerivAt (fun s => spikeP v (pt s θ)) (velF v (ea v t) (eb v t) θ) t := by
  have e : (fun s => spikeP v (pt s θ)) = fun s =>
      v * s + Real.log (1 + ea v s ^ 2) - Real.log ((2 * v * θ) ^ 2 + (eb v s * (1 + ea v s ^ 2)) ^ 2) := by
    funext s; rw [spikeP_eq]; simp [sN]
  rw [e]
  have h1p : 0 < 1 + ea v t ^ 2 := by positivity
  have hD : 0 < (2 * v * θ) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2 := by have := eb_pos v t; positivity
  have ha2 := ((hasDerivAt_ea v t).pow 2).const_add 1
  have hl1 := ha2.log h1p.ne'
  have hD' := (((hasDerivAt_eb v t).mul ha2).pow 2).const_add ((2 * v * θ) ^ 2)
  have hl2 := hD'.log hD.ne'
  refine ((((hasDerivAt_id' t).const_mul v).add hl1).sub hl2).congr_deriv ?_
  simp only [velF, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- **The spike's velocity `P_τ`**, in closed form. -/
theorem spike_dtau (θ t : ℝ) : coordPartial 0 (spikeP v) (pt t θ) = velF v (ea v t) (eb v t) θ :=
  (hasDerivAt_tau ((contDiffAt_spikeP (m := 1) v _).differentiableAt one_ne_zero)).unique (spikeP_line_tau v θ t)

/-- **The spike's `e^P Q_τ`**, in closed form. -/
theorem spike_dtauQ (θ t : ℝ) :
    Real.exp (spikeP v (pt t θ)) * coordPartial 0 (spikeQ v) (pt t θ) = velQF v (ea v t) (eb v t) θ := by
  have hq := (hasDerivAt_tau ((contDiff_spikeQ (m := 1) v).contDiffAt.differentiableAt one_ne_zero)).unique
    (spikeQ_line_tau v θ t)
  rw [hq, spikeP_eq, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (sN_pos v _)]
  have hE := exp_mul_ea v t
  have ha := ea_pos v t
  have hb := eb_pos v t
  have hN := sN_pos v (pt t θ)
  have hsN : sN v (pt t θ) = (2 * v * θ) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2 := by simp [sN]
  have hx : Real.exp (v * t) = (ea v t)⁻¹ := eq_inv_of_mul_eq_one_left hE
  simp only [pt_zero, velQF, hx, ← hsN]
  field_simp

theorem speedSq_spike (θ t : ℝ) :
    speedSq (spikeP v) (spikeQ v) (pt t θ) = velF v (ea v t) (eb v t) θ ^ 2 + velQF v (ea v t) (eb v t) θ ^ 2 := by
  rw [speedSq, ← spike_dtau, ← spike_dtauQ, exp_two]; ring

theorem tendsto_ea (hv : 0 < v) : Tendsto (ea v) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hv)

theorem tendsto_eb (hv : v < 1) : Tendsto (eb v) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.2 hv))

/-- **The asymptotic velocity of the spike**: `2 − v` at the point `θ = 0`, `v` everywhere else. -/
def spikeVel (θ : ℝ) : ℝ := if θ = 0 then 2 - v else v

theorem velF_zero {a b : ℝ} (hb : b ≠ 0) : velF v a b 0 = 2 - v + 2 * v * a ^ 2 / (1 + a ^ 2) := by
  have : 0 < 1 + a ^ 2 := by positivity
  unfold velF; field_simp; ring

theorem velQF_zero {a b : ℝ} (hb : b ≠ 0) : velQF v a b 0 = 2 * v * a / (1 + a ^ 2) := by
  have : 0 < 1 + a ^ 2 := by positivity
  unfold velQF; field_simp; ring

theorem tendsto_velF (hv0 : 0 < v) (hv1 : v < 1) (θ : ℝ) :
    Tendsto (fun t => velF v (ea v t) (eb v t) θ) atTop (𝓝 (spikeVel v θ)) ∧
      Tendsto (fun t => velQF v (ea v t) (eb v t) θ) atTop (𝓝 0) := by
  have ha := tendsto_ea v hv0
  have hb := tendsto_eb v hv1
  by_cases hθ : θ = 0
  · subst hθ
    simp only [spikeVel, if_true]
    constructor
    · have h := (tendsto_const_nhds (x := 2 - v)).add ((tendsto_const_nhds (x := 2 * v)).mul (ha.pow 2) |>.div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (ha.pow 2)) (by norm_num))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div] at h
      exact h.congr fun t => (velF_zero v (eb_pos v t).ne').symm
    · have h := ((tendsto_const_nhds (x := 2 * v)).mul ha).div ((tendsto_const_nhds (x := (1 : ℝ))).add (ha.pow 2))
        (by norm_num)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div] at h
      exact h.congr fun t => (velQF_zero v (eb_pos v t).ne').symm
  · simp only [spikeVel, hθ, if_false]
    have hvθ : 2 * v * θ ≠ 0 := by have := hv0.ne'; positivity
    have hpos : ∀ p : ℝ × ℝ, 0 < (2 * v * θ) ^ 2 + (p.2 * (1 + p.1 ^ 2)) ^ 2 := fun p => by positivity
    have hpos1 : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 ≠ 0 := fun p => by positivity
    have hab := ha.prodMk_nhds hb
    have dA : Continuous fun p : ℝ × ℝ => 1 + p.1 ^ 2 := by fun_prop
    have dB : Continuous fun p : ℝ × ℝ => (2 * v * θ) ^ 2 + (p.2 * (1 + p.1 ^ 2)) ^ 2 := by fun_prop
    have n1 : Continuous fun p : ℝ × ℝ => 2 * v * p.1 ^ 2 := by fun_prop
    have n2 : Continuous fun p : ℝ × ℝ =>
        2 * p.2 ^ 2 * (1 + p.1 ^ 2) * ((1 - v) * (1 + p.1 ^ 2) + 2 * v * p.1 ^ 2) := by fun_prop
    have n3 : Continuous fun p : ℝ × ℝ => -(8 * v ^ 3 * θ ^ 2 * p.1) := by fun_prop
    have n4 : Continuous fun p : ℝ × ℝ => 2 * v * p.1 * p.2 ^ 2 * (1 + p.1 ^ 2) := by fun_prop
    have c1 : Continuous fun p : ℝ × ℝ => velF v p.1 p.2 θ :=
      (continuous_const.sub (n1.div dA hpos1)).add (n2.div dB fun p => (hpos p).ne')
    have c2 : Continuous fun p : ℝ × ℝ => velQF v p.1 p.2 θ :=
      ((n3.div dA hpos1).add n4).div dB fun p => (hpos p).ne'
    constructor
    · have h := (c1.tendsto (0, 0)).comp hab
      have e : velF v 0 0 θ = v := by simp [velF]
      rw [e] at h
      exact h
    · have h := (c2.tendsto (0, 0)).comp hab
      have e : velQF v 0 0 θ = 0 := by simp [velQF]
      rw [e] at h
      exact h

/-- **The spike's velocity at every point.** For `0 < v < 1`, at every `θ`, as `τ → ∞`: `P_τ → v` for `θ ≠ 0` and
`P_τ → 2 − v` at `θ = 0`; `e^P Q_τ → 0`; and the hyperbolic speed squared `P_τ² + e^(2P) Q_τ²` tends to the square of that
limit. -/
theorem spike_velocity (hv0 : 0 < v) (hv1 : v < 1) (θ : ℝ) :
    Tendsto (fun t => coordPartial 0 (spikeP v) (pt t θ)) atTop (𝓝 (spikeVel v θ)) ∧
      Tendsto (fun t => Real.exp (spikeP v (pt t θ)) * coordPartial 0 (spikeQ v) (pt t θ)) atTop (𝓝 0) ∧
      Tendsto (fun t => speedSq (spikeP v) (spikeQ v) (pt t θ)) atTop (𝓝 (spikeVel v θ ^ 2)) := by
  obtain ⟨h1, h2⟩ := tendsto_velF v hv0 hv1 θ
  refine ⟨h1.congr fun t => (spike_dtau v θ t).symm, h2.congr fun t => (spike_dtauQ v θ t).symm, ?_⟩
  have h3 := (h1.pow 2).add (h2.pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
  exact h3.congr fun t => (speedSq_spike v θ t).symm

/-- **The asymptotic velocity is discontinuous at `θ = 0`**, and so is its square, the asymptotic speed squared: `2 − v`
there and `v` everywhere else, for `v ≠ 1`. -/
theorem spikeVel_discontinuous (hv1 : v ≠ 1) :
    ¬ ContinuousAt (spikeVel v) 0 ∧ ¬ ContinuousAt (fun θ => spikeVel v θ ^ 2) 0 := by
  have key : ∀ (f : ℝ → ℝ) (c : ℝ), f 0 ≠ c → (∀ θ, θ ≠ 0 → f θ = c) → ¬ ContinuousAt f 0 := by
    intro f c h0 h1 hc
    have : Tendsto f (𝓝[≠] 0) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun θ hθ => (h1 θ hθ).symm)
    exact h0 (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) this)
  have h4 : (4 : ℝ) - 4 * v ≠ 0 := fun h => hv1 (by linarith)
  constructor
  · refine key _ v ?_ fun θ hθ => by simp [spikeVel, hθ]
    simp only [spikeVel, if_true]
    intro h; exact hv1 (by linarith)
  · refine key _ (v ^ 2) ?_ fun θ hθ => by simp [spikeVel, hθ]
    simp only [spikeVel, if_true]
    intro h; exact h4 (by linear_combination h)

theorem differentiableAt_spikeP (r : Coord 2) : DifferentiableAt ℝ (spikeP v) r :=
  (contDiffAt_spikeP (m := 1) v r).differentiableAt one_ne_zero

theorem differentiableAt_spikeQ (r : Coord 2) : DifferentiableAt ℝ (spikeQ v) r :=
  (contDiff_spikeQ (m := 1) v).contDiffAt.differentiableAt one_ne_zero

/-- **The spike is true: no isometry of the half-plane removes it.** For every `(a, b, c, d)` with `(ad − bc)² = 1`, the image
of the spike under `z ↦ (az + b)/(cz + d)` (or its reflection) has hyperbolic speed squared tending to `(2 − v)²` at `θ = 0` and
to `v²` everywhere else; the limit is discontinuous at `0`. -/
theorem spike_true (hv0 : 0 < v) (hv1 : v < 1) {a b c d : ℝ} (h : (a * d - b * c) ^ 2 = 1) :
    (∀ θ, Tendsto (fun t => speedSq (mobP c d (spikeP v) (spikeQ v)) (mobQ a b c d (spikeP v) (spikeQ v)) (pt t θ))
      atTop (𝓝 (spikeVel v θ ^ 2))) ∧ ¬ ContinuousAt (fun θ => spikeVel v θ ^ 2) 0 :=
  ⟨fun θ => (spike_velocity v hv0 hv1 θ).2.2.congr fun t =>
      (speedSq_mob h (differentiableAt_spikeP v _) (differentiableAt_spikeQ v _)).symm,
    (spikeVel_discontinuous v hv1.ne).2⟩

/-- **The same for every relabelling of the two cycles of the torus**, that is for the same space-time in every chart
`(τ, θ, σ, δ) ↦ (τ, θ, aσ + bδ, cσ + dδ)` with an integer matrix of determinant `±1` (`WallCrossing.pullback_cycleChart`). -/
theorem spike_true_rel (hv0 : 0 < v) (hv1 : v < 1) (B : GL (Fin 2) ℤ) (θ : ℝ) :
    Tendsto (fun t => speedSq (WallCrossing.relP B (spikeP v) (spikeQ v)) (WallCrossing.relQ B (spikeP v) (spikeQ v))
      (pt t θ)) atTop (𝓝 (spikeVel v θ ^ 2)) :=
  (spike_velocity v hv0 hv1 θ).2.2.congr fun t =>
    (speedSq_rel B (differentiableAt_spikeP v _) (differentiableAt_spikeQ v _)).symm

theorem taubQ_partial0 (r : Coord 2) : coordPartial 0 (taubQ v) r = 0 := by
  have eT : taubQ v = fun q : Coord 2 => 2 * v * q 1 := rfl
  rw [eT, coordPartial_const_mul (2 * v) (fun q : Coord 2 => q 1), coordPartial_coord]; simp

theorem taubP_line_tau (θ t : ℝ) :
    HasDerivAt (fun s => taubP v (pt s θ)) (1 - v + 2 * v * ea v t ^ 2 / (1 + ea v t ^ 2)) t := by
  have e : (fun s => taubP v (pt s θ)) = fun s => s - (v * s + Real.log (1 + ea v s ^ 2)) := by
    funext s; rw [taubP_eq]; simp
  rw [e]
  have h1p : 0 < 1 + ea v t ^ 2 := by positivity
  have hl := (((hasDerivAt_ea v t).pow 2).const_add 1).log h1p.ne'
  refine ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).const_mul v).add hl)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- **The Taub solution has no spike**: at every `θ` its velocity `P_τ` tends to `1 − v`, and its speed squared to `(1 − v)²`. -/
theorem taub_velocity (hv0 : 0 < v) (θ : ℝ) :
    Tendsto (fun t => coordPartial 0 (taubP v) (pt t θ)) atTop (𝓝 (1 - v)) ∧
      Tendsto (fun t => speedSq (taubP v) (taubQ v) (pt t θ)) atTop (𝓝 ((1 - v) ^ 2)) := by
  have hd : ∀ t, coordPartial 0 (taubP v) (pt t θ) = 1 - v + 2 * v * ea v t ^ 2 / (1 + ea v t ^ 2) := fun t =>
    (hasDerivAt_tau ((contDiffAt_taubP (m := 1) v _).differentiableAt one_ne_zero)).unique (taubP_line_tau v θ t)
  have ha := tendsto_ea v hv0
  have h := (tendsto_const_nhds (x := 1 - v)).add ((tendsto_const_nhds (x := 2 * v)).mul (ha.pow 2) |>.div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (ha.pow 2)) (by norm_num))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div] at h
  have h1 : Tendsto (fun t => coordPartial 0 (taubP v) (pt t θ)) atTop (𝓝 (1 - v)) :=
    h.congr fun t => (hd t).symm
  refine ⟨h1, (h1.pow 2).congr fun t => ?_⟩
  simp [speedSq, taubQ_partial0]

/-- **The false spike is a choice of coordinates.** For `0 < v < 1`: its velocity `P_τ` tends to `v − 1` at `θ = 0` and to
`1 − v` everywhere else, a jump; but its speed squared tends to `(1 − v)²` at every `θ`, and exchanging the two cycles back gives
the Taub solution, whose velocity tends to `1 − v` at every `θ`. -/
theorem false_spike (hv0 : 0 < v) (hv1 : v < 1) (θ : ℝ) :
    Tendsto (fun t => coordPartial 0 (falseP v) (pt t θ)) atTop (𝓝 (1 - spikeVel v θ)) ∧
      Tendsto (fun t => speedSq (falseP v) (falseQ v) (pt t θ)) atTop (𝓝 ((1 - v) ^ 2)) ∧
      WallCrossing.relP WallCrossing.swapZ (falseP v) (falseQ v) = taubP v ∧
      WallCrossing.relQ WallCrossing.swapZ (falseP v) (falseQ v) = taubQ v := by
  refine ⟨?_, ?_, (swap_swap _ _).1, (swap_swap _ _).2⟩
  · refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (spike_velocity v hv0 hv1 θ).1).congr fun t => ?_
    have := ernstP_partial ((contDiffAt_falseP (m := 1) v (pt t θ)).differentiableAt one_ne_zero) 0
    simp only [if_true] at this
    show 1 - coordPartial 0 (ernstP (falseP v)) (pt t θ) = _
    rw [this]; ring
  · refine (taub_velocity v hv0 θ).2.congr fun t => ?_
    exact (speedSq_rel _ ((contDiffAt_taubP (m := 1) v _).differentiableAt one_ne_zero)
      ((contDiff_taubQ (m := 1) v).contDiffAt.differentiableAt one_ne_zero)).symm

/-- **No uniform convergence near the spike**: on every interval `(−δ, δ)` the velocity `P_τ(τ, ·)` does not converge
uniformly to its limit as `τ → ∞`. -/
theorem spike_not_uniform (hv1 : v ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ¬ TendstoUniformlyOn (fun t θ => coordPartial 0 (spikeP v) (pt t θ)) (spikeVel v) atTop (Ioo (-δ) δ) := by
  intro h
  have hc : ∀ t, ContinuousOn (fun θ => coordPartial 0 (spikeP v) (pt t θ)) (Ioo (-δ) δ) := by
    intro t
    have hb := eb_pos v t
    have e : (fun θ => coordPartial 0 (spikeP v) (pt t θ)) = fun θ => velF v (ea v t) (eb v t) θ :=
      funext fun θ => spike_dtau v θ t
    rw [e]
    have hpos : ∀ θ : ℝ, (2 * v * θ) ^ 2 + (eb v t * (1 + ea v t ^ 2)) ^ 2 ≠ 0 := fun θ => by positivity
    have : Continuous fun θ => velF v (ea v t) (eb v t) θ :=
      continuous_const.add (continuous_const.div (by fun_prop) hpos)
    exact this.continuousOn
  have hcont := h.continuousOn (Frequently.of_forall hc)
  exact (spikeVel_discontinuous v hv1).1 (hcont.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ))

/-! ### The shape of the spike, and its decoupling time -/

/-- **The profile of the spike.** Along `θ = c e^(−(1−v)τ)` the velocity tends to `v + 2(1 − v)/(1 + 4v²c²)`: it runs from
`2 − v` at `c = 0` to `v` as `|c| → ∞`. The spike shrinks like `e^(−(1−v)τ)`, more slowly than the light cone `e^(−τ)`. -/
theorem spike_profile (hv0 : 0 < v) (c : ℝ) :
    Tendsto (fun t => coordPartial 0 (spikeP v) (pt t (c * eb v t))) atTop
      (𝓝 (v + 2 * (1 - v) / (1 + 4 * v ^ 2 * c ^ 2))) := by
  have ha := tendsto_ea v hv0
  have e : ∀ t, coordPartial 0 (spikeP v) (pt t (c * eb v t)) =
      v - 2 * v * ea v t ^ 2 / (1 + ea v t ^ 2) +
        2 * (1 + ea v t ^ 2) * ((1 - v) * (1 + ea v t ^ 2) + 2 * v * ea v t ^ 2) /
          (4 * v ^ 2 * c ^ 2 + (1 + ea v t ^ 2) ^ 2) := by
    intro t
    have hb := eb_pos v t
    have h1 : 0 < 1 + ea v t ^ 2 := by positivity
    have h2 : 0 < 4 * v ^ 2 * c ^ 2 + (1 + ea v t ^ 2) ^ 2 := by positivity
    rw [spike_dtau, velF]
    field_simp
    ring
  have hpos1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
  have hpos2 : ∀ x : ℝ, 4 * v ^ 2 * c ^ 2 + (1 + x ^ 2) ^ 2 ≠ 0 := fun x => by positivity
  have hg : Continuous fun x : ℝ => v - 2 * v * x ^ 2 / (1 + x ^ 2) +
      2 * (1 + x ^ 2) * ((1 - v) * (1 + x ^ 2) + 2 * v * x ^ 2) / (4 * v ^ 2 * c ^ 2 + (1 + x ^ 2) ^ 2) :=
    (continuous_const.sub ((by fun_prop : Continuous fun x : ℝ => 2 * v * x ^ 2).div (by fun_prop) hpos1)).add
      ((by fun_prop : Continuous fun x : ℝ => 2 * (1 + x ^ 2) * ((1 - v) * (1 + x ^ 2) + 2 * v * x ^ 2)).div
        (by fun_prop) hpos2)
  have h := (hg.tendsto 0).comp ha
  have e0 : v - 2 * v * (0 : ℝ) ^ 2 / (1 + 0 ^ 2) +
      2 * (1 + 0 ^ 2) * ((1 - v) * (1 + 0 ^ 2) + 2 * v * 0 ^ 2) / (4 * v ^ 2 * c ^ 2 + (1 + 0 ^ 2) ^ 2) =
      v + 2 * (1 - v) / (1 + 4 * v ^ 2 * c ^ 2) := by
    ring_nf
  rw [e0] at h
  exact h.congr fun t => (e t).symm

/-- The inequality behind the decoupling time. -/
theorem velF_gap {a b θ : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hb : 0 < b) (hθ : θ ^ 2 = b ^ 2) :
    2 * (1 - v) / (1 + 4 * v ^ 2) - 2 * v * a ^ 2 ≤ velF v a b θ - v := by
  set A := 1 + a ^ 2 with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [sq_nonneg a]
  have hA0 : 0 < A := by linarith
  have t1 : 2 * v * a ^ 2 / A ≤ 2 * v * a ^ 2 := div_le_self (by positivity) hA1
  have t2 : 2 * b ^ 2 * A * ((1 - v) * A + 2 * v * a ^ 2) / ((2 * v * θ) ^ 2 + (b * A) ^ 2) =
      2 * A * ((1 - v) * A + 2 * v * a ^ 2) / (4 * v ^ 2 + A ^ 2) := by
    rw [show (2 * v * θ) ^ 2 = 4 * v ^ 2 * b ^ 2 by rw [mul_pow, hθ]; ring]
    field_simp
  have t3 : 2 * (1 - v) / (1 + 4 * v ^ 2) ≤ 2 * A * ((1 - v) * A + 2 * v * a ^ 2) / (4 * v ^ 2 + A ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 hv1).le (sq_nonneg v)) (by nlinarith : (0 : ℝ) ≤ A ^ 2 - 1),
      mul_nonneg (mul_nonneg hA0.le (sq_nonneg a)) (by positivity : (0 : ℝ) ≤ v * (1 + 4 * v ^ 2))]
  have e : velF v a b θ - v = -(2 * v * a ^ 2 / A) +
      2 * b ^ 2 * A * ((1 - v) * A + 2 * v * a ^ 2) / ((2 * v * θ) ^ 2 + (b * A) ^ 2) := by
    rw [velF]; ring
  rw [e, t2]
  linarith

/-- **The decoupling time diverges at the spike.** At the time `τ_θ = log(1/|θ|)/(1 − v)` the point `θ ≠ 0` is still at
least `2(1 − v)/(1 + 4v²) − 2v e^(−2vτ_θ)` away from its limit velocity `v`; `τ_θ → ∞` as `θ → 0`, and for `θ` near `0` the
gap is at least `(1 − v)/(1 + 4v²)`. So the time after which the points of the circle near the spike move by themselves grows
like `log(1/|θ|)/(1 − v)`. -/
theorem spike_decoupling_time (hv0 : 0 < v) (hv1 : v < 1) :
    (∀ θ : ℝ, θ ≠ 0 → 2 * (1 - v) / (1 + 4 * v ^ 2) - 2 * v * ea v (-Real.log |θ| / (1 - v)) ^ 2 ≤
      coordPartial 0 (spikeP v) (pt (-Real.log |θ| / (1 - v)) θ) - v) ∧
    Tendsto (fun θ : ℝ => -Real.log |θ| / (1 - v)) (𝓝[≠] 0) atTop ∧
    ∀ᶠ θ in 𝓝[≠] (0 : ℝ), (1 - v) / (1 + 4 * v ^ 2) ≤
      coordPartial 0 (spikeP v) (pt (-Real.log |θ| / (1 - v)) θ) - v := by
  have hw : 0 < 1 - v := sub_pos.2 hv1
  have hgap : ∀ θ : ℝ, θ ≠ 0 → 2 * (1 - v) / (1 + 4 * v ^ 2) - 2 * v * ea v (-Real.log |θ| / (1 - v)) ^ 2 ≤
      coordPartial 0 (spikeP v) (pt (-Real.log |θ| / (1 - v)) θ) - v := by
    intro θ hθ
    have hb : eb v (-Real.log |θ| / (1 - v)) = |θ| := by
      rw [eb, show -((1 - v) * (-Real.log |θ| / (1 - v))) = Real.log |θ| by field_simp,
        Real.exp_log (abs_pos.2 hθ)]
    rw [spike_dtau]
    exact velF_gap v hv0 hv1 (by rw [hb]; exact abs_pos.2 hθ) (by rw [hb, sq_abs])
  have hT : Tendsto (fun θ : ℝ => -Real.log |θ| / (1 - v)) (𝓝[≠] 0) atTop := by
    have h1 : Tendsto (fun θ : ℝ => Real.log |θ|) (𝓝[≠] 0) atBot := by
      have := Real.tendsto_log_nhdsNE_zero
      exact this.congr fun θ => (Real.log_abs θ).symm
    exact (tendsto_neg_atBot_atTop.comp h1).atTop_div_const hw
  refine ⟨hgap, hT, ?_⟩
  have hsmall : Tendsto (fun θ : ℝ => 2 * v * ea v (-Real.log |θ| / (1 - v)) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have := ((tendsto_ea v hv0).comp hT).pow 2 |>.const_mul (2 * v)
    simpa using this
  have hpos : 0 < (1 - v) / (1 + 4 * v ^ 2) := by positivity
  filter_upwards [self_mem_nhdsWithin, hsmall.eventually (gt_mem_nhds hpos)] with θ hθ hs
  have := hgap θ hθ
  have e : 2 * (1 - v) / (1 + 4 * v ^ 2) = 2 * ((1 - v) / (1 + 4 * v ^ 2)) := by ring
  linarith

end limits

/-! ## 5. Ernst potentials exist, and are periodic -/

section potential

variable {P Q : Coord 2 → ℝ}

/-- The `θ`-component `e^(2P) Q_τ` of the Ernst current. -/
def ernstA (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := Real.exp (2 * P r) * coordPartial 0 Q r

/-- The `τ`-component `e^(2P − 2τ) Q_θ` of the Ernst current. -/
def ernstB (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := Real.exp (2 * P r - 2 * r 0) * coordPartial 1 Q r

/-- The Ernst current as a 1-form: `e^(2P − 2τ) Q_θ dτ + e^(2P) Q_τ dθ`. -/
def ernstForm (P Q : Coord 2 → ℝ) (r : Coord 2) : Coord 2 →L[ℝ] ℝ :=
  ernstB P Q r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    ernstA P Q r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem fderiv_apply_two {F : Coord 2 → ℝ} {r : Coord 2} (x : Coord 2) :
    fderiv ℝ F r x = x 0 * coordPartial 0 F r + x 1 * coordPartial 1 F r := by
  have hx : x = x 0 • (Pi.single 0 1 : Coord 2) + x 1 • (Pi.single 1 1 : Coord 2) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul]
  simp [coordPartial, smul_eq_mul]

/-- **The Ernst current is closed exactly by the second field equation**: `∂_θ(e^(2P−2τ) Q_θ) = ∂_τ(e^(2P) Q_τ)` when
`waveQ P Q = 0`. -/
theorem ernst_closed {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hQ : ContDiffAt ℝ 2 Q r) (hF : waveQ P Q r = 0) :
    coordPartial 1 (ernstB P Q) r = coordPartial 0 (ernstA P Q) r := by
  have dP : DifferentiableAt ℝ P r := hP.differentiableAt (by norm_num)
  have dE2 : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (2 * P q - 2 * q 0)) r :=
    ((dP.const_mul 2).sub ((differentiableAt_apply 0 r).const_mul 2)).exp
  have dE : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (2 * P q)) r := (dP.const_mul 2).exp
  have eB : ernstB P Q = fun q => Real.exp (2 * P q - 2 * q 0) * coordPartial 1 Q q := rfl
  have eA : ernstA P Q = fun q => Real.exp (2 * P q) * coordPartial 0 Q q := rfl
  rw [eB, eA, coordPartial_mul dE2 (differentiableAt_coordPartial hQ 1), coordPartial_expLin dP,
    coordPartial_mul dE (differentiableAt_coordPartial hQ 0), coordPartial_exp (dP.const_mul 2),
    coordPartial_const_mul]
  simp only [waveQ] at hF
  simp only [if_true, show ((1 : Fin 2) = 0) = False by decide, if_false, mul_zero, sub_zero, mul_one]
  rw [exp_two_sub, exp_two, exp_neg_two] at *
  linear_combination (-(Real.exp (P r) ^ 2)) * hF

/-- **Ernst potentials exist on every convex open set** where `P`, `Q` are `C³` and the second field equation holds: there is
a `C³` function `R` with `R_θ = e^(2P) Q_τ` and `R_τ = e^(2P−2τ) Q_θ` (Mathlib's Poincaré lemma for closed 1-forms on convex
sets). -/
theorem exists_ernstPotential {V : Set (Coord 2)} (hV : IsOpen V) (hc : Convex ℝ V)
    (hP : ∀ r ∈ V, ContDiffAt ℝ 3 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 3 Q r) (hF : ∀ r ∈ V, waveQ P Q r = 0) :
    ∃ R : Coord 2 → ℝ, (∀ r ∈ V, ContDiffAt ℝ 3 R r) ∧ IsErnstPotential P Q R V := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h213 : (2 : WithTop ℕ∞) + 1 ≤ 3 := by norm_num
  have cA : ∀ r ∈ V, ContDiffAt ℝ 2 (ernstA P Q) r := fun r hr =>
    ((contDiffAt_const.mul ((hP r hr).of_le l23)).exp).mul (contDiffAt_coordPartial (hQ r hr) h213 0)
  have cB : ∀ r ∈ V, ContDiffAt ℝ 2 (ernstB P Q) r := fun r hr =>
    (((contDiffAt_const.mul ((hP r hr).of_le l23)).sub (contDiffAt_const.mul (contDiffAt_apply ℝ ℝ 0 r))).exp).mul
      (contDiffAt_coordPartial (hQ r hr) h213 1)
  have cω : ∀ r ∈ V, ContDiffAt ℝ 2 (ernstForm P Q) r := fun r hr =>
    ((cB r hr).smul contDiffAt_const).add ((cA r hr).smul contDiffAt_const)
  have hω : ∀ r ∈ V, HasFDerivAt (ernstForm P Q)
      ((fderiv ℝ (ernstB P Q) r).smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
        (fderiv ℝ (ernstA P Q) r).smulRight (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) r :=
    fun r hr => (((cB r hr).differentiableAt (by norm_num)).hasFDerivAt.smul_const
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)).add
      (((cA r hr).differentiableAt (by norm_num)).hasFDerivAt.smul_const
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))
  have hsymm : ∀ a ∈ V, ∀ x y, fderiv ℝ (ernstForm P Q) a x y = fderiv ℝ (ernstForm P Q) a y x := by
    intro a ha x y
    rw [(hω a ha).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, fderiv_apply_two]
    have hcl := ernst_closed ((hP a ha).of_le l23) ((hQ a ha).of_le l23) (hF a ha)
    rw [hcl]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  obtain ⟨R, hR⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hV
    (fun r hr => ((cω r hr).differentiableAt (by norm_num)).differentiableWithinAt) hsymm
  refine ⟨R, fun r hr => ?_, fun r hr => ?_⟩
  · rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨ernstForm P Q, ⟨V, hV.mem_nhds hr, hR⟩, cω r hr⟩
  · have hd := (hR r hr).fderiv
    constructor
    · show fderiv ℝ R r (Pi.single 1 1) = _
      rw [hd]; simp [ernstForm, ernstA]
    · show fderiv ℝ R r (Pi.single 0 1) = _
      rw [hd]; simp [ernstForm, ernstB]

/-- The `τ`-derivative of a function that is periodic in `θ` is periodic, and of an odd one is odd. -/
theorem partial0_symm {F : Coord 2 → ℝ} {T0 t y y' c : ℝ} (ht : T0 < t) (hF : ∀ r ∈ late T0, DifferentiableAt ℝ F r)
    (h : ∀ s, T0 < s → F (pt s y') = c * F (pt s y)) :
    coordPartial 0 F (pt t y') = c * coordPartial 0 F (pt t y) := by
  have h1 := hasDerivAt_tau (hF (pt t y') ht)
  have h2 := (hasDerivAt_tau (hF (pt t y) ht)).const_mul c
  have hev : (fun s => F (pt s y')) =ᶠ[𝓝 t] fun s => c * F (pt s y) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact h s hs
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **An Ernst potential of a periodic solution with `P` even and `Q` odd in `θ` is periodic.** -/
theorem ernstPotential_periodic {R : Coord 2 → ℝ} {T0 ℓ : ℝ} (hQ : ∀ r ∈ late T0, DifferentiableAt ℝ Q r) (hRd : ∀ r ∈ late T0, DifferentiableAt ℝ R r)
    (hR : IsErnstPotential P Q R (late T0))
    (perP : ∀ t x, T0 < t → P (pt t (x + ℓ)) = P (pt t x)) (perQ : ∀ t x, T0 < t → Q (pt t (x + ℓ)) = Q (pt t x))
    (evP : ∀ t x, T0 < t → P (pt t (-x)) = P (pt t x)) (oddQ : ∀ t x, T0 < t → Q (pt t (-x)) = -Q (pt t x)) :
    ∀ t x, T0 < t → R (pt t (x + ℓ)) = R (pt t x) := by
  intro t x ht
  have mem : ∀ y, pt t y ∈ late T0 := fun y => ht
  set A : ℝ → ℝ := fun y => Real.exp (2 * P (pt t y)) * coordPartial 0 Q (pt t y) with hA
  have hgR : ∀ y, HasDerivAt (fun y => R (pt t y)) (A y) y := fun y => by
    have := hasDerivAt_theta (hRd (pt t y) (mem y))
    rwa [(hR _ (mem y)).1] at this
  have Aodd : ∀ y, A (-y) = -A y := fun y => by
    have k := partial0_symm (c := -1) (y := y) (y' := -y) ht hQ (fun s hs => by rw [oddQ s y hs]; ring)
    simp only [hA, evP t y ht, k]; ring
  have Aper : ∀ y, A (y + ℓ) = A y := fun y => by
    have k := partial0_symm (c := 1) (y := y) (y' := y + ℓ) ht hQ (fun s hs => by rw [perQ s y hs]; ring)
    simp only [hA, perP t y ht, k]; ring
  -- `R(t, ·)` is even
  have hE : ∀ y, HasDerivAt (fun y => R (pt t y) - R (pt t (-y))) 0 y := fun y => by
    have h2 := (hgR (-y)).comp y (hasDerivAt_neg y)
    refine ((hgR y).sub h2).congr_deriv ?_
    simp only [Function.comp, Aodd]; ring
  have Ec := is_const_of_deriv_eq_zero (fun y => (hE y).differentiableAt) (fun y => (hE y).deriv)
  have heven : ∀ y, R (pt t (-y)) = R (pt t y) := fun y => by
    have := Ec y 0
    simp only [neg_zero, sub_self] at this
    linarith
  -- `R(t, · + ℓ) − R(t, ·)` is constant, and zero at `−ℓ/2`
  have hD : ∀ y, HasDerivAt (fun y => R (pt t (y + ℓ)) - R (pt t y)) 0 y := fun y => by
    have h2 := (hgR (y + ℓ)).comp y ((hasDerivAt_id' y).add_const ℓ)
    refine (h2.sub (hgR y)).congr_deriv ?_
    simp only [Aper]; ring
  have Dc := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt) (fun y => (hD y).deriv)
  have := Dc x (-(ℓ / 2))
  rw [show -(ℓ / 2) + ℓ = ℓ / 2 by ring, ← heven (ℓ / 2), sub_self] at this
  linarith

end potential

/-! ## 6. The second mode: `f'' = −e^(−2τ) f` with `f' → 1/(2π)` -/

section mode2

open MeasureTheory

theorem continuous_mode : Continuous mode := Gowdy.contDiff_mode.1.continuous

theorem mode_le (t : ℝ) : mode t ≤ 2 * Real.pi := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun φ => Real.cos (Real.exp (-t) * Real.sin φ))
    (g := fun _ => (1 : ℝ)) Real.two_pi_pos.le ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun φ _ => Real.cos_le_one _)
  simpa [mode] using h

theorem mode_ge (t : ℝ) : 2 * Real.pi - Real.pi * Real.exp (-2 * t) ≤ mode t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun φ => Real.cos (Real.exp (-t) * Real.sin φ))
    (f := fun _ => 1 - Real.exp (-2 * t) / 2) Real.two_pi_pos.le (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (fun φ _ => by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.exp (-t) * Real.sin φ)
      have h2 : (Real.exp (-t) * Real.sin φ) ^ 2 ≤ Real.exp (-2 * t) := by
        rw [mul_pow, exp_neg_two]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)])
      linarith)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  unfold mode
  linarith

theorem abs_modeD_le (t : ℝ) : |modeD t| ≤ 2 * Real.pi * Real.exp (-2 * t) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := Real.exp (-2 * t))
    (f := fun φ => Real.exp (-t) * Real.sin φ * Real.sin (Real.exp (-t) * Real.sin φ)) fun φ _ => by
      rw [Real.norm_eq_abs, abs_mul, exp_neg_two]
      have h1 := Real.abs_sin_le_abs (x := Real.exp (-t) * Real.sin φ)
      have h2 : |Real.exp (-t) * Real.sin φ| ≤ Real.exp (-t) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      nlinarith [abs_nonneg (Real.exp (-t) * Real.sin φ), abs_nonneg (Real.sin (Real.exp (-t) * Real.sin φ))]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at h
  unfold modeD
  linarith

theorem pi_le_mode {t : ℝ} (ht : 0 ≤ t) : Real.pi ≤ mode t := by
  have h := mode_ge t
  have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [Real.pi_pos]

theorem mode_pos' {t : ℝ} (ht : 0 ≤ t) : 0 < mode t := lt_of_lt_of_le Real.pi_pos (pi_le_mode ht)

/-- `∫_1^τ mode⁻²`. -/
def modeH (t : ℝ) : ℝ := ∫ s in (1 : ℝ)..t, (mode s ^ 2)⁻¹

/-- **The second mode** `mode · ∫_1^τ mode⁻²`. -/
def modeY (t : ℝ) : ℝ := mode t * modeH t

/-- Its derivative. -/
def modeYD (t : ℝ) : ℝ := modeD t * modeH t + (mode t)⁻¹

theorem continuousOn_modeInv : ContinuousOn (fun s => (mode s ^ 2)⁻¹) (Ici 0) := fun s hs =>
  ((continuous_mode.continuousAt.pow 2).inv₀ (pow_ne_zero 2 (mode_pos' hs).ne')).continuousWithinAt

theorem hasDerivAt_modeH {t : ℝ} (ht : 0 < t) : HasDerivAt modeH ((mode t ^ 2)⁻¹) t := by
  have hsub : ∀ {u : ℝ}, 0 < u → uIcc 1 u ⊆ Ici 0 := fun {u} hu x hx => by
    simp only [mem_Ici]
    rcases le_total 1 u with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  refine intervalIntegral.integral_hasDerivAt_right ((continuousOn_modeInv.mono (hsub ht)).intervalIntegrable)
    ((continuousOn_modeInv.mono (Ioi_subset_Ici_self)).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (continuousOn_modeInv.continuousAt (Ici_mem_nhds ht))

theorem hasDerivAt_modeY {t : ℝ} (ht : 0 < t) : HasDerivAt modeY (modeYD t) t := by
  have hm := (mode_pos' ht.le).ne'
  refine ((hasDerivAt_mode t).mul (hasDerivAt_modeH ht)).congr_deriv ?_
  simp only [modeYD]
  field_simp

theorem hasDerivAt_modeYD {t : ℝ} (ht : 0 < t) : HasDerivAt modeYD (-(Real.exp (-2 * t) * modeY t)) t := by
  have hm := (mode_pos' ht.le).ne'
  refine (((hasDerivAt_modeD t).mul (hasDerivAt_modeH ht)).add ((hasDerivAt_mode t).inv hm)).congr_deriv ?_
  simp only [modeY]
  field_simp
  ring

/-- **A solution of `f'' = −e^(−2τ) f` is as smooth as one likes**, on any open set. -/
theorem ode_contDiffOn {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ∀ t ∈ U, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ U, HasDerivAt g (-(Real.exp (-2 * t) * f t)) t) :
    ∀ n : ℕ, ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g U := by
  intro n
  induction n with
  | zero =>
    exact ⟨contDiffOn_zero.2 fun t ht => (hf t ht).continuousAt.continuousWithinAt,
      contDiffOn_zero.2 fun t ht => (hg t ht).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e]
    have hn : ¬ ((n : WithTop ℕ∞) = ⊤) := by simp
    refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen hU).2 ⟨fun t ht => (hf t ht).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ih.2.congr fun t ht => (hf t ht).deriv⟩,
      (contDiffOn_succ_iff_deriv_of_isOpen hU).2 ⟨fun t ht => (hg t ht).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩⟩
    have hc : ContDiffOn ℝ n (fun t => -(Real.exp (-2 * t) * f t)) U :=
      ((contDiff_const.mul contDiff_id).exp.contDiffOn.mul ih.1).neg
    exact hc.congr fun t ht => (hg t ht).deriv

theorem contDiffOn_modeY (n : ℕ) : ContDiffOn ℝ n modeY (Ioi 0) ∧ ContDiffOn ℝ n modeYD (Ioi 0) :=
  ode_contDiffOn isOpen_Ioi (fun t ht => hasDerivAt_modeY ht) (fun t ht => hasDerivAt_modeYD ht) n

theorem modeH_bounds {t : ℝ} (ht : 1 ≤ t) :
    (t - 1) / (4 * Real.pi ^ 2) ≤ modeH t ∧ modeH t ≤ (t - 1) / Real.pi ^ 2 := by
  have hcont : IntervalIntegrable (fun s => (mode s ^ 2)⁻¹) volume 1 t :=
    (continuousOn_modeInv.mono fun x hx => by
      rw [uIcc_of_le ht] at hx; simp only [mem_Ici]; linarith [hx.1]).intervalIntegrable
  have hpi := Real.pi_pos
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) ht (continuous_const.intervalIntegrable _ _) hcont
      (f := fun _ => (4 * Real.pi ^ 2)⁻¹) fun s hs => by
        have h1 := mode_le s
        have h2 := mode_pos' (by linarith [hs.1] : (0 : ℝ) ≤ s)
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    unfold modeH
    rw [div_eq_mul_inv]; linarith
  · have h := intervalIntegral.integral_mono_on (μ := volume) ht hcont (continuous_const.intervalIntegrable _ _)
      (g := fun _ => (Real.pi ^ 2)⁻¹) fun s hs => by
        have h1 := pi_le_mode (by linarith [hs.1] : (0 : ℝ) ≤ s)
        have h2 := mode_pos' (by linarith [hs.1] : (0 : ℝ) ≤ s)
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    unfold modeH
    rw [div_eq_mul_inv]; linarith

theorem tendsto_mode : Tendsto mode atTop (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun t => 2 * Real.pi - Real.pi * Real.exp (-2 * t)) atTop (𝓝 (2 * Real.pi)) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have h := (tendsto_const_nhds (x := 2 * Real.pi)).sub (this.const_mul Real.pi)
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun t => ?_
    simp only [Function.comp, id]; ring_nf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds mode_ge mode_le

theorem tendsto_texp : Tendsto (fun t => (t - 1) * Real.exp (-2 * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    exact mul_le_mul (by linarith) this (Real.exp_pos _).le (by linarith)

theorem modeH_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ modeH t :=
  le_trans (div_nonneg (by linarith) (by positivity)) (modeH_bounds ht).1

/-- **The second mode's velocity tends to `1/(2π)`.** -/
theorem tendsto_modeYD : Tendsto modeYD atTop (𝓝 (1 / (2 * Real.pi))) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun t => modeD t * modeH t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_texp.const_mul (2 / Real.pi)).trans (by rw [mul_zero]))
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (modeH_nonneg ht)]
    have hb := (modeH_bounds ht).2
    have hd := abs_modeD_le t
    calc |modeD t| * modeH t ≤ (2 * Real.pi * Real.exp (-2 * t)) * ((t - 1) / Real.pi ^ 2) :=
          mul_le_mul hd hb (modeH_nonneg ht) (by positivity)
      _ = 2 / Real.pi * ((t - 1) * Real.exp (-2 * t)) := by field_simp
  have h2 := tendsto_mode.inv₀ (by positivity)
  have := h1.add h2
  rw [zero_add, ← one_div] at this
  exact this

/-- **The second mode grows without bound.** -/
theorem tendsto_modeY : Tendsto modeY atTop atTop := by
  have hpi := Real.pi_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_div_const
    (by positivity : (0 : ℝ) < 4 * Real.pi))
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hb := (modeH_bounds ht).1
  have hm := pi_le_mode (by linarith : (0 : ℝ) ≤ t)
  have : (t - 1) / (4 * Real.pi) = Real.pi * ((t - 1) / (4 * Real.pi ^ 2)) := by field_simp
  simp only [id, ← sub_eq_add_neg]
  rw [this, modeY]
  exact mul_le_mul hm hb (div_nonneg (by linarith) (by positivity)) (mode_pos' (by linarith)).le

theorem tendsto_exp_modeY : Tendsto (fun t => Real.exp (-2 * t) * modeY t) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  refine squeeze_zero' ?_ ?_ ((tendsto_texp.const_mul (2 / Real.pi)).trans (by rw [mul_zero]))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mode_pos' (by linarith)).le (modeH_nonneg ht))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hb := (modeH_bounds ht).2
    have hm := mode_le t
    calc Real.exp (-2 * t) * modeY t ≤ Real.exp (-2 * t) * (2 * Real.pi * ((t - 1) / Real.pi ^ 2)) := by
          rw [modeY]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hm hb (modeH_nonneg ht) (by positivity)) (Real.exp_pos _).le
      _ = 2 / Real.pi * ((t - 1) * Real.exp (-2 * t)) := by field_simp

/-- A function whose derivative tends to a positive limit tends to `+∞`. -/
theorem tendsto_atTop_of_hasDerivAt {f f' : ℝ → ℝ} {T w : ℝ} (hw : 0 < w)
    (hd : ∀ s, T < s → HasDerivAt f (f' s) s) (hl : Tendsto f' atTop (𝓝 w)) : Tendsto f atTop atTop := by
  obtain ⟨T1, hT1⟩ := (eventually_atTop.1 ((hl.eventually (lt_mem_nhds (half_lt_self hw))).and
    (eventually_gt_atTop T)))
  set T2 := max T1 (T + 1)
  have hT2 : ∀ s, T2 ≤ s → w / 2 < f' s ∧ T < s := fun s hs => hT1 s (le_trans (le_max_left _ _) hs)
  have hT2' : T < T2 := (hT2 T2 le_rfl).2
  have mono : MonotoneOn (fun s => f s - w / 2 * s) (Ici T2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T2) ?_ ?_ ?_
    · exact fun s hs => (((hd s (lt_of_lt_of_le hT2' hs)).continuousAt).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (((hd s (lt_trans hT2' hs)).differentiableAt).sub
        ((differentiableAt_id.const_mul _))).differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have h : HasDerivAt (fun s => f s - w / 2 * s) (f' s - w / 2) s :=
        ((hd s (lt_trans hT2' hs)).sub ((hasDerivAt_id' s).const_mul (w / 2))).congr_deriv (by ring)
      rw [h.deriv]
      have := (hT2 s hs.le).1
      linarith
  have key : ∀ s, T2 ≤ s → f T2 + w / 2 * (s - T2) ≤ f s := fun s hs => by
    have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    simp only at this
    linarith
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop T2).mono key) ?_
  have h := tendsto_atTop_add_const_left atTop (f T2)
    ((tendsto_atTop_add_const_right atTop (-T2) tendsto_id).const_mul_atTop (by positivity : (0 : ℝ) < w / 2))
  refine h.congr fun s => ?_
  simp only [id, sub_eq_add_neg]

end mode2

/-! ## 7. A true spike on the circle: a vacuum T³ Gowdy space-time with two spikes -/

section swapPartials

variable {P Q : Coord 2 → ℝ} {r : Coord 2}

theorem swapN_partial (hP : DifferentiableAt ℝ P r) (hQ : DifferentiableAt ℝ Q r) (i : Fin 2) :
    coordPartial i (fun q => Q q ^ 2 + Real.exp (-P q) ^ 2) r =
      2 * Q r * coordPartial i Q r - 2 * Real.exp (-P r) ^ 2 * coordPartial i P r := by
  have hy : DifferentiableAt ℝ (fun q => Real.exp (-P q)) r := hP.neg.exp
  have hn : DifferentiableAt ℝ (fun q => -P q) r := hP.neg
  have d1 : DifferentiableAt ℝ (fun q => Q q ^ 2) r := hQ.pow 2
  have d2 : DifferentiableAt ℝ (fun q => Real.exp (-P q) ^ 2) r := hy.pow 2
  rw [coordPartial_add d1 d2, coordPartial_pow hQ, coordPartial_pow hy, coordPartial_exp hn, coordPartial_neg]
  push_cast; ring

theorem swapN_pos (P Q : Coord 2 → ℝ) (r : Coord 2) : 0 < Q r ^ 2 + Real.exp (-P r) ^ 2 := by
  have := Real.exp_pos (-P r); positivity

theorem relP_swap_partial (hP : DifferentiableAt ℝ P r) (hQ : DifferentiableAt ℝ Q r) (i : Fin 2) :
    coordPartial i (WallCrossing.relP WallCrossing.swapZ P Q) r = coordPartial i P r +
      (2 * Q r * coordPartial i Q r - 2 * Real.exp (-P r) ^ 2 * coordPartial i P r) /
        (Q r ^ 2 + Real.exp (-P r) ^ 2) := by
  have e : WallCrossing.relP WallCrossing.swapZ P Q = fun q => P q + Real.log (Q q ^ 2 + Real.exp (-P q) ^ 2) :=
    funext (relP_swap P Q)
  have hN : DifferentiableAt ℝ (fun q => Q q ^ 2 + Real.exp (-P q) ^ 2) r := (hQ.pow 2).add (hP.neg.exp.pow 2)
  have hl : DifferentiableAt ℝ (fun q => Real.log (Q q ^ 2 + Real.exp (-P q) ^ 2)) r :=
    hN.log (swapN_pos P Q r).ne'
  rw [e, coordPartial_add hP hl,
    coordPartial_real_comp (φ := Real.log) (Real.differentiableAt_log (swapN_pos P Q r).ne') hN,
    Real.deriv_log, swapN_partial hP hQ]
  field_simp

theorem relQ_swap_partial (hP : DifferentiableAt ℝ P r) (hQ : DifferentiableAt ℝ Q r) (i : Fin 2) :
    coordPartial i (WallCrossing.relQ WallCrossing.swapZ P Q) r =
      (coordPartial i Q r * (Q r ^ 2 + Real.exp (-P r) ^ 2) -
        Q r * (2 * Q r * coordPartial i Q r - 2 * Real.exp (-P r) ^ 2 * coordPartial i P r)) /
          (Q r ^ 2 + Real.exp (-P r) ^ 2) ^ 2 := by
  have e : WallCrossing.relQ WallCrossing.swapZ P Q = fun q => Q q / (Q q ^ 2 + Real.exp (-P q) ^ 2) :=
    funext (relQ_swap P Q)
  have hN : DifferentiableAt ℝ (fun q => Q q ^ 2 + Real.exp (-P q) ^ 2) r := (hQ.pow 2).add (hP.neg.exp.pow 2)
  rw [e, coordPartial_div hQ hN (swapN_pos P Q r).ne', swapN_partial hP hQ]

theorem exp_two_relP_swap (P Q : Coord 2 → ℝ) (r : Coord 2) :
    Real.exp (2 * WallCrossing.relP WallCrossing.swapZ P Q r) =
      Real.exp (2 * P r) * (Q r ^ 2 + Real.exp (-P r) ^ 2) ^ 2 := by
  rw [relP_swap, exp_two, Real.exp_add, Real.exp_log (swapN_pos P Q r), exp_two]; ring

end swapPartials

section periodic

variable (a : ℝ)

/-- **The polarised seed** `P = a·Y(τ) cos θ`, with the second mode `Y`; with `Q = 1` (`kasQ`). -/
def seedP : Coord 2 → ℝ := fun r => a * modeY (r 0) * Real.cos (r 1)

/-- Its `λ`. -/
def seedL : Coord 2 → ℝ := fun r =>
  a ^ 2 * (modeY (r 0) * modeYD (r 0) * Real.cos (r 1) ^ 2 -
    1 / 2 * (modeYD (r 0) ^ 2 + Real.exp (-2 * r 0) * modeY (r 0) ^ 2))

/-- Step 1: exchange of the cycles. -/
def pOneP : Coord 2 → ℝ := WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ
/-- Step 1, its `Q`. -/
def pOneQ : Coord 2 → ℝ := WallCrossing.relQ WallCrossing.swapZ (seedP a) kasQ
/-- Step 2: Gowdy-to-Ernst, with the potential `2a Y'(τ) sin θ`. -/
def pTwoP : Coord 2 → ℝ := ernstP (pOneP a)
/-- The potential `2a Y'(τ) sin θ`. -/
def pTwoQ : Coord 2 → ℝ := fun r => 2 * a * modeYD (r 0) * Real.sin (r 1)
/-- Step 2, its `λ`. -/
def pTwoL : Coord 2 → ℝ := fun r => seedL a r + r 0 - 2 * pOneP a r
/-- Step 3: exchange of the cycles, the false spikes. -/
def pThreeP : Coord 2 → ℝ := WallCrossing.relP WallCrossing.swapZ (pTwoP a) (pTwoQ a)
/-- Step 3, its `Q`. -/
def pThreeQ : Coord 2 → ℝ := WallCrossing.relQ WallCrossing.swapZ (pTwoP a) (pTwoQ a)

theorem convex_late (T0 : ℝ) : Convex ℝ (late T0) :=
  convex_halfSpace_gt (f := fun r : Coord 2 => r 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ T0

/-! ### Smoothness on `τ > 0` -/

theorem contDiffAt_modeY_time (k : ℕ) {r : Coord 2} (hr : 0 < r 0) :
    ContDiffAt ℝ k (fun q : Coord 2 => modeY (q 0)) r ∧ ContDiffAt ℝ k (fun q : Coord 2 => modeYD (q 0)) r :=
  ⟨((contDiffOn_modeY k).1.contDiffAt (Ioi_mem_nhds hr)).comp r (contDiffAt_apply ℝ ℝ 0 r),
    ((contDiffOn_modeY k).2.contDiffAt (Ioi_mem_nhds hr)).comp r (contDiffAt_apply ℝ ℝ 0 r)⟩

theorem contDiffAt_seedP (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (seedP a) r :=
  (contDiffAt_const.mul (contDiffAt_modeY_time k hr).1).mul (contDiff_cos_theta.contDiffAt)

theorem contDiffAt_seedL (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (seedL a) r := by
  have h1 := (contDiffAt_modeY_time k hr).1
  have h2 := (contDiffAt_modeY_time k hr).2
  have he : ContDiffAt ℝ k (fun q : Coord 2 => Real.exp (-2 * q 0)) r :=
    (contDiffAt_const.mul (contDiffAt_apply ℝ ℝ 0 r)).exp
  exact contDiffAt_const.mul (((h1.mul h2).mul (contDiff_cos_theta.contDiffAt.pow 2)).sub
    (contDiffAt_const.mul ((h2.pow 2).add (he.mul (h1.pow 2)))))

theorem contDiffAt_pOneP (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pOneP a) r :=
  WallCrossing.contDiffAt_relP _ (contDiffAt_seedP a k hr) contDiffAt_const
theorem contDiffAt_pOneQ (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pOneQ a) r :=
  WallCrossing.contDiffAt_relQ _ (contDiffAt_seedP a k hr) contDiffAt_const
theorem contDiffAt_pTwoP (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pTwoP a) r :=
  (contDiffAt_apply ℝ ℝ 0 r).sub (contDiffAt_pOneP a k hr)
theorem contDiffAt_pTwoQ (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pTwoQ a) r :=
  (contDiffAt_const.mul (contDiffAt_modeY_time k hr).2).mul (contDiff_sin_theta.contDiffAt)
theorem contDiffAt_pTwoL (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pTwoL a) r :=
  ((contDiffAt_seedL a k hr).add (contDiffAt_apply ℝ ℝ 0 r)).sub (contDiffAt_const.mul (contDiffAt_pOneP a k hr))
theorem contDiffAt_pThreeP (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pThreeP a) r :=
  WallCrossing.contDiffAt_relP _ (contDiffAt_pTwoP a k hr) (contDiffAt_pTwoQ a k hr)
theorem contDiffAt_pThreeQ (k : ℕ) {r : Coord 2} (hr : 0 < r 0) : ContDiffAt ℝ k (pThreeQ a) r :=
  WallCrossing.contDiffAt_relQ _ (contDiffAt_pTwoP a k hr) (contDiffAt_pTwoQ a k hr)

theorem c2 {f : Coord 2 → ℝ} {r : Coord 2} (h : ContDiffAt ℝ (2 : ℕ) f r) : ContDiffAt ℝ 2 f r := by exact_mod_cast h
theorem c3 {f : Coord 2 → ℝ} {r : Coord 2} (h : ContDiffAt ℝ (3 : ℕ) f r) : ContDiffAt ℝ 3 f r := by exact_mod_cast h
theorem d1 {f : Coord 2 → ℝ} {r : Coord 2} (h : ContDiffAt ℝ (1 : ℕ) f r) : DifferentiableAt ℝ f r :=
  h.differentiableAt (by norm_num)

/-! ### The seed solves the field equations -/

theorem seed_partial {r : Coord 2} (hr : 0 < r 0) :
    coordPartial 0 (seedP a) r = a * modeYD (r 0) * Real.cos (r 1) ∧
      coordPartial 1 (seedP a) r = -(a * modeY (r 0) * Real.sin (r 1)) := by
  refine coordPartial_of_lines (d1 (contDiffAt_seedP a 1 hr)) ?_ ?_
  · exact ((hasDerivAt_modeY hr).const_mul a).mul_const (Real.cos (r 1))
  · exact ((Real.hasDerivAt_cos (r 1)).const_mul (a * modeY (r 0))).congr_deriv (by ring)

theorem seed_partial2 {r : Coord 2} (hr : 0 < r 0) :
    coordPartial 0 (coordPartial 0 (seedP a)) r = -(a * (Real.exp (-2 * r 0) * modeY (r 0))) * Real.cos (r 1) ∧
      coordPartial 1 (coordPartial 1 (seedP a)) r = -(a * modeY (r 0) * Real.cos (r 1)) := by
  have e0 := coordPartial_congr_of_isOpen (isOpen_late 0) (fun q hq => (seed_partial a hq).1) hr 0
  have e1 := coordPartial_congr_of_isOpen (isOpen_late 0) (fun q hq => (seed_partial a hq).2) hr 1
  rw [e0, e1]
  have s0 : DifferentiableAt ℝ (fun q : Coord 2 => a * modeYD (q 0) * Real.cos (q 1)) r :=
    d1 ((contDiffAt_const.mul (contDiffAt_modeY_time 1 hr).2).mul contDiff_cos_theta.contDiffAt)
  have s1 : DifferentiableAt ℝ (fun q : Coord 2 => -(a * modeY (q 0) * Real.sin (q 1))) r :=
    d1 ((contDiffAt_const.mul (contDiffAt_modeY_time 1 hr).1).mul contDiff_sin_theta.contDiffAt).neg
  constructor
  · exact (coordPartial_of_lines s0 (((hasDerivAt_modeYD hr).const_mul a).mul_const (Real.cos (r 1)))
      ((Real.hasDerivAt_cos (r 1)).const_mul (a * modeYD (r 0)))).1.trans (by ring)
  · exact (coordPartial_of_lines s1 (((hasDerivAt_modeY hr).const_mul a).mul_const (Real.sin (r 1))).neg
      ((Real.hasDerivAt_sin (r 1)).const_mul (a * modeY (r 0))).neg).2.trans (by ring)

theorem seedL_partial {r : Coord 2} (hr : 0 < r 0) :
    coordPartial 0 (seedL a) r = a ^ 2 * (modeYD (r 0) ^ 2 * Real.cos (r 1) ^ 2 +
        Real.exp (-2 * r 0) * modeY (r 0) ^ 2 * Real.sin (r 1) ^ 2) ∧
      coordPartial 1 (seedL a) r = -(2 * a ^ 2 * modeY (r 0) * modeYD (r 0) * Real.cos (r 1) * Real.sin (r 1)) := by
  refine coordPartial_of_lines (d1 (contDiffAt_seedL a 1 hr)) ?_ ?_
  · have f := hasDerivAt_modeY hr
    have g := hasDerivAt_modeYD hr
    have e : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * r 0)) (r 0) := by
      simpa [mul_comm] using ((hasDerivAt_id' (r 0)).const_mul (-2)).exp
    have h := ((((f.mul g).mul_const (Real.cos (r 1) ^ 2)).sub
      (((g.pow 2).add (e.mul (f.pow 2))).const_mul (1 / 2)))).const_mul (a ^ 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    have hs := Real.sin_sq_add_cos_sq (r 1)
    linear_combination (-(a ^ 2 * Real.exp (-2 * r 0) * modeY (r 0) ^ 2)) * hs
  · have c := Real.hasDerivAt_cos (r 1)
    have h := ((((c.pow 2).const_mul (modeY (r 0) * modeYD (r 0))).sub_const
      (1 / 2 * (modeYD (r 0) ^ 2 + Real.exp (-2 * r 0) * modeY (r 0) ^ 2)))).const_mul (a ^ 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring

theorem kasQ_partial (i : Fin 2) (r : Coord 2) : coordPartial i kasQ r = 0 := coordPartial_const _ _ _

theorem kasQ_partial2 (i : Fin 2) (r : Coord 2) : coordPartial i (coordPartial i kasQ) r = 0 := by
  have : coordPartial i kasQ = fun _ => 0 := funext (kasQ_partial i)
  rw [this]; exact coordPartial_const _ _ _

theorem seed_equations :
    FieldEquations (seedP a) kasQ (late 0) ∧ LambdaEquations (seedP a) kasQ (seedL a) (late 0) := by
  refine ⟨fun r hr => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · simp only [waveP, (seed_partial2 a hr).1, (seed_partial2 a hr).2, kasQ_partial]; ring
  · simp only [waveQ, kasQ_partial, kasQ_partial2]; ring
  · simp only [density, (seedL_partial a hr).1, (seed_partial a hr).1, (seed_partial a hr).2, kasQ_partial]; ring
  · simp only [flux, (seedL_partial a hr).2, (seed_partial a hr).1, (seed_partial a hr).2, kasQ_partial]; ring

/-! ### The first Ernst potential, `2a Y'(τ) sin θ` -/

theorem pTwoQ_partial {r : Coord 2} (hr : 0 < r 0) :
    coordPartial 0 (pTwoQ a) r = -(2 * a * (Real.exp (-2 * r 0) * modeY (r 0)) * Real.sin (r 1)) ∧
      coordPartial 1 (pTwoQ a) r = 2 * a * modeYD (r 0) * Real.cos (r 1) := by
  refine coordPartial_of_lines (d1 (contDiffAt_pTwoQ a 1 hr)) ?_ ?_
  · exact (((hasDerivAt_modeYD hr).const_mul (2 * a)).mul_const (Real.sin (r 1))).congr_deriv (by ring)
  · exact (Real.hasDerivAt_sin (r 1)).const_mul (2 * a * modeYD (r 0))

theorem pot_one_per : IsErnstPotential (pOneP a) (pOneQ a) (pTwoQ a) (late 0) := by
  intro r hr
  have hr' : 0 < r 0 := hr
  have hP0 := d1 (contDiffAt_seedP a 1 hr')
  have hQ0 : DifferentiableAt ℝ kasQ r := differentiableAt_const _
  have q0 := relQ_swap_partial hP0 hQ0 0
  have q1 := relQ_swap_partial hP0 hQ0 1
  have e2 := exp_two_relP_swap (seedP a) kasQ r
  simp only [kasQ_partial] at q0 q1
  have hk : kasQ r = 1 := rfl
  rw [hk] at q0 q1 e2
  have hE' : Real.exp (seedP a r) = (Real.exp (-seedP a r))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hy := Real.exp_pos (-seedP a r)
  have hN : 0 < (1 : ℝ) ^ 2 + Real.exp (-seedP a r) ^ 2 := by positivity
  obtain ⟨s0, s1⟩ := seed_partial a hr'
  obtain ⟨t0, t1⟩ := pTwoQ_partial a hr'
  refine ⟨?_, ?_⟩
  · show coordPartial 1 (pTwoQ a) r = Real.exp (2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r) *
      coordPartial 0 (WallCrossing.relQ WallCrossing.swapZ (seedP a) kasQ) r
    rw [t1, q0, e2, exp_two, s0, hE']
    field_simp
    ring
  · show coordPartial 0 (pTwoQ a) r = Real.exp (2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r - 2 * r 0) *
      coordPartial 1 (WallCrossing.relQ WallCrossing.swapZ (seedP a) kasQ) r
    have hx : Real.exp (2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r - 2 * r 0) =
        Real.exp (2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r) * Real.exp (-r 0) ^ 2 := by
      rw [show 2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r - 2 * r 0 =
        2 * WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ r + -2 * r 0 by ring, Real.exp_add, exp_neg_two]
    rw [t0, q1, hx, e2, exp_two, exp_neg_two, s1, hE']
    field_simp
    ring

/-! ### The chain is vacuum -/

theorem pOne_equations :
    FieldEquations (pOneP a) (pOneQ a) (late 0) ∧ LambdaEquations (pOneP a) (pOneQ a) (seedL a) (late 0) :=
  (WallCrossing.rel_equations_iff _ (isOpen_late 0) (fun r hr => c2 (contDiffAt_seedP a 2 hr))
    (fun _ _ => contDiffAt_const) (fun r hr => c2 (contDiffAt_seedL a 2 hr))).2 (seed_equations a)

theorem pTwo_equations :
    FieldEquations (pTwoP a) (pTwoQ a) (late 0) ∧ LambdaEquations (pTwoP a) (pTwoQ a) (pTwoL a) (late 0) :=
  ernst_equations (isOpen_late 0) (fun r hr => c2 (contDiffAt_pOneP a 2 hr)) (fun r hr => c2 (contDiffAt_pOneQ a 2 hr))
    (fun r hr => d1 (contDiffAt_seedL a 1 hr)) (pot_one_per a) (pOne_equations a).1 (pOne_equations a).2

theorem pThree_equations :
    FieldEquations (pThreeP a) (pThreeQ a) (late 0) ∧ LambdaEquations (pThreeP a) (pThreeQ a) (pTwoL a) (late 0) :=
  (WallCrossing.rel_equations_iff _ (isOpen_late 0) (fun r hr => c2 (contDiffAt_pTwoP a 2 hr))
    (fun r hr => c2 (contDiffAt_pTwoQ a 2 hr)) (fun r hr => c2 (contDiffAt_pTwoL a 2 hr))).2 (pTwo_equations a)

/-- The second Ernst potential exists on `τ > 0` (Poincaré). -/
theorem pFour_exists :
    ∃ R : Coord 2 → ℝ, (∀ r ∈ late 0, ContDiffAt ℝ 3 R r) ∧ IsErnstPotential (pThreeP a) (pThreeQ a) R (late 0) :=
  exists_ernstPotential (isOpen_late 0) (convex_late 0) (fun r hr => c3 (contDiffAt_pThreeP a 3 hr))
    (fun r hr => c3 (contDiffAt_pThreeQ a 3 hr)) (fun r hr => ((pThree_equations a).1 r hr).2)

/-- **The spike on the circle**, its `Q`: an Ernst potential of the false spikes. -/
def pFourQ : Coord 2 → ℝ := (pFour_exists a).choose
/-- Its `P`: `τ` minus that of the false spikes. -/
def pFourP : Coord 2 → ℝ := ernstP (pThreeP a)
/-- Its `λ`. -/
def pFourL : Coord 2 → ℝ := fun r => pTwoL a r + r 0 - 2 * pThreeP a r

theorem pFour_equations :
    FieldEquations (pFourP a) (pFourQ a) (late 0) ∧ LambdaEquations (pFourP a) (pFourQ a) (pFourL a) (late 0) :=
  ernst_equations (isOpen_late 0) (fun r hr => c2 (contDiffAt_pThreeP a 2 hr))
    (fun r hr => c2 (contDiffAt_pThreeQ a 2 hr)) (fun r hr => d1 (contDiffAt_pTwoL a 1 hr))
    (pFour_exists a).choose_spec.2 (pThree_equations a).1 (pThree_equations a).2

/-! ### Periodicity and parity -/

theorem swap_sym {P Q : Coord 2 → ℝ} {r r' : Coord 2} {c : ℝ} (hc : c ^ 2 = 1) (hP : P r' = P r)
    (hQ : Q r' = c * Q r) :
    WallCrossing.relP WallCrossing.swapZ P Q r' = WallCrossing.relP WallCrossing.swapZ P Q r ∧
      WallCrossing.relQ WallCrossing.swapZ P Q r' = c * WallCrossing.relQ WallCrossing.swapZ P Q r := by
  rw [relP_swap, relP_swap, relQ_swap, relQ_swap, hP, hQ, mul_pow, hc, one_mul]
  exact ⟨rfl, by ring⟩

theorem seedP_sym (t x : ℝ) : seedP a (pt t (x + 2 * Real.pi)) = seedP a (pt t x) ∧
    seedP a (pt t (-x)) = seedP a (pt t x) := by
  simp [seedP, Real.cos_add_two_pi, Real.cos_neg]

theorem pTwoQ_sym (t x : ℝ) : pTwoQ a (pt t (x + 2 * Real.pi)) = 1 * pTwoQ a (pt t x) ∧
    pTwoQ a (pt t (-x)) = -1 * pTwoQ a (pt t x) := by
  simp [pTwoQ, Real.sin_add_two_pi, Real.sin_neg]

theorem pOneP_sym (t x : ℝ) : pOneP a (pt t (x + 2 * Real.pi)) = pOneP a (pt t x) ∧
    pOneP a (pt t (-x)) = pOneP a (pt t x) :=
  ⟨(swap_sym (c := 1) (by norm_num) (seedP_sym a t x).1 (by simp [kasQ])).1,
    (swap_sym (c := 1) (by norm_num) (seedP_sym a t x).2 (by simp [kasQ])).1⟩

theorem pTwoP_sym (t x : ℝ) : pTwoP a (pt t (x + 2 * Real.pi)) = pTwoP a (pt t x) ∧
    pTwoP a (pt t (-x)) = pTwoP a (pt t x) := by
  refine ⟨?_, ?_⟩ <;> simp only [pTwoP, ernstP, pt_zero, (pOneP_sym a t x).1, (pOneP_sym a t x).2]

theorem pThree_sym (t x : ℝ) :
    pThreeP a (pt t (x + 2 * Real.pi)) = pThreeP a (pt t x) ∧ pThreeQ a (pt t (x + 2 * Real.pi)) = pThreeQ a (pt t x) ∧
      pThreeP a (pt t (-x)) = pThreeP a (pt t x) ∧ pThreeQ a (pt t (-x)) = -pThreeQ a (pt t x) := by
  obtain ⟨h1, h2⟩ := swap_sym (c := 1) (by norm_num) (pTwoP_sym a t x).1 (pTwoQ_sym a t x).1
  obtain ⟨h3, h4⟩ := swap_sym (c := -1) (by norm_num) (pTwoP_sym a t x).2 (pTwoQ_sym a t x).2
  exact ⟨h1, by rw [pThreeQ, h2, one_mul], h3, by rw [pThreeQ, h4, neg_one_mul]⟩

theorem pFourQ_per (t x : ℝ) (ht : 0 < t) : pFourQ a (pt t (x + 2 * Real.pi)) = pFourQ a (pt t x) :=
  ernstPotential_periodic (P := pThreeP a) (Q := pThreeQ a) (fun r hr => d1 (contDiffAt_pThreeQ a 1 hr))
    (fun r hr => ((pFour_exists a).choose_spec.1 r hr).differentiableAt (by norm_num)) (pFour_exists a).choose_spec.2
    (fun t x _ => (pThree_sym a t x).1) (fun t x _ => (pThree_sym a t x).2.1) (fun t x _ => (pThree_sym a t x).2.2.1)
    (fun t x _ => (pThree_sym a t x).2.2.2) t x ht

theorem pFourP_per (t x : ℝ) : pFourP a (pt t (x + 2 * Real.pi)) = pFourP a (pt t x) := by
  simp only [pFourP, ernstP, pt_zero, (pThree_sym a t x).1]

theorem pFourL_per (t x : ℝ) : pFourL a (pt t (x + 2 * Real.pi)) = pFourL a (pt t x) := by
  simp only [pFourL, pTwoL, seedL, pt_zero, pt_one, (pOneP_sym a t x).1, (pThree_sym a t x).1, Real.cos_add_two_pi]

/-- **The spike on the circle is a T³ Gowdy solution**: `C³`, `2π`-periodic in `θ`, solving the field equations on
`τ > 0`; so the tree's `asymptotic_velocity` applies to it. -/
theorem pFour_isGowdySolution : IsGowdySolution (pFourP a) (pFourQ a) 0 (2 * Real.pi) where
  pos := Real.two_pi_pos
  smP r hr := c3 ((contDiffAt_apply ℝ ℝ 0 r).sub (contDiffAt_pThreeP a 3 hr))
  smQ := (pFour_exists a).choose_spec.1
  perP t x _ := pFourP_per a t x
  perQ t x ht := pFourQ_per a t x ht
  eqs := (pFour_equations a).1

/-- **The spike on the circle solves Einstein's vacuum equations** on `τ > 0`, with all three functions `2π`-periodic. -/
theorem pFour_isVacuum : IsVacuum (gowdy (pFourP a) (pFourQ a) (pFourL a)) (base ⁻¹' late 0) :=
  (gowdy_isVacuum_iff (isOpen_late 0) (fun r hr => ((pFour_isGowdySolution a).smP r hr).of_le (by norm_num))
    (fun r hr => ((pFour_isGowdySolution a).smQ r hr).of_le (by norm_num))
    (fun r hr => c2 (((contDiffAt_pTwoL a 2 hr).add (contDiffAt_apply ℝ ℝ 0 r)).sub
      (contDiffAt_const.mul (contDiffAt_pThreeP a 2 hr))))).2 (pFour_equations a)

end periodic

/-! ### The velocity of the spike on the circle -/

section velocity

variable {a : ℝ}

/-- The chain of velocities along `θ`: `P₄_τ = 1 − P₃_τ`, `P₃_τ = P₂_τ + N₂_τ/N₂`, `P₂_τ = 1 − P₁_τ`. -/
theorem pFour_dtau (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    coordPartial 0 (pFourP a) (pt t θ) = 1 - (coordPartial 0 (pTwoP a) (pt t θ) +
      (2 * pTwoQ a (pt t θ) * coordPartial 0 (pTwoQ a) (pt t θ) -
        2 * Real.exp (-pTwoP a (pt t θ)) ^ 2 * coordPartial 0 (pTwoP a) (pt t θ)) /
          (pTwoQ a (pt t θ) ^ 2 + Real.exp (-pTwoP a (pt t θ)) ^ 2)) ∧
    coordPartial 0 (pTwoP a) (pt t θ) = 1 - (a * modeYD t * Real.cos θ +
      (2 * 1 * 0 - 2 * Real.exp (-(a * modeY t * Real.cos θ)) ^ 2 * (a * modeYD t * Real.cos θ)) /
        (1 ^ 2 + Real.exp (-(a * modeY t * Real.cos θ)) ^ 2)) ∧
    pTwoQ a (pt t θ) = 2 * a * modeYD t * Real.sin θ ∧
    coordPartial 0 (pTwoQ a) (pt t θ) = -(2 * a * (Real.exp (-2 * t) * modeY t) * Real.sin θ) := by
  have hr : 0 < (pt t θ) 0 := ht
  have h3 := relP_swap_partial (d1 (contDiffAt_pTwoP a 1 hr)) (d1 (contDiffAt_pTwoQ a 1 hr)) 0
  have h1 := relP_swap_partial (d1 (contDiffAt_seedP a 1 hr)) (differentiableAt_const (c := (1 : ℝ))) 0
  have e4 := ernstP_partial (d1 (contDiffAt_pThreeP a 1 hr)) 0
  have e2 := ernstP_partial (d1 (contDiffAt_pOneP a 1 hr)) 0
  simp only [if_true] at e4 e2
  have hs := (seed_partial a hr).1
  simp only [pt_zero, pt_one] at hs
  have hq := (pTwoQ_partial a hr).1
  simp only [pt_zero, pt_one] at hq
  refine ⟨?_, ?_, by simp [pTwoQ], hq⟩
  · rw [show pFourP a = ernstP (pThreeP a) from rfl, e4, show pThreeP a =
      WallCrossing.relP WallCrossing.swapZ (pTwoP a) (pTwoQ a) from rfl, h3]
  · rw [show pTwoP a = ernstP (pOneP a) from rfl, e2, show pOneP a =
      WallCrossing.relP WallCrossing.swapZ (seedP a) kasQ from rfl]
    have h1' := h1
    simp only [coordPartial_const] at h1'
    rw [show (kasQ : Coord 2 → ℝ) = fun _ => (1 : ℝ) from rfl, h1', hs]
    simp [seedP]

theorem tendsto_seed_vel (θ : ℝ) :
    Tendsto (fun t => a * modeYD t * Real.cos θ) atTop (𝓝 (a * Real.cos θ / (2 * Real.pi))) := by
  have := (tendsto_modeYD.const_mul a).mul_const (Real.cos θ)
  convert this using 2
  ring

theorem tendsto_P2_vel {θ : ℝ} (ha0 : 0 < a) (hc : 0 < Real.cos θ) :
    Tendsto (fun t => coordPartial 0 (pTwoP a) (pt t θ)) atTop (𝓝 (1 - a * Real.cos θ / (2 * Real.pi))) := by
  have hy : Tendsto (fun t => Real.exp (-(a * modeY t * Real.cos θ))) atTop (𝓝 0) := by
    have h := tendsto_modeY.const_mul_atTop (mul_pos ha0 hc)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun t => ?_
    simp only [Function.comp]; ring_nf
  have hv := tendsto_seed_vel (a := a) θ
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hv.add (((tendsto_const_nhds (x := 2 * 1 * (0 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (hy.pow 2) |>.mul hv)).div
    ((tendsto_const_nhds (x := (1 : ℝ) ^ 2)).add (hy.pow 2)) (by norm_num)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, add_zero,
    zero_div, Pi.div_apply] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [(pFour_dtau (a := a) θ ht).2.1]; ring

/-- **At the spike point `θ = 0`**: the velocity tends to `2 − a/(2π)`. -/
theorem pFour_velocity_zero (ha0 : 0 < a) :
    Tendsto (fun t => coordPartial 0 (pFourP a) (pt t 0)) atTop (𝓝 (2 - a / (2 * Real.pi))) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_P2_vel (θ := 0) ha0 (by simp))
  simp only [Real.cos_zero, mul_one] at h
  rw [show (2 : ℝ) - a / (2 * Real.pi) = 1 + (1 - a / (2 * Real.pi)) by ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨e4, -, eQ, -⟩ := pFour_dtau (a := a) 0 ht
  rw [e4, eQ]
  have hy := Real.exp_pos (-pTwoP a (pt t 0))
  simp only [Real.sin_zero, mul_zero, zero_mul, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  field_simp
  ring

/-- **Near the spike, `0 < |θ| < π/2`**: the velocity tends to `a cos θ/(2π)`. -/
theorem pFour_velocity_near (ha0 : 0 < a) (ha1 : a < 2 * Real.pi) {θ : ℝ} (hθ : θ ≠ 0) (hθ2 : |θ| < Real.pi / 2) :
    Tendsto (fun t => coordPartial 0 (pFourP a) (pt t θ)) atTop (𝓝 (a * Real.cos θ / (2 * Real.pi))) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩
  have hsin : Real.sin θ ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    have hpi := Real.pi_pos
    have h1 : |(n : ℝ) * Real.pi| < Real.pi / 2 := by rw [hn]; exact hθ2
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : |(n : ℝ)| < 1 := by nlinarith
    have h3 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h2
      have := abs_lt.1 this
      omega
    rw [h3] at hn; simp at hn; exact hθ hn.symm
  have hw : 0 < 1 - a * Real.cos θ / (2 * Real.pi) := by
    have hpi := Real.pi_pos
    have : a * Real.cos θ < 2 * Real.pi := by nlinarith [Real.cos_le_one θ]
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hv2 := tendsto_P2_vel (θ := θ) ha0 hc
  -- `P₂ → ∞` along the line, so `e^(−P₂) → 0`
  have hP2 : Tendsto (fun t => pTwoP a (pt t θ)) atTop atTop :=
    tendsto_atTop_of_hasDerivAt (T := 0) hw (fun s hs => hasDerivAt_tau (d1 (contDiffAt_pTwoP a 1 (by exact hs))))
      hv2
  have hy2 : Tendsto (fun t => Real.exp (-pTwoP a (pt t θ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hP2
  have hQ : Tendsto (fun t => 2 * a * modeYD t * Real.sin θ) atTop (𝓝 (2 * a * (1 / (2 * Real.pi)) * Real.sin θ)) :=
    ((tendsto_modeYD.const_mul (2 * a)).mul_const (Real.sin θ))
  have hdQ : Tendsto (fun t => -(2 * a * (Real.exp (-2 * t) * modeY t) * Real.sin θ)) atTop (𝓝 0) := by
    have := ((tendsto_exp_modeY.const_mul (2 * a)).mul_const (Real.sin θ)).neg
    simpa using this
  have hQ0 : 2 * a * (1 / (2 * Real.pi)) * Real.sin θ ≠ 0 := by
    have := Real.pi_pos; positivity
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hv2.add ((((tendsto_const_nhds (x := (2 : ℝ))).mul hQ).mul hdQ |>.sub
    (((tendsto_const_nhds (x := (2 : ℝ))).mul (hy2.pow 2)).mul hv2)).div ((hQ.pow 2).add (hy2.pow 2))
      (by simpa using pow_ne_zero 2 hQ0)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero, add_zero,
    zero_div, Pi.div_apply] at h
  rw [show a * Real.cos θ / (2 * Real.pi) = 1 - (1 - a * Real.cos θ / (2 * Real.pi)) by ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨e4, -, eQ, edQ⟩ := pFour_dtau (a := a) θ ht
  rw [e4, eQ, edQ]

/-- **A true spike on the circle.** For `0 < a < 2π` the space-time `(pFourP a, pFourQ a, pFourL a)` is a T³ Gowdy solution
(`C³`, `2π`-periodic, vacuum on `τ > 0`), so `bkl_locality_gowdy` (the tree's `points_decouple`) gives it an asymptotic
velocity `v(θ)` at every point of the circle, with the speed squared tending to `v(θ)²`. That velocity is `2 − a/(2π)` at
`θ = 0` and `a cos θ/(2π)` for `0 < |θ| < π/2`: it, and the speed, are discontinuous at `θ = 0`. -/
theorem periodic_spike (ha0 : 0 < a) (ha1 : a < 2 * Real.pi) :
    IsGowdySolution (pFourP a) (pFourQ a) 0 (2 * Real.pi) ∧
      IsVacuum (gowdy (pFourP a) (pFourQ a) (pFourL a)) (base ⁻¹' late 0) ∧
      (∀ t x, 0 < t → pFourL a (pt t (x + 2 * Real.pi)) = pFourL a (pt t x)) ∧
      ∃ v : ℝ → ℝ, (∀ θ, FreeLimit (pFourP a) (pFourQ a) (v θ) (coneF θ)) ∧
        (∀ θ, Tendsto (fun t => speedSq (pFourP a) (pFourQ a) (pt t θ)) atTop (𝓝 (v θ ^ 2))) ∧
        v 0 = 2 - a / (2 * Real.pi) ∧ (∀ θ, θ ≠ 0 → |θ| < Real.pi / 2 → v θ = a * Real.cos θ / (2 * Real.pi)) ∧
        ¬ ContinuousAt v 0 ∧ ¬ ContinuousAt (fun θ => v θ ^ 2) 0 := by
  have hG := pFour_isGowdySolution a
  have hV := pFour_isVacuum a
  have smL : ∀ r ∈ late 0, ContDiffAt ℝ 2 (pFourL a) r := fun r hr =>
    c2 (((contDiffAt_pTwoL a 2 hr).add (contDiffAt_apply ℝ ℝ 0 r)).sub (contDiffAt_const.mul (contDiffAt_pThreeP a 2 hr)))
  obtain ⟨v, hv, -, -⟩ := bkl_locality_gowdy Real.two_pi_pos hG.smP hG.smQ smL hG.perP hG.perQ hV
  have lim : ∀ θ, Tendsto (fun t => coordPartial 0 (pFourP a) (pt t θ)) atTop (𝓝 (v θ)) := fun θ =>
    (hv θ).velP.comp (tendsto_center θ)
  have v0 : v 0 = 2 - a / (2 * Real.pi) := tendsto_nhds_unique (lim 0) (pFour_velocity_zero ha0)
  have vθ : ∀ θ, θ ≠ 0 → |θ| < Real.pi / 2 → v θ = a * Real.cos θ / (2 * Real.pi) := fun θ h1 h2 =>
    tendsto_nhds_unique (lim θ) (pFour_velocity_near ha0 ha1 h1 h2)
  have hpi := Real.pi_pos
  set c := a / (2 * Real.pi) with hcdef
  have hc1 : c < 1 := by rw [hcdef, div_lt_one (by positivity)]; exact ha1
  have hc0 : 0 < c := by positivity
  -- near `0` the velocity is `c cos θ`, which tends to `c`
  have hev : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), v θ = a * Real.cos θ / (2 * Real.pi) := by
    have : ∀ᶠ θ in 𝓝 (0 : ℝ), |θ| < Real.pi / 2 := by
      have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
      exact continuous_abs.continuousAt.eventually_lt continuousAt_const h0
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with θ h1 h2 using vθ θ h2 h1
  have hcos : Tendsto (fun θ => a * Real.cos θ / (2 * Real.pi)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    have := ((Real.continuous_cos.tendsto 0).const_mul a).div_const (2 * Real.pi)
    rw [Real.cos_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hvl : Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝 c) := hcos.congr' (hev.mono fun θ h => h.symm)
  refine ⟨hG, hV, fun t x _ => pFourL_per a t x, v, hv, fun θ => ?_, v0, vθ, ?_, ?_⟩
  · have h1 := (hv θ).velP.comp (tendsto_center θ)
    have h2 := (hv θ).velQ.comp (tendsto_center θ)
    have h3 := (h1.pow 2).add (h2.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
    refine h3.congr fun t => ?_
    simp only [Function.comp, speedSq, exp_two]; ring
  · intro hcont
    have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hvl
    rw [v0] at this
    linarith
  · intro hcont
    have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) (hvl.pow 2)
    simp only [v0] at this
    nlinarith

/-- The speed squared tends to `v²` wherever the tree's `FreeLimit` holds. -/
theorem freeLimit_speed {P Q : Coord 2 → ℝ} {v θ : ℝ} (h : FreeLimit P Q v (coneF θ)) :
    Tendsto (fun t => speedSq P Q (pt t θ)) atTop (𝓝 (v ^ 2)) := by
  have h3 := ((h.velP.comp (tendsto_center θ)).pow 2).add ((h.velQ.comp (tendsto_center θ)).pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
  refine h3.congr fun t => ?_
  simp only [Function.comp, speedSq, exp_two]; ring

/-- **The spikes on the circle are true**: in every chart `(τ, θ, σ, δ) ↦ (τ, θ, aσ + bδ, cσ + dδ)` of the torus with an integer
matrix of determinant `±1` (the same space-time, `WallCrossing.pullback_cycleChart`), the speed squared has the same limits
`v(θ)²`, discontinuous at `θ = 0`. -/
theorem periodic_spike_true (B : GL (Fin 2) ℤ) {v : ℝ → ℝ}
    (hv : ∀ θ, FreeLimit (pFourP a) (pFourQ a) (v θ) (coneF θ)) (θ : ℝ) :
    Tendsto (fun t => speedSq (WallCrossing.relP B (pFourP a) (pFourQ a)) (WallCrossing.relQ B (pFourP a) (pFourQ a))
      (pt t θ)) atTop (𝓝 (v θ ^ 2)) := by
  refine (freeLimit_speed (hv θ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hG := pFour_isGowdySolution a
  exact (speedSq_rel B (((hG.smP (pt t θ) ht).differentiableAt (by norm_num)))
    (((hG.smQ (pt t θ) ht).differentiableAt (by norm_num)))).symm

end velocity

end RH.ColeyProblems
