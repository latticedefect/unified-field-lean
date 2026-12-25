import Vendor.Whole.Dec24.GravityLaw.KerrInterior
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Solution

/-!
# The asymptotic velocity of the rotating hole is 1

`KerrInterior.lean` writes the interior of the Kerr hole as a Gowdy space-time in the area-time chart `(τ, Z)`, on
`wedge k = {|Z| + e^(−τ) < k}`, `k = √(M² − a²)`. As `τ → ∞` at a fixed `Z₀` with `|Z₀| < k` the hole reaches its outer horizon.
The theorems of `Gowdy/Solution.lean` on the asymptotic velocity are for solutions periodic in space, and the hole is not
periodic in `Z`; here their conclusion is proved for the hole.

* `cos_uK_eq`, `cK_eq`: on the wedge, `cos u` and `cos θ` are functions `xS`, `yS` of `(e^(−2τ), Z)`, and these are smooth at
  `(0, Z₀)` (`contDiffAt_xS`, `contDiffAt_yS`), with values `1` and `Z₀/k` there.
* `freeLimit_of_smooth`: if `P = τ + F(e^(−2τ), Z)` and `Q = G(e^(−2τ), Z)` with `F`, `G` twice continuously differentiable at
  `(0, Z₀)` and `G_Z(0, Z₀) = 0`, then `P`, `Q` have the asymptotic velocity `1` at `Z₀`, in the sense `FreeLimit` of
  `Gowdy/Solution.lean`. No periodicity and no field equation is used.
* **`rK_tendsto`**, `cK_tendsto`: `r → M + k = r₊` and `cos θ → Z₀/k` (`rp_eq`: `r₊` is `RH.KerrComplexTime.rp`).
* **`kerr_freeLimit`**: `FreeLimit (kerrP M a k) (kerrQ M a k) 1 (coneF Z₀)`: on `|Z − Z₀| ≤ e^(−τ)`, `P_τ → 1`, `e^P Q_τ → 0`, and
  the other terms of the field equations tend to `0`.
* **`kerrP_velocity`**, `kerrQ_velocity`: the two velocities at the fixed point `Z₀`.
* **`kerrQ_tendsto`**: `Q → −Ω₊`, minus the angular velocity `RH.KerrComplexTime.omp` of the outer horizon, the value `torusX`
  takes there (`kerrQ_limit_eq_torusX`).
* **`kerrP_sub_tendsto`**: the boundary field, `P − τ → log g_φφ(r₊, Z₀/k)`; `gff_horizon` gives `g_φφ` there.
* **`kerr_null_velocity`**: along the two null directions of the `(τ, Z)` plane, `Dp P → 1`, `Dm P → 1`, `velp → 0`, `velm → 0`.
* `lambda_asymptotic_on`: `lambda_asymptotic` of `Gowdy/Solution.lean` with the equations for `λ` on any set that contains the
  shrinking interval at late time.
* **`kerrLam_asymptotic`**, `kerrLam_velocity`: `λ_τ → 1` and `e^(−τ) λ_Z → 0`.

What is not here: the points `|Z₀| ≥ k`, which the wedge does not contain at any time; the inner horizon, which is not in the
wedge; the rate of the convergence.

On the proof path: the hole is a point of the billiard with velocity `1`, and its end in the boundary of the half-plane is the
rotation of its horizon.
-/

set_option autoImplicit false

-- as in `KerrInterior.lean`: with these two global instances `simp` cannot decide an equation of indices.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.KerrVelocity

open Real Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open scoped Topology

variable {M a k Z₀ : ℝ} {q : Coord 2}

/-! ## 1. The coordinates `(e^(−2τ), Z)` -/

/-- `(τ, Z) ↦ (e^(−2τ), Z)`. -/
def sq (q : Coord 2) : Coord 2 := pt (exp (-2 * q 0)) (q 1)

theorem contDiff_sq {m : WithTop ℕ∞} : ContDiff ℝ m sq := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2)))
  · exact contDiff_apply ℝ ℝ (1 : Fin 2)

theorem deriv_exp_neg_two (x : ℝ) : deriv (fun s : ℝ => exp (-2 * s)) x = -2 * exp (-2 * x) := by
  have h : HasDerivAt (fun s : ℝ => exp (-2 * s)) (exp (-2 * x) * (-2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (-2)).exp
  rw [h.deriv]
  ring

theorem partial_S (q : Coord 2) (i : Fin 2) :
    coordPartial i (fun x : Coord 2 => exp (-2 * x 0)) q = if i = 0 then -2 * exp (-2 * q 0) else 0 := by
  rw [coordPartial_coord_fun (fun s : ℝ => exp (-2 * s)) i 0 q, deriv_exp_neg_two]

theorem coordPartial_sq (q : Coord 2) (i : Fin 2) :
    coordPartial i sq q = (if i = 0 then -2 * exp (-2 * q 0) else 0) • Pi.single (0 : Fin 2) (1 : ℝ) +
      (if i = 1 then (1 : ℝ) else 0) • Pi.single (1 : Fin 2) (1 : ℝ) := by
  have hd : DifferentiableAt ℝ sq q := (contDiff_sq (m := 1)).contDiffAt.differentiableAt one_ne_zero
  have key : ∀ j : Fin 2, coordPartial i sq q j = coordPartial i (fun x => sq x j) q := fun j => by
    have h := (hasFDerivAt_pi'.1 hd.hasFDerivAt j).fderiv
    show _ = fderiv ℝ (fun x => sq x j) q _
    rw [h]
    rfl
  ext j
  rw [key]
  fin_cases j
  · refine (partial_S q i).trans ?_
    fin_cases i <;> simp
  · refine (coordPartial_coord i 1 q).trans ?_
    fin_cases i <;> simp

theorem coordPartial_comp_sq {F : Coord 2 → ℝ} (hF : DifferentiableAt ℝ F (sq q)) (i : Fin 2) :
    coordPartial i (fun x => F (sq x)) q = (if i = 0 then -2 * exp (-2 * q 0) else 0) * coordPartial 0 F (sq q) +
      (if i = 1 then (1 : ℝ) else 0) * coordPartial 1 F (sq q) := by
  have hd : DifferentiableAt ℝ sq q := (contDiff_sq (m := 1)).contDiffAt.differentiableAt one_ne_zero
  have h := (hF.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  show fderiv ℝ (F ∘ sq) q _ = _
  rw [h, ContinuousLinearMap.comp_apply]
  show fderiv ℝ F (sq q) (coordPartial i sq q) = _
  rw [coordPartial_sq, map_add, map_smul, map_smul]
  rfl

theorem partial0_comp_sq {F : Coord 2 → ℝ} (hF : DifferentiableAt ℝ F (sq q)) :
    coordPartial 0 (fun x => F (sq x)) q = -2 * exp (-2 * q 0) * coordPartial 0 F (sq q) := by
  rw [coordPartial_comp_sq hF]; simp

theorem partial1_comp_sq {F : Coord 2 → ℝ} (hF : DifferentiableAt ℝ F (sq q)) :
    coordPartial 1 (fun x => F (sq x)) q = coordPartial 1 F (sq q) := by
  rw [coordPartial_comp_sq hF]; simp

/-- The first and second partial derivatives of `H = c τ + F(e^(−2τ), Z)`. -/
theorem jet_comp_sq {H F : Coord 2 → ℝ} {c : ℝ} (hH : ∀ᶠ x in 𝓝 q, H x = c * x 0 + F (sq x))
    (hF : ContDiffAt ℝ 2 F (sq q)) :
    coordPartial 0 H q = c - 2 * exp (-2 * q 0) * coordPartial 0 F (sq q) ∧
      coordPartial 1 H q = coordPartial 1 F (sq q) ∧
      coordPartial 0 (coordPartial 0 H) q = 4 * exp (-2 * q 0) * coordPartial 0 F (sq q) +
        4 * exp (-2 * q 0) ^ 2 * coordPartial 0 (coordPartial 0 F) (sq q) ∧
      coordPartial 1 (coordPartial 1 H) q = coordPartial 1 (coordPartial 1 F) (sq q) := by
  have hsd : ∀ x, DifferentiableAt ℝ sq x := fun x =>
    (contDiff_sq (m := 1)).contDiffAt.differentiableAt one_ne_zero
  have hdF : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ F (sq x) :=
    (hsd q).continuousAt.eventually (eventually_differentiableAt hF)
  have h0 : coordPartial 0 H =ᶠ[𝓝 q] fun x => c - 2 * exp (-2 * x 0) * coordPartial 0 F (sq x) := by
    filter_upwards [hH.eventually_nhds, hdF] with x hx hd
    have d0 : DifferentiableAt ℝ (fun y : Coord 2 => c * y 0) x :=
      ((contDiffAt_c0 x (m := 1)).differentiableAt one_ne_zero).const_mul c
    have d1 : DifferentiableAt ℝ (fun y => F (sq y)) x := hd.comp x (hsd x)
    rw [coordPartial_congr hx, coordPartial_add d0 d1, coordPartial_const_mul, coordPartial_coord,
      partial0_comp_sq hd]
    simp
    ring
  have h1 : coordPartial 1 H =ᶠ[𝓝 q] fun x => coordPartial 1 F (sq x) := by
    filter_upwards [hH.eventually_nhds, hdF] with x hx hd
    have d0 : DifferentiableAt ℝ (fun y : Coord 2 => c * y 0) x :=
      ((contDiffAt_c0 x (m := 1)).differentiableAt one_ne_zero).const_mul c
    have d1 : DifferentiableAt ℝ (fun y => F (sq y)) x := hd.comp x (hsd x)
    rw [coordPartial_congr hx, coordPartial_add d0 d1, coordPartial_const_mul, coordPartial_coord,
      partial1_comp_sq hd]
    simp
  have p0 := differentiableAt_coordPartial hF 0
  have p1 := differentiableAt_coordPartial hF 1
  have dS : DifferentiableAt ℝ (fun x : Coord 2 => exp (-2 * x 0)) q :=
    (((contDiffAt_c0 q (m := 1)).differentiableAt one_ne_zero).const_mul (-2)).exp
  refine ⟨h0.self_of_nhds, h1.self_of_nhds, ?_, ?_⟩
  · have d2 : DifferentiableAt ℝ (fun x : Coord 2 => 2 * exp (-2 * x 0)) q := dS.const_mul 2
    have d3 : DifferentiableAt ℝ (fun x => coordPartial 0 F (sq x)) q := p0.comp q (hsd q)
    rw [coordPartial_congr h0, coordPartial_sub (differentiableAt_const c) (d2.fun_mul d3),
      coordPartial_const, coordPartial_mul d2 d3, coordPartial_const_mul, partial_S,
      partial0_comp_sq p0]
    simp
    ring
  · rw [coordPartial_congr h1, partial1_comp_sq p1]

/-! ## 2. The shrinking interval -/

theorem tendsto_time (Z₀ : ℝ) : Tendsto (fun r : Coord 2 => r 0) (coneF Z₀) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem tendsto_R (Z₀ : ℝ) : Tendsto (fun r : Coord 2 => exp (-r 0)) (coneF Z₀) (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_time Z₀)

theorem tendsto_Z (Z₀ : ℝ) : Tendsto (fun r : Coord 2 => r 1) (coneF Z₀) (𝓝 Z₀) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_R Z₀)
  exact (mem_inf_of_right (mem_principal_self _) : {r : Coord 2 | |r 1 - Z₀| ≤ exp (-r 0)} ∈ coneF Z₀)

theorem tendsto_sq (Z₀ : ℝ) : Tendsto sq (coneF Z₀) (𝓝 (pt 0 Z₀)) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · have h := (tendsto_R Z₀).pow 2
    rw [zero_pow two_ne_zero] at h
    exact h.congr fun r => (Gowdy.exp_neg_two _).symm
  · exact tendsto_Z Z₀

/-- At late time the shrinking interval at `Z₀`, `|Z₀| < k`, lies in the wedge. -/
theorem eventually_wedge (hZ : |Z₀| < k) : ∀ᶠ r in coneF Z₀, r ∈ wedge k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hZ
  have m := (tendsto_Z Z₀).sub (tendsto_R Z₀)
  have p := (tendsto_Z Z₀).add (tendsto_R Z₀)
  rw [sub_zero] at m
  rw [add_zero] at p
  exact (m.eventually (lt_mem_nhds h1)).and (p.eventually (gt_mem_nhds h2))

/-- **Fields smooth in `(e^(−2τ), Z)` have the asymptotic velocity 1.** If near the shrinking interval at `Z₀`
`P = τ + F(e^(−2τ), Z)` and `Q = G(e^(−2τ), Z)`, with `F`, `G` twice continuously differentiable at `(0, Z₀)` and
`G_Z(0, Z₀) = 0`, then `P_τ → 1`, `e^P Q_τ → 0`, and the other terms of the field equations tend to `0`. -/
theorem freeLimit_of_smooth {P Q F G : Coord 2 → ℝ} {U : Set (Coord 2)} (hU : IsOpen U)
    (hcone : ∀ᶠ r in coneF Z₀, r ∈ U) (hP : ∀ r ∈ U, P r = r 0 + F (sq r)) (hQ : ∀ r ∈ U, Q r = G (sq r))
    (hF : ContDiffAt ℝ 2 F (pt 0 Z₀)) (hG : ContDiffAt ℝ 2 G (pt 0 Z₀)) (hG1 : coordPartial 1 G (pt 0 Z₀) = 0) :
    FreeLimit P Q 1 (coneF Z₀) := by
  have hR := tendsto_R Z₀
  have hs := tendsto_sq Z₀
  have c1 : ∀ {f : Coord 2 → ℝ}, ContDiffAt ℝ 2 f (pt 0 Z₀) → ∀ i,
      Tendsto (fun r => coordPartial i f (sq r)) (coneF Z₀) (𝓝 (coordPartial i f (pt 0 Z₀))) := fun hf i =>
    (differentiableAt_coordPartial hf i).continuousAt.tendsto.comp hs
  have c2 : ∀ {f : Coord 2 → ℝ}, ContDiffAt ℝ 2 f (pt 0 Z₀) → ∀ i,
      Tendsto (fun r => coordPartial i (coordPartial i f) (sq r)) (coneF Z₀)
        (𝓝 (coordPartial i (coordPartial i f) (pt 0 Z₀))) := fun hf i =>
    (contDiffAt_coordPartial (m := 0) (contDiffAt_coordPartial (m := 1) hf (by norm_num) i) (by norm_num)
      i).continuousAt.tendsto.comp hs
  have hE : Tendsto (fun r => exp (F (sq r))) (coneF Z₀) (𝓝 (exp (F (pt 0 Z₀)))) :=
    (Real.continuous_exp.tendsto _).comp (hF.continuousAt.tendsto.comp hs)
  have ev : ∀ᶠ r in coneF Z₀, r ∈ U ∧ ContDiffAt ℝ 2 F (sq r) ∧ ContDiffAt ℝ 2 G (sq r) :=
    hcone.and ((hs.eventually (hF.eventually (by simp))).and (hs.eventually (hG.eventually (by simp))))
  have nP : ∀ r ∈ U, ∀ᶠ x in 𝓝 r, P x = 1 * x 0 + F (sq x) := fun r hr =>
    eventually_of_mem (hU.mem_nhds hr) fun x hx => by rw [hP x hx, one_mul]
  have jP := fun r (hr : r ∈ U) (hf : ContDiffAt ℝ 2 F (sq r)) => jet_comp_sq (nP r hr) hf
  have nQ : ∀ r ∈ U, ∀ᶠ x in 𝓝 r, Q x = 0 * x 0 + G (sq x) := fun r hr =>
    eventually_of_mem (hU.mem_nhds hr) fun x hx => by rw [hQ x hx, zero_mul, zero_add]
  have jQ := fun r (hr : r ∈ U) (hf : ContDiffAt ℝ 2 G (sq r)) => jet_comp_sq (nQ r hr) hf
  have eP : ∀ r ∈ U, exp (P r) * exp (-r 0) = exp (F (sq r)) := fun r hr => by
    rw [hP r hr, ← exp_add]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (((hR.pow 2).const_mul 2).mul (c1 hF 0)).const_sub 1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    rw [(jP r hr.1 hr.2.1).1, Gowdy.exp_neg_two]
  · have h := ((hE.mul hR).mul (c1 hG 0)).const_mul (-2)
    simp only [mul_zero, zero_mul] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jQ r hr.1 hr.2.2).1, Gowdy.exp_neg_two, ← eP r hr.1]
    ring
  · have h := hR.mul (c1 hF 1)
    rw [zero_mul] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jP r hr.1 hr.2.1).2.1]
  · have h := hE.mul (c1 hG 1)
    rw [hG1, mul_zero] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jQ r hr.1 hr.2.2).2.1, ← eP r hr.1]
    ring
  · have h := (((hR.pow 2).const_mul 4).mul (c1 hF 0)).add ((((hR.pow 2).pow 2).const_mul 4).mul (c2 hF 0))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    rw [(jP r hr.1 hr.2.1).2.2.1, Gowdy.exp_neg_two]
  · have h := (((hE.mul hR).const_mul 4).mul (c1 hG 0)).add (((hE.mul (hR.pow 3)).const_mul 4).mul (c2 hG 0))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jQ r hr.1 hr.2.2).2.2.1, Gowdy.exp_neg_two, ← eP r hr.1]
    ring
  · have h := (hR.pow 2).mul (c2 hF 1)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jP r hr.1 hr.2.1).2.2.2, Gowdy.exp_neg_two]
  · have h := (hE.mul hR).mul (c2 hG 1)
    simp only [mul_zero, zero_mul] at h
    refine h.congr' (ev.mono fun r hr => ?_)
    beta_reduce
    rw [(jQ r hr.1 hr.2.2).2.2.2, Gowdy.exp_neg_two, ← eP r hr.1]
    ring

/-! ## 3. `cos u` and `cos θ` as smooth functions of `(e^(−2τ), Z)` -/

/-- `1 + cos(θ − u) cos(θ + u)`. -/
def abS (k : ℝ) (p : Coord 2) : ℝ := 1 + (p 1 ^ 2 - p 0) / k ^ 2

/-- `sin²(θ − u) sin²(θ + u)`. -/
def dsS (k : ℝ) (p : Coord 2) : ℝ := abS k p ^ 2 - (2 * p 1 / k) ^ 2

/-- `cos u`. -/
def xS (k : ℝ) (p : Coord 2) : ℝ := √((abS k p + √(dsS k p)) / 2)

/-- `cos θ`. -/
def yS (k : ℝ) (p : Coord 2) : ℝ := p 1 / (k * xS k p)

theorem cos_uK_eq (hk : 0 < k) (hq : q ∈ wedge k) : cos (uK k q) = xS k (sq q) := by
  obtain ⟨hsa, hsb, -, hcu, -, -, -⟩ := trig hk hq
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  have hcA : cos (al k q) = Af k q := cos_arccos (by linarith) hA.le
  have hcB : cos (be k q) = Bf k q := cos_arccos hB.le (by linarith)
  have hs : sq q 0 = exp (-q 0) ^ 2 := Gowdy.exp_neg_two _
  have hz : sq q 1 = q 1 := rfl
  have hk0 := hk.ne'
  have e1 : abS k (sq q) = 1 + cos (al k q) * cos (be k q) := by
    rw [hcA, hcB]
    unfold abS Af Bf
    rw [hs, hz]
    field_simp
    ring
  have e2 : 2 * sq q 1 / k = cos (al k q) + cos (be k q) := by
    rw [hcA, hcB]
    unfold Af Bf
    rw [hz]
    field_simp
    ring
  have e3 : dsS k (sq q) = (sin (al k q) * sin (be k q)) ^ 2 := by
    unfold dsS
    rw [e1, e2, mul_pow, sin_sq, sin_sq]
    ring
  have e4 : 2 * uK k q = be k q - al k q := by unfold uK; ring
  have e5 : cos (uK k q) ^ 2 = (1 + cos (al k q) * cos (be k q) + sin (al k q) * sin (be k q)) / 2 := by
    rw [cos_sq, e4, cos_sub]
    ring
  unfold xS
  rw [e3, Real.sqrt_sq (mul_pos hsa hsb).le, e1, ← e5, Real.sqrt_sq hcu.le]

theorem rK_eq (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) : rK M k q = M + k * xS k (sq q) := by
  unfold rK
  rw [cos_uK_eq hk hq]

theorem cK_eq (hk : 0 < k) (hq : q ∈ wedge k) : cK k q = yS k (sq q) := by
  obtain ⟨-, -, -, hcu, -, -, hZ⟩ := trig hk hq
  have hz : sq q 1 = q 1 := rfl
  unfold yS cK
  rw [← cos_uK_eq hk hq, hz, eq_div_iff (mul_pos hk hcu).ne', hZ]
  ring

theorem ratio_lt (hk : 0 < k) (hZ : |Z₀| < k) : 0 < 1 - (Z₀ / k) ^ 2 := by
  have h : |Z₀ / k| < 1 := by
    rw [abs_div, abs_of_pos hk, div_lt_one hk]
    exact hZ
  have := (sq_lt_one_iff_abs_lt_one _).2 h
  linarith

theorem abS_zero (k Z₀ : ℝ) : abS k (pt 0 Z₀) = 1 + (Z₀ / k) ^ 2 := by
  simp [abS, div_pow]

theorem dsS_zero (k Z₀ : ℝ) : dsS k (pt 0 Z₀) = (1 - (Z₀ / k) ^ 2) ^ 2 := by
  unfold dsS
  rw [abS_zero, pt_one]
  ring

theorem xS_zero (hk : 0 < k) (hZ : |Z₀| < k) : xS k (pt 0 Z₀) = 1 := by
  unfold xS
  rw [dsS_zero, Real.sqrt_sq (ratio_lt hk hZ).le, abS_zero,
    show (1 + (Z₀ / k) ^ 2 + (1 - (Z₀ / k) ^ 2)) / 2 = 1 by ring, Real.sqrt_one]

theorem yS_zero (hk : 0 < k) (hZ : |Z₀| < k) : yS k (pt 0 Z₀) = Z₀ / k := by
  unfold yS
  rw [xS_zero hk hZ, mul_one, pt_one]

theorem contDiffAt_xS (hk : 0 < k) (hZ : |Z₀| < k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (xS k) (pt 0 Z₀) := by
  have hab : ContDiffAt ℝ m (abS k) (pt 0 Z₀) :=
    contDiffAt_const.add ((((contDiffAt_c1 _).pow 2).sub (contDiffAt_c0 _)).div_const _)
  have hds : ContDiffAt ℝ m (dsS k) (pt 0 Z₀) :=
    (hab.pow 2).sub (((contDiffAt_const.mul (contDiffAt_c1 _)).div_const _).pow 2)
  have h1 : dsS k (pt 0 Z₀) ≠ 0 := by
    rw [dsS_zero]
    exact (pow_pos (ratio_lt hk hZ) 2).ne'
  have h2 : (abS k (pt 0 Z₀) + √(dsS k (pt 0 Z₀))) / 2 ≠ 0 := by
    rw [dsS_zero, Real.sqrt_sq (ratio_lt hk hZ).le, abS_zero]
    ring_nf
    norm_num
  exact ((hab.add (hds.sqrt h1)).div_const 2).sqrt h2

theorem contDiffAt_yS (hk : 0 < k) (hZ : |Z₀| < k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (yS k) (pt 0 Z₀) := by
  refine (contDiffAt_c1 _).div (contDiffAt_const.mul (contDiffAt_xS hk hZ)) ?_
  rw [xS_zero hk hZ, mul_one]
  exact hk.ne'

/-! ## 4. The hole reaches its outer horizon -/

/-- `r₊ = M + k` is the outer horizon of `KerrComplexTime.lean`. -/
theorem rp_eq (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : RH.KerrComplexTime.rp M a = M + k := by
  unfold RH.KerrComplexTime.rp RH.KerrComplexTime.D
  rw [← hkM, Real.sqrt_sq hk.le]

/-- `r → r₊` on the shrinking interval at `Z₀`. -/
theorem rK_tendsto_cone (M : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) : Tendsto (rK M k) (coneF Z₀) (𝓝 (M + k)) := by
  have h := (((contDiffAt_xS hk hZ (m := 0)).continuousAt.tendsto.comp (tendsto_sq Z₀)).const_mul k).const_add M
  rw [xS_zero hk hZ, mul_one] at h
  exact h.congr' ((eventually_wedge hZ).mono fun r hr => (rK_eq M hk hr).symm)

/-- `cos θ → Z₀/k` on the shrinking interval at `Z₀`. -/
theorem cK_tendsto_cone (hk : 0 < k) (hZ : |Z₀| < k) : Tendsto (cK k) (coneF Z₀) (𝓝 (Z₀ / k)) := by
  have h := (contDiffAt_yS hk hZ (m := 0)).continuousAt.tendsto.comp (tendsto_sq Z₀)
  rw [yS_zero hk hZ] at h
  exact h.congr' ((eventually_wedge hZ).mono fun r hr => (cK_eq hk hr).symm)

/-- **The hole reaches its outer horizon**: at every fixed `Z₀` with `|Z₀| < k`, `r → r₊ = M + k` as `τ → ∞`. -/
theorem rK_tendsto (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => rK M k (pt t Z₀)) atTop (𝓝 (M + k)) ∧ M + k = RH.KerrComplexTime.rp M a :=
  ⟨(rK_tendsto_cone M hk hZ).comp (tendsto_center Z₀), (rp_eq hk hkM).symm⟩

/-- At fixed `Z₀` with `|Z₀| < k`, `cos θ → Z₀/k`: the points of the horizon are labelled by `Z₀`. -/
theorem cK_tendsto (hk : 0 < k) (hZ : |Z₀| < k) : Tendsto (fun t => cK k (pt t Z₀)) atTop (𝓝 (Z₀ / k)) :=
  (cK_tendsto_cone hk hZ).comp (tendsto_center Z₀)

/-! ## 5. The fields as smooth functions of `(e^(−2τ), Z)` -/

/-- `g_φφ` as a function of `(e^(−2τ), Z)`. -/
def gS (M a k : ℝ) (p : Coord 2) : ℝ := gff M a (M + k * xS k p) (yS k p)

/-- `g_tφ/g_φφ` as a function of `(e^(−2τ), Z)`. -/
def qS (M a k : ℝ) (p : Coord 2) : ℝ := gtf M a (M + k * xS k p) (yS k p) / gS M a k p

theorem sig_ne (a c : ℝ) {r : ℝ} (hr : 0 < r) : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := by positivity

theorem gff_pos' (a : ℝ) {M r c : ℝ} (hM : 0 < M) (hr : 0 < r) (hc : 0 < 1 - c ^ 2) : 0 < gff M a r c := by
  unfold gff
  positivity

theorem gS_zero_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) : 0 < gS M a k (pt 0 Z₀) := by
  unfold gS
  rw [xS_zero hk hZ, yS_zero hk hZ]
  exact gff_pos' a hM (by linarith) (ratio_lt hk hZ)

theorem contDiffAt_rS (M : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun p => M + k * xS k p) (pt 0 Z₀) :=
  contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_xS hk hZ))

theorem sigS_ne (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) :
    (M + k * xS k (pt 0 Z₀)) ^ 2 + a ^ 2 * yS k (pt 0 Z₀) ^ 2 ≠ 0 := by
  rw [xS_zero hk hZ]
  exact sig_ne a _ (by linarith)

theorem contDiffAt_gS (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (gS M a k) (pt 0 Z₀) := by
  have hr : ContDiffAt ℝ m (fun p => M + k * xS k p) (pt 0 Z₀) := contDiffAt_rS M hk hZ
  have hc : ContDiffAt ℝ m (yS k) (pt 0 Z₀) := contDiffAt_yS hk hZ
  have hv : ContDiffAt ℝ m (fun p => 1 - yS k p ^ 2) (pt 0 Z₀) := contDiffAt_const.sub (hc.pow 2)
  exact hv.mul (((hr.pow 2).add contDiffAt_const).add
    (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div ((hr.pow 2).add (contDiffAt_const.mul (hc.pow 2)))
      (sigS_ne a hM hk hZ)))

theorem contDiffAt_qS (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (qS M a k) (pt 0 Z₀) := by
  have hr : ContDiffAt ℝ m (fun p => M + k * xS k p) (pt 0 Z₀) := contDiffAt_rS M hk hZ
  have hc : ContDiffAt ℝ m (yS k) (pt 0 Z₀) := contDiffAt_yS hk hZ
  have hv : ContDiffAt ℝ m (fun p => 1 - yS k p ^ 2) (pt 0 Z₀) := contDiffAt_const.sub (hc.pow 2)
  exact ((((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).neg).div
    ((hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))) (sigS_ne a hM hk hZ)).div (contDiffAt_gS a hM hk hZ)
      (gS_zero_pos a hM hk hZ).ne'

theorem kerrP_eq_smooth (M a : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) :
    kerrP M a k q = q 0 + log (gS M a k (sq q)) := by
  unfold kerrP gS
  rw [rK_eq M hk hq, cK_eq hk hq, add_comm]

theorem kerrQ_eq_smooth (M a : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) : kerrQ M a k q = qS M a k (sq q) := by
  unfold kerrQ qS gS
  rw [rK_eq M hk hq, cK_eq hk hq]

/-- `r₊² + a² = 2 M r₊`, with `r₊ = M + k`. -/
theorem horizon_eq (hkM : k ^ 2 = M ^ 2 - a ^ 2) : 2 * M * (M + k) = (M + k) ^ 2 + a ^ 2 := by
  linear_combination -hkM

/-- `g_φφ` on the outer horizon: `sin² θ (r₊² + a²)²/Σ₊`, with `cos θ = c`. -/
theorem gff_horizon (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (c : ℝ) :
    gff M a (M + k) c = (1 - c ^ 2) * ((M + k) ^ 2 + a ^ 2) ^ 2 / ((M + k) ^ 2 + a ^ 2 * c ^ 2) := by
  have hS := sig_ne a c (show 0 < M + k by linarith)
  have h := div_mul_cancel₀ (a ^ 2 * (2 * M * (M + k)) * (1 - c ^ 2)) hS
  rw [eq_div_iff hS]
  unfold gff
  rw [horizon_eq hkM] at h ⊢
  linear_combination (1 - c ^ 2) * h

/-- **On the horizon `Q` does not depend on the latitude**: at `e^(−2τ) = 0` it is `−Ω₊` for every `Z`. -/
theorem qS_zero (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    qS M a k (pt 0 Z₀) = -RH.KerrComplexTime.omp M a := by
  have hr : 0 < M + k := by linarith
  have hv := (ratio_lt hk hZ).ne'
  have hS := sig_ne a (Z₀ / k) hr
  have hg := (gff_pos' a hM hr (ratio_lt hk hZ)).ne'
  have hR : (M + k) ^ 2 + a ^ 2 ≠ 0 := by positivity
  have key := (eq_div_iff hS).1 (gff_horizon hM hk hkM (Z₀ / k))
  unfold qS gS RH.KerrComplexTime.omp
  rw [xS_zero hk hZ, yS_zero hk hZ, mul_one, rp_eq hk hkM, div_eq_iff hg]
  unfold gtf
  rw [horizon_eq hkM, div_eq_iff hS, mul_assoc (-(a / ((M + k) ^ 2 + a ^ 2))), key]
  generalize 1 - (Z₀ / k) ^ 2 = V
  field_simp

theorem partial1_qS_zero (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    coordPartial 1 (qS M a k) (pt 0 Z₀) = 0 := by
  rw [coordPartial_eq_deriv_update ((contDiffAt_qS a hM hk hZ (m := 1)).differentiableAt one_ne_zero)]
  have h : (fun t => qS M a k (Function.update (pt 0 Z₀) 1 t)) =ᶠ[𝓝 (pt 0 Z₀ 1)]
      fun _ => -RH.KerrComplexTime.omp M a := by
    have ho : ∀ᶠ t in 𝓝 Z₀, |t| < k := continuous_abs.continuousAt.eventually (gt_mem_nhds hZ)
    refine Eventually.mono (show ∀ᶠ t in 𝓝 (pt 0 Z₀ 1), |t| < k from ho) fun t ht => ?_
    have hu : Function.update (pt 0 Z₀) 1 t = pt 0 t := by
      ext j
      fin_cases j <;> simp [pt]
    show qS M a k (Function.update (pt 0 Z₀) 1 t) = _
    rw [hu, qS_zero hM hk hkM ht]
  rw [h.deriv_eq, deriv_const]

/-! ## 6. The asymptotic velocity of the hole -/

/-- **The rotating hole has the asymptotic velocity 1 at every point of its horizon.** For `|Z₀| < k`, uniformly on
`|Z − Z₀| ≤ e^(−τ)` as `τ → ∞`: `P_τ → 1`, `e^P Q_τ → 0`, and `e^(−τ) P_Z`, `e^(P−τ) Q_Z`, `P_ττ`, `e^P Q_ττ`, `e^(−2τ) P_ZZ`,
`e^(P−2τ) Q_ZZ` all tend to `0`: the conclusion of `cone_asymptotic_velocity` with `v = 1`, without periodicity. -/
theorem kerr_freeLimit (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    FreeLimit (kerrP M a k) (kerrQ M a k) 1 (coneF Z₀) :=
  freeLimit_of_smooth (F := fun p => log (gS M a k p)) (G := qS M a k) (isOpen_wedge k) (eventually_wedge hZ)
    (fun _ hr => kerrP_eq_smooth M a hk hr) (fun _ hr => kerrQ_eq_smooth M a hk hr)
    ((contDiffAt_gS a hM hk hZ).log (gS_zero_pos a hM hk hZ).ne') (contDiffAt_qS a hM hk hZ)
    (partial1_qS_zero hM hk hkM hZ)

/-- **The velocity of the hole is 1**: `P_τ → 1` at every fixed `Z₀` with `|Z₀| < k`. -/
theorem kerrP_velocity (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => coordPartial 0 (kerrP M a k) (pt t Z₀)) atTop (𝓝 1) :=
  (kerr_freeLimit hM hk hkM hZ).velP.comp (tendsto_center Z₀)

/-- The other component of the velocity vanishes: `e^P Q_τ → 0`. -/
theorem kerrQ_velocity (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => exp (kerrP M a k (pt t Z₀)) * coordPartial 0 (kerrQ M a k) (pt t Z₀)) atTop (𝓝 0) :=
  (kerr_freeLimit hM hk hkM hZ).velQ.comp (tendsto_center Z₀)

/-- `Q → −Ω₊` on the shrinking interval at `Z₀`. -/
theorem kerrQ_tendsto_cone (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (kerrQ M a k) (coneF Z₀) (𝓝 (-RH.KerrComplexTime.omp M a)) := by
  have h := (contDiffAt_qS a hM hk hZ (m := 0)).continuousAt.tendsto.comp (tendsto_sq Z₀)
  rw [qS_zero hM hk hkM hZ] at h
  exact h.congr' ((eventually_wedge hZ).mono fun r hr => (kerrQ_eq_smooth M a hk hr).symm)

/-- **`Q` tends to the rotation of the horizon**: `Q → −Ω₊`, the same at every `Z₀`. -/
theorem kerrQ_tendsto (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => kerrQ M a k (pt t Z₀)) atTop (𝓝 (-RH.KerrComplexTime.omp M a)) :=
  (kerrQ_tendsto_cone hM hk hkM hZ).comp (tendsto_center Z₀)

/-- The limit of `Q` is the first coordinate `torusX` of the shape of the symmetry torus at the outer horizon, at every
latitude (`KerrTorus.drag_rp`). -/
theorem kerrQ_limit_eq_torusX (ha : 0 < a) (haM : a < M) (θ : ℝ) :
    -RH.KerrComplexTime.omp M a = KerrTorus.torusX M a (RH.KerrComplexTime.rp M a) θ := by
  unfold KerrTorus.torusX
  rw [KerrTorus.drag_rp haM ha]

/-- **The boundary field**: `P − τ → log g_φφ(r₊, Z₀/k)` on the shrinking interval at `Z₀`. -/
theorem kerrP_sub_tendsto_cone (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun r => kerrP M a k r - r 0) (coneF Z₀) (𝓝 (log (gff M a (M + k) (Z₀ / k)))) := by
  have h := ((contDiffAt_gS a hM hk hZ (m := 0)).log (gS_zero_pos a hM hk hZ).ne').continuousAt.tendsto.comp
    (tendsto_sq Z₀)
  have e : gS M a k (pt 0 Z₀) = gff M a (M + k) (Z₀ / k) := by
    unfold gS
    rw [xS_zero hk hZ, yS_zero hk hZ, mul_one]
  rw [e] at h
  refine h.congr' ((eventually_wedge hZ).mono fun r hr => ?_)
  show log (gS M a k (sq r)) = kerrP M a k r - r 0
  rw [kerrP_eq_smooth M a hk hr, add_sub_cancel_left]

/-- The boundary field at fixed `Z₀`: `P − τ → log g_φφ(r₊, Z₀/k)` (`gff_horizon` gives the value in closed form). -/
theorem kerrP_sub_tendsto (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun t => kerrP M a k (pt t Z₀) - t) atTop (𝓝 (log (gff M a (M + k) (Z₀ / k)))) :=
  (kerrP_sub_tendsto_cone a hM hk hZ).comp (tendsto_center Z₀)

/-! ## 7. The two null directions -/

/-- A `FreeLimit` of velocity `v` gives the limits along the two null directions: `Dp P → v`, `e^P Dp Q → 0`, `Dm P → v`,
`e^P Dm Q → 0`, the conclusion of `cone_velocity`. -/
theorem null_of_freeLimit {P Q : Coord 2 → ℝ} {v : ℝ} {l : Filter (Coord 2)} (h : FreeLimit P Q v l) :
    Tendsto (Dp P) l (𝓝 v) ∧ Tendsto (velp P Q) l (𝓝 0) ∧ Tendsto (Dm P) l (𝓝 v) ∧ Tendsto (velm P Q) l (𝓝 0) := by
  have h1 := h.velP.add h.gradP
  have h2 := h.velQ.add h.gradQ
  have h3 := h.velP.sub h.gradP
  have h4 := h.velQ.sub h.gradQ
  rw [add_zero] at h1 h2
  rw [sub_zero] at h3 h4
  exact ⟨h1, h2.congr fun r => by simp only [velp, Dp]; ring, h3, h4.congr fun r => by simp only [velm, Dm]; ring⟩

/-- **The two null velocities of the hole on the shrinking interval at `Z₀`** have the same limit `(1, 0)`. -/
theorem kerr_null_cone (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (Dp (kerrP M a k)) (coneF Z₀) (𝓝 1) ∧ Tendsto (velp (kerrP M a k) (kerrQ M a k)) (coneF Z₀) (𝓝 0) ∧
      Tendsto (Dm (kerrP M a k)) (coneF Z₀) (𝓝 1) ∧ Tendsto (velm (kerrP M a k) (kerrQ M a k)) (coneF Z₀) (𝓝 0) :=
  null_of_freeLimit (kerr_freeLimit hM hk hkM hZ)

/-- **The two null directions arrive at the horizon with the same velocity**: at fixed `Z₀`, `Dp P → 1`, `e^P Dp Q → 0`,
`Dm P → 1`, `e^P Dm Q → 0`. -/
theorem kerr_null_velocity (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => Dp (kerrP M a k) (pt t Z₀)) atTop (𝓝 1) ∧
      Tendsto (fun t => velp (kerrP M a k) (kerrQ M a k) (pt t Z₀)) atTop (𝓝 0) ∧
      Tendsto (fun t => Dm (kerrP M a k) (pt t Z₀)) atTop (𝓝 1) ∧
      Tendsto (fun t => velm (kerrP M a k) (kerrQ M a k) (pt t Z₀)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := kerr_null_cone hM hk hkM hZ
  have c := tendsto_center Z₀
  exact ⟨h1.comp c, h2.comp c, h3.comp c, h4.comp c⟩

/-! ## 8. The field `λ` -/

/-- `lambda_asymptotic` of `Gowdy/Solution.lean`, with the two equations for `λ` on a set `V` that contains the shrinking
interval at late time, in place of a half-plane `{τ > T0}`: `λ_τ → v²` and `e^(−τ) λ_θ → 0`. -/
theorem lambda_asymptotic_on {P Q lam : Coord 2 → ℝ} {θ v : ℝ} {V : Set (Coord 2)} (hv : FreeLimit P Q v (coneF θ))
    (hV : ∀ᶠ r in coneF θ, r ∈ V) (hL : LambdaEquations P Q lam V) :
    Tendsto (coordPartial 0 lam) (coneF θ) (𝓝 (v ^ 2)) ∧
      Tendsto (fun r => exp (-r 0) * coordPartial 1 lam r) (coneF θ) (𝓝 0) := by
  constructor
  · have := ((hv.velP.pow 2).add (hv.gradP.pow 2)).add ((hv.velQ.pow 2).add (hv.gradQ.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    refine this.congr' (hV.mono fun r hr => ?_)
    rw [(hL r hr).1]; simp only [density, Gowdy.exp_two, Gowdy.exp_neg_two]; ring
  · have := ((hv.gradP.mul hv.velP).add (hv.gradQ.mul hv.velQ)).const_mul 2
    simp only [zero_mul, add_zero, mul_zero] at this
    refine this.congr' (hV.mono fun r hr => ?_)
    beta_reduce
    rw [(hL r hr).2]; simp only [flux, Gowdy.exp_two]; ring

/-- **The limits of `λ` for the hole**: on the shrinking interval at `Z₀`, `λ_τ → 1` and `e^(−τ) λ_Z → 0`. -/
theorem kerrLam_asymptotic (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (coordPartial 0 (kerrLam M a k)) (coneF Z₀) (𝓝 1) ∧
      Tendsto (fun r => exp (-r 0) * coordPartial 1 (kerrLam M a k) r) (coneF Z₀) (𝓝 0) := by
  have h := lambda_asymptotic_on (kerr_freeLimit hM hk hkM hZ) (eventually_wedge hZ)
    (kerr_interior_fieldEquations hM hk hkM).2
  rwa [one_pow] at h

/-- `λ_τ → 1` at every fixed `Z₀` with `|Z₀| < k`. -/
theorem kerrLam_velocity (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => coordPartial 0 (kerrLam M a k) (pt t Z₀)) atTop (𝓝 1) :=
  (kerrLam_asymptotic hM hk hkM hZ).1.comp (tendsto_center Z₀)

end RH.GravityLaw.KerrVelocity
