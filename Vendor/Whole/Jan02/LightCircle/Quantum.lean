import Vendor.Whole.Jan02.LightCircle.Dictionary
import Vendor.Whole.Jan01.UnfoldedMomentum.JointVac

/-!
# The quantum circle of tables follows light

`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`: the quantum lattice on the circle follows every vacuum Gowdy metric with two polarisations, and only those. By
`lit_iff_vacuum` gravity with one polarisation and light is the same thing in other letters, so the same lattice follows it.

* `place`: the table's point for a metric with light, `z = ψ + i e^((P − τ)/2)`: across is the potential of light, up is the size of the circle that it runs along.
* `EveryLit`, `OnlyLit`, **`rootIILight`**: one choice of observables, evolutions and numbers of points, with which the lattice follows every vacuum metric **and** every metric
  with light, off the walls but for a null set; and what its states follow, without ripples and with momentum zero, solves Einstein's and Maxwell's equations.
* `partner_lit`, **`one_state`**: a vacuum metric and its partner with light are followed by the same states.
* `turned`, **`light_is_followed`**: an example with light in it: an electric field along one circle that changes in time.

**What it teaches.** The quantum circle of tables does not know whether it is a circle of gravity with two polarisations or of gravity with one and light. The second polarisation
of gravity and light are one wave, read by two dictionaries; the first polarisation is read at half size and counted from the time.

**What it does not say.** Light along one of the two circles, and gravity with one polarisation beside it. With both polarisations and both potentials the table has four
dimensions, the complex hyperbolic plane, and this half plane lies in it; that is not here. The dictionary has the time in it. That the walls of the table are there for
light is put in: `ψ ↦ −ψ` is the conjugation of charge, `ψ ↦ ψ + 1` a shift of the potential by the unit of the circle's holonomy; the inversion mixes the metric and light.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightCircle

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
  RH.GravityLaw.UnfoldedFlow RH.GravityLaw.UnfoldedOnly
open RH.GravityLaw.EinsteinLimit (VacuumPair InTable)
open RH.GravityLaw.Gowdy (late gowdy base)
open RH.GravityLaw.UnfoldedLimit (Moves moves_of_inTable)
open scoped Topology

/-! ## 1. Every metric with light -/

/-- A vacuum metric, read as a metric with light. -/
theorem partner_lit {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsLit (gowdy (backP P) (fun _ => 0) (backL P lam)) 0 (along Q) (base ⁻¹' V) ↔ IsVacuum (gowdy P Q lam) (base ⁻¹' V) := by
  have h0 : ∀ r : Coord 2, ContDiffAt ℝ 2 (fun q : Coord 2 => q 0) r := fun r => (contDiffAt_apply ℝ ℝ 0 r).of_le le_top
  have b1 : ∀ r ∈ V, ContDiffAt ℝ 2 (backP P) r := fun r hr => (h0 r).sub (contDiffAt_const.mul (hP r hr))
  have b2 : ∀ r ∈ V, ContDiffAt ℝ 2 (backL P lam) r := fun r hr => ((contDiffAt_const.mul (hL r hr)).add (h0 r)).sub (contDiffAt_const.mul (hP r hr))
  rw [lit_iff_vacuum b1 hQ b2, (part_back P lam).1, (part_back P lam).2]

/-- **The table's point for a metric with light.** -/
theorem place (P ψ : Coord 2 → ℝ) (r : Coord 2) : ((gowdyPt (partP P) ψ r : ℍ) : ℂ) = ψ r + Real.exp ((P r - r 0) / 2) * Complex.I := by
  have e : -partP P r = (P r - r 0) / 2 := by unfold partP; ring
  refine Complex.ext ?_ ?_
  · show ψ r = _
    generalize Real.exp ((P r - r 0) / 2) = y; simp
  · show Real.exp (-partP P r) = _
    rw [e]; generalize Real.exp ((P r - r 0) / 2) = y; simp

/-- **Some periodic `λ` makes `(P, ψ, λ)` a metric with light**: all of Einstein's equations with the stress of light, and Maxwell's. -/
def LitPair (L : ℝ) (P ψ : Coord 2 → ℝ) (S : Set (Coord 2)) : Prop := ∃ lam : Coord 2 → ℝ, (∀ r ∈ S, ContDiffAt ℝ 2 lam r) ∧
  (∀ t x, Gowdy.pt t x ∈ S → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) ∧ IsLit (gowdy P (fun _ => 0) lam) 0 (along ψ) (base ⁻¹' S)

/-- **Every metric with light is followed**, if no relabelling of the table leaves all of it unchanged at any time and it meets the walls in a null set. -/
def EveryLit (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P ψ lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 ψ r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → ψ (Gowdy.pt t (x + L)) = ψ (Gowdy.pt t x)) →
  (∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) →
  IsLit (gowdy P (fun _ => 0) lam) 0 (along ψ) (base ⁻¹' late T0) → T0 < τ₀ → τ₀ < τ₁ → Moves (uni (partP P) ψ) τ₀ τ₁ → ThinWalls (partP P) ψ τ₀ τ₁ →
  ∃ x, FollowsVacuumU L f V N x (partP P) ψ τ₀ τ₁

/-- **What is followed is a metric with light.** -/
def OnlyLit (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P ψ : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HU (N ħ)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 ψ r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, ψ (Gowdy.pt t (x + L)) = ψ (Gowdy.pt t x)) →
  ThinWalls (partP P) ψ τ₀ τ₁ → FollowsVacuumU L f V N x (partP P) ψ τ₀ τ₁ → LitPair L P ψ {r | r 0 ∈ Ioo τ₀ τ₁}

theorem partP_period {P : Coord 2 → ℝ} {L t x : ℝ} (h : P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) : partP P (Gowdy.pt t (x + L)) = partP P (Gowdy.pt t x) := by
  unfold partP; rw [h]; simp

theorem everyLit_of_vacuum {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {N : ℝ → ℕ} (h : EveryVacuumU L f V N) : EveryLit L f V N := by
  intro P ψ lam T0 τ₀ τ₁ hP hψ hL pP pψ pL hlit h0 h01 hm hw
  have two : ∀ {F : Coord 2 → ℝ}, (∀ r ∈ late T0, ContDiffAt ℝ 3 F r) → ∀ r ∈ late T0, ContDiffAt ℝ 2 F r := fun hF r hr => (hF r hr).of_le (by norm_num)
  refine h (partP P) ψ (partL P lam) T0 τ₀ τ₁ (fun r hr => smooth_partP (hP r hr)) hψ (fun r hr => smooth_partL (two hP r hr) (hL r hr)) (fun t x ht => partP_period (pP t x ht)) pψ
    (fun t x ht => ?_) ((lit_iff_vacuum (two hP) (two hψ) hL).1 hlit) h0 h01 hm hw
  unfold partL; rw [pP t x ht, pL t x ht]; simp

theorem onlyLit_of_vacuum {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {N : ℝ → ℕ} (h : OnlyVacuumU L f V N) : OnlyLit L f V N := by
  intro P ψ τ₀ τ₁ x hP hψ pP pψ hw hx
  obtain ⟨l, h1, h2, h3⟩ := h (partP P) ψ τ₀ τ₁ x (fun r hr => smooth_partP (hP r hr)) hψ (fun t x => partP_period (pP t x)) pψ hw hx
  have h0 : ∀ r : Coord 2, ContDiffAt ℝ 2 (fun q : Coord 2 => q 0) r := fun r => (contDiffAt_apply ℝ ℝ 0 r).of_le le_top
  have e := (partner_lit (V := {r | r 0 ∈ Ioo τ₀ τ₁}) (fun r hr => smooth_partP (hP r hr)) (fun r hr => hψ r hr) h1).2 h3
  rw [(back_part P l).1] at e
  refine ⟨backL (partP P) l, fun r hr => ((contDiffAt_const.mul (h1 r hr)).add (h0 r)).sub (contDiffAt_const.mul (smooth_partP (hP r hr))), fun t x ht => ?_, e⟩
  unfold backL; rw [h2 t x ht, partP_period (pP t x)]; simp

/-! ## 2. Root II with light -/

/-- **Root II with light.** One choice of observables, of evolutions of the quantum lattice and of numbers of points serves for both: the vacuum metrics with two polarisations, and
the metrics with one polarisation and light. -/
def RootIILight : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ (EveryVacuumU L f V N ∧ OnlyVacuumU L f V N) ∧ EveryLit L f V N ∧ OnlyLit L f V N

/-- **Root II with light is a theorem.** -/
theorem rootIILight : RootIILight := fun L hL => by
  obtain ⟨f, V, N, h1, h2, h3, h4, h5⟩ := rootIIVacuumUnfolded L hL
  exact ⟨f, V, N, h1, h2, h3, ⟨h4, h5⟩, everyLit_of_vacuum h4, onlyLit_of_vacuum h5⟩

/-- **One state, two universes**: what follows a vacuum metric with the polarisations `P`, `Q` follows the metric with the polarisation `τ − 2P` and the light `Q`. -/
theorem one_state {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {N : ℝ → ℕ} {x : ∀ ħ, HU (N ħ)} {P Q : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} :
    FollowsVacuumU L f V N x P Q τ₀ τ₁ ↔ FollowsVacuumU L f V N x (partP (backP P)) Q τ₀ τ₁ := by rw [(part_back P P).1]

/-! ## 3. Light that changes in time -/

/-- A universe in free flight over the table: half a circle about `1/4`. -/
def flightP (t : ℝ) : ℝ := Real.log (Real.cosh (t / 20) / 2)
@[inherit_doc flightP]
def flightQ (t : ℝ) : ℝ := 1 / 4 + 2 * (Real.sinh (t / 20) / Real.cosh (t / 20))

theorem flightP_deriv (t : ℝ) : HasDerivAt flightP (1 / 20 * (Real.sinh (t / 20) / Real.cosh (t / 20))) t := by
  have hc := (Real.cosh_pos (t / 20)).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.cosh (t / 20) / 2) (Real.sinh (t / 20) * (1 / 20) / 2) t := ((Real.hasDerivAt_cosh _).comp t ((hasDerivAt_id t).div_const 20)).div_const 2
  refine (h1.log (by positivity)).congr_deriv ?_
  field_simp

theorem tanh_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => Real.sinh (t / 20) / Real.cosh (t / 20)) (1 / 20 / Real.cosh (t / 20) ^ 2) t := by
  have hc := (Real.cosh_pos (t / 20)).ne'
  have h1 : HasDerivAt (fun t : ℝ => Real.sinh (t / 20)) (Real.cosh (t / 20) * (1 / 20)) t := (Real.hasDerivAt_sinh _).comp t ((hasDerivAt_id t).div_const 20)
  have h2 : HasDerivAt (fun t : ℝ => Real.cosh (t / 20)) (Real.sinh (t / 20) * (1 / 20)) t := (Real.hasDerivAt_cosh _).comp t ((hasDerivAt_id t).div_const 20)
  refine (h1.div h2 hc).congr_deriv ?_
  have := Real.cosh_sq_sub_sinh_sq (t / 20)
  field_simp
  linarith

theorem flightQ_deriv (t : ℝ) : HasDerivAt flightQ (1 / 10 / Real.cosh (t / 20) ^ 2) t :=
  (((tanh_deriv t).const_mul 2).const_add (1 / 4)).congr_deriv (by ring)

theorem flight_exp (t : ℝ) : Real.exp (2 * flightP t) = Real.cosh (t / 20) ^ 2 / 4 := by
  rw [Gowdy.exp_two, flightP, Real.exp_log (by have := Real.cosh_pos (t / 20); positivity)]; ring

/-- The flight solves the field equations. -/
theorem flight_field : Gowdy.FieldEquations (fun r => flightP (r 0)) (fun r => flightQ (r 0)) univ := by
  rw [Gowdy.homogeneous_iff_ode]
  have d1 : deriv flightP = fun t => 1 / 20 * (Real.sinh (t / 20) / Real.cosh (t / 20)) := funext fun t => (flightP_deriv t).deriv
  have d2 : deriv flightQ = fun t => 1 / 10 / Real.cosh (t / 20) ^ 2 := funext fun t => (flightQ_deriv t).deriv
  intro t
  have hc := (Real.cosh_pos (t / 20)).ne'
  constructor
  · rw [flight_exp, d1, d2]
    rw [((tanh_deriv t).const_mul (1 / 20)).deriv]
    field_simp; norm_num
  · rw [d1, d2]
    have h2 : HasDerivAt (fun t : ℝ => Real.cosh (t / 20)) (Real.sinh (t / 20) * (1 / 20)) t := (Real.hasDerivAt_cosh _).comp t ((hasDerivAt_id t).div_const 20)
    have h3 : HasDerivAt (fun t : ℝ => 1 / 10 / Real.cosh (t / 20) ^ 2) (-(1 / 100) * Real.sinh (t / 20) / Real.cosh (t / 20) ^ 3) t := by
      refine ((hasDerivAt_const t (1 / 10 : ℝ)).div (h2.pow 2) (pow_ne_zero 2 hc)).congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp; ring
    rw [h3.deriv]
    field_simp; ring

theorem smooth_flightP {n : ℕ} (r : Coord 2) : ContDiffAt ℝ n (fun r : Coord 2 => flightP (r 0)) r := by
  have h : ContDiff ℝ n flightP := by
    unfold flightP
    exact ((Real.contDiff_cosh.comp (contDiff_id.div_const 20)).div_const 2).log fun t => by have := Real.cosh_pos (id t / 20); positivity
  exact (h.comp (contDiff_apply ℝ ℝ 0)).contDiffAt

theorem smooth_flightQ {n : ℕ} (r : Coord 2) : ContDiffAt ℝ n (fun r : Coord 2 => flightQ (r 0)) r := by
  have h : ContDiff ℝ n flightQ := by
    unfold flightQ
    exact contDiff_const.add (contDiff_const.mul ((Real.contDiff_sinh.comp (contDiff_id.div_const 20)).div (Real.contDiff_cosh.comp (contDiff_id.div_const 20))
      fun t => (Real.cosh_pos _).ne'))
  exact (h.comp (contDiff_apply ℝ ℝ 0)).contDiffAt

theorem flight_lambda : Gowdy.LambdaEquations (fun r => flightP (r 0)) (fun r => flightQ (r 0)) (fun r => r 0 / 400) univ := by
  intro r _
  have hc := (Real.cosh_pos (r 0 / 20)).ne'
  have t := Real.cosh_sq_sub_sinh_sq (r 0 / 20)
  have e : ∀ i, coordPartial i (fun r : Coord 2 => r 0 / 400) r = if i = 0 then 1 / 400 else 0 := fun i => by
    rw [Gowdy.coordPartial_time (fun t => t / 400)]
    simp only [((hasDerivAt_id' (r 0)).div_const 400).deriv]
  simp only [Gowdy.density, Gowdy.flux, Gowdy.coordPartial_time, e, (flightP_deriv _).deriv, (flightQ_deriv _).deriv, flight_exp]
  norm_num
  field_simp
  nlinarith

/-- **The universe with light**: its first polarisation is `τ − 2 log(cosh(τ/20)/2)`, and the potential of the light is `1/4 + 2 tanh(τ/20)`. -/
theorem flight_lit (V : Set (Coord 2)) (hV : IsOpen V) :
    IsLit (gowdy (backP fun r => flightP (r 0)) (fun _ => 0) (backL (fun r => flightP (r 0)) fun r => r 0 / 400)) 0 (along fun r => flightQ (r 0)) (base ⁻¹' V) := by
  have h3 : ∀ r : Coord 2, ContDiffAt ℝ 2 (fun r : Coord 2 => r 0 / 400) r := fun r => ((contDiff_apply ℝ ℝ 0).div_const 400).contDiffAt
  rw [partner_lit (fun r _ => smooth_flightP r) (fun r _ => smooth_flightQ r) fun r _ => h3 r,
    Gowdy.gowdy_isVacuum_iff hV (fun r _ => smooth_flightP r) (fun r _ => smooth_flightQ r) fun r _ => h3 r]
  exact ⟨fun r _ => flight_field r trivial, fun r _ => flight_lambda r trivial⟩

/-- **There is an electric field in it, at every moment**, along the circle, and it is not constant: `ψ_τ = 1/(10 cosh²(τ/20))`. -/
theorem flight_shines (p : Coord 4) : curl (along fun r => flightQ (r 0)) p 0 2 = 1 / 10 / Real.cosh (p 0 / 20) ^ 2 ∧ 0 < curl (along fun r => flightQ (r 0)) p 0 2 := by
  have h : curl (along fun r => flightQ (r 0)) p 0 2 = 1 / 10 / Real.cosh (p 0 / 20) ^ 2 := by
    rw [curl_along ((smooth_flightQ (n := 1) (base p)).differentiableAt (by norm_num))]
    show coordPartial 0 (fun r : Coord 2 => flightQ (r 0)) (base p) = _
    rw [Gowdy.coordPartial_time]
    exact (flightQ_deriv _).deriv
  have hc := Real.cosh_pos (p 0 / 20)
  exact ⟨h, by rw [h]; positivity⟩

/-- It stays in one copy of the table for the times from `0` to `1`. -/
theorem flight_inTable : InTable (fun r => flightP (r 0)) (fun r => flightQ (r 0)) 0 1 := by
  refine ⟨1, fun t ht θ => ?_⟩
  rw [one_smul]
  set u := t / 20 with hu
  have u0 : 0 ≤ u := div_nonneg ht.1 (by norm_num)
  have u1 : u ≤ 1 / 20 := by rw [hu]; linarith [ht.2]
  have hc := Real.cosh_pos u
  have s0 : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.2 u0
  have hq := Real.cosh_sq_sub_sinh_sq u
  -- the slope is below an eighth
  have small : Real.sinh u / Real.cosh u < 1 / 8 := by
    rw [div_lt_iff₀ hc, Real.sinh_eq, Real.cosh_eq]
    have a : 1 - 2 * u ≤ Real.exp (-(2 * u)) := by have := Real.add_one_le_exp (-(2 * u)); linarith
    have b : Real.exp (-u) = Real.exp u * Real.exp (-(2 * u)) := by rw [← Real.exp_add]; congr 1; ring
    have c := Real.exp_pos u
    have d : Real.exp u * (1 - 2 * u) ≤ Real.exp (-u) := by rw [b]; exact mul_le_mul_of_nonneg_left a c.le
    nlinarith
  have r0 : 0 ≤ Real.sinh u / Real.cosh u := div_nonneg s0 hc.le
  have re : (gowdyPt (fun r => flightP (r 0)) (fun r => flightQ (r 0)) (Gowdy.pt t θ)).re = 1 / 4 + 2 * (Real.sinh u / Real.cosh u) := rfl
  have im : (gowdyPt (fun r => flightP (r 0)) (fun r => flightQ (r 0)) (Gowdy.pt t θ)).im = 2 / Real.cosh u := by
    show Real.exp (-Real.log (Real.cosh u / 2)) = _
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have im2 : (2 / Real.cosh u) ^ 2 = 4 * (1 - (Real.sinh u / Real.cosh u) ^ 2) := by field_simp; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [re]; linarith
  · rw [re]; linarith
  · first
      | (rw [re, im, im2]; nlinarith)
      | (rw [UpperHalfPlane.normSq_apply] ; rw [re, im]; nlinarith)
      | (show 1 < Complex.normSq _; rw [Complex.normSq_apply]; show 1 < (gowdyPt _ _ _).re * (gowdyPt _ _ _).re + (gowdyPt _ _ _).im * (gowdyPt _ _ _).im; rw [re, im]; nlinarith)

/-- **Light is followed by the quantum circle**: in every system of `rootIILight` there are states that follow the universe with the electric field above, from the time `0` to `1`. -/
theorem light_is_followed {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} {N : ℝ → ℕ} (h : EveryLit L f V N) :
    ∃ x, FollowsVacuumU L f V N x (partP (backP fun r => flightP (r 0))) (fun r => flightQ (r 0)) 0 1 := by
  have h0 : ∀ {n : ℕ} (r : Coord 2), ContDiffAt ℝ n (fun q : Coord 2 => q 0) r := fun r => (contDiff_apply ℝ ℝ 0).contDiffAt
  have h3 : ∀ r : Coord 2, ContDiffAt ℝ 2 (fun r : Coord 2 => r 0 / 400) r := fun r => ((contDiff_apply ℝ ℝ 0).div_const 400).contDiffAt
  have e := (part_back (fun r => flightP (r 0)) fun r => r 0 / 400).1
  refine h (backP fun r => flightP (r 0)) (fun r => flightQ (r 0)) (backL (fun r => flightP (r 0)) fun r => r 0 / 400) (-1) 0 1
    (fun r _ => (h0 (n := 3) r).sub (contDiffAt_const.mul (smooth_flightP (n := 3) r))) (fun r _ => smooth_flightQ (n := 3) r)
    (fun r _ => ((contDiffAt_const.mul (h3 r)).add (h0 (n := 2) r)).sub (contDiffAt_const.mul (smooth_flightP (n := 2) r))) (fun t x _ => rfl) (fun t x _ => rfl) (fun t x _ => rfl)
    (flight_lit _ (Gowdy.isOpen_late _)) (by norm_num) one_pos ?_ ?_
  · rw [e]; exact moves_of_inTable flight_inTable
  · rw [e]; exact thinWalls_of_inTable flight_inTable

end RH.LightCircle

end

#print axioms RH.LightCircle.rootIILight
#print axioms RH.LightCircle.light_is_followed
#print axioms RH.LightCircle.flight_shines
