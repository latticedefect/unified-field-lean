import Vendor.Whole.Dec30.ShannonGravity.MirrorRing
import Vendor.Whole.Dec25.WeakCoupling.GluedHole
import Vendor.Whole.Nov17.YmGapNewer.WickAngle

/-!
# The two speeds of light round a spinning hole are two boosts, their mean is the plaquette, and the orbits are where they peak

Tom, 2026-12-31: "we know the two speeds to the inner ourter orbits ergosphers and that it cause the alttice to do holomony its realivaility".

`MirrorRing.lean` has the two rates `fwd`, `bwd` at which light goes round the circle `r` in the equator. Read them as speeds on the rim `ρ = √(r² + a²)`. With the rapidities `η = arsinh (a/r)` (`spinBoost`) and `ζ = arsinh √(Δ/2Mr)` (`openBoost`):

* **`two_boosts`**: `ρ · fwd = tanh (η + ζ)` and `ρ · bwd = tanh (η − ζ)`. This is Einstein's addition of speeds: the hole's spin gives `η`, and light's own way round adds `ζ` forward and backward.
* **`mean_is_plaquette`**: the mean `η` is the plaquette that the tree reads for the plane of the spin (`RH.SharedLink.plane`, `U = (r + ia)/ρ`): its angle is `gd η`, the Wick turn of the boost (`WickAngle.gd`). So half the sum of the two rapidities of light is the holonomy's boost, at every radius.
* **`horizon_iff`**, **`shell_iff`**, `outside_iff`: the horizon is where `ζ = 0`, the shell `2M` where `ζ = η`, and outside it `ζ > η`.
* **`orbit_iff_peak_fwd`**, **`orbit_iff_peak_bwd`**: light goes round freely, with no mirrors, exactly where a rate does not change with `r`: the inner orbit for the forward one, the outer orbit for the backward one.
* **`clock_does_not_close`**: outside `2M`, go once round keeping at each step to what a clock at rest calls the same time: far-off time does not come back, it is `2π · 2J/(r − 2M)` off; and the delay between the two flashes (`MirrorRing.home_first`) is twice that. That gap is the holonomy of time round the ring.

**Used by name.** `light_round_iff`, `bwd_sign`, `home_first`, `ringNorm_mul`; `nullOrbit_In_iff`, `ring_eq` (`KerrGeodesic/Photon.lean`); `plane`, `c0_plane`, `c1_plane`; `gd`, `cos_gd`, `sin_gd`.

**Triviality check.** `two_boosts` is the addition theorem of `tanh` once the two rapidities are named; that a null circle is a geodesic where the rate is stationary is known. New is that they fit: one pair of rapidities gives the horizon, the shell, the two orbits, the delay, and the plaquette of the tree.

What is not here: that a lattice's plaquette is turned by a hole; `plane` is the tree's reading of a plane of spin as a plaquette (`GluedHole.lean`), with no dynamics.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TwoBoosts

open Real Filter Topology
open RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon RH.MirrorRing
open RH.FabricEntropy (angMom)

variable {M a r : ℝ}

/-- The rapidity of the spin at the radius `r`. -/
def spinBoost (a r : ℝ) : ℝ := arsinh (a / r)

/-- The rapidity that light's own way round adds to it. -/
def openBoost (M a r : ℝ) : ℝ := arsinh √(Del M a r / (2 * M * r))

/-! ## 1. Two boosts -/

theorem spin_values (hr : 0 < r) : sinh (spinBoost a r) = a / r ∧ cosh (spinBoost a r) = √(r ^ 2 + a ^ 2) / r := by
  refine ⟨sinh_arsinh _, ?_⟩
  rw [spinBoost, cosh_arsinh, show 1 + (a / r) ^ 2 = (r ^ 2 + a ^ 2) / r ^ 2 by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]

theorem open_values (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : sinh (openBoost M a r) = √(Del M a r) / √(2 * M * r) ∧ cosh (openBoost M a r) = √(r ^ 2 + a ^ 2) / √(2 * M * r) := by
  have hm : 0 < 2 * M * r := by positivity
  refine ⟨by rw [openBoost, sinh_arsinh, Real.sqrt_div hD], ?_⟩
  rw [openBoost, cosh_arsinh, Real.sq_sqrt (by positivity), show 1 + Del M a r / (2 * M * r) = (r ^ 2 + a ^ 2) / (2 * M * r) by unfold Del; field_simp; ring, Real.sqrt_div (by positivity)]

/-- **The two speeds of light on the rim are the spin's speed with light's own added, forward and backward**, by the addition of speeds of relativity. -/
theorem two_boosts (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) :
    √(r ^ 2 + a ^ 2) * fwd M a r = tanh (spinBoost a r + openBoost M a r) ∧ √(r ^ 2 + a ^ 2) * bwd M a r = tanh (spinBoost a r - openBoost M a r) := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM.le hr hD
  obtain ⟨s1, c1⟩ := spin_values (a := a) hr
  obtain ⟨s2, c2⟩ := open_values (a := a) hM hr hD
  have hρ : 0 < √(r ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm : 0 < √(2 * M * r) := Real.sqrt_pos.2 (by positivity)
  have hq := Real.sq_sqrt (show 0 ≤ r ^ 2 + a ^ 2 by positivity)
  constructor
  · rw [tanh_eq_sinh_div_cosh, sinh_add, cosh_add, s1, c1, s2, c2, fwd]
    have e : √(r ^ 2 + a ^ 2) / r * (√(r ^ 2 + a ^ 2) / √(2 * M * r)) + a / r * (√(Del M a r) / √(2 * M * r)) = (r ^ 2 + a ^ 2 + a * √(Del M a r)) / (r * √(2 * M * r)) := by
      field_simp; rw [hq]
    rw [e, eq_div_iff (by positivity)]
    field_simp
  · rw [tanh_eq_sinh_div_cosh, sinh_sub, cosh_sub, s1, c1, s2, c2, bwd]
    have e : √(r ^ 2 + a ^ 2) / r * (√(r ^ 2 + a ^ 2) / √(2 * M * r)) - a / r * (√(Del M a r) / √(2 * M * r)) = (r ^ 2 + a ^ 2 - a * √(Del M a r)) / (r * √(2 * M * r)) := by
      field_simp; rw [hq]
    rw [e, eq_div_iff (by positivity)]
    field_simp

/-! ## 2. The mean is the plaquette -/

/-- **The mean of the two rapidities of light is the boost of the plane's plaquette**: the plaquette `U = (r + ia)/√(r² + a²)` turns by `gd η`, the Wick turn of the spin's rapidity `η`. -/
theorem mean_is_plaquette (hr : 0 < r) : RH.SharedLink.c0 (RH.SharedLink.plane r hr.ne' a) = cos (WickAngle.gd (spinBoost a r)) ∧ RH.SharedLink.c1 (RH.SharedLink.plane r hr.ne' a) = sin (WickAngle.gd (spinBoost a r)) := by
  obtain ⟨s1, c1⟩ := spin_values (a := a) hr
  have hρ : 0 < √(r ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_⟩
  · rw [RH.SharedLink.c0_plane, WickAngle.cos_gd, c1, one_div_div]
  · rw [RH.SharedLink.c1_plane, WickAngle.sin_gd, tanh_eq_sinh_div_cosh, s1, c1]; field_simp

/-! ## 3. The horizon and the shell -/

/-- **The horizon is where light adds nothing.** -/
theorem horizon_iff (hM : 0 < M) (hr : 0 < r) (hD : 0 ≤ Del M a r) : openBoost M a r = 0 ↔ Del M a r = 0 := by
  have hm : 0 < 2 * M * r := by positivity
  rw [openBoost, arsinh_eq_zero_iff, Real.sqrt_eq_zero (by positivity), div_eq_zero_iff, or_iff_left hm.ne']

theorem compare (hM : 0 < M) (hr : 0 < r) : Del M a r / (2 * M * r) - (a / r) ^ 2 = (r - 2 * M) * (r ^ 2 + a ^ 2) / (2 * M * r ^ 2) := by
  unfold Del; field_simp; ring

/-- **Outside the shell light's own part is the larger.** -/
theorem outside_iff (hM : 0 < M) (hr : 0 < r) (ha : 0 ≤ a) : spinBoost a r < openBoost M a r ↔ 2 * M < r := by
  have h := compare (a := a) hM hr
  rw [spinBoost, openBoost, arsinh_lt_arsinh, Real.lt_sqrt (by positivity), ← sub_pos, h, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_right (by positivity), sub_pos]

/-- **The shell is where the two parts are equal**: the backward flash stands still. -/
theorem shell_iff (hM : 0 < M) (hr : 0 < r) (ha : 0 ≤ a) (hD : 0 ≤ Del M a r) : openBoost M a r = spinBoost a r ↔ r = 2 * M := by
  have h := compare (a := a) hM hr
  have hm : 0 < 2 * M * r := by positivity
  rw [spinBoost, openBoost, arsinh_inj, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero, or_iff_left (by positivity), sub_eq_zero]

/-! ## 4. The orbits are where the speeds peak -/

/-- A rate that is null on every circle near `r` is a free orbit's exactly where it is stationary. -/
theorem orbit_iff_of_null {w : ℝ → ℝ} {w' : ℝ} (hr : 0 < r) (hw : HasDerivAt w w' r) (hn : ∀ᶠ x in 𝓝 r, ringNorm M a x 1 (w x) = 0) (hK : (r ^ 2 + a ^ 2) * w r - 2 * M / r * (1 - a * w r) * a ≠ 0) :
    IsNullGeodesic (kerrIn M a) (fun s => ![s, r, π / 2, w r * s]) ↔ w' = 0 := by
  have hn' : ∀ᶠ x in 𝓝 r, (x ^ 2 + a ^ 2) * w x ^ 2 - 1 + 2 * M / x * (1 - a * w x) ^ 2 = 0 := by
    filter_upwards [hn, eventually_ne_nhds hr.ne'] with x hx hx0
    rw [(ring_eq hx0 1 (w x)).2] at hx
    linear_combination hx
  have h0 := hn'.self_of_nhds
  have hd : HasDerivAt (fun x => (x ^ 2 + a ^ 2) * w x ^ 2 - 1 + 2 * M / x * (1 - a * w x) ^ 2)
      ((2 * r) * w r ^ 2 + (r ^ 2 + a ^ 2) * (2 * w r * w') + (-(2 * M) / r ^ 2 * (1 - a * w r) ^ 2 + 2 * M / r * (2 * (1 - a * w r) * (-(a * w'))))) r := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + a ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)
    have h2 : HasDerivAt (fun x => w x ^ 2) (2 * w r * w') r := by simpa using hw.fun_pow 2
    have h3 : HasDerivAt (fun x : ℝ => 2 * M / x) (-(2 * M) / r ^ 2) r := by
      have := (hasDerivAt_inv hr.ne').const_mul (2 * M)
      refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    have h4 : HasDerivAt (fun x => (1 - a * w x) ^ 2) (2 * (1 - a * w r) * (-(a * w'))) r := by simpa using ((hw.const_mul a).const_sub 1).fun_pow 2
    exact ((h1.mul h2).sub_const 1).add (h3.mul h4)
  have hz : (2 * r) * w r ^ 2 + (r ^ 2 + a ^ 2) * (2 * w r * w') + (-(2 * M) / r ^ 2 * (1 - a * w r) ^ 2 + 2 * M / r * (2 * (1 - a * w r) * (-(a * w')))) = 0 :=
    hd.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hn')
  have key : w' * ((r ^ 2 + a ^ 2) * w r - 2 * M / r * (1 - a * w r) * a) * r ^ 2 = -(r ^ 3 * w r ^ 2 - M * (1 - a * w r) ^ 2) := by
    have h5 : (2 * r * w r ^ 2 + (r ^ 2 + a ^ 2) * (2 * w r * w') + (-(2 * M) / r ^ 2 * (1 - a * w r) ^ 2 + 2 * M / r * (2 * (1 - a * w r) * (-(a * w'))))) * r ^ 2 = 0 := by rw [hz, zero_mul]
    have e1 : (-(2 * M) / r ^ 2 * (1 - a * w r) ^ 2) * r ^ 2 = -(2 * M) * (1 - a * w r) ^ 2 := by field_simp
    linear_combination (1 / 2) * h5 - (1 / 2) * e1
  rw [nullOrbit_In_iff hr.ne']
  constructor
  · rintro ⟨h1, -⟩
    have h6 : w' * ((r ^ 2 + a ^ 2) * w r - 2 * M / r * (1 - a * w r) * a) * r ^ 2 = 0 := by rw [key]; linarith
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right (by positivity))).resolve_right hK
  · intro h
    rw [h, zero_mul, zero_mul] at key
    have h1 : r ^ 3 * w r ^ 2 = M * (1 - a * w r) ^ 2 := by linarith
    refine ⟨h1, ?_⟩
    have e2 : 2 * M / r * (1 - a * w r) ^ 2 = 2 * r ^ 2 * w r ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hr.ne']; linear_combination -2 * h1
    rw [e2] at h0
    linear_combination h0

theorem Del_near (hD : 0 < Del M a r) : ∀ᶠ x in 𝓝 r, 0 < Del M a x := by
  have hc : Continuous fun x => Del M a x := by unfold Del; fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds hD)

theorem Del_deriv (hD : 0 < Del M a r) : DifferentiableAt ℝ (fun x => √(Del M a x)) r := by
  have h : DifferentiableAt ℝ (fun x => Del M a x) r := by unfold Del; fun_prop
  exact h.sqrt hD.ne'

/-- The rates are null on every circle near `r`. -/
theorem null_near (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 < Del M a r) : (∀ᶠ x in 𝓝 r, ringNorm M a x 1 (fwd M a x) = 0) ∧ ∀ᶠ x in 𝓝 r, ringNorm M a x 1 (bwd M a x) = 0 := by
  have h : ∀ x, 0 < x → 0 < Del M a x → ringNorm M a x 1 (fwd M a x) = 0 ∧ ringNorm M a x 1 (bwd M a x) = 0 := fun x hx hDx => by
    constructor
    · have := ((light_round_iff (a := a) hM hx hDx.le (fwd M a x)).2.2 (Or.inl rfl)) 0
      rwa [quad_orbit_In hx.ne'] at this
    · have := ((light_round_iff (a := a) hM hx hDx.le (bwd M a x)).2.2 (Or.inr rfl)) 0
      rwa [quad_orbit_In hx.ne'] at this
  constructor
  · filter_upwards [Del_near hD, lt_mem_nhds hr] with x h1 h2 using (h x h2 h1).1
  · filter_upwards [Del_near hD, lt_mem_nhds hr] with x h1 h2 using (h x h2 h1).2

/-- **The inner orbit**: light goes round with the spin, freely, exactly where the forward rate is stationary in `r`. -/
theorem orbit_iff_peak_fwd (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 < Del M a r) : IsNullGeodesic (kerrIn M a) (fun s => ![s, r, π / 2, fwd M a r * s]) ↔ deriv (fun x => fwd M a x) r = 0 := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD.le
  have hs := Real.sqrt_pos.2 hD
  have hq := Real.sq_sqrt hD.le
  have hdiff : DifferentiableAt ℝ (fun x => fwd M a x) r := by
    unfold fwd
    exact ((Del_deriv hD).const_add a).div (((by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x ^ 2 + a ^ 2) r)).add ((Del_deriv hD).const_mul a)) d1.ne'
  refine orbit_iff_of_null hr hdiff.hasDerivAt (null_near hM hr hD).1 ?_
  have e : ((r ^ 2 + a ^ 2) * fwd M a r - 2 * M / r * (1 - a * fwd M a r) * a) = √(Del M a r) := by
    have h2 : 2 * M * r = r ^ 2 + a ^ 2 - √(Del M a r) ^ 2 := by rw [hq]; unfold Del; ring
    have h1 : 1 - a * fwd M a r = r ^ 2 / (r ^ 2 + a ^ 2 + a * √(Del M a r)) := by rw [fwd]; field_simp; ring
    rw [h1, fwd]
    field_simp
    linear_combination (-a) * h2
  rw [e]; exact hs.ne'

/-- **The outer orbit**: light goes round against it, freely, exactly where the backward rate is stationary. -/
theorem orbit_iff_peak_bwd (hM : 0 ≤ M) (hr : 0 < r) (hD : 0 < Del M a r) : IsNullGeodesic (kerrIn M a) (fun s => ![s, r, π / 2, bwd M a r * s]) ↔ deriv (fun x => bwd M a x) r = 0 := by
  obtain ⟨d1, d2⟩ := dens (a := a) hM hr hD.le
  have hs := Real.sqrt_pos.2 hD
  have hq := Real.sq_sqrt hD.le
  have hdiff : DifferentiableAt ℝ (fun x => bwd M a x) r := by
    unfold bwd
    exact ((Del_deriv hD).const_sub a).div (((by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x ^ 2 + a ^ 2) r)).sub ((Del_deriv hD).const_mul a)) d2.ne'
  refine orbit_iff_of_null hr hdiff.hasDerivAt (null_near hM hr hD).2 ?_
  have e : ((r ^ 2 + a ^ 2) * bwd M a r - 2 * M / r * (1 - a * bwd M a r) * a) = -√(Del M a r) := by
    have h2 : 2 * M * r = r ^ 2 + a ^ 2 - √(Del M a r) ^ 2 := by rw [hq]; unfold Del; ring
    have h1 : 1 - a * bwd M a r = r ^ 2 / (r ^ 2 + a ^ 2 - a * √(Del M a r)) := by rw [bwd]; field_simp; ring
    rw [h1, bwd]
    field_simp
    linear_combination (-a) * h2
  rw [e]; exact neg_ne_zero.2 hs.ne'

/-! ## 5. The holonomy of time -/

/-- How far far-off time slips, for each radian round, when one keeps to what a clock at rest calls the same time: `g_tφ/g_tt`, read off the metric in the equator. -/
def slip (M a r : ℝ) : ℝ := kerrBL M a ![0, r, π / 2, 0] 0 3 / kerrBL M a ![0, r, π / 2, 0] 0 0

theorem slip_eq (hr : 0 < r) (h : r ≠ 2 * M) : slip M a r = 2 * angMom M a / (r - 2 * M) := by
  have h1 : r - 2 * M ≠ 0 := sub_ne_zero.2 h
  have e0 : kerrBL M a ![0, r, π / 2, 0] 0 3 = -(2 * M * a / r) := by
    simp [kerrBL, Sig_equator]; field_simp
  have e1 : kerrBL M a ![0, r, π / 2, 0] 0 0 = -((r - 2 * M) / r) := by
    simp [kerrBL, Sig_equator]; field_simp; ring
  rw [slip, e0, e1, angMom, neg_div_neg_eq]; field_simp

/-- **Time does not close round a spinning hole**: once round, far-off time is `2π · slip` off, and the two flashes come home twice that apart. -/
theorem clock_does_not_close (hM : 0 ≤ M) (ha : 0 < a) (hr : 2 * M < r) : 2 * π * slip M a r = 4 * π * angMom M a / (r - 2 * M) ∧ 2 * π / -bwd M a r - 2 * π / fwd M a r = 2 * (2 * π * slip M a r) := by
  have hr0 : 0 < r := by linarith
  have h1 : r - 2 * M ≠ 0 := (sub_pos.2 hr).ne'
  have h := slip_eq (a := a) hr0 hr.ne'
  exact ⟨by rw [h]; ring, by rw [home_first hM ha hr, h]; ring⟩

end RH.TwoBoosts

end
