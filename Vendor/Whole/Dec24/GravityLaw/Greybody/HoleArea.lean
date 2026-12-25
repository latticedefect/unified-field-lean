import Vendor.Whole.Dec24.GravityLaw.Greybody
import Vendor.Whole.Dec24.PenroseProcess.PenroseProcess

/-!
# The area of the hole under a scattered wave

A wave of frequency `ω` and azimuthal number `m` sent at the hole from infinity with unit energy flux comes back with the flux `|R|²`.
The hole takes the energy `1 − |R|²` and, with it, the angular momentum `(m/ω)(1 − |R|²)` (`absorbed`). `Greybody.lean` proves
`ω (1 − |R|²) = (ω − mΩ₊) |T|²` (`hole_flux`); `Horizon/AreaLaw.lean` proves the first law `dM = (κ₊/8π) dA + Ω₊ dJ`
(`first_law_mass`); `PenroseProcess.lean` reads it as "the area grows exactly when `δM ≥ Ω₊ δJ`" (`area_grows_iff`). This file joins
them, for a hole with `0 ≤ a < M` and a scattering solution with `ω ≠ 0`:

* `hole_area_change`: `(κ₊/8π) δA = ((ω − mΩ₊)/ω)² |T|²` along `absorbed`. The right side is a square.
* `hole_area_grows`: so the area does not decrease, on the superradiant band as well as off it.
  `hole_area_increases`: it increases strictly when `ω ≠ mΩ₊`. `hole_area_fixed`: at `ω = mΩ₊` it is unchanged (there `|R| = 1` and
  `absorbed` is zero).
* `superradiance_is_penrose_step`: on the band `0 < ω < mΩ₊` of a hole with `a > 0` the scattered wave is a Penrose step in the sense
  of `RH.PenroseProcess.penrose_step`: the hole loses mass, loses angular momentum, and the energy that comes out is at most `Ω₊`
  times the angular momentum that comes out.

What is not here: that the wave's energy and angular momentum at infinity are in the ratio `ω : m` is the definition of `absorbed`,
not derived from a stress tensor; the area is the function `area M a` of the two parameters, and the hole is not evolved.

On the proof path: `Extremal.lean` has the corresponding statement at `a = M`, where the area is not differentiable and the
quantity is `M² − J`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody

open Real
open RH.KerrComplexTime (kp omp)
open RH.FabricEntropy (area angMom)
open RH.GravityLaw.Horizon (spin subExtremal mem_subExtremal_iff first_law_mass)
open RH.GravityLaw.Bogoliubov (kp_pos)

variable {M a om m lam : ℝ} {R T : ℂ} {u u' : ℝ → ℂ}

/-- What the hole takes from a wave of unit incident energy: the energy `1 − |R|²` and the angular momentum `(m/ω)(1 − |R|²)`. -/
def absorbed (om m : ℝ) (R : ℂ) : ℝ × ℝ := (1 - ‖R‖ ^ 2, m / om * (1 - ‖R‖ ^ 2))

theorem spin_hole (hM : 0 < M) (a : ℝ) : spin (M, angMom M a) = a := by
  show M * a / M = a
  field_simp

theorem hole_mem_subExtremal (ha : 0 ≤ a) (h : a < M) : (M, angMom M a) ∈ subExtremal :=
  (mem_subExtremal_iff (ha.trans_lt h)).2 (by rw [abs_of_nonneg ha]; exact h)

/-- The absorbed fraction in terms of the transmission: `1 − |R|² = ((ω − mΩ₊)/ω) |T|²`. -/
theorem hole_absorbed_eq (hom : om ≠ 0) (hs : IsHoleScattering M a om m lam R T u u') :
    1 - ‖R‖ ^ 2 = (om - m * omp M a) / om * ‖T‖ ^ 2 := by
  have hf := hole_flux hs
  field_simp
  linarith

/-- **The first law for a scattered wave**: `(κ₊/8π) δA = ((ω − mΩ₊)/ω)² |T|²` along what the hole takes. For `0 ≤ a < M`,
`ω ≠ 0` and a scattering solution. -/
theorem hole_area_change (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hs : IsHoleScattering M a om m lam R T u u') :
    kp M a / (8 * π) * fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (absorbed om m R) =
      ((om - m * omp M a) / om) ^ 2 * ‖T‖ ^ 2 := by
  have hM : 0 < M := ha.trans_lt h
  have h1 := first_law_mass (hole_mem_subExtremal ha h) (absorbed om m R)
  simp only [spin_hole hM, absorbed] at h1 ⊢
  have hΓ := hole_absorbed_eq hom hs
  generalize fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (1 - ‖R‖ ^ 2, m / om * (1 - ‖R‖ ^ 2)) = dA at *
  have e : kp M a / (8 * π) * dA = (om - m * omp M a) / om * (1 - ‖R‖ ^ 2) := by
    field_simp
    field_simp at h1
    linarith
  rw [e, hΓ]
  ring

/-- **The area of the hole does not decrease under a scattered wave**, on the superradiant band and off it: the derivative of the
area along `absorbed` is `≥ 0`. For `0 ≤ a < M`, `ω ≠ 0` and a scattering solution. -/
theorem hole_area_grows (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hs : IsHoleScattering M a om m lam R T u u') :
    0 ≤ fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (absorbed om m R) := by
  have hk : 0 < kp M a / (8 * π) := div_pos (kp_pos ha h) (by positivity)
  have e := hole_area_change ha h hom hs
  have h0 : 0 ≤ ((om - m * omp M a) / om) ^ 2 * ‖T‖ ^ 2 := by positivity
  rw [← e] at h0
  exact nonneg_of_mul_nonneg_right h0 hk

/-- **It increases strictly off the threshold**: for `0 ≤ a < M`, `ω ≠ 0`, `ω ≠ mΩ₊`. -/
theorem hole_area_increases (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) (hq : om - m * omp M a ≠ 0)
    (hs : IsHoleScattering M a om m lam R T u u') :
    0 < fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) (M, angMom M a) (absorbed om m R) := by
  have hk : 0 < kp M a / (8 * π) := div_pos (kp_pos ha h) (by positivity)
  have e := hole_area_change ha h hom hs
  have hT : 0 < ‖T‖ := norm_pos_iff.2 (hole_T_ne_zero ha h hom hq hs)
  have h0 : 0 < ((om - m * omp M a) / om) ^ 2 * ‖T‖ ^ 2 := by
    have : (om - m * omp M a) / om ≠ 0 := div_ne_zero hq hom
    positivity
  rw [← e] at h0
  exact pos_of_mul_pos_right h0 hk.le

/-- **At the threshold `ω = mΩ₊` the hole is unchanged**: for a scattering solution there (none is constructed), `absorbed` is zero,
since `|R| = 1`. -/
theorem hole_area_fixed (hom : om ≠ 0) (hq : om = m * omp M a) (hs : IsHoleScattering M a om m lam R T u u') :
    absorbed om m R = 0 := by
  have h1 := hole_mirror hom hq hs
  simp [absorbed, h1]

/-- **Superradiant scattering is a Penrose step.** For `0 < a < M` and `0 < ω < mΩ₊`, for a scattering solution, the two components
of `absorbed` are negative (the hole gives mass, `1 − |R|² < 0`, and angular momentum), and the energy that comes out is at most
`Ω₊` times the angular momentum that comes out. -/
theorem superradiance_is_penrose_step (ha : 0 < a) (h : a < M) (hom : 0 < om) (hband : om < m * omp M a)
    (hs : IsHoleScattering M a om m lam R T u u') :
    1 - ‖R‖ ^ 2 < 0 ∧ m / om * (1 - ‖R‖ ^ 2) < 0 ∧
      -(1 - ‖R‖ ^ 2) ≤ omp M a * -(m / om * (1 - ‖R‖ ^ 2)) := by
  have hM : 0 < M := ha.trans h
  have hq : om - m * omp M a ≠ 0 := (sub_neg.2 hband).ne
  have hR : 1 < ‖R‖ := (hole_norm_R ha.le h hom hq hs).2.2 hband
  have hΓ : 1 - ‖R‖ ^ 2 < 0 := by nlinarith [norm_nonneg R]
  have hx := hole_mem_subExtremal ha.le h
  have hJ : 0 < ((M, angMom M a) : ℝ × ℝ).2 := mul_pos hM ha
  have hp := RH.PenroseProcess.penrose_step hx hJ (hole_area_grows ha.le h hom.ne' hs) (v := absorbed om m R) hΓ
  simp only [spin_hole hM, absorbed] at hp
  exact ⟨hΓ, hp.1, hp.2⟩

end RH.GravityLaw.Greybody
