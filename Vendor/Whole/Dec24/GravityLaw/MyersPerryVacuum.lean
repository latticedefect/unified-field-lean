import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.HorizonFunction
import Vendor.Whole.Dec23.QueensKerr.MyersPerryErgo

/-!
# The Myers–Perry holes solve Einstein's vacuum equations

The files of `MyersPerryVacuum/`: `KerrSchild` (the vacuum equations of `η + H k ⊗ k` are linear), `Algebra` and `Core` (the
rotating hole in Cartesian coordinates, for any matrix of spins), `Frame` (the spins of `n` planes), `Metric` (the metric field with
the quadratic form `RH.QueensKerr.myersPerry`), `ToCartesian` and `Vacuum` (the change of coordinates and the theorem for every `n`),
`Charts` (Kerr, and charts covering the sphere of directions), `HorizonFunction` (the horizon from the Killing fields).

Here the theorem is read in the dimensions of the record: 4 (Kerr), 6, and 8, the cell with three equal spins `√5 r₀` and mass
parameter `216 r₀⁵` included, and joined to the horizon function (`myersPerry_solution`).

On the proof path: every rotating hole of the record, in every even dimension, is a solution of the field equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix
open Matrix RH.QueensKerr Real

variable {n : ℕ}

/-- **Dimension 6, two spins**: vacuum. -/
theorem mpMetric_six_isVacuum (μ : ℝ) (a : Fin 2 → ℝ) (c : SphereChart 2) :
    IsVacuum (n := 6) (mpMetric μ a c) (mpDomain μ a c) := mpMetric_isVacuum μ a c

/-- **Dimension 8, three equal spins**: vacuum. -/
theorem mpMetric_eight_equal_isVacuum (μ a : ℝ) (c : SphereChart 3) :
    IsVacuum (n := 8) (mpMetric μ (fun _ => a) c) (mpDomain μ (fun _ => a) c) := mpMetric_isVacuum μ _ c

/-- **Dimension 8, any three spins**: vacuum. -/
theorem mpMetric_eight_isVacuum (μ : ℝ) (a : Fin 3 → ℝ) (c : SphereChart 3) :
    IsVacuum (n := 8) (mpMetric μ a c) (mpDomain μ a c) := mpMetric_isVacuum μ a c

/-- **The eight-dimensional cell of the record**, three spins `√5 r₀` and mass parameter `216 r₀⁵`: it is vacuum, and `r₀` is a zero of its
horizon function. -/
theorem cell_isVacuum {r₀ : ℝ} (h : 0 < r₀) (c : SphereChart 3) :
    IsVacuum (n := 8) (mpMetric (216 * r₀ ^ 5) (fun _ => √5 * r₀) c) (mpDomain (216 * r₀ ^ 5) (fun _ => √5 * r₀) c) ∧
      horizonFn (216 * r₀ ^ 5) (fun _ : Fin 3 => √5 * r₀) r₀ = 0 :=
  ⟨mpMetric_isVacuum _ _ c, by rw [← cell_mass h]; exact horizonFn_mpMass 2 h _⟩

/-- **The equal-spin hole of the record** with horizon radius `R`, in dimension `2k + 4`: it is vacuum, and its Killing generator has length zero
at `r = R` in every direction. -/
theorem equal_spin_solution (k : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ) (c : SphereChart (k + 1)) :
    IsVacuum (mpMetric (mpMass k R a) (fun _ => a) c) (mpDomain (mpMass k R a) (fun _ => a) c) ∧
      ∀ p : Coord (2 + ((k + 1) + (k + 1))), lat p ∈ c.W → p (iR (k + 1)) = R →
        quad (mpMetric (mpMass k R a) (fun _ => a) c) p (orbit 1 (mpOm (fun _ => a) R)) = 0 := by
  refine ⟨mpMetric_isVacuum _ _ c, fun p hp hr => ?_⟩
  have h0 : p (iR (k + 1)) ≠ 0 := by rw [hr]; exact hR.ne'
  have h := (generator_null_iff (mpMass k R a) (fun _ => a) c hp h0).2 (by rw [hr]; exact horizonFn_mpMass k hR a)
  rwa [hr] at h

/-- **The Myers–Perry metric, whole**: for every number `n` of spins, mass parameter and spins, the metric field in the coordinates
`(t, r, y, φ)` has the quadratic form `RH.QueensKerr.myersPerry`; on its domain it is Lorentzian and solves the vacuum equations; its
time translation and rotations are Killing; and the Killing generator is null exactly where the horizon function `Π − μ r` vanishes. -/
theorem myersPerry_solution (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) :
    (∀ p v, quad (mpMetric μ a c) p v = myersPerry n μ a (p (iR n)) (fun i => c.m i (lat p)) (v (iT n)) (v (iR n))
      (fun i => fderiv ℝ (c.m i) (lat p) (lat v)) (fderiv ℝ c.α (lat p) (lat v)) (fun i => v (iF i))) ∧
    (∀ p ∈ mpDomain μ a c, IsLorentzianAt (mpMetric μ a c) p) ∧
    IsVacuum (mpMetric μ a c) (mpDomain μ a c) ∧
    (∀ s ω, IsKilling (mpMetric μ a c) (fun _ => orbit s ω) Set.univ) ∧
    ∀ p, lat p ∈ c.W → p (iR n) ≠ 0 →
      (quad (mpMetric μ a c) p (orbit 1 (mpOm a (p (iR n)))) = 0 ↔ horizonFn μ a (p (iR n)) = 0) :=
  ⟨quad_mpMetric μ a c, fun _ hp => mpMetric_isLorentzianAt μ a c hp, mpMetric_isVacuum μ a c, isKilling_orbit μ a c,
    fun _ hp hr => generator_null_iff μ a c hp hr⟩

end RH.GravityLaw.MyersPerryVacuum
