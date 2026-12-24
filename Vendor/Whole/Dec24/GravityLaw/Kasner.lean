import Vendor.Whole.Dec24.GravityLaw.Kasner.Bianchi
import Vendor.Whole.Dec24.GravityLaw.Kasner.Epochs

/-!
# Kasner epochs and vacuum Bianchi I: the joins to the record's scale factors and walls

* `kasner_iff_null`: the Kasner conditions are `∑ p = 1` on the null cone of the DeWitt form; `dewitt_kasner`: the exponents
  of every epoch are null.
* `dewitt_beta`: the DeWitt form of Hartnoll–Yang's scale factors `(β₁, β₂, β₃) s x y` is `−2 s²`.
* `pairD_eq_inverse`: the pairing `RH.WallLattice.pairD 3` of the three walls is the inverse form of the DeWitt form, and
  `dewitt_eq_wallLattice`: the DeWitt form is `−2` times `RH.WallLattice.dewitt`.
* `einsteinHilbert_kinetic`: with these, the kinetic term of the Einstein–Hilbert density is `RH.WallLattice.dewitt`.

On the proof path: the form that the record's billiard, walls and hyperboloid use is the one that Einstein's equations give.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Kasner

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewittMetric)
open RH.BilliardBound (kasner kasner_sum kasner_sum_sq)
open RH.Vesica (β₁ β₂ β₃)
open RH.WallLattice (pairD)
open scoped BigOperators Matrix

/-- **The Kasner conditions are the null cone**: `∑ p = 1` and `∑ p² = 1` say `∑ p = 1` and `dewitt p = 0`. -/
theorem kasner_iff_null (p : Fin 3 → ℝ) :
    (∑ i, p i = 1 ∧ ∑ i, p i ^ 2 = 1) ↔ ∑ i, p i = 1 ∧ dewitt p = 0 := by
  refine and_congr_right fun h => ?_
  rw [dewitt, h, one_pow, sub_eq_zero]

/-- The exponents of every epoch of the record are null for the DeWitt form. -/
theorem dewitt_kasner (u : ℝ) : dewitt (kasner u) = 0 :=
  ((kasner_iff_null _).1 ⟨kasner_sum u, kasner_sum_sq u⟩).2

/-- **Hartnoll–Yang's scale factors lie on the hyperboloid `dewitt = −2 s²`** of the form that the Einstein–Hilbert density
gives (`einsteinHilbert_bianchiOne`). -/
theorem dewitt_beta {s x y : ℝ} (hy : y ≠ 0) : dewitt ![β₁ s x y, β₂ s x y, β₃ s x y] = -2 * s ^ 2 :=
  RH.GravityLaw.DeWittWave.dewitt_betaVec hy

/-- The DeWitt form is `−2` times the form `b₀b₁ + b₁b₂ + b₂b₀` that the wall reflections keep
(`RH.WallLattice.dewitt_reflect`). -/
theorem dewitt_eq_wallLattice (v : Fin 3 → ℝ) : dewitt v = -2 * RH.WallLattice.dewitt v :=
  RH.GravityLaw.DeWittWave.dewitt_eq v

/-- **The pairing of the walls is the inverse form of `dewitt`**: `dewittMetric` has quadratic form `dewitt` and invertible
matrix, and `pairD 3 a b` is `aᵀ G⁻¹ b`. -/
theorem pairD_eq_inverse (x : Coord 3) :
    (∀ v, quad dewittMetric x v = dewitt v) ∧ IsUnit (dewittMetric x).det ∧
      ∀ a b : Fin 3 → ℚ, (pairD 3 a b : ℝ) =
        (fun i => (a i : ℝ)) ⬝ᵥ ((dewittMetric x)⁻¹ *ᵥ fun i => (b i : ℝ)) := by
  refine ⟨RH.GravityLaw.DeWittWave.quad_dewitt x, ?_, fun a b =>
    (RH.GravityLaw.DeWittWave.inverse_dewitt_pairD x a b).symm⟩
  rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [dewittMetric]

/-- **The kinetic term of gravity on three scale factors is the record's form**: for `N > 0`, `√|det g| R` is a total
derivative plus `−2 (e^(∑ b)/N) (b₀'b₁' + b₁'b₂' + b₂'b₀')`. -/
theorem einsteinHilbert_kinetic {N : ℝ → ℝ} {b : Fin 3 → ℝ → ℝ} {x : Coord 4} (hNc : ContDiffAt ℝ 2 N (x 0))
    (hN : 0 < N (x 0)) (hb : ∀ i, ContDiffAt ℝ 2 (b i) (x 0)) :
    √|(bianchiOne N b x).det| * scalarCurvature (bianchiOne N b) x =
      deriv (fun t => 2 * Real.exp (∑ i, b i t) * (∑ i, deriv (b i) t) / N t) (x 0) +
        -2 * (Real.exp (∑ i, b i (x 0)) / N (x 0)) * RH.WallLattice.dewitt fun i => deriv (b i) (x 0) := by
  rw [einsteinHilbert_bianchiOne hNc hN hb, dewitt_eq_wallLattice]
  ring

end RH.GravityLaw.Kasner
