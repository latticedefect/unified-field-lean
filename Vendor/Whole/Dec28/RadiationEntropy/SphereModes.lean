import Vendor.Whole.Dec24.MetricCodes.Part04
import Vendor.Whole.Dec23.RotorLeeYang.SphereMean

/-!
# The modes of the three-sphere: `n²` of them, at the frequency `n`

Tom, 2026-12-28: "Prove the radiation's entropy".

A closed universe is a three-sphere, the unit sphere of four-space. Its harmonics of degree `l` are the harmonic homogeneous polynomials of degree `l` in four variables.

* **`modes_count`**: there are `(l + 1)²` of them, from the tree's `finrank_harmonicHomogeneousSubmodule` (`Vendor/Whole/Dec24/MetricCodes/Part04.lean`).
* **`modes_frequency`**: on them the conformally coupled operator of the unit sphere, its Laplacian `lap` (`Vendor/Whole/Dec23/RotorLeeYang/SphereChart.lean`) minus `R/6 = 1`, is `−(l + 1)²`. So a wave
  `e^{−iωη}` times such a harmonic solves the conformal wave equation in conformal time exactly for `ω² = (l + 1)²` (`wave_solves_iff`): the frequencies are the whole numbers.
* Every homogeneous polynomial is a sum of such eigenfunctions: that is the tree's `RH.RotorLeeYang.spectral`.

This is `g = 1, c = 0` of `SphereGas.lean`. That light has `2(n² − 1)` modes at the frequency `n`, and a Weyl fermion `2(ν² − ¼)` at the half-integer `ν`, are the textbook counts and are not derived here;
the entropy at high temperature does not depend on `c`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open MvPolynomial RH.RotorLeeYang
open SpherePacking

theorem harmonicDimension_four : ∀ l : ℕ, Gegenbauer.harmonicDimension 4 l = (l + 1) ^ 2
  | 0 => by simp
  | l + 1 => by
    rw [Gegenbauer.harmonicDimension_succ, show 4 + l - 1 = l + 3 by omega, show 4 + l - 2 = l + 2 by omega, Nat.choose_symm_of_eq_add (show l + 3 = (l + 1) + 2 by ring),
      Nat.choose_symm_of_eq_add (show l + 2 = l + 2 from rfl)]
    have h1 := Nat.triangle_succ (l + 2)
    have h2 := Nat.triangle_succ (l + 1)
    rw [Nat.choose_two_right, Nat.choose_two_right]
    simp only [Nat.add_sub_cancel] at *
    have e1 : (l + 3) * (l + 3 - 1) = (l + 2) * (l + 3) := by rw [show l + 3 - 1 = l + 2 by omega]; ring
    have e2 : (l + 2) * (l + 2 - 1) = (l + 1) * (l + 2) := by rw [show l + 2 - 1 = l + 1 by omega]; ring
    rw [e1, e2]
    have d1 : 2 ∣ (l + 2) * (l + 3) := (Nat.even_mul_succ_self (l + 2)).two_dvd
    have d2 : 2 ∣ (l + 1) * (l + 2) := (Nat.even_mul_succ_self (l + 1)).two_dvd
    obtain ⟨a, ha⟩ := d1
    obtain ⟨b, hb⟩ := d2
    rw [ha, hb, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    nlinarith

/-- **There are `(l + 1)²` harmonics of degree `l` on the three-sphere.** -/
theorem modes_count (l : ℕ) : Module.finrank ℝ (harmonicHomogeneousSubmodule 4 l) = (l + 1) ^ 2 := by
  rw [finrank_harmonicHomogeneousSubmodule (by norm_num), harmonicDimension_four]

/-- A real polynomial in four variables, in the chart of `SphereChart.lean`. -/
def onSphere (p : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Idx 2) ℂ := rename some (map (algebraMap ℝ ℂ) p)

theorem pderiv_onSphere (p : MvPolynomial (Fin 4) ℝ) (i : Fin 4) : pderiv (some i) (onSphere p) = onSphere (pderiv i p) := by
  rw [onSphere, onSphere, pderiv_rename (Option.some_injective _), pderiv_map]

theorem pderiv_none_onSphere (p : MvPolynomial (Fin 4) ℝ) : pderiv none (onSphere p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  have := vars_rename (some : Fin 4 → Option (Fin 4)) (map (algebraMap ℝ ℂ) p) h
  simp at this

/-- **The frequency**: the Laplacian of the unit three-sphere minus one is `−(l + 1)²` on the harmonics of degree `l`. -/
theorem modes_frequency {l : ℕ} {p : MvPolynomial (Fin 4) ℝ} (hp : p ∈ harmonicHomogeneousSubmodule 4 l) :
    lap (onSphere p) - onSphere p = -(((l : ℂ) + 1) ^ 2 • onSphere p) := by
  obtain ⟨h1, h2⟩ := (mem_harmonicHomogeneousSubmodule p).1 hp
  have hh : (onSphere p).IsHomogeneous l := (h1.map _).rename_isHomogeneous
  have he : euler (onSphere p) = (l : ℂ) • onSphere p := by rw [euler_eq hh, pderiv_none_onSphere, mul_zero, sub_zero]
  have hee : euler (euler (onSphere p)) = (l : ℂ) • (l : ℂ) • onSphere p := by
    rw [he, euler_smul, he]
  have hl : ∑ j : Fin 4, pderiv (some j) (pderiv (some j) (onSphere p)) = 0 := by
    simp_rw [pderiv_onSphere]
    have := congrArg onSphere h2
    simpa [onSphere, map_sum] using this
  have e : lap (onSphere p) = X none ^ 2 * ∑ j : Fin 4, pderiv (some j) (pderiv (some j) (onSphere p)) - euler (euler (onSphere p)) - ((2 : ℕ) : ℂ) • euler (onSphere p) := rfl
  rw [e, hl, hee, he, mul_zero]
  simp only [smul_smul, zero_sub]
  module

/-- **The conformal wave equation on a closed universe**: `e^{−iωη}` times a harmonic of degree `l` solves `φ'' = Δφ − φ` in conformal time exactly when `ω² = (l + 1)²`. -/
theorem wave_solves_iff {l : ℕ} {p : MvPolynomial (Fin 4) ℝ} (hp : p ∈ harmonicHomogeneousSubmodule 4 l) (h0 : onSphere p ≠ 0) (ω : ℝ) :
    (∀ η : ℝ, deriv (deriv fun η : ℝ => Complex.exp (-(ω * η * Complex.I))) η • onSphere p = Complex.exp (-(ω * η * Complex.I)) • (lap (onSphere p) - onSphere p)) ↔ ω ^ 2 = ((l : ℝ) + 1) ^ 2 := by
  have d1 : ∀ (z : ℂ) (η : ℝ), HasDerivAt (fun η : ℝ => z * Complex.exp (-(ω * η * Complex.I))) (z * (-(ω * Complex.I)) * Complex.exp (-(ω * η * Complex.I))) η := fun z η => by
    have h1 : HasDerivAt (fun η : ℝ => -((ω : ℂ) * η * Complex.I)) (-(ω * Complex.I)) η := by
      have h2 := (((Complex.ofRealCLM.hasDerivAt (x := η)).const_mul (ω : ℂ)).mul_const Complex.I).neg
      exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)).congr_deriv (by simp)
    exact (h1.cexp.const_mul z).congr_deriv (by ring)
  have d2 : deriv (fun η : ℝ => Complex.exp (-(ω * η * Complex.I))) = fun η : ℝ => -(ω * Complex.I) * Complex.exp (-(ω * η * Complex.I)) := funext fun η => by
    simpa using (d1 1 η).deriv
  have d3 : ∀ η : ℝ, deriv (deriv fun η : ℝ => Complex.exp (-(ω * η * Complex.I))) η = -((ω : ℂ) ^ 2) * Complex.exp (-(ω * η * Complex.I)) := fun η => by
    rw [d2, (d1 _ η).deriv]
    linear_combination (ω : ℂ) ^ 2 * Complex.exp (-(ω * η * Complex.I)) * Complex.I_sq
  simp_rw [d3, modes_frequency hp, smul_neg, smul_smul, neg_mul, neg_smul, neg_inj]
  constructor
  · intro h
    have h1 := h 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, one_mul] at h1
    have h2 := smul_left_injective ℂ h0 h1
    exact_mod_cast h2
  · intro h η
    have : (ω : ℂ) ^ 2 = ((l : ℂ) + 1) ^ 2 := by exact_mod_cast h
    rw [this, mul_comm]

end RH.RadiationEntropy
