import Vendor.Whole.Dec18.TurokCmHartnollMp.BerryPhase
import Vendor.Whole.Dec22.YangMillsTheta.ContinuumLimit

/-!
# Hartnoll–Yang's Hecke tower is the SU(2) character of the gauge theory

`RH.BerryPhase.heckeTower θ n` is Hartnoll–Yang's normalised Hecke tower (arXiv:2502.02661 eqs. 11–13): `c₀ = 1`,
`c₁ = 2cos θ`, `c_{n+2} = 2cos θ c_{n+1} − c_n`. `RH.BoostRotation.su2Char n θ` is the character of the spin-`n/2`
representation of `SU(2)` at the rotation by `θ`, which `RH.ClassGaugeBridge` and the Yang–Mills torus use.

* `heckeTower_eq_su2Char`: they are equal for every `n`.
* `heckePow_tower`: Hecke's recursion at a tempered eigenvalue `λ = 2√q cos θ` is `√q^k` times the tower.
* `weight_eq_tower`: the spin-`k/2` weight of the lattice Yang–Mills torus (`RH.YangMillsTheta.weight`, the coefficient in
  `tendsto_torus`) is the moment of the tower against the one-link class law `e^{x cos θ} sin²θ dθ`.

Why it is here: it makes the Hecke tower of Hartnoll–Yang's Wheeler–DeWitt wave, the Berry holonomy of
`RH.BerryPhase.satake_is_berry`, and the weights of the gauge theory of `RH.YangMillsTheta` one function.
-/

set_option autoImplicit false

namespace RH.BerryPhase

open RH.BoostRotation (su2Char su2Char_zero su2Char_one su2Char_succ_succ heckePow heckePow_rotation)
open RH.ClassGaugeBridge (classWeight classZ decayRatio classMoment)

/-- **The Hecke tower is the `SU(2)` character**: `c_n(θ) = χ_{n/2}(θ)` for every `n`. -/
theorem heckeTower_eq_su2Char (θ : ℝ) : ∀ n : ℕ, heckeTower θ n = su2Char n θ
  | 0 => by rw [su2Char_zero]; rfl
  | 1 => by rw [su2Char_one]; rfl
  | n + 2 => by
    rw [su2Char_succ_succ, ← heckeTower_eq_su2Char θ (n + 1), ← heckeTower_eq_su2Char θ n]
    rfl

/-- **Hecke's recursion at a tempered eigenvalue is the tower**: `a_{p^k}` at `λ = 2√q cos θ` is `√q^k c_k(θ)`. -/
theorem heckePow_tower {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    heckePow q (2 * √q * Real.cos θ) k = √q ^ k * heckeTower θ k := by
  rw [heckeTower_eq_su2Char, heckePow_rotation hq]

/-- **The Yang–Mills weight is the tower's moment against the class law**: the spin-`k/2` weight of the lattice torus at
coupling `x` is `∫₀^π c_k(θ) e^{x cos θ} sin²θ dθ / ((k + 1) ∫₀^π e^{x cos θ} sin²θ dθ)`. -/
theorem weight_eq_tower (k : ℕ) (x : ℝ) :
    RH.YangMillsTheta.weight k x =
      (∫ θ in (0 : ℝ)..Real.pi, heckeTower θ k * classWeight (x / 2) θ) / ((k + 1) * classZ (x / 2)) := by
  unfold RH.YangMillsTheta.weight decayRatio classMoment
  simp_rw [heckeTower_eq_su2Char]

/-- The three statements together. -/
theorem one_character :
    (∀ θ : ℝ, ∀ n : ℕ, heckeTower θ n = su2Char n θ) ∧
      (∀ q : ℝ, 0 ≤ q → ∀ θ : ℝ, ∀ k : ℕ, heckePow q (2 * √q * Real.cos θ) k = √q ^ k * heckeTower θ k) ∧
      (∀ (k : ℕ) (x : ℝ), RH.YangMillsTheta.weight k x =
        (∫ θ in (0 : ℝ)..Real.pi, heckeTower θ k * classWeight (x / 2) θ) / ((k + 1) * classZ (x / 2))) :=
  ⟨heckeTower_eq_su2Char, fun _ hq => heckePow_tower hq, weight_eq_tower⟩

end RH.BerryPhase
