import Vendor.Whole.Dec31.MeetIntegers.Quaternions
import Vendor.Whole.Dec26.HalfTurns.HalfTurns

/-!
# A zero of `ζ` and its mirror image are the two components of a spinor

Tom's line 5: an antiparticle is the same wave backward in time. On the zeros of `ζ` the reflection `ρ ↦ 1 − ρ` takes the height `γ` to `−γ`. Here a zero with `γ > 0` and its image are put side by side, as two components.

* `pairState ρ v`: the state with the component `v 0` on `ρ` and `v 1` on `1 − ρ`.
* **`flow_pair`**: the flow over the time `t` acts on the two components as `boost (2iγt)`, and **`flow_turns_space`**: on events that matrix is a turn of space by the angle `2γt` about one axis, and keeps the time (`RH.PenroseSky.boost_event`). The height of the zero is half the rate of the turn.
* **`quat_pair`**: the tree's quaternion `RH.MeetIntegers.Quaternion.quat` is, on the two components, complex conjugation and then `−crossM`, the tree's half-turn of the sky `w ↦ −1/w` (`RH.HalfTurns.crossM`, whose square is `−1`).
* `mirror_boost`: conjugation and `crossM` keep every turn and reverse every boost: `crossM · conj (boost z) = boost (−z̄) · crossM`. That is why `quat` keeps the flow here: the flow is a turn, because the zero is on the line.

**What it teaches.** The sign `−1` of the quaternion on the zeros and the sign `−1` of a spinor's half-turn are one sign: it is the half-turn's, carried by the pair of a zero and its image. And what the Riemann hypothesis gives is that each pair turns and is not stretched.

**Which mirror.** It keeps the flow and turns its generator round, so it is of the kind of charge conjugation and not time reversal (`RH.NightQuantum.NetworkKO.dirac_flow_reversed` is that).

**What it is not.** No field and no particle: the pair has the algebra of a spinor and a rate, nothing else. The linear half of `mirror_boost` was there (`RH.Collatz.crossover_reverses`, on the sky), and its scalar form, `1 − s = s̄` exactly on the line, is `reflect_eq_conj_iff` in `SpinHalf.lean`.

**Triviality check.** Coordinates on a two-dimensional space. The content is that the two signs are the same matrix.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.PairSpinor

open Complex Matrix RH.MeetIntegers RH.PenroseSky RH.HalfTurns
open RH.SorryFill.TowerLimitClosed (reflect reflect_reflect)
open scoped ComplexConjugate

/-- The state with the component `v 0` on the zero `ρ` and `v 1` on its mirror image `1 − ρ`. -/
def pairState (ρ : Z) (v : Fin 2 → ℂ) : H := v 0 • basis ρ + v 1 • basis (reflect ρ)

theorem basis_apply (ρ σ : Z) : basis ρ σ = if σ = ρ then 1 else 0 := by
  rw [basis, lp.single_apply, Pi.single_apply]

theorem pairState_apply (ρ : Z) (v : Fin 2 → ℂ) (σ : Z) : pairState ρ v σ = v 0 * (if σ = ρ then 1 else 0) + v 1 * (if σ = reflect ρ then 1 else 0) := by
  rw [pairState, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, basis_apply, basis_apply, smul_eq_mul, smul_eq_mul]

/-- **On a zero and its image the quaternion is conjugation and then the half-turn `−crossM`.** -/
theorem quat_pair {ρ : Z} (hρ : 0 < ord ρ) (v : Fin 2 → ℂ) : Quaternion.quat (pairState ρ v) = pairState ρ (-(crossM *ᵥ fun i => conj (v i))) := by
  have e0 : (-(crossM *ᵥ fun i => conj (v i))) 0 = conj (v 1) := by simp [crossM, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (-(crossM *ᵥ fun i => conj (v i))) 1 = -conj (v 0) := by simp [crossM, mulVec, dotProduct, Fin.sum_univ_two]
  have s0 : Quaternion.sgn ρ = 1 := if_pos hρ
  have s1 : Quaternion.sgn (reflect ρ) = -1 := by rw [Quaternion.sgn_reflect, s0]
  ext σ
  rw [Quaternion.quat_apply, pairState_apply, pairState_apply, e0, e1]
  by_cases h1 : σ = ρ
  · subst h1
    rw [s0, if_neg (reflect_ne σ), if_pos rfl, if_pos rfl, if_neg (reflect_ne σ).symm]
    simp
  · by_cases h2 : σ = reflect ρ
    · subst h2
      rw [s1, reflect_reflect, if_pos rfl, if_neg (reflect_ne ρ).symm, if_neg (reflect_ne ρ), if_pos rfl]
      simp
    · have h3 : reflect σ ≠ ρ := fun h => h2 (by rw [← h, reflect_reflect])
      have h4 : reflect σ ≠ reflect ρ := fun h => h1 (by rw [← reflect_reflect σ, h, reflect_reflect])
      rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2]
      simp

/-- **The flow on a zero and its image is `boost (2iγt)`.** -/
theorem flow_pair (ρ : Z) (t : ℝ) (v : Fin 2 → ℂ) : RH.MeetIntegers.turn t (pairState ρ v) = pairState ρ (boost (I * ((2 * ord ρ * t : ℝ) : ℂ)) *ᵥ v) := by
  have e0 : (boost (I * ((2 * ord ρ * t : ℝ) : ℂ)) *ᵥ v) 0 = exp ((ord ρ * t : ℝ) * I) * v 0 := by
    simp only [boost, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, zero_mul, add_zero]
    congr 2; push_cast; ring
  have e1 : (boost (I * ((2 * ord ρ * t : ℝ) : ℂ)) *ᵥ v) 1 = exp ((-ord ρ * t : ℝ) * I) * v 1 := by
    simp only [boost, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, zero_mul, zero_add]
    congr 2; push_cast; ring
  ext σ
  rw [turn_apply, pairState_apply, pairState_apply, e0, e1]
  by_cases h1 : σ = ρ
  · subst h1
    rw [if_pos rfl, if_neg (reflect_ne σ).symm]
    ring
  · by_cases h2 : σ = reflect ρ
    · subst h2
      rw [ord_reflect, if_neg (reflect_ne ρ), if_pos rfl]
      ring
    · rw [if_neg h1, if_neg h2]
      ring

/-- **That matrix is a turn of space** by the angle `2γt` about one axis, and keeps the time. -/
theorem flow_turns_space (γ s t x y z : ℝ) : move (boost (I * ((2 * γ * s : ℝ) : ℂ))) (event t x y z) =
    event t (Real.cos (2 * γ * s) * x - Real.sin (2 * γ * s) * y) (Real.sin (2 * γ * s) * x + Real.cos (2 * γ * s) * y) z := by
  have h := boost_event 0 (2 * γ * s) t x y z
  rw [ofReal_zero, zero_add] at h
  rw [h]
  simp

/-- **Conjugation and the half-turn keep the turns and reverse the boosts**: `crossM · conj (boost z) = boost (−z̄) · crossM`. -/
theorem mirror_boost (z : ℂ) : crossM * (boost z).map conj = boost (-conj z) * crossM := by
  have a : conj (exp (z / 2)) = exp (-(-conj z / 2)) := by
    rw [← exp_conj, map_div₀, map_ofNat]; congr 1; ring
  have b : conj (exp (-(z / 2))) = exp (-conj z / 2) := by
    rw [← exp_conj, map_neg, map_div₀, map_ofNat]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossM, boost, Matrix.mul_apply, Fin.sum_univ_two, a, b, -map_div₀]

end RH.NightQuantum.PairSpinor

#print axioms RH.NightQuantum.PairSpinor.quat_pair
#print axioms RH.NightQuantum.PairSpinor.flow_pair
#print axioms RH.NightQuantum.PairSpinor.flow_turns_space
#print axioms RH.NightQuantum.PairSpinor.mirror_boost
