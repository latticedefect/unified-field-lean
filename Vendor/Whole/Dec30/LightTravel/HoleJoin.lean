import Vendor.Whole.Dec30.LightTravel.EraAverage
import Vendor.Whole.Dec29.KerrPhase.KerrPhase

/-!
# The averaged light of an era is `π Ω/κ` of a Kerr hole

Tom, 2026-12-30: "tell every agent to sereach the entire tree and how to serach and make sure things are called dfiferently", "OMG dude we have
blackholes everywhre".

`era_average` has the light of one era, averaged over the directions of approach: `π / sinh |x|`, `x` the difference of the logarithms of the two
nearly equal sides. The tree had `1/sinh` under other names, used here:

* `RH.KerrPhase.conjRap x = −log tanh (x/2)`, the involution with `sinh x* = 1/sinh x` (`sinh_conjRap`): **`era_average_conj`**: the average is
  `π sinh |x|*`.
* At the rung of a prime the second fact below was already here, twice: `RH.HoleComplexTime` `prime_ratio` (`Ω/κ = 1/sinh η` for `M = (q + 1)/4`, `a = √q/2`)
  and `potential_over_temperature` of `Dec23/ChemicalPotential/HawkingPotential.lean` (`Ω(D)/κ(D) = 1/sinh η`). `omega_div_kappa` is the same for every Kerr
  hole with `0 < a < M`. In those words the averaged light of an era is `π` times a potential over a temperature.
* `RH.KerrPhase.rap M a = ½ log (r₊/r₋)`, the rapidity of a Kerr hole, with `√(M² − a²)/M = tanh y`, `a/M = sech y` (`gap_div_mass`,
  `spin_div_mass`): **`omega_div_kappa`**: the twist over the boost, `Ω/κ`, is `1/sinh y` at both horizons. **`era_average_hole`**: for the hole
  whose rapidity is `|x|`, that is `r₊/r₋` the square of the ratio of the two sides, the average is `π Ω₊/κ₊`. **`exists_hole`**: for every `x ≠ 0`
  there is one, `M = cosh x`, `a = 1`.

With the temperature `T = κ/2π` this is `Ω/(2T)`, half the angular potential in Hawking's factor for a rotating hole. Two sides that become equal go
with a hole that becomes extremal, `κ → 0`.

**Triviality check.** `Ω/κ = 1/sinh y` is `a/√(M² − a²)` read in the rapidity. The hole is matched to the era by one number, `r₊/r₋ = e^{2|x|}`: that
the light of an era and the twist over the boost are one function of it is the content. No hole is found inside the universe.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open Real (sinh cosh)
open Filter Set MeasureTheory RH.KerrComplexTime RH.KerrPhase
open scoped Topology

/-- The average is `π` times the hyperbolic sine of the conjugate rapidity. -/
theorem era_average_conj {x c W : ℝ} (hx : x ≠ 0) (hc : 0 < c) (hW : 0 < W) :
    Tendsto (fun L => 1 / (2 * c) * ∫ w in (-W)..W, eraLight (-L + x / 2) (-L - x / 2) c w) atTop
      (𝓝 (Real.pi * sinh (conjRap |x|))) := by
  rw [sinh_conjRap (abs_pos.2 hx), ← div_eq_mul_inv]
  exact era_average hx hc hW

/-- The gap is `a sinh y`. -/
theorem gap_eq_sinh {M a : ℝ} (h : a < M) (ha : 0 < a) : RH.KerrComplexTime.D M a = a * sinh (rap M a) := by
  have hM : 0 < M := ha.trans h
  have h1 := gap_div_mass h ha
  have h2 := spin_div_mass h ha
  have hc : 0 < cosh (rap M a) := Real.cosh_pos _
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_div_iff hM.ne' hc.ne'] at h1
  rw [← one_div, div_eq_div_iff hM.ne' hc.ne'] at h2
  have h3 : cosh (rap M a) * (RH.KerrComplexTime.D M a - a * sinh (rap M a)) = 0 := by
    linear_combination h1 - sinh (rap M a) * h2
  linarith [(mul_eq_zero.1 h3).resolve_left hc.ne']

/-- **The twist over the boost is `1/sinh y`**, at both horizons. -/
theorem omega_div_kappa {M a : ℝ} (h : a < M) (ha : 0 < a) :
    omp M a / kp M a = 1 / sinh (rap M a) ∧ omm M a / km M a = 1 / sinh (rap M a) := by
  have hs : 0 < sinh (rap M a) := Real.sinh_pos_iff.2 (rap_pos h ha)
  have hd : rp M a - rm M a = 2 * (a * sinh (rap M a)) := by rw [← gap_eq_sinh h ha, rp, rm]; ring
  have h1 : 0 < rp M a ^ 2 + a ^ 2 := by positivity
  have h2 : 0 < rm M a ^ 2 + a ^ 2 := by positivity
  constructor
  · rw [omp, kp, hd]; field_simp
  · rw [omm, km, hd]; field_simp

/-- **The averaged light of an era is `π Ω₊/κ₊` of the Kerr hole of the same rapidity.** -/
theorem era_average_hole {M a x c W : ℝ} (h : a < M) (ha : 0 < a) (hx : |x| = rap M a) (hc : 0 < c) (hW : 0 < W) :
    Tendsto (fun L => 1 / (2 * c) * ∫ w in (-W)..W, eraLight (-L + x / 2) (-L - x / 2) c w) atTop
      (𝓝 (Real.pi * (omp M a / kp M a))) := by
  have hx0 : x ≠ 0 := abs_pos.1 (by rw [hx]; exact rap_pos h ha)
  rw [(omega_div_kappa h ha).1, mul_one_div, ← hx]
  exact era_average hx0 hc hW

/-- For every `x ≠ 0` there is a Kerr hole of rapidity `|x|`. -/
theorem exists_hole {x : ℝ} (hx : x ≠ 0) : ∃ M a : ℝ, 0 < a ∧ a < M ∧ rap M a = |x| := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h1 : 1 < cosh |x| := Real.one_lt_cosh.2 hx'.ne'
  refine ⟨cosh |x|, 1, one_pos, h1, Real.sinh_injective ?_⟩
  have h2 := gap_eq_sinh h1 one_pos
  rw [one_mul] at h2
  rw [← h2, RH.KerrComplexTime.D, one_pow, Real.cosh_sq, add_sub_cancel_right, Real.sqrt_sq (Real.sinh_pos_iff.2 hx').le]

end RH.LightTravel

end
