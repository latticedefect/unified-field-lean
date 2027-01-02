import Vendor.Whole.Jan01.PairWaves.AnyLap

/-!
# The drift of two bodies

`AnyLap.lean` for the first correction of two bodies, `pairU ν`, where `ν = m₀m₁/(m₀ + m₁)²` is how the mass is shared, `0` for a light body round a heavy one and `¼` for two that are equal. `PairLaw.lean` has where it comes from.

* `pair_slopes`, `pair_pull`: the slopes, and the push on the closest point along the ellipse.
* **`pair_onward`**: the drift over one lap is `6π/ℓ²`: `ν` is in every term of the law and not in the sum.
* **`pair_lap`**: so for every share of the mass the two come to their closest point again at the angle `2π + 6πη/ℓ²`, up to `C η²`, with `ℓ² = a(1 − e²)` in units of the whole mass.

**What it teaches.** Two bodies drift as one light body does round the hole of their whole mass (`Laps.lean`).
**Triviality check.** The value is known (Robertson 1938). That it is the drift of the motions themselves, with a bound, is the theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology Real

/-! ## 1. The correction of two bodies -/

/-- **The first correction to the energy of two bodies about each other**, per reduced mass, for the share `ν = m₀m₁/(m₀ + m₁)²` of the masses: `−(1 − 3ν)/8 P⁴ − (1/2r)((3 + ν) P² + ν p²) + 1/(2r²)`, `P² = p² + L²/r²`. -/
def pairU (ν : ℝ) (x : Four) : ℝ :=
  -((1 - 3 * ν) / 8 * (x.2.2.1 ^ 2 + x.2.2.2 ^ 2 * x.2.1 ^ 2) ^ 2) - x.2.1 / 2 * ((3 + ν) * (x.2.2.1 ^ 2 + x.2.2.2 ^ 2 * x.2.1 ^ 2) + ν * x.2.2.1 ^ 2) + x.2.1 ^ 2 / 2

theorem pairU_smooth (ν : ℝ) {n : ℕ∞} : ContDiff ℝ n (pairU ν) := by unfold pairU; fun_prop

section slopes
variable {U : Four → ℝ} {η k p L u : ℝ}

theorem slopeK_eq (hU : Differentiable ℝ U) (h : HasDerivAt (fun k => U (η, k, p, L)) u k) : slopeK U (η, k, p, L) = u :=
  ((hU _).hasFDerivAt.comp_hasDerivAt k ((hasDerivAt_const k η).prodMk ((hasDerivAt_id k).prodMk (hasDerivAt_const k (p, L))))).unique h
theorem slopeP_eq (hU : Differentiable ℝ U) (h : HasDerivAt (fun p => U (η, k, p, L)) u p) : slopeP U (η, k, p, L) = u :=
  ((hU _).hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const p η).prodMk ((hasDerivAt_const p k).prodMk ((hasDerivAt_id p).prodMk (hasDerivAt_const p L))))).unique h
theorem slopeL_eq (hU : Differentiable ℝ U) (h : HasDerivAt (fun L => U (η, k, p, L)) u L) : slopeL U (η, k, p, L) = u :=
  ((hU _).hasFDerivAt.comp_hasDerivAt L ((hasDerivAt_const L η).prodMk ((hasDerivAt_const L k).prodMk ((hasDerivAt_const L p).prodMk (hasDerivAt_id L))))).unique h
end slopes

theorem pair_slopes (ν η k p L : ℝ) :
    slopeK (pairU ν) (η, k, p, L) = -((1 - 3 * ν) / 2 * (p ^ 2 + L ^ 2 * k ^ 2) * (L ^ 2 * k)) - ((3 + ν) * (p ^ 2 + L ^ 2 * k ^ 2) + ν * p ^ 2) / 2 - (3 + ν) * L ^ 2 * k ^ 2 + k ∧
      slopeP (pairU ν) (η, k, p, L) = -((1 - 3 * ν) / 2 * (p ^ 2 + L ^ 2 * k ^ 2) * p) - (3 + 2 * ν) * k * p ∧
      slopeL (pairU ν) (η, k, p, L) = -((1 - 3 * ν) / 2 * (p ^ 2 + L ^ 2 * k ^ 2) * (L * k ^ 2)) - (3 + ν) * L * k ^ 3 := by
  have d := (pairU_smooth ν (n := 1)).differentiable one_ne_zero
  refine ⟨slopeK_eq d ?_, slopeP_eq d ?_, slopeL_eq d ?_⟩
  · have i := hasDerivAt_id' k
    have q := ((i.fun_pow 2).const_mul (L ^ 2)).const_add (p ^ 2)
    refine ((((q.fun_pow 2).const_mul ((1 - 3 * ν) / 8)).fun_neg.fun_sub ((i.div_const 2).fun_mul ((q.const_mul (3 + ν)).add_const (ν * p ^ 2)))).fun_add ((i.fun_pow 2).div_const 2)).congr_deriv ?_
    push_cast; ring
  · have i := hasDerivAt_id' p
    have q := (i.fun_pow 2).add_const (L ^ 2 * k ^ 2)
    refine ((((q.fun_pow 2).const_mul ((1 - 3 * ν) / 8)).fun_neg.fun_sub (((q.const_mul (3 + ν)).fun_add ((i.fun_pow 2).const_mul ν)).const_mul (k / 2))).add_const (k ^ 2 / 2)).congr_deriv ?_
    push_cast; ring
  · have i := hasDerivAt_id' L
    have q := ((i.fun_pow 2).mul_const (k ^ 2)).const_add (p ^ 2)
    refine ((((q.fun_pow 2).const_mul ((1 - 3 * ν) / 8)).fun_neg.fun_sub (((q.const_mul (3 + ν)).add_const (ν * p ^ 2)).const_mul (k / 2))).add_const (k ^ 2 / 2)).congr_deriv ?_
    push_cast; ring

/-! ## 2. The drift -/

/-- The push on the closest point, along the ellipse. -/
theorem pair_pull {ν ℓ e : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) (φ : ℝ) : pull0 (pairU ν) ℓ e φ =
    ((-((1 - 3 * ν) / 2 * (1 + e ^ 2)) - (3 + ν) / 2 * (1 + e ^ 2) - (3 + ν) + 1) * cos φ + e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1) * cos φ ^ 2 - ν * e * sin φ ^ 2 - 3 / 2 * ν * e ^ 2 * (sin φ ^ 2 * cos φ)) / ℓ ^ 2 := by
  have n := rateφ_zero (U := pairU ν) hℓ e0 e1 φ
  have sc := sin_sq_add_cos_sq φ
  rw [pull0, div_eq_iff n]
  simp only [rateY, rateφ, spot, zero_mul, sub_zero, add_zero, pair_slopes]
  have hP : (e * sin φ / ℓ) ^ 2 + ℓ ^ 2 * ((1 + e * cos φ) / ℓ ^ 2) ^ 2 = (1 + 2 * e * cos φ + e ^ 2) / ℓ ^ 2 := by field_simp; linear_combination e ^ 2 * sc
  rw [hP]
  generalize sin φ = s at *
  generalize cos φ = c at *
  field_simp
  linear_combination (1 + e * c) ^ 2 * (-((1 - 3 * ν) * (1 + 2 * e * c + e ^ 2) * e) - 2 * (3 + ν) * (1 + e * c) * e) * sc

/-- **The drift of two bodies does not know how the mass is shared**: `6π/ℓ²`, whatever `ν` is. -/
theorem pair_onward {ν ℓ e : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : onward (pairU ν) ℓ e = 6 * π / ℓ ^ 2 := by
  have e' : pull0 (pairU ν) ℓ e = fun φ => ((-((1 - 3 * ν) / 2 * (1 + e ^ 2)) - (3 + ν) / 2 * (1 + e ^ 2) - (3 + ν) + 1) * cos φ + e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1) * cos φ ^ 2 - ν * e * sin φ ^ 2 - 3 / 2 * ν * e ^ 2 * (sin φ ^ 2 * cos φ)) / ℓ ^ 2 :=
    funext fun φ => pair_pull hℓ e0 e1 φ
  rw [onward, e']
  generalize -((1 - 3 * ν) / 2 * (1 + e ^ 2)) - (3 + ν) / 2 * (1 + e ^ 2) - (3 + ν) + 1 = a
  have d : ∀ x : ℝ, HasDerivAt (fun x => (a * sin x + e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1) * ((x + sin x * cos x) / 2) - ν * e * ((x - sin x * cos x) / 2) - 3 / 2 * ν * e ^ 2 * (sin x ^ 3 / 3)) / ℓ ^ 2)
      ((a * cos x + e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1) * cos x ^ 2 - ν * e * sin x ^ 2 - 3 / 2 * ν * e ^ 2 * (sin x ^ 2 * cos x)) / ℓ ^ 2) x := fun x => by
    have s := hasDerivAt_sin x; have c := hasDerivAt_cos x; have i := hasDerivAt_id' x
    have m := s.fun_mul c
    refine ((((((s.const_mul a).fun_add (((i.fun_add m).div_const 2).const_mul (e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1)))).fun_sub (((i.fun_sub m).div_const 2).const_mul (ν * e))).fun_sub (((s.fun_pow 3).div_const 3).const_mul (3 / 2 * ν * e ^ 2)))).div_const (ℓ ^ 2)).congr_deriv ?_
    have sc := sin_sq_add_cos_sq x
    congr 1
    push_cast
    linear_combination (-(e * (-(1 - 3 * ν) - 2 * (3 + ν) + 1)) / 2 + ν * e / 2) * sc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  field_simp; ring

/-- **Two bodies, one lap.** From the closest point of an ellipse with `ℓ² = a(1 − e²)` (in units of their total mass) the two come to their closest point again at the angle `2π + 6πη/(a(1 − e²))`, up to `C η²`, for every share of the mass. -/
theorem pair_lap (ν : ℝ) {ℓ e : ℝ} (hℓ : 0 < ℓ) (e0 : 0 < e) (e1 : e < 1) : ∃ T C η₀ : ℝ, 0 < T ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    (∃ k p φ : ℝ → ℝ, LapMoves (pairU ν) η ℓ T k p φ ∧ FromClosest ℓ e k p φ) ∧ ∀ k p φ : ℝ → ℝ, LapMoves (pairU ν) η ℓ T k p φ → FromClosest ℓ e k p φ →
      (∃ t ∈ Ico 0 T, φ t ∈ Icc (3 * π / 2) (5 * π / 2) ∧ p t = 0) ∧
        ∀ t ∈ Ico 0 T, φ t ∈ Icc (3 * π / 2) (5 * π / 2) → p t = 0 → |φ t - 2 * π - η * (6 * π / ℓ ^ 2)| ≤ C * η ^ 2 ∧ |k t - (1 + e) / ℓ ^ 2| ≤ C * η := by
  have := any_lap (pairU_smooth ν (n := 2)) hℓ e0 e1
  rwa [pair_onward hℓ e0 e1] at this

end RH.PairWaves

end

#print axioms RH.PairWaves.pair_slopes
#print axioms RH.PairWaves.pair_onward
#print axioms RH.PairWaves.pair_lap
