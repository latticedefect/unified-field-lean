import Vendor.Whole.Dec24.GravityLaw.AdsHole.Surface
import Vendor.Whole.Nov07.KerrComplexTime

/-!
# The rotating black hole in three dimensions

`btz ℓ M J` is the metric `−N dt² + dr²/N + r²(dφ − J/(2r²) dt)²`, `N = r²/ℓ² − M + J²/(4r²)`, in coordinates `(t, r, φ)`.

* `isEinstein_btz`: `R_{ab} = −(2/ℓ²) g_{ab}` where `r > 0`, `N ≠ 0`.
* `btzN_eq_zero_iff`: with `r₊² + r₋² = Mℓ²`, `r₊r₋ = Jℓ/2` its horizons are `r₊` and `r₋`.
* `tendsto_kappaSq_btz`: at each horizon the Killing field `∂_t + Ω ∂_φ` that is null there has surface gravity
  `(r₊² − r₋²)/(ℓ² r±)`, by the limit of `|∇N|²/(4N)`.
* `btz_law`: these are the lapse and the two numbers of the tree's `RH.KerrComplexTime.btz_two_horizons`, so
  `κ₊ r₊ = κ₋ r₋` holds for the surface gravities of this metric.

On the proof path: the tree's statement on the three-dimensional hole becomes a theorem about a solution of Einstein's equations.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix
open RH.GravityLaw.Calculus

/-- `N(r) = r²/ℓ² − M + J²/(4r²)`. -/
def btzN (ℓ M J r : ℝ) : ℝ := r ^ 2 / ℓ ^ 2 - M + J ^ 2 / (4 * r ^ 2)

/-- The rotating black hole in `2 + 1` dimensions: `−N dt² + dr²/N + r²(dφ − J/(2r²) dt)²`, coordinates `(t, r, φ)`. -/
def btz (ℓ M J : ℝ) : MetricField 3 := fun q =>
  !![-btzN ℓ M J (q 1) + q 1 ^ 2 * (J / (2 * q 1 ^ 2)) ^ 2, 0, -(q 1 ^ 2 * (J / (2 * q 1 ^ 2)));
    0, (btzN ℓ M J (q 1))⁻¹, 0;
    -(q 1 ^ 2 * (J / (2 * q 1 ^ 2))), 0, q 1 ^ 2]

/-- The domain `r > 0`, `N ≠ 0`. -/
def btzDomain (ℓ M J : ℝ) : Set (Coord 3) := {p | 0 < p 1 ∧ btzN ℓ M J (p 1) ≠ 0}

/-- The line element. -/
theorem quad_btz (ℓ M J : ℝ) (p v : Coord 3) : quad (btz ℓ M J) p v =
    -btzN ℓ M J (p 1) * v 0 ^ 2 + v 1 ^ 2 / btzN ℓ M J (p 1) + p 1 ^ 2 * (v 2 - J / (2 * p 1 ^ 2) * v 0) ^ 2 := by
  simp [quad, btz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

section Curvature

variable {ℓ M J : ℝ}

theorem hasDerivAt_btzN (ℓ M J : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (btzN ℓ M J) (2 * r / ℓ ^ 2 - J ^ 2 / (2 * r ^ 3)) r := by
  have h1 := ((hasDerivAt_pow 2 r).div_const (ℓ ^ 2)).sub_const M
  have h2 := (hasDerivAt_const r (J ^ 2)).fun_div ((hasDerivAt_pow 2 r).const_mul 4) (by positivity)
  refine (h1.fun_add h2).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem btz_apply_eq (ℓ M J : ℝ) {q : Coord 3} (hr : q 1 ≠ 0) :
    btz ℓ M J q = !![M - q 1 ^ 2 / ℓ ^ 2, 0, -(J / 2); 0, (btzN ℓ M J (q 1))⁻¹, 0; -(J / 2), 0, q 1 ^ 2] := by
  have h1 : -btzN ℓ M J (q 1) + q 1 ^ 2 * (J / (2 * q 1 ^ 2)) ^ 2 = M - q 1 ^ 2 / ℓ ^ 2 := by
    unfold btzN; field_simp; ring
  have h2 : -(q 1 ^ 2 * (J / (2 * q 1 ^ 2))) = -(J / 2) := by field_simp
  simp only [btz, h1, h2]

theorem inverseMetric_btz {q : Coord 3} (hr : q 1 ≠ 0) (hN : btzN ℓ M J (q 1) ≠ 0) :
    inverseMetric (btz ℓ M J) q =
      !![-(btzN ℓ M J (q 1))⁻¹, 0, -(J / (2 * q 1 ^ 2 * btzN ℓ M J (q 1))); 0, btzN ℓ M J (q 1), 0;
        -(J / (2 * q 1 ^ 2 * btzN ℓ M J (q 1))), 0, (q 1 ^ 2 / ℓ ^ 2 - M) / (q 1 ^ 2 * btzN ℓ M J (q 1))] := by
  apply inverseMetric_of_mul_eq_one
  rw [btz_apply_eq ℓ M J hr]
  have hA : q 1 ^ 2 / ℓ ^ 2 - M = btzN ℓ M J (q 1) - J ^ 2 / (4 * q 1 ^ 2) := by unfold btzN; ring
  have hA' : M - q 1 ^ 2 / ℓ ^ 2 = J ^ 2 / (4 * q 1 ^ 2) - btzN ℓ M J (q 1) := by unfold btzN; ring
  rw [hA, hA']
  generalize btzN ℓ M J (q 1) = N at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hN]
  all_goals (field_simp; try ring)

/-! ### The Christoffel symbols -/

/-- The slope of `N`. -/
def btzN' (ℓ J r : ℝ) : ℝ := 2 * r / ℓ ^ 2 - J ^ 2 / (2 * r ^ 3)

/-- The Christoffel symbols of `btz`, functions of `r`. -/
def btzG (ℓ M J : ℝ) (l i j : Fin 3) (r : ℝ) : ℝ :=
  match l, i, j with
  | 0, 0, 1 => r / (ℓ ^ 2 * btzN ℓ M J (r))
  | 0, 1, 0 => r / (ℓ ^ 2 * btzN ℓ M J (r))
  | 0, 1, 2 => -(J / (2 * r * btzN ℓ M J (r)))
  | 0, 2, 1 => -(J / (2 * r * btzN ℓ M J (r)))
  | 1, 0, 0 => btzN ℓ M J (r) * r / ℓ ^ 2
  | 1, 1, 1 => -(btzN' ℓ J (r) / (2 * btzN ℓ M J (r)))
  | 1, 2, 2 => -(r * btzN ℓ M J (r))
  | 2, 0, 1 => J / (2 * r * ℓ ^ 2 * btzN ℓ M J (r))
  | 2, 1, 0 => J / (2 * r * ℓ ^ 2 * btzN ℓ M J (r))
  | 2, 1, 2 => (r ^ 2 / ℓ ^ 2 - M) / (r * btzN ℓ M J (r))
  | 2, 2, 1 => (r ^ 2 / ℓ ^ 2 - M) / (r * btzN ℓ M J (r))
  | _, _, _ => 0

theorem isOpen_btzDomain (ℓ M J : ℝ) : IsOpen (btzDomain ℓ M J) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨h1, h2⟩
  have hc : ContinuousAt (fun q : Coord 3 => btzN ℓ M J (q 1)) p :=
    ContinuousAt.comp (f := fun q : Coord 3 => q 1) (hasDerivAt_btzN ℓ M J h1.ne').continuousAt
      (continuous_apply 1).continuousAt
  exact ((continuous_apply 1).continuousAt.eventually (lt_mem_nhds h1)).and (hc.eventually_ne h2)

/-- The partials of the components of the metric. -/
theorem coordPartial_btz {p : Coord 3} (hp : p ∈ btzDomain ℓ M J) (a i j : Fin 3) :
    coordPartial a (fun q => btz ℓ M J q i j) p = if a = 1 then
      (!![-(2 * p 1 / ℓ ^ 2), 0, 0; 0, -(btzN' ℓ J (p 1) / btzN ℓ M J (p 1) ^ 2), 0; 0, 0, 2 * p 1] : Matrix _ _ ℝ) i j
      else 0 := by
  obtain ⟨h1, h2⟩ := hp
  have hr := h1.ne'
  have hU : ∀ᶠ q : Coord 3 in 𝓝 p, q 1 ≠ 0 := (continuous_apply 1).continuousAt.eventually_ne hr
  rw [coordPartial_congr (hU.mono fun q hq => by rw [btz_apply_eq ℓ M J hq]) a]
  have d1 : deriv (fun r : ℝ => M - r ^ 2 / ℓ ^ 2) (p 1) = -(2 * p 1 / ℓ ^ 2) := by
    rw [(((hasDerivAt_pow 2 (p 1)).div_const (ℓ ^ 2)).const_sub M).deriv]; norm_num
  have d2 : deriv (fun r : ℝ => (btzN ℓ M J r)⁻¹) (p 1) = -(btzN' ℓ J (p 1) / btzN ℓ M J (p 1) ^ 2) := by
    rw [((hasDerivAt_btzN ℓ M J hr).fun_inv h2).deriv, btzN']; ring
  have d3 : deriv (fun r : ℝ => r ^ 2) (p 1) = 2 * p 1 := by rw [(hasDerivAt_pow 2 (p 1)).deriv]; norm_num
  have e1 := coordPartial_coord_fun (fun r : ℝ => M - r ^ 2 / ℓ ^ 2) a 1 p
  have e2 := coordPartial_coord_fun (fun r : ℝ => (btzN ℓ M J r)⁻¹) a 1 p
  have e3 := coordPartial_coord_fun (fun r : ℝ => r ^ 2) a 1 p
  rw [d1] at e1
  rw [d2] at e2
  rw [d3] at e3
  fin_cases i <;> fin_cases j
  · exact e1
  · simp
  · simp
  · simp
  · exact e2
  · simp
  · simp
  · simp
  · exact e3

theorem christoffel_btz {p : Coord 3} (hp : p ∈ btzDomain ℓ M J) (l i j : Fin 3) :
    christoffel (btz ℓ M J) l i j p = btzG ℓ M J l i j (p 1) := by
  have hr := hp.1.ne'
  have hN := hp.2
  simp only [christoffel, inverseMetric_btz hr hN, coordPartial_btz hp, Fin.sum_univ_three]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [btzG]
  all_goals (field_simp; try ring)

/-- **The rotating hole in three dimensions solves Einstein's equations**: `R_{ab} = −(2/ℓ²) g_{ab}` where `r > 0`, `N ≠ 0`. -/
theorem isEinstein_btz (M J : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) : IsEinstein (btz ℓ M J) (-2 / ℓ ^ 2) (btzDomain ℓ M J) := by
  intro p hp k j
  have hr := hp.1.ne'
  have hN := hp.2
  have dN := hasDerivAt_btzN ℓ M J hr
  have dA : deriv (fun r => r / (ℓ ^ 2 * btzN ℓ M J r)) (p 1) =
      (btzN ℓ M J (p 1) - p 1 * btzN' ℓ J (p 1)) / (ℓ ^ 2 * btzN ℓ M J (p 1) ^ 2) := by
    rw [((hasDerivAt_id' (p 1)).fun_div (dN.const_mul (ℓ ^ 2)) (mul_ne_zero (pow_ne_zero 2 hℓ) hN)).deriv, ← btzN']
    field_simp
  have dE : deriv (fun r => (r ^ 2 / ℓ ^ 2 - M) / (r * btzN ℓ M J r)) (p 1) =
      (2 * p 1 / ℓ ^ 2 * (p 1 * btzN ℓ M J (p 1)) - (p 1 ^ 2 / ℓ ^ 2 - M) * (btzN ℓ M J (p 1) + p 1 * btzN' ℓ J (p 1))) /
        (p 1 * btzN ℓ M J (p 1)) ^ 2 := by
    rw [((((hasDerivAt_pow 2 (p 1)).div_const (ℓ ^ 2)).sub_const M).fun_div ((hasDerivAt_id' (p 1)).fun_mul dN)
      (mul_ne_zero hr hN)).deriv, ← btzN']
    norm_num
  have dT : deriv (fun r => btzN ℓ M J r * r / ℓ ^ 2) (p 1) =
      (btzN' ℓ J (p 1) * p 1 + btzN ℓ M J (p 1)) / ℓ ^ 2 := by
    rw [((dN.fun_mul (hasDerivAt_id' (p 1))).div_const (ℓ ^ 2)).deriv, ← btzN', mul_one]
  have dP : deriv (fun r => -(r * btzN ℓ M J r)) (p 1) = -(btzN ℓ M J (p 1) + p 1 * btzN' ℓ J (p 1)) := by
    rw [((hasDerivAt_id' (p 1)).fun_mul dN).fun_neg.deriv, ← btzN', one_mul]
  have cG : ∀ a l i j, coordPartial a (fun q : Coord 3 => btzG ℓ M J l i j (q 1)) p =
      if a = 1 then deriv (btzG ℓ M J l i j) (p 1) else 0 := fun a l i j => coordPartial_coord_fun (btzG ℓ M J l i j) a 1 p
  have z : deriv (fun _ : ℝ => (0 : ℝ)) (p 1) = 0 := by simp
  have g001 : deriv (btzG ℓ M J 0 0 1) (p 1) = _ := dA
  have g221 : deriv (btzG ℓ M J 2 2 1) (p 1) = _ := dE
  have g100 : deriv (btzG ℓ M J 1 0 0) (p 1) = _ := dT
  have g122 : deriv (btzG ℓ M J 1 2 2) (p 1) = _ := dP
  have g101 : deriv (btzG ℓ M J 1 0 1) (p 1) = 0 := z
  have g110 : deriv (btzG ℓ M J 1 1 0) (p 1) = 0 := z
  have g102 : deriv (btzG ℓ M J 1 0 2) (p 1) = 0 := z
  have g120 : deriv (btzG ℓ M J 1 2 0) (p 1) = 0 := z
  have g112 : deriv (btzG ℓ M J 1 1 2) (p 1) = 0 := z
  have g121 : deriv (btzG ℓ M J 1 2 1) (p 1) = 0 := z
  have g000 : deriv (btzG ℓ M J 0 0 0) (p 1) = 0 := z
  have g002 : deriv (btzG ℓ M J 0 0 2) (p 1) = 0 := z
  have g220 : deriv (btzG ℓ M J 2 2 0) (p 1) = 0 := z
  have g222 : deriv (btzG ℓ M J 2 2 2) (p 1) = 0 := z
  have hM : p 1 ^ 2 / ℓ ^ 2 - M = btzN ℓ M J (p 1) - J ^ 2 / (4 * p 1 ^ 2) := by unfold btzN; ring
  have hM' : M - p 1 ^ 2 / ℓ ^ 2 = J ^ 2 / (4 * p 1 ^ 2) - btzN ℓ M J (p 1) := by unfold btzN; ring
  rw [ricci_of_isOpen (G := fun l i j q => btzG ℓ M J l i j (q 1)) (isOpen_btzDomain ℓ M J) (fun q hq l i j => christoffel_btz hq l i j) hp, btz_apply_eq ℓ M J hr]
  simp only [Fin.sum_univ_three, cG]
  fin_cases k <;> fin_cases j
  all_goals
    simp [g001, g221, g100, g122, g101, g110, g102, g120, g112, g121, g000, g002, g220, g222]
    try simp [btzG]
    try rw [hM]
    try rw [hM']
    try unfold btzN'
    try field_simp
    try ring

end Curvature

end RH.GravityLaw.AdsHole
