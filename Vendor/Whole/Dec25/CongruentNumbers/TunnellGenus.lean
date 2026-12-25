import Vendor.Whole.Dec25.CongruentNumbers.TunnellClasses
import Vendor.Whole.Dec25.CongruentNumbers.TunnellGenusCount

/-!
# Tunnell's formula in the language of a genus of ternary lattices

The genus of `x² + t y² + 32 z²` (`t = 2, 4`) has two classes, the lattices `{z even}` and `{x ≡ z mod 2}` of
`(ℤ³, x² + t y² + 8 z²)`; `R(t, 32; m)` and `R'(t; m)` count their vectors of norm `m` (`TunnellGenusCount.lean`).

* **`two_mul_coeff_tunnellSeries_genus`** (no hypothesis): for `m` odd, `2 a_t(m) = R(t, 32; m) − R'(t; m)`. Tunnell's
  weight-`3/2` form is half the difference of the theta series of the two classes, as Gross's special-value formula
  writes the Shimura lift through a Brandt module (here of rank `2`: the Eisenstein vector and the vector `(1, −1)` of the form of
  `y² = x³ − x`, the one newform of level `32`).
* **`GenusRatioFormula`**: the special-value formula for this genus, `L(E_n, 1) = L(E_1, 1) · ((R − R')/2)² / √n` for `n` odd
  and `L(E_{2m}, 1) = L(E_1, 1) · √2 ((R − R')/2)² / √m`. It has no transcendental constant: the period `β` is `4 L(E_1, 1)`.
  **`TunnellCentralValue.genusRatio`**: Tunnell's formula gives it (at `n = 1`, `a(1) = 1`).
* **`GenusRatioFormula.vanishing`**: it gives `TunnellVanishing`, since `L(E_1, 1) ≠ 0` (`1` is not congruent, Fermat), and so
  **`isCongruent_iff_tunnellCondition_of_genusRatio`**: Tunnell's criterion for every squarefree `n`.

So on the quaternion route the open statement is `GenusRatioFormula`: the central values of the quadratic twists of
`y² = x³ − x` are the squares of the coefficients of the genus-difference theta series. A proof by Gross's method goes through
the quaternion algebra ramified at `2` and `∞` (Hamilton's), an order of level `32` in it whose trace-zero lattices are these two
classes, and the Rankin–Selberg identity for the Brandt module.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open PowerSeries RH.DensityFunctional

/-- **Tunnell's coefficient is half the genus difference**: `2 a_t(m) = R(t, 32; m) − R'(t; m)` for `m` odd. -/
theorem two_mul_coeff_tunnellSeries_genus {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    2 * coeff m (tunnellSeries t) = (repCount t 32 m : ℤ) - repCount' t m := by
  rw [two_mul_coeff_tunnellSeries_eq etaThetaIdentity ht ht1 hm, repCount_eight_eq_add ht ht1 hm]
  push_cast
  ring

theorem coeff_tunnellSeries_genus_real {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    ((coeff m (tunnellSeries t) : ℤ) : ℝ) = ((repCount t 32 m : ℝ) - repCount' t m) / 2 := by
  have h := two_mul_coeff_tunnellSeries_genus ht ht1 hm
  have h' : (2 : ℝ) * ((coeff m (tunnellSeries t) : ℤ) : ℝ) = (repCount t 32 m : ℝ) - repCount' t m := by
    exact_mod_cast h
  linarith

/-- `a(1) = 1`. -/
theorem coeff_tunnellSeries_one : coeff 1 (tunnellSeries 2) = 1 := by
  have h := two_mul_coeff_tunnellSeries_eq etaThetaIdentity even_two (by norm_num) (m := 1) (by norm_num)
  have h8 : repCount 2 8 1 = 2 := by decide
  have h32 : repCount 2 32 1 = 2 := by decide
  rw [h8, h32] at h
  push_cast at h
  omega

/-- **The special-value formula for the genus of `x² + t y² + 32 z²`**: the central values of the quadratic twists of
`y² = x³ − x`, over `L(E_1, 1)`, are the squares of half the genus differences. -/
def GenusRatioFormula : Prop :=
  ∀ [(curve ((1 : ℕ) : ℚ)).IsElliptic],
  (∀ n : ℕ, Squarefree n → n % 2 = 1 → ∀ [(curve (n : ℚ)).IsElliptic],
      curveL (curve (n : ℚ)) 1 = curveL (curve ((1 : ℕ) : ℚ)) 1 *
        (((((repCount 2 32 n : ℝ) - repCount' 2 n) / 2) ^ 2 / Real.sqrt n : ℝ) : ℂ)) ∧
  (∀ m : ℕ, Squarefree m → m % 2 = 1 → ∀ [(curve ((2 * m : ℕ) : ℚ)).IsElliptic],
      curveL (curve ((2 * m : ℕ) : ℚ)) 1 = curveL (curve ((1 : ℕ) : ℚ)) 1 *
        ((Real.sqrt 2 * (((repCount 4 32 m : ℝ) - repCount' 4 m) / 2) ^ 2 / Real.sqrt m : ℝ) : ℂ))

/-- **Tunnell's formula gives the genus formula.** -/
theorem TunnellCentralValue.genusRatio (hT : TunnellCentralValue) : GenusRatioFormula := by
  intro _
  have h1 := hT.1 1 squarefree_one (by norm_num)
  rw [coeff_tunnellSeries_one] at h1
  have hβ : ((tunnellPeriod * ((1 : ℤ) : ℝ) ^ 2 / (4 * Real.sqrt ((1 : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((tunnellPeriod / 4 : ℝ) : ℂ) := by
    norm_num
  rw [hβ] at h1
  refine ⟨fun n hsq hodd _ => ?_, fun m hsq hodd _ => ?_⟩
  · rw [hT.1 n hsq hodd, h1, coeff_tunnellSeries_genus_real even_two (by norm_num) hodd]
    push_cast
    ring
  · rw [hT.2 m hsq hodd, h1, coeff_tunnellSeries_genus_real (by decide) (by norm_num) hodd,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    have h22 : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Complex.ofReal_mul, Complex.ofReal_inj]
    set X := (((repCount 4 32 m : ℝ) - repCount' 4 m) / 2) ^ 2
    field_simp
    linear_combination (-2 * tunnellPeriod * X) * h22

/-- **The genus formula gives Tunnell's vanishing statement**, since `L(E_1, 1) ≠ 0`. -/
theorem GenusRatioFormula.vanishing (hG : GenusRatioFormula) : TunnellVanishing := by
  have : (curve ((1 : ℕ) : ℚ)).IsElliptic := curve_isElliptic (by norm_num)
  have hL1 : curveL (curve ((1 : ℕ) : ℚ)) 1 ≠ 0 :=
    curveL_ne_zero_of_not_isCongruent (by norm_num) (by simpa using not_isCongruent_one)
  refine ⟨fun n hsq hodd _ => ?_, fun m hsq hodd _ => ?_⟩
  · have hn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))).ne'
    rw [hG.1 n hsq hodd, mul_eq_zero, or_iff_right hL1, Complex.ofReal_eq_zero, div_eq_zero_iff, or_iff_left hn,
      pow_eq_zero_iff two_ne_zero, ← coeff_tunnellSeries_genus_real even_two (by norm_num) hodd, Int.cast_eq_zero]
  · have hm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))).ne'
    have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    rw [hG.2 m hsq hodd, mul_eq_zero, or_iff_right hL1, Complex.ofReal_eq_zero, div_eq_zero_iff, or_iff_left hm,
      mul_eq_zero, or_iff_right hs2, pow_eq_zero_iff two_ne_zero,
      ← coeff_tunnellSeries_genus_real (by decide) (by norm_num) hodd, Int.cast_eq_zero]

/-- **Tunnell's criterion from the genus formula**, for every squarefree `n`. -/
theorem isCongruent_iff_tunnellCondition_of_genusRatio (hG : GenusRatioFormula) {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) : IsCongruent n ↔ TunnellCondition n :=
  isCongruent_iff_tunnellCondition_of_vanishing hG.vanishing hn hsq

end RH.CongruentNumber
