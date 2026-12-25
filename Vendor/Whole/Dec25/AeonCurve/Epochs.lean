import Vendor.Whole.Dec25.AeonCurve.Crossover
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import Vendor.Whole.Dec24.GravityLaw.Friedmann
import Vendor.Whole.Dec25.CongruentNumbers.Local
import Mathlib.NumberTheory.FLT.Four

/-!
# The aeon's curve: Einstein's equations, the rational epochs, and the `L`-function

The second half of `Crossover.lean`, whose docstring is the record of both: the tree's Friedmann constraint is the curve
(`constraint_iff_epoch`), the next aeon solves the same equations (`crossover_universe`), dust breaks the symmetry (`dust_iff`), a
universe of rational curvature has infinitely many rational epochs exactly when `L(E, 1) = 0` (`curveL_one_eq_zero_iff_infinite`), and
the flat universe has none but the big bang (`flat_epochs`, Fermat).
-/

set_option autoImplicit false

noncomputable section

namespace RH.AeonCurve

open WeierstrassCurve WeierstrassCurve.Affine RH.FreyStitch

/-! ## 4. Einstein's equations -/

section Gravity

open RH.GravityLaw RH.GravityLaw.Friedmann

variable {a : ℝ → ℝ} {I : Set ℝ} {K Λ κ ρ₀ : ℝ}

/-- **Friedmann's equation is the curve**: with Tod's constant `c` (`Λ c⁴ = r`) and `3 c² s² = r`, the constraint at `t` says that
`(a/c, a'/(s c))` is an epoch of the universe of curvature `K/s²`. -/
theorem constraint_iff_epoch {r c s : ℝ} (hc : c ≠ 0) (hs : s ≠ 0) (h1 : Λ * c ^ 4 = r) (h2 : 3 * c ^ 2 * s ^ 2 = r) (t : ℝ) :
    Constraint Λ K r a t ↔ Epoch (K / s ^ 2) (a t / c) (deriv a t / (s * c)) := by
  unfold Constraint Epoch
  have hL : Λ = 3 * s ^ 2 / c ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hc)]
    exact mul_right_cancel₀ (pow_ne_zero 2 hc) (by linear_combination h1 - h2)
  subst hL
  subst h2
  generalize deriv a t = v
  generalize a t = u
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination h
  · intro h
    field_simp at h ⊢
    linear_combination h

/-- **The next aeon solves Einstein's equations with the same constants**: `−1/a` does when `a` does and `Λ = κ ρ₀`. -/
theorem crossover_universe (h : IsScale a I) (hL : Λ = κ * ρ₀)
    (hE : EinsteinEquation (flrw a K) Λ κ (radiation a K ρ₀) (slab I K)) :
    EinsteinEquation (flrw (fun t => -(1 / a t)) K) Λ κ (radiation (fun t => -(1 / a t)) K ρ₀) (slab I K) :=
  (einstein_neg_iff (fun t => 1 / a t) K Λ κ ρ₀ _).2 ((einstein_inversion_same_iff h hE).2 (Or.inl hL))

/-- **Rest mass breaks the crossover**: with a dust term `μ a` the right side of Friedmann's equation is unchanged under
`a ↦ −1/a` only for `μ = 0`. -/
theorem dust_iff (K μ : ℝ) :
    (∀ x : ℝ, x ≠ 0 → x ^ 4 * ((-1 / x) ^ 4 - K * (-1 / x) ^ 2 + μ * (-1 / x) + 1) = x ^ 4 - K * x ^ 2 + μ * x + 1) ↔
      μ = 0 := by
  constructor
  · intro h
    have := h 1 one_ne_zero
    norm_num at this
    linarith
  · rintro rfl x hx
    field_simp
    ring

end Gravity

/-! ## 5. Rational epochs and the `L`-function -/

section Arithmetic

open RH.DensityFunctional RH.CongruentNumber

theorem aeonCurve_isElliptic_rat {K : ℚ} (hm : K ≠ 2) (hp : K ≠ -2) : (aeonCurve K).IsElliptic :=
  aeonCurve_isElliptic two_ne_zero (sub_ne_zero.2 hm.symm) (fun h => hp (by linarith))

/-- **A universe has infinitely many rational epochs exactly when the `L`-function of its curve vanishes at `1`.** For rational
curvature `K ≠ ±2`. -/
theorem curveL_one_eq_zero_iff_infinite (K : ℚ) [(aeonCurve K).IsElliptic] :
    curveL (aeonCurve K) 1 = 0 ↔ {p : ℚ × ℚ | Epoch K p.1 p.2}.Infinite := by
  rw [Set.Infinite, ← finite_point_iff, ← curveL_one_ne_zero_iff_finite, not_not]

/-- **The flat universe's curve is the congruent-number curve of `2`**, `y² = x³ − 4x`. -/
theorem aeonCurve_zero : aeonCurve (0 : ℚ) = cn 2 := by
  simp only [aeonCurve, freyAB, cn]
  congr 1 <;> norm_num

/-- **In the flat universe the only rational epoch is the big bang** (on either sheet). This is Fermat's theorem on
`x⁴ + y⁴ = z²`. -/
theorem flat_epochs (x y : ℚ) : Epoch 0 x y ↔ x = 0 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · intro h
    have h' : y ^ 2 = x ^ 4 + 1 := by unfold Epoch at h; linear_combination h
    have hx : x = 0 := by
      by_contra hx
      have hq : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
      have hs : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
      have hp : x.num ≠ 0 := Rat.num_ne_zero.2 hx
      have key : (y.num * (x.den : ℤ) ^ 2) ^ 2 = (y.den : ℤ) ^ 2 * (x.num ^ 4 + (x.den : ℤ) ^ 4) := by
        have e1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
        have e2 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
        have : ((y.num : ℚ) * (x.den : ℚ) ^ 2) ^ 2 = (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 4 + (x.den : ℚ) ^ 4) := by
          rw [e1, e2]
          linear_combination ((y.den : ℚ) ^ 2 * (x.den : ℚ) ^ 4) * h'
        exact_mod_cast this
      have hdvd : (y.den : ℤ) ∣ y.num * (x.den : ℤ) ^ 2 :=
        (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨_, key⟩
      obtain ⟨t, ht⟩ := hdvd
      refine not_fermat_42 hp hq (c := t) ?_
      rw [ht] at key
      exact mul_left_cancel₀ (pow_ne_zero 2 hs) (by linear_combination -key)
    subst hx
    refine ⟨rfl, ?_⟩
    have : (y - 1) * (y + 1) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num [Epoch]

/-- **Fermat's theorem gives the central value of the flat universe's curve**: `L(E, 1) ≠ 0`. -/
theorem flat_curveL_ne_zero [(aeonCurve (0 : ℚ)).IsElliptic] : curveL (aeonCurve (0 : ℚ)) 1 ≠ 0 := by
  intro h
  refine (curveL_one_eq_zero_iff_infinite 0).1 h ?_
  refine (Set.toFinite ({(0, 1), (0, -1)} : Set (ℚ × ℚ))).subset ?_
  rintro ⟨x, y⟩ hp
  obtain ⟨rfl, rfl | rfl⟩ := (flat_epochs x y).1 hp
  · exact Or.inl rfl
  · exact Or.inr rfl

end Arithmetic

end RH.AeonCurve

#print axioms RH.AeonCurve.constraint_iff_epoch
#print axioms RH.AeonCurve.crossover_universe
#print axioms RH.AeonCurve.dust_iff
#print axioms RH.AeonCurve.curveL_one_eq_zero_iff_infinite
#print axioms RH.AeonCurve.aeonCurve_zero
#print axioms RH.AeonCurve.flat_epochs
#print axioms RH.AeonCurve.flat_curveL_ne_zero
