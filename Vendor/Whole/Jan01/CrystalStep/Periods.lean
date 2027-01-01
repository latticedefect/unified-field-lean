import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Real.GoldenRatio
import Vendor.Nov03.GoldenDigamma

/-!
# Sums of a wave over the squares of a finite field, for five and nine elements

* **`period_eq`**: in a finite field with `q` elements in which `−1` is a square, the sum `η` of a wave over the nonzero squares solves `η² + η = (q − 1)/4`.
* **`period_five`**: with five elements the equation is `η² + η = 1`, and the two sums are `1/φ` and `−φ` (`RH.GoldenDigamma.period1`, `period2`).
* **`period_nine`**: with nine elements it is `η² + η = 2`, and the sums are `1` and `−2`.
* **`moves_squares`**: in `F₉ = F₃[i]` the nonzero squares are `1, −1, i, −i`. They are the four fluxes that `Flux.lean` puts on the four forward moves of the crystal, and the two sums
  are the two values that the gluons see there.

The equation is Gauss's; `gaussSum_sq` is in Mathlib. What is added is that the two cases are one statement.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Finset

section period

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The nonzero squares. -/
def sq (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F := univ.filter fun x => x ≠ 0 ∧ IsSquare x

/-- The sum of a wave over the nonzero squares. -/
def period (ψ : AddChar F ℂ) : ℂ := ∑ x ∈ sq F, ψ x

theorem sum_all {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) : ∑ x, ψ x = 0 :=
  AddChar.sum_eq_zero_of_ne_one (by simpa using hψ one_ne_zero)

/-- Twice the sum over the squares, and one, is the Gauss sum. -/
theorem two_period {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    2 * period ψ + 1 = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
  have h : ∀ x : F, (2 * if x ≠ 0 ∧ IsSquare x then ψ x else 0) + (if x = 0 then 1 else 0) =
      (((quadraticChar F x : ℤ) : ℂ) + 1) * ψ x := by
    intro x
    by_cases h0 : x = 0
    · subst h0; simp
    · by_cases hs : IsSquare x
      · rw [if_pos ⟨h0, hs⟩, if_neg h0, (quadraticChar_one_iff_isSquare h0).2 hs]; push_cast; ring
      · rw [if_neg (fun h => hs h.2), if_neg h0, quadraticChar_neg_one_iff_not_isSquare.2 hs]; push_cast; ring
  have h2 := Finset.sum_congr (rfl : (univ : Finset F) = univ) fun x _ => h x
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_ite_eq' univ (0 : F), if_pos (mem_univ _)] at h2
  simp only [add_mul, one_mul] at h2
  rw [sum_add_distrib, sum_all hψ, add_zero] at h2
  exact h2

/-- **The sum of a wave over the squares solves `η² + η = (q − 1)/4`**, when `−1` is a square. -/
theorem period_eq (h1 : IsSquare (-1 : F)) (h2 : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    period ψ ^ 2 + period ψ = ((Fintype.card F : ℂ) - 1) / 4 := by
  have hc : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2 (quadraticChar_ne_one h2)
  have h := gaussSum_sq hc ((quadraticChar_isQuadratic F).comp _) hψ
  rw [← two_period hψ, MulChar.ringHomComp_apply, (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2 h1] at h
  simp only [map_one, one_mul] at h
  linear_combination h / 4

end period

/-! ## Five elements: the golden ratio -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **With five elements the sums over the squares are `1/φ` and `−φ`.** -/
theorem period_five {ψ : AddChar (ZMod 5) ℂ} (hψ : ψ.IsPrimitive) :
    period ψ ^ 2 + period ψ = 1 ∧ (period ψ = RH.GoldenDigamma.period1 ∨ period ψ = RH.GoldenDigamma.period2) := by
  have h : period ψ ^ 2 + period ψ = 1 := by
    rw [period_eq (by decide) (by rw [ZMod.ringChar_zmod_n]; norm_num) hψ, ZMod.card]; norm_num
  refine ⟨h, ?_⟩
  rw [RH.GoldenDigamma.periods_golden_vendored.1, RH.GoldenDigamma.periods_golden_vendored.2]
  have e : (period ψ - ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) * (period ψ - ((-Real.goldenRatio : ℝ) : ℂ)) = 0 := by
    rw [Real.inv_goldenRatio]
    have h1 : ((Real.goldenRatio : ℝ) : ℂ) + ((Real.goldenConj : ℝ) : ℂ) = 1 := by exact_mod_cast Real.goldenRatio_add_goldenConj
    have h2 : ((Real.goldenRatio : ℝ) : ℂ) * ((Real.goldenConj : ℝ) : ℂ) = -1 := by exact_mod_cast Real.goldenRatio_mul_goldenConj
    simp only [Complex.ofReal_neg]
    linear_combination h + period ψ * h1 + h2
  rcases mul_eq_zero.1 e with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (sub_eq_zero.1 h1)

/-! ## Nine elements: the flux on the crystal -/

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance : Fact (∀ r : ZMod 3, r ^ 2 ≠ (-1) + 0 * r) := ⟨by decide⟩

/-- The field with nine elements, `F₃[i]`. -/
abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

instance : Fintype F9 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

theorem card_F9 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0), Fintype.card_prod, ZMod.card]

/-- The four fluxes `1, −1, i, −i`. -/
def mv : Fin 4 → F9 := ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩]

/-- **The nonzero squares of `F₉` are `1, −1, i, −i`.** -/
theorem moves_squares : sq F9 = univ.image mv := by decide

theorem mv_injective : Function.Injective mv := by decide

theorem char_F9 : ringChar F9 ≠ 2 := by
  intro h
  have h2 := ringChar.Nat.cast_ringChar (R := F9)
  rw [h] at h2
  exact absurd h2 (by decide)

/-- **With nine elements the sums over the squares are `1` and `−2`.** -/
theorem period_nine {ψ : AddChar F9 ℂ} (hψ : ψ.IsPrimitive) :
    period ψ ^ 2 + period ψ = 2 ∧ (period ψ = 1 ∨ period ψ = -2) := by
  have h : period ψ ^ 2 + period ψ = 2 := by
    rw [period_eq (by decide) char_F9 hψ, card_F9]; norm_num
  refine ⟨h, ?_⟩
  have e : (period ψ - 1) * (period ψ + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- The sum over the squares is the sum over the four moves. -/
theorem period_moves (ψ : AddChar F9 ℂ) : period ψ = ∑ i, ψ (mv i) := by
  rw [period, moves_squares, sum_image fun _ _ _ _ h => mv_injective h]

end RH.CrystalStep
