import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Statements
import Vendor.Whole.Jan01.TwinEveryDegree.PrimeCount

/-!
# The totient of `𝔽_q[t]`: residues of low degree, and `φ(P) = |P| − 1` at a prime

For Lichtman's main term (p. 1: `A_h(z) = Σ μ(C)/φ(C) z^{deg C} = Π_{P ∤ h}(1 − z^{deg P}/(|P| − 1))`).

## Here

* `coeff_lowPoly`, `natDegree_lowPoly_lt`, `lowPoly_eq_zero_iff`, `lowPoly_injective`: the polynomials `Σ_{i<d} cᵢ Xⁱ`.
* **`polyTotient_of_irreducible`**: for `P` irreducible of degree `d`, `φ(P) = q^d − 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem coeff_lowPoly {d : ℕ} (c : Fin d → F) (k : ℕ) :
    (lowPoly d c).coeff k = if h : k < d then c ⟨k, h⟩ else 0 := by
  unfold lowPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg (fun (e : k = (b : ℕ)) => hb (Fin.ext e.symm)), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg (fun (e : k = (b : ℕ)) => h (e ▸ b.2)), mul_zero]

theorem lowPoly_eq_zero_iff {d : ℕ} (c : Fin d → F) : lowPoly d c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have := congrArg (fun p : F[X] => p.coeff i) h
    simpa [coeff_lowPoly, i.2] using this
  · rintro rfl
    simp [lowPoly]

theorem lowPoly_injective (d : ℕ) : Function.Injective (lowPoly (F := F) d) := by
  intro c c' h
  funext i
  have := congrArg (fun p : F[X] => p.coeff i) h
  simpa [coeff_lowPoly, i.2] using this

theorem natDegree_lowPoly_lt {d : ℕ} (c : Fin d → F) (hc : c ≠ 0) : (lowPoly d c).natDegree < d := by
  have hne : lowPoly d c ≠ 0 := fun h => hc ((lowPoly_eq_zero_iff c).1 h)
  by_contra hle
  push Not at hle
  have hlc := (lowPoly d c).leadingCoeff_ne_zero.2 hne
  unfold leadingCoeff at hlc
  rw [coeff_lowPoly, dif_neg (by omega)] at hlc
  exact hlc rfl

/-- **`φ(P) = q^d − 1` at a prime of degree `d`.** -/
theorem polyTotient_of_irreducible {P : F[X]} (hP : Irreducible P) :
    polyTotient P = Fintype.card F ^ P.natDegree - 1 := by
  classical
  unfold polyTotient
  have hiff : ∀ c : Fin P.natDegree → F, IsCoprime (lowPoly P.natDegree c) P ↔ c ≠ 0 := by
    intro c
    constructor
    · rintro h rfl
      rw [(lowPoly_eq_zero_iff (0 : Fin P.natDegree → F)).2 rfl, isCoprime_zero_left] at h
      exact hP.not_isUnit h
    · intro hc
      refine ((Irreducible.coprime_iff_not_dvd hP).2 fun hdvd => ?_).symm
      have hne : lowPoly P.natDegree c ≠ 0 := fun h => hc ((lowPoly_eq_zero_iff c).1 h)
      have := Polynomial.natDegree_le_of_dvd hdvd hne
      have := natDegree_lowPoly_lt c hc
      omega
  rw [Finset.filter_congr fun c _ => hiff c, Finset.filter_ne' univ (0 : Fin P.natDegree → F),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.polyTotient_of_irreducible
