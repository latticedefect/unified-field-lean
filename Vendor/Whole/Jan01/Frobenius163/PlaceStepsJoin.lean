import Vendor.FLT.Theorems.Thm_ModularCurve_card_eq_ssCountFormula_of_ssPlaces
import Vendor.Whole.Jan01.Frobenius163.PlaceSteps

/-!
# The steps on the shtuka's places

`PlaceSteps.lean` on the places themselves, through the FLT tree's count
`ModularCurve.card_eq_ssCountFormula_of_ssPlaces` (the supersingular places of `X(1)` in characteristic `q`, over any
algebraically closed field of characteristic `q`, number `ssCountFormula 1 q`).

* **`cousin_places`**: for primes `p`, `p + 4`, `p ≥ 5`, the supersingular places in characteristic `p + 4` are one more than
  in characteristic `p`.
* **`twin_places`**: for primes `p`, `p + 2`, `p ≥ 5`, they are as many when `p ≡ 5 mod 12`, one fewer when `p ≡ 11 mod 12`.
* **`sixty_places`**: along `q ≡ 11 mod 12`, sixty more is five more places.
-/

set_option autoImplicit false

namespace RH.Frobenius163

open AlgebraicCurve ModularCurve

/-- **One more place across every cousin pair.** -/
theorem cousin_places {p : ℕ} (hp : p.Prime) (hq : (p + 4).Prime) (h5 : 5 ≤ p)
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k] [DecidableEq k]
    (W : Finset (Place k (modularFunctionFieldC k 1))) (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces p 1 k)
    (k' : Type*) [Field k'] [CharP k' (p + 4)] [IsAlgClosed k'] [DecidableEq k']
    (W' : Finset (Place k' (modularFunctionFieldC k' 1))) (hW' : ∀ w, w ∈ W' ↔ w ∈ ssPlaces (p + 4) 1 k') :
    W'.card = W.card + 1 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have a := card_eq_ssCountFormula_of_ssPlaces p 1 hp.not_dvd_one k W hW
  have b := card_eq_ssCountFormula_of_ssPlaces (p + 4) 1 hq.not_dvd_one k' W' hW'
  have c := cousin_step hp hq h5
  exact_mod_cast (show (W'.card : ℚ) = W.card + 1 by rw [a, b, c])

/-- **Across a twin pair the places stay (`p ≡ 5 mod 12`) or lose one (`p ≡ 11 mod 12`).** -/
theorem twin_places {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p)
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k] [DecidableEq k]
    (W : Finset (Place k (modularFunctionFieldC k 1))) (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces p 1 k)
    (k' : Type*) [Field k'] [CharP k' (p + 2)] [IsAlgClosed k'] [DecidableEq k']
    (W' : Finset (Place k' (modularFunctionFieldC k' 1))) (hW' : ∀ w, w ∈ W' ↔ w ∈ ssPlaces (p + 2) 1 k') :
    (p % 12 = 5 → W'.card = W.card) ∧ (p % 12 = 11 → W'.card + 1 = W.card) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have a := card_eq_ssCountFormula_of_ssPlaces p 1 hp.not_dvd_one k W hW
  have b := card_eq_ssCountFormula_of_ssPlaces (p + 2) 1 hq.not_dvd_one k' W' hW'
  have c := twin_step hp hq h5
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h, add_zero] at c
    exact_mod_cast (show (W'.card : ℚ) = W.card by rw [a, b, c])
  · rw [if_neg (by omega)] at c
    exact_mod_cast (show (W'.card : ℚ) + 1 = W.card by rw [a, b, c]; ring)

/-- **Sixty more, five more places** along `q ≡ 11 mod 12` (`47, 107, 167, 227`). -/
theorem sixty_places {q : ℕ} (hp : q.Prime) (hq : (q + 60).Prime) (h5 : 5 ≤ q) (h : q % 12 = 11)
    (k : Type*) [Field k] [CharP k q] [IsAlgClosed k] [DecidableEq k]
    (W : Finset (Place k (modularFunctionFieldC k 1))) (hW : ∀ w, w ∈ W ↔ w ∈ ssPlaces q 1 k)
    (k' : Type*) [Field k'] [CharP k' (q + 60)] [IsAlgClosed k'] [DecidableEq k']
    (W' : Finset (Place k' (modularFunctionFieldC k' 1))) (hW' : ∀ w, w ∈ W' ↔ w ∈ ssPlaces (q + 60) 1 k') :
    W'.card = W.card + 5 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have a := card_eq_ssCountFormula_of_ssPlaces q 1 hp.not_dvd_one k W hW
  have b := card_eq_ssCountFormula_of_ssPlaces (q + 60) 1 hq.not_dvd_one k' W' hW'
  have c := sixty_step hp hq h5 h
  exact_mod_cast (show (W'.card : ℚ) = W.card + 5 by rw [a, b, c])

end RH.Frobenius163

#print axioms RH.Frobenius163.cousin_places
#print axioms RH.Frobenius163.twin_places
#print axioms RH.Frobenius163.sixty_places
