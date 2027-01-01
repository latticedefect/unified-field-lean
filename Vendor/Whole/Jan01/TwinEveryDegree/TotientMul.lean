import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Totient

/-!
# The totient of `𝔽_q[t]` is multiplicative: `φ(AB) = φ(A) φ(B)` for coprime monic `A`, `B`

For Lichtman's main term (p. 1): on squarefree `C = P₁ ⋯ P_r`, `φ(C) = Π (|Pᵢ| − 1)`.

## Here

* `isUnit_mk_iff`: the class of `x` is a unit of `F[X]/(C)` exactly when `x` is prime to `C`.
* `coprimeResEquiv`, **`polyTotient_eq_card_units`**: for `C` monic, the residues of degree `< deg C` prime to `C` are the units of
  `F[X]/(C)`, so `φ(C) = |(F[X]/(C))ˣ|`.
* **`polyTotient_mul`**: `φ(AB) = φ(A) φ(B)` for `A`, `B` monic and coprime (the Chinese remainder theorem).
* **`polyTotient_prod`**: `φ(Π_{P ∈ T} P) = Π_{P ∈ T} (q^{deg P} − 1)` for a finite set `T` of monic irreducible polynomials.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem degree_lowPoly_lt {d : ℕ} (c : Fin d → F) : (lowPoly d c).degree < d := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_lowPoly, dif_neg (by omega)]

theorem lowPoly_coeff_of_degree_lt {d : ℕ} {r : F[X]} (hr : r.degree < d) :
    lowPoly d (fun i => r.coeff i) = r := by
  ext k
  rw [coeff_lowPoly]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast not_lt.1 h))).symm

/-- The class of `x` is a unit of `F[X]/(C)` exactly when `x` is prime to `C`. -/
theorem isUnit_mk_iff {C x : F[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {C}) x) ↔ IsCoprime x C := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (F[X] ⧸ Ideal.span {C})ˣ) : F[X] ⧸ Ideal.span {C})
    have h1 : Ideal.Quotient.mk (Ideal.span {C}) (x * y) = Ideal.Quotient.mk (Ideal.span {C}) 1 := by
      rw [map_mul, hy, ← hu, Units.mul_inv, map_one]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨y, -k, by linear_combination hk⟩
  · rintro ⟨u, v, huv⟩
    refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk (Ideal.span {C}) u, ?_⟩
    have hC : Ideal.Quotient.mk (Ideal.span {C}) C = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self C)
    calc Ideal.Quotient.mk (Ideal.span {C}) x * Ideal.Quotient.mk (Ideal.span {C}) u =
          Ideal.Quotient.mk (Ideal.span {C}) (u * x + v * C) := by
          rw [map_add, map_mul, map_mul, hC, mul_zero, add_zero, mul_comm]
      _ = 1 := by rw [huv, map_one]

/-- For `C` monic, the residues of degree `< deg C` prime to `C` are the units of `F[X]/(C)`. -/
def coprimeResEquiv {C : F[X]} (hC : C.Monic) :
    {c : Fin C.natDegree → F // IsCoprime (lowPoly C.natDegree c) C} ≃ (F[X] ⧸ Ideal.span {C})ˣ :=
  Equiv.ofBijective (fun c => (isUnit_mk_iff.2 c.2).unit) (by
    have hdegC : C.degree = (C.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hC.ne_zero
    constructor
    · intro c c' h
      have h' : Ideal.Quotient.mk (Ideal.span {C}) (lowPoly C.natDegree c.1) =
          Ideal.Quotient.mk (Ideal.span {C}) (lowPoly C.natDegree c'.1) := by
        have := congrArg Units.val h
        simpa [IsUnit.unit_spec] using this
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h'
      have hlt : (lowPoly C.natDegree c.1 - lowPoly C.natDegree c'.1).degree < C.degree := by
        rw [hdegC]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (degree_lowPoly_lt c.1) (degree_lowPoly_lt c'.1))
      have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h' hlt
      exact Subtype.ext (lowPoly_injective _ (sub_eq_zero.1 h0))
    · intro u
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {C})
      have hr : (x %ₘ C).degree < C.natDegree := by
        rw [← hdegC]; exact Polynomial.degree_modByMonic_lt x hC
      have hlow := lowPoly_coeff_of_degree_lt hr
      have hmk : Ideal.Quotient.mk (Ideal.span {C}) (x %ₘ C) = Ideal.Quotient.mk (Ideal.span {C}) x := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-(x /ₘ C), ?_⟩
        have := Polynomial.modByMonic_add_div x C
        linear_combination this
      have hcop : IsCoprime (lowPoly C.natDegree (fun i => (x %ₘ C).coeff i)) C := by
        rw [hlow, ← isUnit_mk_iff, hmk, hx]; exact u.isUnit
      refine ⟨⟨fun i => (x %ₘ C).coeff i, hcop⟩, Units.ext ?_⟩
      simp only [IsUnit.unit_spec]
      rw [hlow, hmk, hx])

/-- **`φ(C) = |(F[X]/(C))ˣ|`** for `C` monic. -/
theorem polyTotient_eq_card_units {C : F[X]} (hC : C.Monic) :
    polyTotient C = Nat.card (F[X] ⧸ Ideal.span {C})ˣ := by
  classical
  rw [← Nat.card_congr (coprimeResEquiv hC), Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold polyTotient
  congr 1

/-- **`φ` is multiplicative**: `φ(AB) = φ(A) φ(B)` for `A`, `B` monic and coprime. -/
theorem polyTotient_mul {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (hAB : IsCoprime A B) :
    polyTotient (A * B) = polyTotient A * polyTotient B := by
  rw [polyTotient_eq_card_units (hA.mul hB), polyTotient_eq_card_units hA, polyTotient_eq_card_units hB]
  have e1 : (F[X] ⧸ Ideal.span {A * B}) ≃+* (F[X] ⧸ Ideal.span {A}) × (F[X] ⧸ Ideal.span {B}) := by
    rw [← Ideal.span_singleton_mul_span_singleton]
    exact Ideal.quotientMulEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff A B).2 hAB)
  rw [Nat.card_congr (Units.mapEquiv e1.toMulEquiv).toEquiv, Nat.card_congr MulEquiv.prodUnits.toEquiv, Nat.card_prod]

theorem polyTotient_one : polyTotient (1 : F[X]) = 1 := by
  classical
  unfold polyTotient
  rw [Finset.filter_true_of_mem fun c _ => by simp [natDegree_one] at c ⊢; exact isCoprime_one_right]
  simp [natDegree_one]

/-- Distinct monic irreducible polynomials are coprime. -/
theorem isCoprime_of_monic_irreducible {P Q : F[X]} (hP : P.Monic ∧ Irreducible P) (hQ : Q.Monic ∧ Irreducible Q)
    (hne : P ≠ Q) : IsCoprime P Q := by
  refine (Irreducible.coprime_iff_not_dvd hP.2).2 fun hdvd => hne ?_
  exact Polynomial.eq_of_monic_of_associated hP.1 hQ.1 (hP.2.associated_of_dvd hQ.2 hdvd)

/-- **`φ(Π_{P ∈ T} P) = Π_{P ∈ T} (q^{deg P} − 1)`** for a finite set `T` of monic irreducible polynomials. -/
theorem polyTotient_prod {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    polyTotient (∏ P ∈ T, P) = ∏ P ∈ T, (Fintype.card F ^ P.natDegree - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [polyTotient_one]
  | @insert P T hP ih =>
    have hP' := hT P (mem_insert_self _ _)
    have hT' : ∀ Q ∈ T, Q.Monic ∧ Irreducible Q := fun Q hQ => hT Q (mem_insert_of_mem hQ)
    have hcop : IsCoprime P (∏ Q ∈ T, Q) :=
      IsCoprime.prod_right fun Q hQ => isCoprime_of_monic_irreducible hP' (hT' Q hQ) (fun e => hP (e ▸ hQ))
    rw [prod_insert hP, prod_insert hP, polyTotient_mul hP'.1 (monic_prod_of_monic _ _ fun Q hQ => (hT' Q hQ).1) hcop,
      polyTotient_of_irreducible hP'.2, ih hT']

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.polyTotient_mul
#print axioms RH.TwinEveryDegree.polyTotient_prod
