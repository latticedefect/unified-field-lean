import Vendor.Whole.Jan01.ChowlaAll.Defs

/-!
# Part B: the generic discriminant specialises

`Dgen n h` is the discriminant of the monic `P = f_gen + h + t` of degree `n` over `R[t]`. A ring map keeps `P` monic of
degree `n`, so it commutes with the discriminant (`RH.TwinPrime.discr_map_of_monic`, `Dec30/TwinPrime/Pellet.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

variable {F : Type*} [Field F]

/-- `f_gen + h` is monic of degree `n` when `1 ≤ n` and `deg h < n`. -/
theorem famGen_add_monic {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) :
    (famGen n + h.map (MvPolynomial.C : F →+* MvPolynomial (Fin (n - 1)) F)).Monic := by
  unfold famGen
  rw [add_assoc]
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    have := i.2
    exact_mod_cast (by omega : (i : ℕ) + 1 < n)
  · refine lt_of_le_of_lt (degree_map_le) ?_
    by_cases h0 : h = 0
    · simp [h0]
    · rw [degree_eq_natDegree h0]; exact_mod_cast hd

/-- Adding a constant keeps a monic polynomial of positive degree monic. -/
theorem monic_add_C_of_pos {B : Type*} [CommRing B] {Q : B[X]} (hQ : Q.Monic) (hpos : 1 ≤ Q.natDegree) (c : B) :
    (Q + C c).Monic := by
  nontriviality B
  refine hQ.add_of_left ?_
  refine lt_of_le_of_lt (degree_C_le) ?_
  rw [degree_eq_natDegree hQ.ne_zero]
  exact_mod_cast (by omega : 0 < Q.natDegree)

/-- **Specialisation, at any ring map.** -/
theorem Dgen_map_eval {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ} (hn : 1 ≤ n) {h : F[X]}
    (hd : h.natDegree < n) (φ : MvPolynomial (Fin (n - 1)) F →+* A) (s : A) :
    ((Dgen n h).map φ).eval s = discr (((famGen n + h.map MvPolynomial.C).map φ) + C s) := by
  set Q := famGen n + h.map (MvPolynomial.C : F →+* MvPolynomial (Fin (n - 1)) F) with hQdef
  have hQ : Q.Monic := famGen_add_monic hn hd
  have hQn : Q.natDegree = n := by
    unfold Q famGen
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    have := (famGen_add_monic (F := F) hn hd)
    unfold famGen at this
    rw [add_assoc] at this
    by_contra hne
    have hlt : ((∑ i : Fin (n - 1), C (MvPolynomial.X i) * X ^ ((i : ℕ) + 1) +
        h.map (MvPolynomial.C : F →+* MvPolynomial (Fin (n - 1)) F)).degree) ≥ (X ^ n : (MvPolynomial (Fin (n - 1)) F)[X]).degree :=
      not_lt.1 hne
    exact absurd hlt (not_le.2 (by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_
        refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
        have := i.2
        exact_mod_cast (by omega : (i : ℕ) + 1 < n)
      · refine lt_of_le_of_lt (degree_map_le) ?_
        by_cases h0 : h = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0]; exact_mod_cast hd))
  let S := (MvPolynomial (Fin (n - 1)) F)[X]
  have hP : (Q.map (Polynomial.C : MvPolynomial (Fin (n - 1)) F →+* S) + C (X : S)).Monic := by
    refine monic_add_C_of_pos (hQ.map _) ?_ _
    rw [hQ.natDegree_map, hQn]; exact hn
  let ψ : S →+* A := Polynomial.eval₂RingHom φ s
  have hmap : (Q.map (Polynomial.C : MvPolynomial (Fin (n - 1)) F →+* S) + C (X : S)).map ψ = Q.map φ + C s := by
    rw [Polynomial.map_add, Polynomial.map_map, map_C]
    congr 2
    · exact RingHom.ext fun x => by
        show Polynomial.eval₂ φ s (C x) = φ x
        simp
    · show Polynomial.eval₂ φ s X = s
      simp
  rw [eval_map, Dgen, ← hQdef, ← coe_eval₂RingHom, ← hmap, RH.TwinPrime.discr_map_of_monic _ hP]

theorem famGen_map_eval {n : ℕ} (a : Fin (n - 1) → F) :
    (famGen n).map (MvPolynomial.eval a) = fam n a := by
  simp [famGen, fam, Polynomial.map_sum]

/-- **Specialisation at a point.** -/
theorem Dgen_eval_point {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) (a : Fin (n - 1) → F) (t : F) :
    ((Dgen n h).map (MvPolynomial.eval a)).eval t = discr (fam n a + h + C t) := by
  rw [Dgen_map_eval hn hd, Polynomial.map_add, famGen_map_eval, Polynomial.map_map]
  congr 3
  convert Polynomial.map_id
  ext x; simp

end RH.ChowlaAll

#print axioms RH.ChowlaAll.Dgen_map_eval
#print axioms RH.ChowlaAll.famGen_map_eval
#print axioms RH.ChowlaAll.Dgen_eval_point
