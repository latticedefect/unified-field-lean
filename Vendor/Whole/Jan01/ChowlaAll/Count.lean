import Vendor.Whole.Jan01.ChowlaAll.Defs

/-!
# Part E: degrees and the Schwartz–Zippel count

Give `t` and every `aᵢ` degree 1. `Dgen n h` is a Sylvester determinant of size `2n − 1` whose entries have degree `≤ 1`, so
it has joint degree `≤ 2n − 1`: degree `≤ 2n − 1` in `t`, coefficients of total degree `≤ 2n − 1` in `a`. The resultants in
`Phi` are determinants of size `≤ 4n − 2` in those coefficients; `Phi` has total degree `≤ 24 n²`. Schwartz–Zippel
(`MvPolynomial.schwartz_zippel_totalDegree`) on `𝔽_q^{n−1}` counts its zeros.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

variable {F : Type*} [Field F]

/-! ### Determinants and Sylvester matrices: degree bounds -/

/-- The determinant of an `m × m` matrix whose entries have total degree `≤ d` has total degree `≤ m d`. -/
theorem totalDegree_det_le {τ : Type*} {m : ℕ} (M : Matrix (Fin m) (Fin m) (MvPolynomial τ F)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ m * d := by
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial τ F)).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : F →+* MvPolynomial τ F)]
    exact MvPolynomial.totalDegree_C _
  rw [h1, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = m * d := by simp

/-- A bound on every coefficient and on `0` bounds every entry of a Sylvester matrix. -/
theorem sylvester_entry_le {R : Type*} [Semiring R] (D : R → ℕ) (f g : R[X]) (m k d : ℕ)
    (hf : ∀ j, D (f.coeff j) ≤ d) (hg : ∀ j, D (g.coeff j) ≤ d) (h0 : D 0 ≤ d) (i j : Fin (m + k)) :
    D (sylvester f g m k i j) ≤ d := by
  induction j using Fin.addCases with
  | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp_all
  | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp_all

theorem totalDegree_resultant_le {τ : Type*} (A B : (MvPolynomial τ F)[X]) (d : ℕ)
    (hA : ∀ j, (A.coeff j).totalDegree ≤ d) (hB : ∀ j, (B.coeff j).totalDegree ≤ d) :
    (resultant A B).totalDegree ≤ (A.natDegree + B.natDegree) * d :=
  totalDegree_det_le _ d fun i j =>
    sylvester_entry_le MvPolynomial.totalDegree A B _ _ d hA hB (by simp) i j

theorem totalDegree_natCast {τ : Type*} (k : ℕ) : ((k : MvPolynomial τ F)).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : F →+* MvPolynomial τ F)]
  exact MvPolynomial.totalDegree_C _

theorem totalDegree_coeff_derivative_le {τ : Type*} (A : (MvPolynomial τ F)[X]) (d : ℕ)
    (hA : ∀ j, (A.coeff j).totalDegree ≤ d) (j : ℕ) : ((derivative A).coeff j).totalDegree ≤ d := by
  rw [coeff_derivative]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have : (((j : MvPolynomial τ F) + 1)).totalDegree = 0 := by
    rw [← Nat.cast_succ]; exact totalDegree_natCast _
  rw [this, add_zero]; exact hA _

/-! ### The joint degree on `R[t]`, through `MvPolynomial (Option σ) F` -/

section joint

variable {σ : Type*}

/-- `e⁻¹ : R[t] → MvPolynomial (Option σ) F`, `t ↦ X none`, `X i ↦ X (some i)`. -/
abbrev jsymm (σ : Type*) : (MvPolynomial σ F)[X] →+* MvPolynomial (Option σ) F :=
  ((MvPolynomial.optionEquivLeft F σ).symm : (MvPolynomial σ F)[X] ≃+* MvPolynomial (Option σ) F).toRingHom

theorem jsymm_apply (p : (MvPolynomial σ F)[X]) :
    jsymm σ p = (MvPolynomial.optionEquivLeft F σ).symm p := rfl

theorem natDegree_le_jdeg (p : (MvPolynomial σ F)[X]) : p.natDegree ≤ (jsymm σ p).totalDegree := by
  have := MvPolynomial.natDegree_optionEquivLeft (R := F) ((MvPolynomial.optionEquivLeft F σ).symm p)
  rw [AlgEquiv.apply_symm_apply] at this
  rw [this, jsymm_apply]
  exact MvPolynomial.degreeOf_le_totalDegree _ _

theorem coeff_le_jdeg (p : (MvPolynomial σ F)[X]) (j : ℕ) :
    (p.coeff j).totalDegree ≤ (jsymm σ p).totalDegree := by
  have := MvPolynomial.totalDegree_coeff_optionEquivLeft_le F σ
    ((MvPolynomial.optionEquivLeft F σ).symm p) j
  rwa [AlgEquiv.apply_symm_apply] at this

theorem jsymm_C (r : MvPolynomial σ F) : jsymm σ (Polynomial.C r) = MvPolynomial.rename some r := by
  have : ((MvPolynomial.optionEquivLeft F σ).symm.toAlgHom.comp
      (Polynomial.CAlgHom : MvPolynomial σ F →ₐ[F] (MvPolynomial σ F)[X])) = MvPolynomial.rename some := by
    apply MvPolynomial.algHom_ext; intro i; simp
  exact congrArg (fun φ : MvPolynomial σ F →ₐ[F] MvPolynomial (Option σ) F => φ r) this

theorem jdeg_C_le (r : MvPolynomial σ F) : (jsymm σ (Polynomial.C r)).totalDegree ≤ r.totalDegree := by
  rw [jsymm_C]; exact MvPolynomial.totalDegree_rename_le _ _

theorem jdeg_X : (jsymm σ (Polynomial.X : (MvPolynomial σ F)[X])).totalDegree ≤ 1 := by
  rw [jsymm_apply, MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.totalDegree_X]

theorem jdeg_natCast (k : ℕ) : (jsymm σ (k : (MvPolynomial σ F)[X])).totalDegree = 0 := by
  rw [map_natCast]; exact totalDegree_natCast k

theorem jdeg_discr_le (P : ((MvPolynomial σ F)[X])[X]) (hP : ∀ j, (jsymm σ (P.coeff j)).totalDegree ≤ 1) :
    (jsymm σ (discr P)).totalDegree ≤ P.natDegree - 1 + P.natDegree := by
  have hP' : ∀ j, (jsymm σ ((derivative P).coeff j)).totalDegree ≤ 1 := by
    intro j
    rw [coeff_derivative, map_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← Nat.cast_succ, jdeg_natCast, add_zero]; exact hP _
  rw [discr, map_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hs : (jsymm (F := F) σ ((-1 : (MvPolynomial σ F)[X]) ^ (P.natDegree * (P.natDegree - 1) / 2))).totalDegree = 0 := by
    rw [map_pow, map_neg, map_one,
      show ((-1 : MvPolynomial (Option σ) F)) ^ (P.natDegree * (P.natDegree - 1) / 2) =
        MvPolynomial.C ((-1 : F) ^ (P.natDegree * (P.natDegree - 1) / 2)) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [hs, add_zero, RingHom.map_det]
  refine (totalDegree_det_le _ 1 fun i j => ?_).trans (by simp)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, sylvesterDeriv]
  split_ifs with hn
  · simp
  · rw [Matrix.updateRow_apply]
    split_ifs <;> first
      | (simp; done)
      | (rw [map_natCast, totalDegree_natCast]; exact zero_le_one)
      | exact sylvester_entry_le (fun x => (jsymm σ x).totalDegree) _ _ _ _ 1 hP' hP (by simp) i j

end joint

/-! ### The coefficients of `P = f_a + h + t` -/

theorem totalDegree_famGen_coeff (n k : ℕ) : ((famGen (F := F) n).coeff k).totalDegree ≤ 1 := by
  rw [famGen, coeff_add, finsetSum_coeff, coeff_X_pow]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · simp

theorem natDegree_famGen_le (n : ℕ) : (famGen (F := F) n).natDegree ≤ n := by
  rw [famGen]
  refine (natDegree_add_le _ _).trans (max_le (natDegree_X_pow_le _) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := i.isLt; omega

/-- The polynomial `P` over `R[t]` whose discriminant is `Dgen n h`. -/
theorem Dgen_eq (n : ℕ) (h : F[X]) :
    Dgen n h = discr (((famGen n + h.map MvPolynomial.C).map
      (Polynomial.C : MvPolynomial (Fin (n - 1)) F →+* _)) +
      Polynomial.C (Polynomial.X : (MvPolynomial (Fin (n - 1)) F)[X])) := rfl

theorem jdeg_Dgen_le {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) :
    (jsymm (Fin (n - 1)) (Dgen n h)).totalDegree ≤ 2 * n - 1 := by
  rw [Dgen_eq]
  set Q : (MvPolynomial (Fin (n - 1)) F)[X] := famGen n + h.map MvPolynomial.C with hQ
  set P : ((MvPolynomial (Fin (n - 1)) F)[X])[X] :=
    Q.map (Polynomial.C : MvPolynomial (Fin (n - 1)) F →+* _) + Polynomial.C Polynomial.X with hPdef
  have hQn : Q.natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le (natDegree_famGen_le n) ((natDegree_map_le).trans hd.le))
  have hPn : P.natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_map_le).trans hQn) (by simp))
  have hQc : ∀ k, (Q.coeff k).totalDegree ≤ 1 := by
    intro k
    rw [hQ, coeff_add, coeff_map]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_famGen_coeff n k) ?_)
    simp
  have hPc : ∀ j, (jsymm (Fin (n - 1)) (P.coeff j)).totalDegree ≤ 1 := by
    intro j
    rw [hPdef, coeff_add, coeff_map, coeff_C, map_add]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((jdeg_C_le _).trans (hQc j)) ?_)
    split_ifs
    · exact jdeg_X
    · simp
  refine (jdeg_discr_le P hPc).trans ?_
  omega

theorem Dgen_natDegree_le {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) :
    (Dgen n h).natDegree ≤ 2 * n :=
  (natDegree_le_jdeg _).trans ((jdeg_Dgen_le hn hd).trans (Nat.sub_le _ _))

theorem Dgen_coeff_totalDegree_le {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) (j : ℕ) :
    ((Dgen n h).coeff j).totalDegree ≤ 2 * n :=
  (coeff_le_jdeg _ j).trans ((jdeg_Dgen_le hn hd).trans (Nat.sub_le _ _))

theorem Phi_totalDegree_le {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) :
    (Phi n h).totalDegree ≤ 24 * n ^ 2 := by
  have h0 : (0 : F[X]).natDegree < n := by simp; omega
  have c0 := Dgen_coeff_totalDegree_le hn h0
  have ch := Dgen_coeff_totalDegree_le hn hd
  have n0 := Dgen_natDegree_le hn h0
  have nh := Dgen_natDegree_le hn hd
  have c0' := totalDegree_coeff_derivative_le _ _ c0
  have n0' : (derivative (Dgen n 0)).natDegree ≤ 2 * n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans n0)
  have r1 := totalDegree_resultant_le _ _ _ c0 ch
  have r2 := totalDegree_resultant_le _ _ _ c0 c0'
  have l0 : (Dgen n 0).leadingCoeff.totalDegree ≤ 2 * n := c0 _
  have lh : (Dgen n h).leadingCoeff.totalDegree ≤ 2 * n := ch _
  have m1 : (resultant (Dgen n 0) (Dgen n h)).totalDegree ≤ (2 * n + 2 * n) * (2 * n) :=
    r1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add n0 nh))
  have m2 : (resultant (Dgen n 0) (derivative (Dgen n 0))).totalDegree ≤ (2 * n + 2 * n) * (2 * n) :=
    r2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add n0 n0'))
  unfold Phi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _).trans ?_
  nlinarith

/-- **The bad coefficients are few.** -/
theorem bad_card_le [Fintype F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n) {h : F[X]} (hd : h.natDegree < n)
    (hΦ : Phi n h ≠ 0) :
    (Finset.univ.filter (fun a : Fin (n - 1) → F => MvPolynomial.eval a (Phi n h) = 0)).card ≤
      24 * n ^ 2 * Fintype.card F ^ (n - 2) := by
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hΦ (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hSZ
  set N := (Finset.univ.filter (fun a : Fin (n - 1) → F => MvPolynomial.eval a (Phi n h) = 0)).card
  set q := Fintype.card F
  have hq : (0 : ℚ≥0) < q := by exact_mod_cast Fintype.card_pos
  have hpow : (q : ℚ≥0) ^ (n - 1) = q * q ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have key : (N : ℚ≥0) ≤ (Phi n h).totalDegree * q ^ (n - 2) := by
    rw [div_le_iff₀ (by positivity), hpow] at hSZ
    calc (N : ℚ≥0) ≤ _ := hSZ
      _ = _ := by field_simp
  have hdeg := Phi_totalDegree_le (by omega : 1 ≤ n) hd
  have : (N : ℚ≥0) ≤ ((24 * n ^ 2 * q ^ (n - 2) : ℕ) : ℚ≥0) := by
    refine key.trans ?_
    push_cast
    gcongr
    exact_mod_cast hdeg
  exact_mod_cast this

#print axioms Dgen_natDegree_le
#print axioms Phi_totalDegree_le
#print axioms bad_card_le

end RH.ChowlaAll
