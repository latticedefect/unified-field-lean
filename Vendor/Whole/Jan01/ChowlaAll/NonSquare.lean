import Vendor.Whole.Jan01.ChowlaAll.Specialize

/-!
# Part C: on a good line, Stepanov's bound

At `a` with `Phi(a) ≠ 0`: `D₀(t) = disc(f_a + t)` and `D_h(t) = disc(f_a + h + t)` keep their generic degrees, `D₀` has
positive degree and is squarefree, and `D₀`, `D_h` are coprime; so `D₀ D_h` has a simple root over `𝔽̄_q` and is not a square
there. Shifted to a point where it does not vanish, it meets the hypotheses of Stepanov's point count
(`P2MW.S_WeilStepanov_weil_stepanov.solution`; with `pointCount_sub_card`, `N − q = Σ_t χ(P(t))`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

/-- Over a field: a nonzero resultant, with the second formal degree at least the true degree, gives coprimality. -/
theorem isCoprime_of_resultant_ne_zero {K : Type*} [Field K] {f g : K[X]} (hf : f ≠ 0) {k : ℕ}
    (hk : g.natDegree ≤ k) (hres : resultant f g f.natDegree k ≠ 0) : IsCoprime f g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl] at hres
  have h2 : resultant f g ≠ 0 := right_ne_zero_of_mul hres
  by_contra hc
  exact h2 (resultant_eq_zero_iff.mpr ⟨Or.inl hf, hc⟩)

/-- A polynomial `D₀ D₁` over an algebraically closed field, with `D₀` separable of positive degree and coprime to `D₁`,
is not a square. -/
theorem not_square_of_separable {K : Type*} [Field K] [IsAlgClosed K] {D₀ D₁ : K[X]} (hs : D₀.Separable)
    (hdeg : 1 ≤ D₀.natDegree) (hc : IsCoprime D₀ D₁) (hD₁ : D₁ ≠ 0) :
    ¬ ∃ g : K[X], D₀ * D₁ = g ^ 2 := by
  rintro ⟨g, hg⟩
  have hD₀ : D₀ ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root D₀ (by
    rw [degree_eq_natDegree hD₀]; exact_mod_cast (Nat.one_le_iff_ne_zero.mp hdeg))
  have hP : D₀ * D₁ ≠ 0 := mul_ne_zero hD₀ hD₁
  have hρ1 : ¬ D₁.IsRoot ρ := by
    intro h1
    obtain ⟨u, v, huv⟩ := hc
    have := congrArg (fun p => p.eval ρ) huv
    simp [eval_add, eval_mul, hρ.eq_zero, h1.eq_zero] at this
  have hm0 : rootMultiplicity ρ D₀ = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hs ρ) ((rootMultiplicity_pos hD₀).mpr hρ)
  have hm1 : rootMultiplicity ρ D₁ = 0 := rootMultiplicity_eq_zero hρ1
  have hgg : g * g ≠ 0 := by rw [← sq, ← hg]; exact hP
  have key := rootMultiplicity_mul (x := ρ) hP
  rw [hm0, hm1, hg, sq, rootMultiplicity_mul hgg] at key
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **The sum over one line.** -/
theorem inner_bound (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {h : F[X]} (hd : h.natDegree < n)
    (hdeg0 : (Dgen (F := F) n 0).natDegree ≤ 2 * n) (hdeg1 : (Dgen n h).natDegree ≤ 2 * n)
    (hpos : 1 ≤ (Dgen (F := F) n 0).natDegree) (hbig : 256 * n ^ 2 ≤ Fintype.card F)
    (a : Fin (n - 1) → F) (ha : MvPolynomial.eval a (Phi n h) ≠ 0) :
    |∑ t : F, quadraticChar F (discr (fam n a + C t) * discr (fam n a + h + C t))| ≤
      32 * n * (Nat.sqrt (Fintype.card F) + 1) := by
  classical
  set φ := MvPolynomial.eval (R := F) a with hφ
  set G₀ := Dgen (F := F) n 0 with hG₀
  set G₁ := Dgen (F := F) n h with hG₁
  set D₀ := G₀.map φ with hD₀
  set D₁ := G₁.map φ with hD₁
  have hn1 : 1 ≤ n := by omega
  simp only [Phi, map_mul] at ha
  have hlc0 : φ G₀.leadingCoeff ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have hlc1 : φ G₁.leadingCoeff ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
  have hr01 : φ (resultant G₀ G₁) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hr00 : φ (resultant G₀ (derivative G₀)) ≠ 0 := right_ne_zero_of_mul ha
  have hnd0 : D₀.natDegree = G₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc0
  have hnd1 : D₁.natDegree = G₁.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc1
  have hD₀ne : D₀ ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hnd0; omega
  have hD₁ne : D₁ ≠ 0 := by
    intro h0
    have : D₁.leadingCoeff = φ G₁.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc1
    rw [h0, leadingCoeff_zero] at this
    exact hlc1 this.symm
  -- coprimality of `D₀`, `D₁`
  have hcop : IsCoprime D₀ D₁ := by
    apply isCoprime_of_resultant_ne_zero hD₀ne le_rfl
    rw [hnd0, hnd1, hD₀, hD₁, resultant_map_map]
    exact hr01
  -- separability of `D₀`
  have hsep : D₀.Separable := by
    have hder : derivative D₀ = (derivative G₀).map φ := derivative_map G₀ φ
    apply isCoprime_of_resultant_ne_zero hD₀ne (k := (derivative G₀).natDegree)
    · rw [hder]; exact natDegree_map_le
    · rw [hnd0, hder, resultant_map_map]; exact hr00
  -- the polynomial `P` in `t`
  set P := D₀ * D₁ with hP
  have hPeval : ∀ t : F, P.eval t = discr (fam n a + C t) * discr (fam n a + h + C t) := by
    intro t
    rw [hP, eval_mul, hD₀, hD₁, hG₀, hG₁, Dgen_eval_point hn1 (by simp; omega) a t,
      Dgen_eval_point hn1 hd a t, add_zero]
  have hPne : P ≠ 0 := mul_ne_zero hD₀ne hD₁ne
  have hPdeg : P.natDegree = D₀.natDegree + D₁.natDegree := natDegree_mul hD₀ne hD₁ne
  have hPle : P.natDegree ≤ 4 * n := by omega
  have hsqrt : n ≤ n ^ 2 := by nlinarith
  have hqbig : 4 * n < Fintype.card F := by nlinarith
  -- a point where `P` does not vanish
  obtain ⟨c, hc⟩ : ∃ c : F, P.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id hall (by omega))
  set Q := P.comp (X + C c) with hQ
  have hXc : (X + C c : F[X]).natDegree = 1 := natDegree_X_add_C c
  have hQdeg : Q.natDegree = P.natDegree := by rw [hQ, natDegree_comp, hXc, mul_one]
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, hQ, eval_comp]; simpa using hc
  have hQeval : ∀ t : F, Q.eval t = P.eval (t + c) := by
    intro t; rw [hQ, eval_comp]; simp
  -- not a square over the algebraic closure
  let ι := algebraMap F (AlgebraicClosure F)
  have hns : ¬ ∃ g : (AlgebraicClosure F)[X], Q.map ι = g ^ 2 := by
    rintro ⟨g, hg⟩
    have hc' : IsCoprime (D₀.map ι) (D₁.map ι) := by simpa using hcop.map (mapRingHom ι)
    apply not_square_of_separable (hsep.map (f := ι))
      (by rw [natDegree_map]; omega) hc' ((Polynomial.map_ne_zero_iff ι.injective).mpr hD₁ne)
    refine ⟨g.comp (X - C (ι c)), ?_⟩
    have h1 : Q.map ι = (P.map ι).comp (X + C (ι c)) := by
      rw [hQ, Polynomial.map_comp]; simp
    have h2 : P.map ι = (Q.map ι).comp (X - C (ι c)) := by
      rw [h1, comp_assoc]; simp
    rw [← Polynomial.map_mul, ← hP, h2, hg, pow_comp]
  -- Stepanov
  have hF : ringChar F ≠ 2 := by
    intro h2; have := FiniteField.even_card_of_char_two h2
    rcases hq with ⟨k, hk⟩; omega
  have hstep := P2MW.S_WeilStepanov_weil_stepanov.solution Q hq (by omega) hQ0 hns (by
    rw [hQdeg]; nlinarith)
  have hcount := P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount_sub_card Q hF
  unfold P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount at hcount
  rw [hcount, add_sub_cancel_left] at hstep
  have hsum : ∑ t : F, quadraticChar F (discr (fam n a + C t) * discr (fam n a + h + C t)) =
      ∑ x : F, quadraticChar F (Q.eval x) := by
    simp_rw [hQeval, ← hPeval]
    exact (Equiv.sum_comp (Equiv.addRight c) (fun x => quadraticChar F (P.eval x))).symm
  rw [hsum]
  refine hstep.trans ?_
  rw [hQdeg]
  have : (P.natDegree : ℤ) ≤ 4 * n := by exact_mod_cast hPle
  have hs : (0 : ℤ) ≤ Nat.sqrt (Fintype.card F) + 1 := by positivity
  nlinarith

end RH.ChowlaAll

#print axioms RH.ChowlaAll.isCoprime_of_resultant_ne_zero
#print axioms RH.ChowlaAll.not_square_of_separable
#print axioms RH.ChowlaAll.inner_bound
