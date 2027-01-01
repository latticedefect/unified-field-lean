import Vendor.Whole.Jan01.ChowlaAll.Chowla

/-!
# Chowla over `𝔽_q[t]` at any number of points: the triple, and every `r`

Tom, 2027-01-01: "we should have solved Prime k-tuples Conjecture", "tripple".

For `q` odd, `n ≥ 2`, distinct shifts `h₀, …, h_r` of degree `< n` and `q ≥ 64 (r + 1)² n²`:

`|Σ_{f monic, deg f = n} μ(f + h₀) ⋯ μ(f + h_r)| ≤ 16 (r + 1) n (⌊√q⌋ + 1) q^{n−1} + 10 (r + 1) n² q^{n−1}`

(`chowla_many_point`), so the correlation is `O_{n,r}(q^{n − 1/2})` against `qⁿ` terms and tends to `0` as `q → ∞`
(`chowla_many_point_limit`). Three points: `chowla_three_point`. This is Carmon–Rudnick's Theorem 1.1 (arXiv:1205.1599) at every
`r`, with other constants; `RH.ChowlaAll.chowla_two_point` is `r = 1`.

The argument is the two-point one with more factors, and it uses that folder's lemmas by name. Shift so that `h₀ = 0`
(`monicOf_add`). On the line `f_a + t`, Pellet (`RH.TwinPrime.pellet`) turns the product into the quadratic character of
`P(t) = D₀(t) ∏ᵢ D_{hᵢ}(t)`, `D_h(t) = disc(f_a + h + t)` (`many_sum_eq`). If `D₀` is squarefree of positive degree and coprime
to each `D_{hᵢ}`, a root of `D₀` is a simple root of `P`, so `P` is not a square (`RH.ChowlaAll.not_square_of_separable`, with
`D₁ = ∏ᵢ D_{hᵢ}`), and Stepanov bounds the sum over `t` by `8 deg P (⌊√q⌋ + 1)`, `deg P ≤ 2n(r + 1)` (`inner_bound_many`).
Those conditions hold off the zeros of `PhiMany = lc(D₀) Res(D₀, D₀') ∏ᵢ lc(D_{hᵢ}) Res(D₀, D_{hᵢ})`, and each factor is a
nonzero polynomial in `a` by the two-point folder's generic lemmas (`Dgen_zero_separable`, `resultant_ne_zero_generic`), one
shift at a time: only the pairs `(0, hᵢ)` enter, never `(hᵢ, hⱼ)` (`PhiMany_ne_zero`). Its total degree is at most
`10 (r + 1) n²` (`PhiMany_totalDegree_le`), so Schwartz–Zippel leaves at most `10 (r + 1) n² q^{n−2}` bad lines
(`bad_card_le_many`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaMany

open Polynomial Finset RH.ChowlaAll

variable {F : Type*} [Field F]

/-- The bad-line polynomial for the shifts `0, h₁, …, h_k`: away from its zeros `D₀` keeps its degree and is squarefree, and
each `D_{hᵢ}` keeps its degree and is coprime to `D₀`. -/
def PhiMany (n : ℕ) {k : ℕ} (h : Fin k → F[X]) : MvPolynomial (Fin (n - 1)) F :=
  (Dgen n 0).leadingCoeff * resultant (Dgen n 0) (derivative (Dgen n 0)) *
    ∏ i, ((Dgen n (h i)).leadingCoeff * resultant (Dgen n 0) (Dgen n (h i)))

theorem Dgen_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {h : F[X]} (hh : h ≠ 0)
    (hd : h.natDegree < n) : Dgen (F := F) n h ≠ 0 := by
  have hpos := (Dgen_zero_separable (F := F) hF hn).1
  have hres := resultant_ne_zero_generic hF hn hh hd
  intro h1
  apply hres
  rw [h1, resultant_zero_right, natDegree_zero, pow_zero, mul_one]
  exact zero_pow (by omega)

/-- **The bad-line polynomial is not zero.** -/
theorem PhiMany_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {h : Fin k → F[X]}
    (hh : ∀ i, h i ≠ 0) (hd : ∀ i, (h i).natDegree < n) : PhiMany n h ≠ 0 := by
  obtain ⟨hpos, hsep⟩ := Dgen_zero_separable (F := F) hF hn
  have h0 : Dgen (F := F) n 0 ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hpos; omega
  refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 h0) hsep) ?_
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact mul_ne_zero (leadingCoeff_ne_zero.2 (Dgen_ne_zero hF hn (hh i) (hd i)))
    (resultant_ne_zero_generic hF hn (hh i) (hd i))

theorem PhiMany_totalDegree_le {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {h : Fin k → F[X]} (hd : ∀ i, (h i).natDegree < n) :
    (PhiMany n h).totalDegree ≤ 10 * (k + 1) * n ^ 2 := by
  have h0 : (0 : F[X]).natDegree < n := by simp; omega
  have c0 := Dgen_coeff_totalDegree_le hn h0
  have n0 := Dgen_natDegree_le hn h0
  have c0' := totalDegree_coeff_derivative_le _ _ c0
  have n0' : (derivative (Dgen (F := F) n 0)).natDegree ≤ 2 * n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans n0)
  have hsq : 2 * n ≤ 2 * n ^ 2 := by nlinarith
  have base : ((Dgen (F := F) n 0).leadingCoeff *
      resultant (Dgen n 0) (derivative (Dgen n 0))).totalDegree ≤ 10 * n ^ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have r2 := totalDegree_resultant_le _ _ _ c0 c0'
    have m2 : (resultant (Dgen (F := F) n 0) (derivative (Dgen n 0))).totalDegree ≤ (2 * n + 2 * n) * (2 * n) :=
      r2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add n0 n0'))
    have l0 : (Dgen (F := F) n 0).leadingCoeff.totalDegree ≤ 2 * n := c0 _
    nlinarith
  have each : ∀ i, ((Dgen n (h i)).leadingCoeff *
      resultant (Dgen (F := F) n 0) (Dgen n (h i))).totalDegree ≤ 10 * n ^ 2 := by
    intro i
    have ch := Dgen_coeff_totalDegree_le hn (hd i)
    have nh := Dgen_natDegree_le hn (hd i)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have r1 := totalDegree_resultant_le _ _ _ c0 ch
    have m1 : (resultant (Dgen (F := F) n 0) (Dgen n (h i))).totalDegree ≤ (2 * n + 2 * n) * (2 * n) :=
      r1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add n0 nh))
    have lh : (Dgen n (h i)).leadingCoeff.totalDegree ≤ 2 * n := ch _
    nlinarith
  have hp : (∏ i, ((Dgen n (h i)).leadingCoeff *
      resultant (Dgen (F := F) n 0) (Dgen n (h i)))).totalDegree ≤ k * (10 * n ^ 2) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, ((Dgen n (h i)).leadingCoeff * resultant (Dgen (F := F) n 0) (Dgen n (h i))).totalDegree
        ≤ ∑ _i : Fin k, 10 * n ^ 2 := Finset.sum_le_sum fun i _ => each i
      _ = k * (10 * n ^ 2) := by simp
  unfold PhiMany
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  nlinarith

/-- Adding a polynomial of degree `< n` to a monic polynomial of degree `n` adds its coefficients. -/
theorem monicOf_add {n : ℕ} (c : Fin n → F) {g : F[X]} (hg : g.natDegree < n) :
    monicOf n c + g = monicOf n (c + fun j : Fin n => g.coeff j) := by
  ext m
  rw [coeff_add, coeff_monicOf, coeff_monicOf]
  split_ifs with h1 h2
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m), add_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m), add_zero]

variable [Fintype F] [DecidableEq F]

/-- **Pellet at every point.** `μ(f) ∏ᵢ μ(f + hᵢ) = (−1)^{n(k+1)} χ(disc f ∏ᵢ disc(f + hᵢ))`, summed line by line. -/
theorem many_sum_eq (hF : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {h : Fin k → F[X]}
    (hd : ∀ i, (h i).natDegree < n) :
    ∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c) *
        ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i) =
      (-1) ^ (n * (k + 1)) * ∑ a : Fin (n - 1) → F, ∑ t : F,
        quadraticChar F (discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t)) := by
  rw [sum_monicOf_eq hn (fun f => RH.TwinPrime.polyMoebius f * ∏ i, RH.TwinPrime.polyMoebius (f + h i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨hm, hdeg⟩ := fam_add_C_monic hn a t
  have hi : ∀ i, RH.TwinPrime.polyMoebius (fam n a + C t + h i) =
      (-1) ^ n * quadraticChar F (discr (fam n a + h i + C t)) := by
    intro i
    have hlt : (h i).degree < (fam n a + C t).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hdeg]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast hd i)
    have hm' : (fam n a + C t + h i).Monic := hm.add_of_left hlt
    have hdeg' : (fam n a + C t + h i).natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]
    rw [RH.TwinPrime.pellet hF hm', hdeg', add_right_comm (fam n a) (C t) (h i)]
  show RH.TwinPrime.polyMoebius (fam n a + C t) *
      ∏ i, RH.TwinPrime.polyMoebius (fam n a + C t + h i) = _
  rw [RH.TwinPrime.pellet hF hm, hdeg, Finset.prod_congr rfl fun i _ => hi i, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_mul, map_prod]
  ring

/-- **The sum over one line**, at every number of points. -/
theorem inner_bound_many (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {h : Fin k → F[X]}
    (hd : ∀ i, (h i).natDegree < n) (hbig : 64 * (k + 1) ^ 2 * n ^ 2 ≤ Fintype.card F)
    (a : Fin (n - 1) → F) (ha : MvPolynomial.eval a (PhiMany n h) ≠ 0) :
    |∑ t : F, quadraticChar F (discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t))| ≤
      16 * (k + 1) * n * (Nat.sqrt (Fintype.card F) + 1) := by
  classical
  have hF : ringChar F ≠ 2 := by
    intro h2; have := FiniteField.even_card_of_char_two h2
    rcases hq with ⟨m, hm⟩; omega
  set φ := MvPolynomial.eval (R := F) a with hφ
  set G₀ := Dgen (F := F) n 0 with hG₀
  set D₀ := G₀.map φ with hD₀
  have hn1 : 1 ≤ n := by omega
  have hpos : 1 ≤ G₀.natDegree := (Dgen_zero_separable (F := F) hF hn).1
  simp only [PhiMany, map_mul, map_prod] at ha
  have hlc0 : φ G₀.leadingCoeff ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hr00 : φ (resultant G₀ (derivative G₀)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hprod := right_ne_zero_of_mul ha
  rw [Finset.prod_ne_zero_iff] at hprod
  have hlci : ∀ i, φ (Dgen n (h i)).leadingCoeff ≠ 0 := fun i =>
    left_ne_zero_of_mul (hprod i (mem_univ i))
  have hr0i : ∀ i, φ (resultant G₀ (Dgen n (h i))) ≠ 0 := fun i =>
    right_ne_zero_of_mul (hprod i (mem_univ i))
  have hnd0 : D₀.natDegree = G₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc0
  have hndi : ∀ i, ((Dgen n (h i)).map φ).natDegree = (Dgen n (h i)).natDegree := fun i =>
    natDegree_map_of_leadingCoeff_ne_zero φ (hlci i)
  have hD₀ne : D₀ ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hnd0; omega
  have hDine : ∀ i, (Dgen n (h i)).map φ ≠ 0 := by
    intro i h0
    have : ((Dgen n (h i)).map φ).leadingCoeff = φ (Dgen n (h i)).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero φ (hlci i)
    rw [h0, leadingCoeff_zero] at this
    exact hlci i this.symm
  -- `D₀` is coprime to every `D_{hᵢ}`, hence to their product
  have hcopi : ∀ i, IsCoprime D₀ ((Dgen n (h i)).map φ) := by
    intro i
    apply isCoprime_of_resultant_ne_zero hD₀ne le_rfl
    rw [hnd0, hndi i, hD₀, resultant_map_map]
    exact hr0i i
  set D₁ := ∏ i, (Dgen n (h i)).map φ with hD₁
  have hcop : IsCoprime D₀ D₁ := IsCoprime.prod_right fun i _ => hcopi i
  have hD₁ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hDine i
  -- `D₀` is separable
  have hsep : D₀.Separable := by
    have hder : derivative D₀ = (derivative G₀).map φ := derivative_map G₀ φ
    apply isCoprime_of_resultant_ne_zero hD₀ne (k := (derivative G₀).natDegree)
    · rw [hder]; exact natDegree_map_le
    · rw [hnd0, hder, resultant_map_map]; exact hr00
  -- degrees
  have hdeg0 : D₀.natDegree ≤ 2 * n := by
    rw [hnd0]; exact Dgen_natDegree_le hn1 (by simp; omega)
  have hdeg1 : D₁.natDegree ≤ k * (2 * n) := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, ((Dgen n (h i)).map φ).natDegree ≤ ∑ _i : Fin k, 2 * n :=
          Finset.sum_le_sum fun i _ => by rw [hndi i]; exact Dgen_natDegree_le hn1 (hd i)
      _ = k * (2 * n) := by simp
  -- the polynomial `P` in `t`
  set P := D₀ * D₁ with hP
  have hPeval : ∀ t : F, P.eval t = discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t) := by
    intro t
    rw [hP, eval_mul, hD₁, eval_prod, hD₀, hG₀, Dgen_eval_point hn1 (by simp; omega) a t, add_zero]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Dgen_eval_point hn1 (hd i) a t
  have hPne : P ≠ 0 := mul_ne_zero hD₀ne hD₁ne
  have hPdeg : P.natDegree = D₀.natDegree + D₁.natDegree := natDegree_mul hD₀ne hD₁ne
  have hPle : P.natDegree ≤ 2 * n * (k + 1) := by rw [hPdeg]; nlinarith
  have hP1 : 1 ≤ P.natDegree := by omega
  have hqbig : 2 * n * (k + 1) < Fintype.card F := by
    have h1 : 1 ≤ n * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  -- a point where `P` does not vanish
  obtain ⟨c, hc⟩ : ∃ c : F, P.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id hall
      (lt_of_le_of_lt hPle hqbig))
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
  have hstep := P2MW.S_WeilStepanov_weil_stepanov.solution Q hq (by omega) hQ0 hns (by
    rw [hQdeg]; nlinarith [Nat.mul_le_mul hPle hPle])
  have hcount := P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount_sub_card Q hF
  unfold P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.pointCount at hcount
  rw [hcount, add_sub_cancel_left] at hstep
  have hsum : ∑ t : F, quadraticChar F (discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t)) =
      ∑ x : F, quadraticChar F (Q.eval x) := by
    simp_rw [hQeval, ← hPeval]
    exact (Equiv.sum_comp (Equiv.addRight c) (fun x => quadraticChar F (P.eval x))).symm
  rw [hsum]
  refine hstep.trans ?_
  rw [hQdeg]
  have : (P.natDegree : ℤ) ≤ 2 * n * (k + 1) := by exact_mod_cast hPle
  have hs : (0 : ℤ) ≤ Nat.sqrt (Fintype.card F) + 1 := by positivity
  nlinarith

/-- **The bad coefficients are few.** -/
theorem bad_card_le_many {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {h : Fin k → F[X]} (hd : ∀ i, (h i).natDegree < n)
    (hΦ : PhiMany n h ≠ 0) :
    (Finset.univ.filter (fun a : Fin (n - 1) → F => MvPolynomial.eval a (PhiMany n h) = 0)).card ≤
      10 * (k + 1) * n ^ 2 * Fintype.card F ^ (n - 2) := by
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hΦ (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hSZ
  set N := (Finset.univ.filter (fun a : Fin (n - 1) → F => MvPolynomial.eval a (PhiMany n h) = 0)).card
  set q := Fintype.card F
  have hq : (0 : ℚ≥0) < q := by exact_mod_cast Fintype.card_pos
  have hpow : (q : ℚ≥0) ^ (n - 1) = q * q ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have key : (N : ℚ≥0) ≤ (PhiMany n h).totalDegree * q ^ (n - 2) := by
    rw [div_le_iff₀ (by positivity), hpow] at hSZ
    calc (N : ℚ≥0) ≤ _ := hSZ
      _ = _ := by field_simp
  have hdeg := PhiMany_totalDegree_le (by omega : 1 ≤ n) hd
  have : (N : ℚ≥0) ≤ ((10 * (k + 1) * n ^ 2 * q ^ (n - 2) : ℕ) : ℚ≥0) := by
    refine key.trans ?_
    push_cast
    gcongr
    exact_mod_cast hdeg
  exact_mod_cast this

/-- **Chowla over `𝔽_q[t]` at the shifts `0, h₁, …, h_k`.** -/
theorem chowla_many (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {h : Fin k → F[X]}
    (hh : ∀ i, h i ≠ 0) (hd : ∀ i, (h i).natDegree < n)
    (hbig : 64 * (k + 1) ^ 2 * n ^ 2 ≤ Fintype.card F) :
    |∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c) *
        ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i)| ≤
      16 * (k + 1) * n * (Nat.sqrt (Fintype.card F) + 1) * Fintype.card F ^ (n - 1) +
        10 * (k + 1) * n ^ 2 * Fintype.card F ^ (n - 1) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    exact (Nat.not_even_iff_odd.mpr hq) (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  set q := Fintype.card F with hq_def
  rw [many_sum_eq hF (by omega) hd, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hΦ := PhiMany_ne_zero hF hn hh hd
  set inner : (Fin (n - 1) → F) → ℤ := fun a =>
    ∑ t : F, quadraticChar F (discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t)) with hinner
  set bad := (univ : Finset (Fin (n - 1) → F)).filter (fun a => MvPolynomial.eval a (PhiMany n h) = 0)
  have htriv : ∀ a, |inner a| ≤ q := fun a => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t : F, |quadraticChar F (discr (fam n a + C t) * ∏ i, discr (fam n a + h i + C t))|
        ≤ ∑ _t : F, (1 : ℤ) := sum_le_sum fun t _ => abs_quadraticChar_le _
      _ = q := by simp [hq_def]
  have hgood : ∀ a, MvPolynomial.eval a (PhiMany n h) ≠ 0 →
      |inner a| ≤ 16 * (k + 1) * n * (Nat.sqrt q + 1) := fun a ha => by
    exact_mod_cast inner_bound_many hq hn hd hbig a ha
  have hbad := bad_card_le_many (F := F) hn hd hΦ
  have hcard : (univ : Finset (Fin (n - 1) → F)).card = q ^ (n - 1) := by
    simp [hq_def]
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (n - 1) → F))
    (fun a => MvPolynomial.eval a (PhiMany n h) = 0) (fun a => |inner a|)
  have hb : ∑ a ∈ bad, |inner a| ≤ (10 * (k + 1) * n ^ 2 * q ^ (n - 1) : ℕ) := by
    calc ∑ a ∈ bad, |inner a| ≤ ∑ _a ∈ bad, (q : ℤ) := sum_le_sum fun a _ => htriv a
      _ = (bad.card : ℤ) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((10 * (k + 1) * n ^ 2 * q ^ (n - 2) : ℕ) : ℤ) * q := by gcongr
      _ = (10 * (k + 1) * n ^ 2 * q ^ (n - 1) : ℕ) := by
        have : n - 1 = n - 2 + 1 := by omega
        rw [this, pow_succ]; push_cast; ring
  have hg : ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (PhiMany n h) = 0), |inner a| ≤
      (16 * (k + 1) * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) := by
    calc ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (PhiMany n h) = 0), |inner a|
        ≤ ∑ _a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (PhiMany n h) = 0),
            ((16 * (k + 1) * n * (Nat.sqrt q + 1) : ℕ) : ℤ) :=
          sum_le_sum fun a ha => by
            have := hgood a (mem_filter.1 ha).2
            exact_mod_cast this
      _ = ((univ.filter (fun a => ¬ MvPolynomial.eval a (PhiMany n h) = 0)).card : ℤ) *
            ((16 * (k + 1) * n * (Nat.sqrt q + 1) : ℕ) : ℤ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((q ^ (n - 1) : ℕ) : ℤ) * ((16 * (k + 1) * n * (Nat.sqrt q + 1) : ℕ) : ℤ) := by
          gcongr
          rw [← hcard]; exact_mod_cast card_filter_le _ _
      _ = (16 * (k + 1) * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) := by push_cast; ring
  calc |∑ a : Fin (n - 1) → F, inner a| ≤ ∑ a : Fin (n - 1) → F, |inner a| := abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ bad, |inner a| +
          ∑ a ∈ univ.filter (fun a => ¬ MvPolynomial.eval a (PhiMany n h) = 0), |inner a| :=
        hsplit.symm
    _ ≤ (10 * (k + 1) * n ^ 2 * q ^ (n - 1) : ℕ) + (16 * (k + 1) * n * (Nat.sqrt q + 1) * q ^ (n - 1) : ℕ) :=
        add_le_add hb hg
    _ = _ := by push_cast; ring

/-- **Chowla over `𝔽_q[t]` at `r + 1` distinct shifts.** For `q` odd, `n ≥ 2`, distinct `h₀, …, h_r` of degree `< n` and
`q ≥ 64 (r + 1)² n²`: `|Σ_f μ(f + h₀) ⋯ μ(f + h_r)| ≤ 16 (r + 1) n (⌊√q⌋ + 1) q^{n−1} + 10 (r + 1) n² q^{n−1}`, the sum over
the `qⁿ` monic `f` of degree `n`. -/
theorem chowla_many_point (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {r : ℕ} {h : Fin (r + 1) → F[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n)
    (hbig : 64 * (r + 1) ^ 2 * n ^ 2 ≤ Fintype.card F) :
    |∑ c : Fin n → F, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i)| ≤
      16 * (r + 1) * n * (Nat.sqrt (Fintype.card F) + 1) * Fintype.card F ^ (n - 1) +
        10 * (r + 1) * n ^ 2 * Fintype.card F ^ (n - 1) := by
  have hsh : ∀ (c : Fin n → F) (i : Fin (r + 1)),
      monicOf n c + h i = monicOf n (c + fun j : Fin n => (h 0).coeff j) + (h i - h 0) := by
    intro c i
    rw [← monicOf_add c (hd 0)]; ring
  have hsum : ∑ c : Fin n → F, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i) =
      ∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c) *
        ∏ j : Fin r, RH.TwinPrime.polyMoebius (monicOf n c + (h j.succ - h 0)) := by
    calc ∑ c : Fin n → F, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i)
        = ∑ c : Fin n → F, (fun c' : Fin n → F => ∏ i, RH.TwinPrime.polyMoebius (monicOf n c' + (h i - h 0)))
            (Equiv.addRight (fun j : Fin n => (h 0).coeff j) c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          show _ = ∏ i, RH.TwinPrime.polyMoebius (monicOf n (c + fun j : Fin n => (h 0).coeff j) + (h i - h 0))
          exact Finset.prod_congr rfl fun i _ => by rw [hsh c i]
      _ = ∑ c : Fin n → F, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + (h i - h 0)) :=
          Equiv.sum_comp (Equiv.addRight (fun j : Fin n => (h 0).coeff j))
            (fun c' : Fin n → F => ∏ i, RH.TwinPrime.polyMoebius (monicOf n c' + (h i - h 0)))
      _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fin.prod_univ_succ, sub_self, add_zero]
  rw [hsum]
  exact chowla_many (h := fun j : Fin r => h j.succ - h 0) hq hn
    (fun j => sub_ne_zero.2 (hinj.ne (Fin.succ_ne_zero j)))
    (fun j => (natDegree_sub_le _ _).trans_lt (max_lt (hd _) (hd 0))) hbig

/-- **Three-point Chowla over `𝔽_q[t]`.** For `q` odd, `n ≥ 2`, distinct `h₀, h₁, h₂` of degree `< n` and `q ≥ 576 n²`:
`|Σ_f μ(f + h₀) μ(f + h₁) μ(f + h₂)| ≤ 48 n (⌊√q⌋ + 1) q^{n−1} + 30 n² q^{n−1}`. -/
theorem chowla_three_point (hq : Odd (Fintype.card F)) {n : ℕ} (hn : 2 ≤ n) {h₀ h₁ h₂ : F[X]}
    (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂)
    (hd₀ : h₀.natDegree < n) (hd₁ : h₁.natDegree < n) (hd₂ : h₂.natDegree < n)
    (hbig : 576 * n ^ 2 ≤ Fintype.card F) :
    |∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c + h₀) *
        RH.TwinPrime.polyMoebius (monicOf n c + h₁) * RH.TwinPrime.polyMoebius (monicOf n c + h₂)| ≤
      48 * n * (Nat.sqrt (Fintype.card F) + 1) * Fintype.card F ^ (n - 1) +
        30 * n ^ 2 * Fintype.card F ^ (n - 1) := by
  have hinj : Function.Injective ![h₀, h₁, h₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hd : ∀ i, (![h₀, h₁, h₂] i).natDegree < n := by
    intro i; fin_cases i <;> simp [hd₀, hd₁, hd₂]
  have hmain := chowla_many_point (r := 2) hq hn hinj hd (by linarith)
  have hsum : ∀ c : Fin n → F, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + ![h₀, h₁, h₂] i) =
      RH.TwinPrime.polyMoebius (monicOf n c + h₀) * RH.TwinPrime.polyMoebius (monicOf n c + h₁) *
        RH.TwinPrime.polyMoebius (monicOf n c + h₂) := by
    intro c; rw [Fin.prod_univ_three]; rfl
  rw [Finset.sum_congr rfl fun c _ => hsum c] at hmain
  refine hmain.trans (le_of_eq ?_)
  push_cast; ring

/-- **The correlation at `r + 1` points tends to zero as `q → ∞`**, at every degree `n ≥ 2` and every set of distinct shifts:
for every `ε > 0` there is `Q` such that over every finite field with `q ≥ Q` odd elements,
`|Σ_f μ(f + h₀) ⋯ μ(f + h_r)| ≤ ε qⁿ`. -/
theorem chowla_many_point_limit {n : ℕ} (hn : 2 ≤ n) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], Odd (Fintype.card K) → Q ≤ Fintype.card K →
      ∀ h : Fin (r + 1) → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        |(∑ c : Fin n → K, ∏ i, RH.TwinPrime.polyMoebius (monicOf n c + h i) : ℤ)| ≤
          ε * (Fintype.card K : ℝ) ^ n := by
  set M : ℕ := ⌈42 * ((r : ℝ) + 1) * (n : ℝ) ^ 2 / ε⌉₊ + 1 with hM
  refine ⟨64 * (r + 1) ^ 2 * n ^ 2 + M ^ 2, ?_⟩
  intro K _ _ _ hK hQ h hinj hd
  have hbig : 64 * (r + 1) ^ 2 * n ^ 2 ≤ Fintype.card K := le_trans (Nat.le_add_right _ _) hQ
  have hb := chowla_many_point hK hn hinj hd hbig
  set q := Fintype.card K with hq
  set s := Nat.sqrt q with hs
  have hsM : M ≤ s := Nat.le_sqrt.2 (by nlinarith [hQ])
  have hs1 : 1 ≤ s := le_trans (by omega) hsM
  have hsq : s * s ≤ q := Nat.sqrt_le q
  have hMε : 42 * ((r : ℝ) + 1) * (n : ℝ) ^ 2 / ε ≤ s := by
    have h1 := Nat.le_ceil (42 * ((r : ℝ) + 1) * (n : ℝ) ^ 2 / ε)
    have h2 : ((⌈42 * ((r : ℝ) + 1) * (n : ℝ) ^ 2 / ε⌉₊ : ℕ) : ℝ) ≤ s := by
      exact_mod_cast (by omega : ⌈42 * ((r : ℝ) + 1) * (n : ℝ) ^ 2 / ε⌉₊ ≤ s)
    linarith
  have hbR := (Int.cast_le (R := ℝ)).2 hb
  push_cast at hbR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsqR : (s : ℝ) * s ≤ q := by exact_mod_cast hsq
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have e1 : (n : ℝ) * (s + 1) ≤ 2 * n ^ 2 * s := by
    nlinarith [mul_nonneg (mul_nonneg hn0 hs0) (sub_nonneg.2 hn1),
      mul_nonneg (mul_nonneg hn0 hn0) (sub_nonneg.2 hs1R), mul_nonneg hn0 (sub_nonneg.2 hn1)]
  have e2 : (n : ℝ) ^ 2 ≤ n ^ 2 * s := by
    nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (sub_nonneg.2 hs1R)]
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  have hA : 16 * ((r : ℝ) + 1) * n * (s + 1) + 10 * ((r : ℝ) + 1) * n ^ 2 ≤
      42 * ((r : ℝ) + 1) * n ^ 2 * s := by
    nlinarith [mul_le_mul_of_nonneg_left e1 hr1, mul_le_mul_of_nonneg_left e2 hr1]
  have hB : 42 * ((r : ℝ) + 1) * n ^ 2 * s ≤ ε * q := by
    have h42 : 42 * ((r : ℝ) + 1) * n ^ 2 ≤ ε * s := by
      have := (div_le_iff₀ hε).1 hMε; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h42) hs0, mul_nonneg hε.le (sub_nonneg.2 hsqR)]
  have hqpos : (0 : ℝ) ≤ (q : ℝ) ^ (n - 1) := by positivity
  have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  push_cast
  calc _ ≤ 16 * ((r : ℝ) + 1) * n * (s + 1) * (q : ℝ) ^ (n - 1) +
        10 * ((r : ℝ) + 1) * n ^ 2 * (q : ℝ) ^ (n - 1) := hbR
    _ = (16 * ((r : ℝ) + 1) * n * (s + 1) + 10 * ((r : ℝ) + 1) * n ^ 2) * (q : ℝ) ^ (n - 1) := by ring
    _ ≤ (ε * q) * (q : ℝ) ^ (n - 1) := by gcongr; linarith
    _ = ε * (q : ℝ) ^ n := by rw [hpow]; ring

end RH.ChowlaMany

#print axioms RH.ChowlaMany.PhiMany_ne_zero
#print axioms RH.ChowlaMany.inner_bound_many
#print axioms RH.ChowlaMany.chowla_many
#print axioms RH.ChowlaMany.chowla_many_point
#print axioms RH.ChowlaMany.chowla_three_point
#print axioms RH.ChowlaMany.chowla_many_point_limit
