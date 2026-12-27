import Mathlib

/-!
# The two-log bound: the zero lemma

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §2. Let `gcd(b₁, b₂) = 1`, `R ≤ b₁`, `0 < R' ≤ R`, `0 < S' ≤ S`,
(Z1) `K + L − 1 ≤ R'S'` and (Z2) `2(K − 1)(L − 1) < (R − R' + 1)(S − S' + 1)`. A polynomial `Σ c_{kl} X^k Y^l`, `k < K`,
`l < L`, that vanishes at the `RS` points `(r b₂ + s b₁, 2^r 3^s)`, `r < R`, `s < S`, is zero (`zero_lemma`). So the
`KL × RS` clock matrix `(r b₂ + s b₁)^k 2^{lr} 3^{ls}` has rank `KL`.

The polynomials live in `ℂ[X][Y]` (Mathlib's `Polynomial (Polynomial ℂ)`, inner variable `X`, outer variable `Y`), a unique
factorisation domain.

* `Bivar.degX`: the `X`-degree, `natDegree ∘ Bivariate.swap`, additive on products (`degX_mul`).
* `Bivar.shift a u`: the ring map `P(X, Y) ↦ P(X + a, u Y)` (`coeff_shift`, `evalEval_shift`, `shift_shift`); for `u ≠ 0` an
  automorphism (`shiftEquiv`).
* `Bivar.eq_monomial_of_shift_eq`: the invariance lemma. `F(X + a, u Y) = λ F(X, Y)` with `a ≠ 0` and `n ↦ uⁿ` injective
  forces `F = c Yⁿ`.
* `Bivar.natDegree_resultant_le`: `deg_X Res_Y(A, B) ≤ deg_Y A · deg_X B + deg_Y B · deg_X A`, from the Sylvester matrix.
* `Bivar.card_common_zeros_le`: an irreducible `F` and a `B` with `F ∤ B` have at most `deg_X F · deg_Y B + deg_Y F · deg_X B`
  common zeros with distinct `x`-coordinates. Through Mathlib's `Polynomial.resultant`: `exists_mul_add_mul_eq_C_resultant`,
  `resultant_eq_zero_iff`, `resultant_map_map`, and Gauss's lemma over `ℂ(X)`
  (`IsPrimitive.irreducible_iff_irreducible_map_fraction_map`, `IsPrimitive.dvd_of_fraction_map_dvd_fraction_map`).
* `gridX_inj`: the x-coordinates `r b₂ + s b₁`, `r < b₁`, are distinct. `gridY_ratio_pow_inj`: for `(i, j) ≠ (i', j')`,
  `2^i 3^j / 2^{i'} 3^{j'}` is not a root of unity.
* `card_box_le_of_common_factor` (case 2: the translates have a common factor, against (Z1)),
  `card_grid_le_of_no_common_factor` (case 1: they do not, against (Z2)), and `zero_lemma`.

The hypothesis `0 < b₂` of `zero_lemma` is not used by the proof (for `b₂ = 0` coprimality forces `b₁ = 1`); it is kept
because the parameters of §5 carry it.
-/

set_option autoImplicit false

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace RH.TwoLogs

namespace Bivar

/-- The degree in the inner variable `X` of `p ∈ ℂ[X][Y]`: the `Y`-degree of `p` with the variables swapped. -/
def degX (p : ℂ[X][Y]) : ℕ := (Bivariate.swap p).natDegree

/-- The coefficient of `X^j Y^i` in `swap p` is the coefficient of `X^i Y^j` in `p`. -/
theorem coeff_coeff_swap (p : ℂ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp_all [map_add]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

/-- `deg_X p ≤ d` iff every `Y`-coefficient of `p` has degree at most `d`. -/
theorem degX_le_iff (p : ℂ[X][Y]) (d : ℕ) : degX p ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [degX, natDegree_le_iff_coeff_eq_zero, Polynomial.ext_iff, coeff_coeff_swap, coeff_zero]
  exact ⟨fun h j N hN => h N hN j, fun h N hN j => h j N hN⟩

/-- Every `Y`-coefficient of `p` has degree at most `deg_X p`. -/
theorem natDegree_coeff_le_degX (p : ℂ[X][Y]) (j : ℕ) : (p.coeff j).natDegree ≤ degX p :=
  (degX_le_iff p _).1 le_rfl j

/-- `swap` keeps nonzero polynomials nonzero. -/
theorem swap_ne_zero {p : ℂ[X][Y]} (hp : p ≠ 0) : Bivariate.swap p ≠ 0 := by
  simpa using hp

/-- `deg_X` is additive on products of nonzero polynomials. -/
theorem degX_mul {p q : ℂ[X][Y]} (hp : p ≠ 0) (hq : q ≠ 0) : degX (p * q) = degX p + degX q := by
  simp only [degX, map_mul]
  exact natDegree_mul (swap_ne_zero hp) (swap_ne_zero hq)

/-- `deg_X` is monotone under divisibility into a nonzero polynomial. -/
theorem degX_le_of_dvd {p q : ℂ[X][Y]} (h : p ∣ q) (hq : q ≠ 0) : degX p ≤ degX q := by
  obtain ⟨r, rfl⟩ := h
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  rw [degX_mul hp hr]
  omega

/-- `deg_X` of a finite product of nonzero polynomials is the sum of the `deg_X`. -/
theorem degX_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℂ[X][Y]) (hf : ∀ i ∈ s, f i ≠ 0) :
    degX (∏ i ∈ s, f i) = ∑ i ∈ s, degX (f i) := by
  simp only [degX, map_prod]
  exact natDegree_prod _ _ fun i hi => swap_ne_zero (hf i hi)

/-- A polynomial of degree 0 in both variables is a constant. -/
theorem eq_CC_of_degrees_zero {F : ℂ[X][Y]} (h1 : F.natDegree = 0) (h2 : degX F = 0) :
    F = C (C ((F.coeff 0).coeff 0)) := by
  have h3 : (F.coeff 0).natDegree = 0 := by have := natDegree_coeff_le_degX F 0; omega
  conv_lhs => rw [eq_C_of_natDegree_eq_zero h1, eq_C_of_natDegree_eq_zero h3]

/-- A constant is not irreducible in `ℂ[X][Y]`. -/
theorem not_irreducible_CC (c : ℂ) : ¬ Irreducible (C (C c) : ℂ[X][Y]) := by
  intro hF
  by_cases hc : c = 0
  · exact hF.ne_zero (by rw [hc]; simp)
  · exact hF.not_isUnit (isUnit_C.2 (isUnit_C.2 (IsUnit.mk0 c hc)))

/-- An irreducible `F ∈ ℂ[X][Y]` has positive degree in `X` or in `Y`. -/
theorem one_le_natDegree_add_degX {F : ℂ[X][Y]} (hF : Irreducible F) : 1 ≤ F.natDegree + degX F := by
  by_contra h
  push Not at h
  have h1 : F.natDegree = 0 := by omega
  have h2 : degX F = 0 := by omega
  exact not_irreducible_CC _ (eq_CC_of_degrees_zero h1 h2 ▸ hF)

/-! ## The translations `P(X, Y) ↦ P(X + a, u Y)` -/

/-- The translation `P(X, Y) ↦ P(X + a, u Y)` as a ring endomorphism of `ℂ[X][Y]`. -/
def shift (a u : ℂ) : ℂ[X][Y] →+* ℂ[X][Y] :=
  (compRingHom (C (C u) * X)).comp (mapRingHom (taylorAlgHom a).toRingHom)

/-- `shift a u P = P(X + a, u Y)`, written as Taylor shift of the coefficients then `Y ↦ u Y`. -/
theorem shift_apply (a u : ℂ) (P : ℂ[X][Y]) :
    shift a u P = (P.map (taylorAlgHom a).toRingHom).comp (C (C u) * X) := rfl

/-- The `Yⁿ`-coefficient of `P(X + a, u Y)` is `uⁿ p_n(X + a)`. -/
theorem coeff_shift (a u : ℂ) (P : ℂ[X][Y]) (n : ℕ) :
    (shift a u P).coeff n = taylor a (P.coeff n) * C (u ^ n) := by
  rw [shift_apply, comp_C_mul_X_coeff, coeff_map, map_pow]
  rfl

/-- Translations compose: `T_{a,u} ∘ T_{a',u'} = T_{a + a', u u'}`. -/
theorem shift_shift (a u a' u' : ℂ) (P : ℂ[X][Y]) :
    shift a u (shift a' u' P) = shift (a + a') (u * u') P := by
  ext1 n
  simp only [coeff_shift, taylor_mul, taylor_C, taylor_taylor, mul_pow, map_mul]
  ring

/-- `T_{0,1}` is the identity. -/
theorem shift_zero_one (P : ℂ[X][Y]) : shift 0 1 P = P := by
  ext1 n
  simp [coeff_shift]

/-- `T_{−a,u⁻¹}` undoes `T_{a,u}`. -/
theorem shift_neg_shift (a u : ℂ) (hu : u ≠ 0) (P : ℂ[X][Y]) : shift (-a) u⁻¹ (shift a u P) = P := by
  rw [shift_shift, neg_add_cancel, inv_mul_cancel₀ hu, shift_zero_one]

/-- `T_{a,u}` undoes `T_{−a,u⁻¹}`. -/
theorem shift_shift_neg (a u : ℂ) (hu : u ≠ 0) (P : ℂ[X][Y]) : shift a u (shift (-a) u⁻¹ P) = P := by
  rw [shift_shift, add_neg_cancel, mul_inv_cancel₀ hu, shift_zero_one]

/-- For `u ≠ 0` the translation is a ring automorphism of `ℂ[X][Y]`. -/
def shiftEquiv (a u : ℂ) (hu : u ≠ 0) : ℂ[X][Y] ≃+* ℂ[X][Y] :=
  RingEquiv.ofRingHom (shift a u) (shift (-a) u⁻¹) (RingHom.ext fun P => shift_shift_neg a u hu P)
    (RingHom.ext fun P => shift_neg_shift a u hu P)

/-- `shiftEquiv a u hu` is `shift a u`. -/
theorem shiftEquiv_apply (a u : ℂ) (hu : u ≠ 0) (P : ℂ[X][Y]) : shiftEquiv a u hu P = shift a u P := rfl

/-- `T_{a,u} P` at `(x, y)` is `P` at `(x + a, u y)`. -/
theorem evalEval_shift (a u x y : ℂ) (P : ℂ[X][Y]) :
    (shift a u P).evalEval x y = P.evalEval (x + a) (u * y) := by
  simp only [evalEval, shift_apply, eval_comp, eval_mul, eval_C, eval_X, ← C_mul]
  have h : eval₂ (taylorAlgHom a).toRingHom (C (u * y)) P = (taylorAlgHom a).toRingHom (eval (C (u * y)) P) := by
    conv_lhs => rw [show (C (u * y) : ℂ[X]) = (taylorAlgHom a).toRingHom (C (u * y)) from
      (taylor_C a (u * y)).symm]
    exact eval₂_at_apply _ _
  rw [eval_map, h]
  exact taylor_eval _ _ _

/-- `Y ∣ T_{a,u} P` iff `Y ∣ P`: the `Y⁰`-coefficient only moves by a Taylor shift. -/
theorem X_dvd_shift_iff (a u : ℂ) (P : ℂ[X][Y]) : X ∣ shift a u P ↔ X ∣ P := by
  simp only [X_dvd_iff, coeff_shift, pow_zero, map_one, mul_one, taylor_eq_zero]

/-- `T_{a,u}` does not raise the `Y`-degree. -/
theorem natDegree_shift_le (a u : ℂ) (P : ℂ[X][Y]) : (shift a u P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_shift, coeff_eq_zero_of_natDegree_lt hN, map_zero, zero_mul]

/-- `T_{a,u}` does not raise the `X`-degree. -/
theorem degX_shift_le (a u : ℂ) (P : ℂ[X][Y]) : degX (shift a u P) ≤ degX P := by
  rw [degX_le_iff]
  intro j
  rw [coeff_shift]
  calc (taylor a (P.coeff j) * C (u ^ j)).natDegree ≤ (taylor a (P.coeff j)).natDegree := natDegree_mul_C_le _ _
    _ = (P.coeff j).natDegree := natDegree_taylor _ _
    _ ≤ degX P := natDegree_coeff_le_degX P j

/-! ## The invariance lemma -/

/-- **Invariance lemma.** If `F(X + a, u Y) = λ F(X, Y)` with `a ≠ 0` and `n ↦ uⁿ` injective, then `F` is a monomial
`c Yⁿ`. Each `Y`-coefficient `f_n` satisfies `uⁿ f_n(X + a) = λ f_n(X)`; the leading coefficients give `uⁿ = λ`, so only one
`n` survives, and then `f_n(X + a) = f_n(X)` makes `f_n` constant (it takes one value on `a ℕ`). -/
theorem eq_monomial_of_shift_eq {F : ℂ[X][Y]} (hF : F ≠ 0) {a u lam : ℂ} (ha : a ≠ 0)
    (hu : ∀ m n : ℕ, u ^ m = u ^ n → m = n) (h : shift a u F = C (C lam) * F) :
    ∃ (c : ℂ) (n : ℕ), F = C (C c) * X ^ n := by
  have hcoeff : ∀ n, taylor a (F.coeff n) * C (u ^ n) = C lam * F.coeff n := by
    intro n
    have := congrArg (fun P => P.coeff n) h
    simpa [coeff_shift, coeff_C_mul] using this
  have hpow : ∀ n, F.coeff n ≠ 0 → u ^ n = lam := by
    intro n hn
    have := congrArg (fun p => p.coeff (F.coeff n).natDegree) (hcoeff n)
    simp only [coeff_mul_C, coeff_C_mul, coeff_taylor_natDegree] at this
    have hl : (F.coeff n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hn
    apply mul_left_cancel₀ hl
    rw [this, mul_comm]
    rfl
  have hn₀ : F.coeff F.natDegree ≠ 0 := by simpa using leadingCoeff_ne_zero.2 hF
  have honly : ∀ n, n ≠ F.natDegree → F.coeff n = 0 := by
    intro n hn
    by_contra h'
    exact hn (hu _ _ ((hpow n h').trans (hpow _ hn₀).symm))
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd (hu 1 2 (by simp)) (by norm_num)
  have hFf : F = C (F.coeff F.natDegree) * X ^ F.natDegree := by
    ext1 n
    rw [coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn]
    · exact honly n hn
  set f := F.coeff F.natDegree with hf
  have htay : taylor a f = f := by
    have h1 := hcoeff F.natDegree
    rw [← hf, ← hpow _ hn₀, mul_comm (C (u ^ F.natDegree)) f] at h1
    exact mul_right_cancel₀ (C_ne_zero.2 (pow_ne_zero _ hu0)) h1
  have hev : ∀ x, f.eval (x + a) = f.eval x := fun x => by rw [← taylor_eval, htay]
  have hconst : f = C (f.eval 0) := by
    apply eq_of_infinite_eval_eq
    have hsub : Set.range (fun n : ℕ => (n : ℂ) * a) ⊆ {x | eval x f = eval x (C (f.eval 0))} := by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, eval_C]
      induction n with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hev, ih]
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
    intro m n hmn
    exact_mod_cast mul_right_cancel₀ ha hmn
  refine ⟨f.eval 0, F.natDegree, ?_⟩
  conv_lhs => rw [hFf, hconst]

/-- An irreducible monomial `c Yⁿ` is divisible by `Y`. -/
theorem X_dvd_of_irreducible_monomial {F : ℂ[X][Y]} (hF : Irreducible F) {c : ℂ} {n : ℕ}
    (h : F = C (C c) * X ^ n) : X ∣ F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, mul_one] at h
    exact absurd (h ▸ hF) (not_irreducible_CC c)
  · rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self X hn.ne') _

/-! ## Resultants and common zeros -/

/-- The degree of a determinant over `ℂ[X]` is at most the sum of column bounds on the degrees of its entries. -/
theorem natDegree_det_le_of_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d j) : M.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ i, M (σ i) i).natDegree ≤ (∏ i, M (σ i) i).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sg | sg
        · rw [sg, one_smul]
        · rw [sg, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i, (M (σ i) i).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i, d i := Finset.sum_le_sum fun i _ => h _ _

/-- **Degree of the resultant.** `Res_Y(A, B) ∈ ℂ[X]` has degree at most `deg_Y A · deg_X B + deg_Y B · deg_X A`: in the
Sylvester matrix the `deg_Y A` columns of `B` have entries of `X`-degree at most `deg_X B`, the `deg_Y B` columns of `A`
entries of `X`-degree at most `deg_X A`. -/
theorem natDegree_resultant_le (A B : ℂ[X][Y]) :
    (resultant A B).natDegree ≤ A.natDegree * degX B + B.natDegree * degX A := by
  unfold resultant
  refine (natDegree_det_le_of_col _ (Fin.addCases (fun _ => degX B) (fun _ => degX A)) ?_).trans ?_
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact natDegree_coeff_le_degX _ _
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact natDegree_coeff_le_degX _ _
      · simp
  · simp [Fin.sum_univ_add]

/-- **Common zeros through the resultant.** If `Res_Y(A, B) ≠ 0`, the common zeros of `A` and `B` with distinct
`x`-coordinates number at most `deg Res_Y(A, B)`: `Res = A p + B q` (`exists_mul_add_mul_eq_C_resultant`) vanishes at each
such `x`. -/
theorem card_le_natDegree_resultant {ι : Type*} (A B : ℂ[X][Y]) (hR : resultant A B ≠ 0)
    (hdeg : A.natDegree ≠ 0 ∨ B.natDegree ≠ 0) (s : Finset ι) (x y : ι → ℂ) (hx : Set.InjOn x s)
    (hz : ∀ i ∈ s, A.evalEval (x i) (y i) = 0 ∧ B.evalEval (x i) (y i) = 0) :
    s.card ≤ (resultant A B).natDegree := by
  classical
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl hdeg
  have hroot : ∀ i ∈ s, (resultant A B).eval (x i) = 0 := by
    intro i hi
    have := congrArg (evalEval (x i) (y i)) hpq
    simp only [evalEval_add, evalEval_mul, (hz i hi).1, (hz i hi).2, zero_mul, add_zero, evalEval_C] at this
    exact this.symm
  rw [← Finset.card_image_of_injOn hx]
  apply card_le_degree_of_subset_roots
  intro z hz'
  rw [Finset.mem_val, Finset.mem_image] at hz'
  obtain ⟨i, hi, rfl⟩ := hz'
  exact (mem_roots hR).2 (hroot i hi)

/-- For `F` irreducible not dividing `B`, `Res_Y(F, B) ≠ 0`. If `deg_Y F = 0` the
resultant is `F^{deg_Y B} ≠ 0`. Otherwise `F` is primitive, so by Gauss's lemma it stays irreducible over the fraction field
`ℂ(X)` and does not divide `B` there; an irreducible not dividing `B` is coprime to it, and `resultant_eq_zero_iff`. -/
theorem resultant_ne_zero_of_irreducible {F B : ℂ[X][Y]} (hF : Irreducible F) (hFB : ¬ F ∣ B) :
    resultant F B ≠ 0 := by
  by_cases h0 : F.natDegree = 0
  · have : resultant F B = F.coeff 0 ^ B.natDegree := by
      show resultant F B F.natDegree B.natDegree = _
      rw [h0, resultant_zero_left_deg]
    rw [this]
    apply pow_ne_zero
    intro hc
    apply hF.ne_zero
    rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
  · intro hres
    have hφ : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) := IsFractionRing.injective _ _
    have hmap : resultant (F.map (algebraMap ℂ[X] (FractionRing ℂ[X])))
        (B.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) = 0 := by
      show resultant _ _ (F.map _).natDegree (B.map _).natDegree = 0
      rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map]
      exact (map_eq_zero_iff _ hφ).2 hres
    obtain ⟨-, hnc⟩ := resultant_eq_zero_iff.1 hmap
    have hprim := hF.isPrimitive h0
    have hirr : Irreducible (F.map (algebraMap ℂ[X] (FractionRing ℂ[X]))) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map).1 hF
    have : IsPrincipalIdealRing (FractionRing ℂ[X])[X] :=
      EuclideanDomain.to_principal_ideal_domain (R := (FractionRing ℂ[X])[X])
    exact hFB (hprim.dvd_of_fraction_map_dvd_fraction_map (hirr.dvd_iff_not_isCoprime.2 hnc))

/-- If `F` irreducible and `B` both have `Y`-degree 0 and `F ∤ B`, they have no common zero: `F(x) = 0` makes `F` associate
to `X − x`, which then divides `B`. -/
theorem no_common_zero_of_natDegree_zero {F B : ℂ[X][Y]} (hF : Irreducible F) (hFB : ¬ F ∣ B)
    (hF0 : F.natDegree = 0) (hB0 : B.natDegree = 0) (x y : ℂ) (hFz : F.evalEval x y = 0)
    (hBz : B.evalEval x y = 0) : False := by
  have hFf : F = C (F.coeff 0) := eq_C_of_natDegree_eq_zero hF0
  have hBb : B = C (B.coeff 0) := eq_C_of_natDegree_eq_zero hB0
  rw [hFf, evalEval_C] at hFz
  rw [hBb, evalEval_C] at hBz
  have hlin : (C (X - C x) : ℂ[X][Y]) ∣ F := by
    rw [hFf]
    exact _root_.map_dvd (C : ℂ[X] →+* ℂ[X][Y]) (dvd_iff_isRoot.2 hFz)
  obtain ⟨W, hW⟩ := hlin
  rcases hF.isUnit_or_isUnit hW with hu | hu
  · have h1 := natDegree_eq_zero_of_isUnit (isUnit_C.1 hu)
    rw [natDegree_X_sub_C] at h1
    exact one_ne_zero h1
  · apply hFB
    rw [hW, hu.mul_right_dvd, hBb]
    exact _root_.map_dvd (C : ℂ[X] →+* ℂ[X][Y]) (dvd_iff_isRoot.2 hBz)

/-- **Common zeros of an irreducible and a non-multiple.** For `F` irreducible with `F ∤ B`, the common zeros of `F` and `B`
with distinct `x`-coordinates number at most `deg_X F · deg_Y B + deg_Y F · deg_X B`. -/
theorem card_common_zeros_le {ι : Type*} {F B : ℂ[X][Y]} (hF : Irreducible F) (hFB : ¬ F ∣ B) (s : Finset ι)
    (x y : ι → ℂ) (hx : Set.InjOn x s) (hz : ∀ i ∈ s, F.evalEval (x i) (y i) = 0 ∧ B.evalEval (x i) (y i) = 0) :
    s.card ≤ degX F * B.natDegree + F.natDegree * degX B := by
  by_cases hdeg : F.natDegree ≠ 0 ∨ B.natDegree ≠ 0
  · calc s.card ≤ (resultant F B).natDegree :=
          card_le_natDegree_resultant F B (resultant_ne_zero_of_irreducible hF hFB) hdeg s x y hx hz
      _ ≤ F.natDegree * degX B + B.natDegree * degX F := natDegree_resultant_le F B
      _ = _ := by ring
  · push Not at hdeg
    have : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact no_common_zero_of_natDegree_zero hF hFB hdeg.1 hdeg.2 _ _ (hz i hi).1 (hz i hi).2
    simp [this]

end Bivar

open Bivar

/-! ## The clock polynomial and the grid -/

/-- The clock polynomial `Σ c_{kl} X^k Y^l` at the point `(r b₂ + s b₁, 2^r 3^s)`. -/
def clockEval (b₁ b₂ K L : ℕ) (c : Fin K → Fin L → ℂ) (r s : ℕ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L, c k l * (((r * b₂ + s * b₁ : ℕ) : ℂ) ^ (k : ℕ)) * (((2 ^ r * 3 ^ s : ℕ) : ℂ) ^ (l : ℕ))

/-- The clock polynomial `P_c = Σ c_{kl} X^k Y^l ∈ ℂ[X][Y]`. -/
def clockPoly (K L : ℕ) (c : Fin K → Fin L → ℂ) : ℂ[X][Y] :=
  ∑ k : Fin K, ∑ l : Fin L, C (C (c k l) * X ^ (k : ℕ)) * X ^ (l : ℕ)

/-- The `x`-coordinate `r b₂ + s b₁` of the grid point `(r, s)`. -/
def gridX (b₁ b₂ r s : ℕ) : ℂ := ((r * b₂ + s * b₁ : ℕ) : ℂ)

/-- The `y`-coordinate `2^r 3^s` of the grid point `(r, s)`. -/
def gridY (r s : ℕ) : ℂ := ((2 ^ r * 3 ^ s : ℕ) : ℂ)

/-- `clockPoly K L c` at `(x, y)` is `Σ c_{kl} x^k y^l`. -/
theorem evalEval_clockPoly (K L : ℕ) (c : Fin K → Fin L → ℂ) (x y : ℂ) :
    (clockPoly K L c).evalEval x y = ∑ k : Fin K, ∑ l : Fin L, c k l * x ^ (k : ℕ) * y ^ (l : ℕ) := by
  simp [clockPoly, evalEval_finsetSum, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]

/-- `clockEval` is `clockPoly` at the grid point `(r b₂ + s b₁, 2^r 3^s)`. -/
theorem clockEval_eq (b₁ b₂ K L : ℕ) (c : Fin K → Fin L → ℂ) (r s : ℕ) :
    clockEval b₁ b₂ K L c r s = (clockPoly K L c).evalEval (gridX b₁ b₂ r s) (gridY r s) := by
  rw [evalEval_clockPoly]
  rfl

/-- The coefficient of `X^k Y^l` in `clockPoly K L c` is `c k l`. -/
theorem coeff_coeff_clockPoly (K L : ℕ) (c : Fin K → Fin L → ℂ) (k : Fin K) (l : Fin L) :
    ((clockPoly K L c).coeff l).coeff k = c k l := by
  simp only [clockPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro l' _ hl'
    rw [if_neg (fun h => hl' (Fin.ext h.symm)), coeff_zero]
  · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun l' _ => ?_
    split_ifs
    · rw [coeff_C_mul_X_pow, if_neg (fun h => hk' (Fin.ext h.symm))]
    · rfl
  · simp

/-- `clockPoly K L c = 0` only for `c = 0`. -/
theorem eq_zero_of_clockPoly_eq_zero {K L : ℕ} {c : Fin K → Fin L → ℂ} (h : clockPoly K L c = 0) : c = 0 := by
  funext k l
  rw [← coeff_coeff_clockPoly K L c k l, h]
  simp

/-- `deg_Y clockPoly ≤ L − 1`. -/
theorem natDegree_clockPoly_le (K L : ℕ) (c : Fin K → Fin L → ℂ) : (clockPoly K L c).natDegree ≤ L - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- `deg_X clockPoly ≤ K − 1`. -/
theorem degX_clockPoly_le (K L : ℕ) (c : Fin K → Fin L → ℂ) : degX (clockPoly K L c) ≤ K - 1 := by
  rw [degX_le_iff]
  intro j
  simp only [clockPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  split_ifs
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

/-- `2^r 3^s ≠ 0`. -/
theorem gridY_ne_zero (r s : ℕ) : gridY r s ≠ 0 := by
  simp [gridY]

/-- The x-coordinates add along the grid. -/
theorem gridX_add (b₁ b₂ r s i j : ℕ) : gridX b₁ b₂ r s + gridX b₁ b₂ i j = gridX b₁ b₂ (r + i) (s + j) := by
  simp only [gridX]
  push_cast
  ring

/-- The y-coordinates multiply along the grid. -/
theorem gridY_mul (r s i j : ℕ) : gridY i j * gridY r s = gridY (r + i) (s + j) := by
  simp only [gridY]
  push_cast
  ring

/-- **The x-coordinates are distinct**: `r b₂ + s b₁ = r' b₂ + s' b₁` with `r, r' < b₁` and `gcd(b₁, b₂) = 1` forces
`(r, s) = (r', s')`. -/
theorem gridX_inj {b₁ b₂ : ℕ} (hcop : Nat.Coprime b₁ b₂) {r s r' s' : ℕ} (hr : r < b₁) (hr' : r' < b₁)
    (h : gridX b₁ b₂ r s = gridX b₁ b₂ r' s') : r = r' ∧ s = s' := by
  have h' : r * b₂ + s * b₁ = r' * b₂ + s' * b₁ := by
    simp only [gridX] at h
    exact_mod_cast h
  have hmod : r * b₂ ≡ r' * b₂ [MOD b₁] := by
    have := congrArg (· % b₁) h'
    simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
  have hrr : r = r' := (Nat.ModEq.cancel_right_of_coprime hcop hmod).eq_of_lt_of_lt hr hr'
  subst hrr
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < b₁) (by omega)⟩

/-- `2^a 3^b = 2^c 3^d` forces `a = c` and `b = d`. -/
theorem two_three_pow_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have h2 := congrArg (fun n => n.factorization 2) h
  have h3 := congrArg (fun n => n.factorization 3) h
  simp only [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization_self, Nat.prime_three.factorization_self] at h2 h3
  have e23 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have e32 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp only [e23, e32, mul_zero, mul_one, add_zero, zero_add] at h2 h3
  exact ⟨h2, h3⟩

/-- For distinct grid points `g ≠ g'`, the ratio `u = 2^i 3^j / 2^{i'} 3^{j'}` is not a root of unity: `m ↦ u^m` is
injective. -/
theorem gridY_ratio_pow_inj {g g' : ℕ × ℕ} (hne : g ≠ g') (m n : ℕ)
    (h : (gridY g.1 g.2 * (gridY g'.1 g'.2)⁻¹) ^ m = (gridY g.1 g.2 * (gridY g'.1 g'.2)⁻¹) ^ n) : m = n := by
  have h0 := gridY_ne_zero g'.1 g'.2
  rw [mul_pow, mul_pow, inv_pow, inv_pow] at h
  have h1 : gridY g.1 g.2 ^ m * gridY g'.1 g'.2 ^ n = gridY g.1 g.2 ^ n * gridY g'.1 g'.2 ^ m := by
    field_simp at h
    linear_combination h
  have h2 : (2 ^ g.1 * 3 ^ g.2) ^ m * (2 ^ g'.1 * 3 ^ g'.2) ^ n =
      (2 ^ g.1 * 3 ^ g.2) ^ n * (2 ^ g'.1 * 3 ^ g'.2) ^ m := by
    simp only [gridY] at h1
    exact_mod_cast h1
  have h3 : 2 ^ (g.1 * m + g'.1 * n) * 3 ^ (g.2 * m + g'.2 * n) =
      2 ^ (g.1 * n + g'.1 * m) * 3 ^ (g.2 * n + g'.2 * m) := by
    simp only [pow_add, pow_mul, mul_pow] at h2 ⊢
    linear_combination h2
  obtain ⟨e1, e2⟩ := two_three_pow_inj h3
  by_contra hmn
  apply hne
  have e1' : ((g.1 * m + g'.1 * n : ℕ) : ℤ) = ((g.1 * n + g'.1 * m : ℕ) : ℤ) := by rw [e1]
  have e2' : ((g.2 * m + g'.2 * n : ℕ) : ℤ) = ((g.2 * n + g'.2 * m : ℕ) : ℤ) := by rw [e2]
  push_cast at e1' e2'
  have k1 : ((g.1 : ℤ) - g'.1) * ((m : ℤ) - n) = 0 := by linear_combination e1'
  have k2 : ((g.2 : ℤ) - g'.2) * ((m : ℤ) - n) = 0 := by linear_combination e2'
  have hmn' : (m : ℤ) - n ≠ 0 := by omega
  have q1 := (mul_eq_zero.1 k1).resolve_right hmn'
  have q2 := (mul_eq_zero.1 k2).resolve_right hmn'
  exact Prod.ext (by omega) (by omega)

/-! ## The two cases of the zero lemma -/

/-- The translation `T_g`, `g = (i, j)`: `P(X, Y) ↦ P(X + i b₂ + j b₁, 2^i 3^j Y)`. -/
abbrev gridShift (b₁ b₂ : ℕ) (g : ℕ × ℕ) : ℂ[X][Y] →+* ℂ[X][Y] := shift (gridX b₁ b₂ g.1 g.2) (gridY g.1 g.2)

/-- **Case 2 of the zero lemma: a common factor.** If an irreducible `F` divides every translate `T_g Q`, `g` in the box
`[0, R') × [0, S')`, and `Y ∤ Q`, then the `R' S'` polynomials `T_g⁻¹ F` are irreducible divisors of `Q`, pairwise
non-associate (an association would make `F` invariant under `T_{g − g'}` up to a constant, so `F` a monomial `c Yⁿ` by
`eq_monomial_of_shift_eq`, so `Y ∣ F ∣ T_g Q`, so `Y ∣ Q`); their product divides `Q`, and each has `deg_X + deg_Y ≥ 1`. -/
theorem card_box_le_of_common_factor {b₁ b₂ R' S' : ℕ} (hcop : Nat.Coprime b₁ b₂) (hRb : R' ≤ b₁) {Q : ℂ[X][Y]}
    (hQ0 : Q ≠ 0) (hXQ : ¬ X ∣ Q) {F : ℂ[X][Y]} (hF : Irreducible F)
    (hdvd : ∀ g ∈ Finset.range R' ×ˢ Finset.range S', F ∣ gridShift b₁ b₂ g Q) :
    R' * S' ≤ Q.natDegree + degX Q := by
  classical
  set box := Finset.range R' ×ˢ Finset.range S' with hbox
  set a : ℕ × ℕ → ℂ := fun g => gridX b₁ b₂ g.1 g.2 with ha_def
  set u : ℕ × ℕ → ℂ := fun g => gridY g.1 g.2 with hu_def
  have hu0 : ∀ g, u g ≠ 0 := fun g => gridY_ne_zero _ _
  set G : ℕ × ℕ → ℂ[X][Y] := fun g => shift (-a g) (u g)⁻¹ F with hG_def
  have hGdvd : ∀ g ∈ box, G g ∣ Q := by
    intro g hg
    have := _root_.map_dvd (shift (-a g) (u g)⁻¹) (hdvd g hg)
    rwa [gridShift, shift_neg_shift _ _ (hu0 g)] at this
  have hGirr : ∀ g, Irreducible (G g) := fun g =>
    (MulEquiv.irreducible_iff (shiftEquiv (-a g) (u g)⁻¹ (inv_ne_zero (hu0 g)))).2 hF
  have hmem : ∀ x ∈ box, x.1 < b₁ := fun x hx => by
    rw [hbox, Finset.mem_product, Finset.mem_range] at hx
    omega
  have hGnd : ∀ g ∈ box, ∀ g' ∈ box, g ≠ g' → ¬ G g ∣ G g' := by
    intro g hg g' hg' hne hd
    have hass := ((hGirr g).associated_of_dvd (hGirr g') hd).map (shift (a g) (u g))
    have e1 : shift (a g) (u g) (G g) = F := shift_shift_neg _ _ (hu0 g) F
    have e2 : shift (a g) (u g) (G g') = shift (a g - a g') (u g * (u g')⁻¹) F := by
      simp only [hG_def, shift_shift, sub_eq_add_neg]
    rw [e1, e2] at hass
    obtain ⟨v, hv⟩ := hass
    obtain ⟨w, hw, hwv⟩ := Polynomial.isUnit_iff.1 v.isUnit
    obtain ⟨lam, -, hlam⟩ := Polynomial.isUnit_iff.1 hw
    have heq : shift (a g - a g') (u g * (u g')⁻¹) F = C (C lam) * F := by
      rw [← hv, ← hwv, ← hlam, mul_comm]
    have ha : a g - a g' ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      obtain ⟨h1, h2⟩ := gridX_inj hcop (hmem g hg) (hmem g' hg') h
      exact hne (Prod.ext h1 h2)
    obtain ⟨c, n, hcn⟩ := eq_monomial_of_shift_eq hF.ne_zero ha (gridY_ratio_pow_inj hne) heq
    have hXs : X ∣ gridShift b₁ b₂ g Q := (X_dvd_of_irreducible_monomial hF hcn).trans (hdvd g hg)
    exact hXQ ((X_dvd_shift_iff _ _ _).1 hXs)
  have hprod : (∏ g ∈ box, G g) ∣ Q :=
    Finset.prod_dvd_of_isRelPrime
      (fun g hg g' hg' hne => ((hGirr g).isRelPrime_iff_not_dvd).2 (hGnd g hg g' hg' hne)) hGdvd
  have hG0 : ∀ g ∈ box, G g ≠ 0 := fun g _ => (hGirr g).ne_zero
  have h1 := add_le_add (natDegree_le_of_dvd hprod hQ0) (degX_le_of_dvd hprod hQ0)
  rw [natDegree_prod _ _ hG0, degX_finsetProd _ _ hG0, ← Finset.sum_add_distrib] at h1
  have h2 : box.card ≤ ∑ g ∈ box, ((G g).natDegree + degX (G g)) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun g _ => one_le_natDegree_add_degX (hGirr g)
  rw [hbox, Finset.card_product, Finset.card_range, Finset.card_range] at h2
  exact h2.trans h1

/-- **Case 1 of the zero lemma: no common factor.** If no irreducible divides all the translates `T_g Q`, `g` in the box,
then every irreducible factor `F` of `Q` misses some `T_{g_F} Q`. Every point of the smaller grid
`[0, R − R' + 1) × [0, S − S' + 1)` is a zero of every `T_g Q`, so of some `F` and of `T_{g_F} Q`; the x-coordinates are
distinct (`gridX_inj`), so `card_common_zeros_le` bounds the zeros of each `F` by `deg_X F (L − 1) + deg_Y F (K − 1)`, and
the distinct factors have `Σ deg_X F ≤ K − 1`, `Σ deg_Y F ≤ L − 1`. -/
theorem card_grid_le_of_no_common_factor {b₁ b₂ K L R S R' S' : ℕ} (hcop : Nat.Coprime b₁ b₂) (hRb : R ≤ b₁)
    (hR' : 0 < R') (hS' : 0 < S') (hR'R : R' ≤ R) (hS'S : S' ≤ S) {Q : ℂ[X][Y]} (hQ0 : Q ≠ 0)
    (hdY : Q.natDegree ≤ L - 1) (hdX : degX Q ≤ K - 1)
    (hvan : ∀ r < R, ∀ s < S, Q.evalEval (gridX b₁ b₂ r s) (gridY r s) = 0)
    (hnc : ∀ F : ℂ[X][Y], Irreducible F → ∃ g ∈ Finset.range R' ×ˢ Finset.range S', ¬ F ∣ gridShift b₁ b₂ g Q) :
    (R - R' + 1) * (S - S' + 1) ≤ 2 * (K - 1) * (L - 1) := by
  classical
  set T := (UniqueFactorizationMonoid.factors Q).toFinset with hT
  have hTirr : ∀ F ∈ T, Irreducible F := fun F hF =>
    UniqueFactorizationMonoid.irreducible_of_factor F (Multiset.mem_toFinset.1 hF)
  have hsel : ∀ F ∈ T, ∃ g ∈ Finset.range R' ×ˢ Finset.range S', ¬ F ∣ gridShift b₁ b₂ g Q :=
    fun F hF => hnc F (hTirr F hF)
  choose! gsel hgmem hgnd using hsel
  set Sg := Finset.range (R - R' + 1) ×ˢ Finset.range (S - S' + 1) with hSg
  have hmemSg : ∀ p ∈ Sg, p.1 < R - R' + 1 ∧ p.2 < S - S' + 1 := fun p hp => by
    rw [hSg, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact hp
  have hQSg : ∀ p ∈ Sg, Q.evalEval (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := hmemSg p hp
    exact hvan _ (by omega) _ (by omega)
  have hshiftSg : ∀ p ∈ Sg, ∀ g ∈ Finset.range R' ×ˢ Finset.range S',
      (gridShift b₁ b₂ g Q).evalEval (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) = 0 := by
    intro p hp g hg
    obtain ⟨h1, h2⟩ := hmemSg p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hg
    rw [gridShift, evalEval_shift, gridX_add, gridY_mul]
    exact hvan _ (by omega) _ (by omega)
  set Z : ℂ[X][Y] → Finset (ℕ × ℕ) :=
    fun F => Sg.filter fun p => F.evalEval (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) = 0 with hZ_def
  have hcover : Sg ⊆ T.biUnion Z := by
    intro p hp
    have hd : Q ∣ (UniqueFactorizationMonoid.factors Q).prod :=
      (UniqueFactorizationMonoid.factors_prod hQ0).symm.dvd
    have h0 := evalEval_dvd (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) hd
    rw [hQSg p hp, zero_dvd_iff, evalEval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨F, hF, hF0⟩ := h0
    exact Finset.mem_biUnion.2 ⟨F, Multiset.mem_toFinset.2 hF, Finset.mem_filter.2 ⟨hp, hF0⟩⟩
  have hZ : ∀ F ∈ T, (Z F).card ≤ degX F * (L - 1) + F.natDegree * (K - 1) := by
    intro F hF
    have hinj : Set.InjOn (fun p : ℕ × ℕ => gridX b₁ b₂ p.1 p.2) (Z F) := by
      intro p hp p' hp' h
      have hp1 := (hmemSg p (Finset.mem_filter.1 hp).1).1
      have hp1' := (hmemSg p' (Finset.mem_filter.1 hp').1).1
      obtain ⟨e1, e2⟩ := gridX_inj hcop (by omega) (by omega) h
      exact Prod.ext e1 e2
    have hz : ∀ p ∈ Z F, F.evalEval (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) = 0 ∧
        (gridShift b₁ b₂ (gsel F) Q).evalEval (gridX b₁ b₂ p.1 p.2) (gridY p.1 p.2) = 0 := by
      intro p hp
      obtain ⟨hpS, hpF⟩ := Finset.mem_filter.1 hp
      exact ⟨hpF, hshiftSg p hpS _ (hgmem F hF)⟩
    refine (card_common_zeros_le (hTirr F hF) (hgnd F hF) (Z F) _ _ hinj hz).trans ?_
    exact add_le_add (Nat.mul_le_mul_left _ ((natDegree_shift_le _ _ _).trans hdY))
      (Nat.mul_le_mul_left _ ((degX_shift_le _ _ _).trans hdX))
  have hTdvd : (∏ F ∈ T, F) ∣ Q := by
    have e : (∏ F ∈ T, F) = (UniqueFactorizationMonoid.factors Q).dedup.prod := by
      rw [Finset.prod_eq_multiset_prod, hT, Multiset.toFinset_val, Multiset.map_id']
    rw [e]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
      (UniqueFactorizationMonoid.factors_prod hQ0).dvd
  have hT0 : ∀ F ∈ T, F ≠ 0 := fun F hF => (hTirr F hF).ne_zero
  have hsumX : ∑ F ∈ T, degX F ≤ K - 1 := by
    rw [← degX_finsetProd _ _ hT0]
    exact (degX_le_of_dvd hTdvd hQ0).trans hdX
  have hsumY : ∑ F ∈ T, F.natDegree ≤ L - 1 := by
    rw [← natDegree_prod _ _ hT0]
    exact (natDegree_le_of_dvd hTdvd hQ0).trans hdY
  calc (R - R' + 1) * (S - S' + 1) = Sg.card := by
        rw [hSg, Finset.card_product, Finset.card_range, Finset.card_range]
    _ ≤ ∑ F ∈ T, (Z F).card := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ F ∈ T, (degX F * (L - 1) + F.natDegree * (K - 1)) := Finset.sum_le_sum hZ
    _ = (∑ F ∈ T, degX F) * (L - 1) + (∑ F ∈ T, F.natDegree) * (K - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ (K - 1) * (L - 1) + (L - 1) * (K - 1) :=
        add_le_add (Nat.mul_le_mul_right _ hsumX) (Nat.mul_le_mul_right _ hsumY)
    _ = 2 * (K - 1) * (L - 1) := by ring

/-! ## The zero lemma -/

set_option linter.unusedVariables false in
/-- **Zero lemma** (blueprint `dag/plans/2026-12-27_two_logs_blueprint.md` §2). Let `gcd(b₁, b₂) = 1`, `R ≤ b₁`,
`0 < R' ≤ R`, `0 < S' ≤ S`, (Z1) `K + L − 1 ≤ R'S'`, (Z2) `2(K − 1)(L − 1) < (R − R' + 1)(S − S' + 1)`. If the clock
polynomial `Σ c_{kl} X^k Y^l` vanishes at every point `(r b₂ + s b₁, 2^r 3^s)`, `r < R`, `s < S`, then `c = 0`.

Proof: `P = clockPoly K L c` has `deg_X P ≤ K − 1`, `deg_Y P ≤ L − 1`; write `P = Yᵐ Q` with `Y ∤ Q`. If an irreducible
divides every translate `T_g Q` of the box, `card_box_le_of_common_factor` gives `R'S' ≤ K + L − 2`, against (Z1); otherwise
`card_grid_le_of_no_common_factor` gives `(R − R' + 1)(S − S' + 1) ≤ 2(K − 1)(L − 1)`, against (Z2). -/
theorem zero_lemma {b₁ b₂ K L R S R' S' : ℕ} (hb₂ : 0 < b₂) (hcop : Nat.Coprime b₁ b₂) (hRb : R ≤ b₁)
    (hR' : 0 < R') (hS' : 0 < S') (hR'R : R' ≤ R) (hS'S : S' ≤ S)
    (hZ1 : K + L - 1 ≤ R' * S') (hZ2 : 2 * (K - 1) * (L - 1) < (R - R' + 1) * (S - S' + 1))
    (c : Fin K → Fin L → ℂ) (hvan : ∀ r < R, ∀ s < S, clockEval b₁ b₂ K L c r s = 0) : c = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · funext k
    exact k.elim0
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · funext k l
    exact l.elim0
  by_contra hc
  have hP : clockPoly K L c ≠ 0 := fun h => hc (eq_zero_of_clockPoly_eq_zero h)
  obtain ⟨Q, hPQ, hXQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (clockPoly K L c) hP 0
  rw [C_0, sub_zero] at hPQ hXQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hPQ
    exact hP hPQ
  have hQdvd : Q ∣ clockPoly K L c := Dvd.intro_left _ hPQ.symm
  have hdY : Q.natDegree ≤ L - 1 := (natDegree_le_of_dvd hQdvd hP).trans (natDegree_clockPoly_le K L c)
  have hdX : degX Q ≤ K - 1 := (degX_le_of_dvd hQdvd hP).trans (degX_clockPoly_le K L c)
  have hQvan : ∀ r < R, ∀ s < S, Q.evalEval (gridX b₁ b₂ r s) (gridY r s) = 0 := by
    intro r hr s hs
    have h := hvan r hr s hs
    rw [clockEval_eq, hPQ, evalEval_mul, evalEval_pow, evalEval_X] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (gridY_ne_zero r s))
  by_cases hcf : ∃ F : ℂ[X][Y], Irreducible F ∧
      ∀ g ∈ Finset.range R' ×ˢ Finset.range S', F ∣ gridShift b₁ b₂ g Q
  · obtain ⟨F, hF, hdvd⟩ := hcf
    have h := (card_box_le_of_common_factor hcop (hR'R.trans hRb) hQ0 hXQ hF hdvd).trans
      (add_le_add hdY hdX)
    generalize R' * S' = t at h hZ1
    omega
  · push Not at hcf
    exact absurd hZ2 (not_lt.2 (card_grid_le_of_no_common_factor hcop hRb hR' hS' hR'R hS'S hQ0 hdY hdX hQvan hcf))

end RH.TwoLogs
