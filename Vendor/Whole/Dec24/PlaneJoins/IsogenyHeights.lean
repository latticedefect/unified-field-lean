import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.IsogenyBoost
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_variableChange_eq_veluQuotient2_veluQuotient2_comp_eq_two_smul_of_two_ne_zero
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_Point_vcInvFun_add
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_veluPointHom_oddOrderSummingSet

/-!
# Heights under isogenies: the certificate from the resultant, every isogeny by coprime forms, the dual of the
2-isogeny

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; "yeah I wouldn't
just focus on 167 and brandt".

Continues `IsogenyBoost`.

* `binForm`, `binForm_hom`, `eval_binForm_mul`, `eval_binForm_reflect`: the homogenisation `Σ fᵢ XⁱZ^{M−i}` of a
  polynomial of degree `≤ M`; it is multiplicative on evaluations and turns `reflect` into the swap `X ↔ Z`.
* **`exists_cert_of_resultant`**: for `f, g ∈ K[X]` of degree `≤ N` with `resultant f g N N ≠ 0` and
  `resultant (reflect N f) (reflect N g) N N ≠ 0` (no common zero of the forms on `ℙ¹`, at both charts), Mathlib's
  `exists_mul_add_mul_eq_C_resultant` gives forms of degree `N − 1` with `Σ qⱼ Fⱼ = Xᵏ^{2N−1}` for `k = X, Z`: the
  certificate of `abs_logHeight_eval_sub_le`.
* **`abs_logHeight_binForms_sub_le`**: then `|h(F(x) : G(x)) − N h(x)| ≤ C`, with no certificate hypothesis.
* **`canon_of_binForms`**: an additive `φ : E_{A,B}(ℚ) → E_{A',B'}(ℚ)` whose `x`-map is `(F : G)` for such a pair of
  degree `d` has `canon ∘ φ = d · canon` and `⟨φP, φQ⟩ = d⟨P, Q⟩`; with `IsDualPair φ ψ d` also the adjunction and
  `canon ∘ ψ = d · canon` (`canon_isog_of_bound`).
* `veluPointMap2_forms`, `vcHom`, `vcHom_forms`: Vélu's 2-isogeny of any curve and a change of variables, as maps by
  forms of degree `2` and `1`.
* **`velu2_dual`**: the dual of `velu2Hom`: `ψ : E_{A',B'}(ℚ) →+ E_{A,B}(ℚ)` (Vélu again, then the change of
  variables of `exists_variableChange_eq_veluQuotient2_veluQuotient2_comp_eq_two_smul_of_two_ne_zero`) with
  `ψ ∘ φ = [2]`, `|h(ψQ) − 2h(Q)| ≤ C`, `canon ∘ ψ = 2 · canon`, the adjunction `⟨φP, Q⟩ = ⟨P, ψQ⟩`, and
  `φ(ψQ) − 2Q` of canonical height `0` (a torsion point) in the kernel of `ψ`.
* `odd_velu_point_hom`: for a rational point of odd prime order `p` on any `E_{A,B}`, FLT's additive Vélu map
  `exists_veluPointHom_oddOrderSummingSet` with kernel `⟨Q⟩`; `canon_odd_velu`: with its quotient a curve of the family
  and its `x`-map a pair of forms of degree `p` with nonzero resultants, `canon ∘ φ = p · canon`.
* **`isogeny_boost_rung`**: the plane and the form side by side: the Kneser step at `p` is the boost of rapidity
  `log p = ½ log p²` on the plane and multiplication by `p` scales `canon` by `p²`; the 2-isogeny scales the
  Mordell–Weil form by `d = 2` with `ψ ∘ φ = [2]`, a boost of rapidity `½ log 2 = log √2`.
* **`endDatum_norm_form_degree`**: for an isogeny endomorphism `α` with its own trace `t` and degree `n`
  (`endDatum_degree_adjoint`) and a datum `D'` with `pointEnd D' = a + bα`, every non-negative quadratic height
  compatible with both, positive somewhere, forces `deg D' = a² + tab + nb²` (`endo_norm_form`).

Why it is here: it closes the two open statements of `IsogenyBoost`: the height bound for every map of `ℙ¹` given by
coprime forms, and the dual of the 2-isogeny.

Not here: `φ ∘ ψ = [2]` on the nose for `velu2_dual` (proved: up to a torsion point of `ker ψ`), so no `IsDualPair`;
the identification `resultant (reflect N f) (reflect N g) N N ≠ 0 ↔ resultant f g N N ≠ 0` (both are hypotheses); the
forms of the odd-degree Vélu `x`-map (a hypothesis of `canon_odd_velu`); the existential `t, n` of
`exists_sq_lt_four_mul_and_forall_exists_finrankAlong_eq` (not identified with `α`'s).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

/-! ## Binary forms from polynomials -/

section BinForm

open MvPolynomial Finset

variable {K : Type*} [Field K]

/-- The homogenisation of `f` at degree `M`: `Σ_{i ≤ M} fᵢ X^i Z^{M−i}`. -/
noncomputable def binForm (M : ℕ) (f : Polynomial K) : MvPolynomial (Fin 2) K :=
  ∑ i ∈ range (M + 1), C (f.coeff i) * X 0 ^ i * X 1 ^ (M - i)

theorem binForm_hom (M : ℕ) (f : Polynomial K) : (binForm M f).IsHomogeneous M := by
  unfold binForm
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := ((isHomogeneous_C_mul_X_pow (f.coeff i) (0 : Fin 2) i).mul (isHomogeneous_X_pow (1 : Fin 2) (M - i)))
  rwa [Nat.add_sub_cancel' hi'] at h

theorem eval_binForm (M : ℕ) (f : Polynomial K) (x : Fin 2 → K) :
    eval x (binForm M f) = ∑ i ∈ range (M + 1), f.coeff i * x 0 ^ i * x 1 ^ (M - i) := by
  simp [binForm, map_sum]

theorem eval_binForm_of_ne {M : ℕ} {f : Polynomial K} (hf : f.natDegree ≤ M) (x : Fin 2 → K) (hz : x 1 ≠ 0) :
    eval x (binForm M f) = x 1 ^ M * f.eval (x 0 / x 1) := by
  rw [eval_binForm, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have e : x 1 ^ M = x 1 ^ i * x 1 ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [e, div_pow]
  field_simp

theorem eval_binForm_of_eq {M : ℕ} (f : Polynomial K) (x : Fin 2 → K) (hz : x 1 = 0) :
    eval x (binForm M f) = f.coeff M * x 0 ^ M := by
  rw [eval_binForm, sum_eq_single M]
  · simp
  · intro i hi hne
    have : M - i ≠ 0 := by have := mem_range.mp hi; omega
    rw [hz, zero_pow this, mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self M)) h

/-- **The homogenisation is multiplicative on evaluations.** -/
theorem eval_binForm_mul {M N : ℕ} {f g : Polynomial K} (hf : f.natDegree ≤ M) (hg : g.natDegree ≤ N)
    (x : Fin 2 → K) : eval x (binForm (M + N) (f * g)) = eval x (binForm M f) * eval x (binForm N g) := by
  by_cases hz : x 1 = 0
  · rw [eval_binForm_of_eq _ _ hz, eval_binForm_of_eq _ _ hz, eval_binForm_of_eq _ _ hz,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hf hg, pow_add]
    ring
  · rw [eval_binForm_of_ne (Polynomial.natDegree_mul_le.trans (add_le_add hf hg)) x hz,
      eval_binForm_of_ne hf x hz, eval_binForm_of_ne hg x hz, Polynomial.eval_mul, pow_add]
    ring

theorem eval_binForm_add (M : ℕ) (f g : Polynomial K) (x : Fin 2 → K) :
    eval x (binForm M (f + g)) = eval x (binForm M f) + eval x (binForm M g) := by
  simp only [eval_binForm, Polynomial.coeff_add, add_mul, sum_add_distrib]

theorem eval_binForm_C (M : ℕ) (r : K) (x : Fin 2 → K) : eval x (binForm M (Polynomial.C r)) = r * x 1 ^ M := by
  by_cases hz : x 1 = 0
  · rw [eval_binForm_of_eq _ _ hz, hz, Polynomial.coeff_C]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · simp [hM.ne', zero_pow hM.ne']
  · rw [eval_binForm_of_ne (by simp) x hz, Polynomial.eval_C, mul_comm]

/-- **`reflect` is the swap `X ↔ Z`.** -/
theorem eval_binForm_reflect (M : ℕ) (f : Polynomial K) (x : Fin 2 → K) :
    eval x (binForm M (f.reflect M)) = eval ![x 1, x 0] (binForm M f) := by
  rw [eval_binForm, eval_binForm, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < M + 1 := mem_range.mp hj
  have e1 : M + 1 - 1 - j = M - j := by omega
  rw [e1, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
  have e2 : M - (M - j) = j := by omega
  rw [e2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem natDegree_reflect_le' {M : ℕ} {f : Polynomial K} (hf : f.natDegree ≤ M) : (f.reflect M).natDegree ≤ M :=
  Polynomial.natDegree_reflect_le.trans (max_le le_rfl hf)

private theorem natDegree_le_pred_of_degree_lt {N : ℕ} {p : Polynomial K} (h : p.degree < N) :
    p.natDegree ≤ N - 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have := (Polynomial.natDegree_lt_iff_degree_lt hp).2 h
    omega

/-- One Bézout identity, homogenised: `P F + Q G = r Z^{M+N}` on evaluations, `M = N − 1`. -/
private theorem binForm_bezout {N : ℕ} (hN : N ≠ 0) {f g : Polynomial K} (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) :
    ∃ p q : Polynomial K, p.natDegree ≤ N - 1 ∧ q.natDegree ≤ N - 1 ∧ ∀ x : Fin 2 → K,
      eval x (binForm (N - 1) p) * eval x (binForm N f) + eval x (binForm (N - 1) q) * eval x (binForm N g) =
        Polynomial.resultant f g N N * x 1 ^ (N - 1 + N) := by
  obtain ⟨p, q, hp, hq, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hN)
  have hp' := natDegree_le_pred_of_degree_lt hp
  have hq' := natDegree_le_pred_of_degree_lt hq
  refine ⟨p, q, hp', hq', fun x => ?_⟩
  rw [← eval_binForm_mul hp' hf, ← eval_binForm_mul hq' hg, ← eval_binForm_add, mul_comm p f, mul_comm q g, e,
    eval_binForm_C]

/-- **The certificate from the resultant.** For `f, g` of degree `≤ N ≠ 0` with nonzero resultants at both charts,
forms `q` of degree `N − 1` with `Σⱼ qₖⱼ Fⱼ = xₖ^{2N−1}`. -/
theorem exists_cert_of_resultant {N : ℕ} (hN : N ≠ 0) {f g : Polynomial K} (hf : f.natDegree ≤ N)
    (hg : g.natDegree ≤ N) (hr : Polynomial.resultant f g N N ≠ 0)
    (hr' : Polynomial.resultant (f.reflect N) (g.reflect N) N N ≠ 0) :
    ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K, (∀ a, (q a).IsHomogeneous (N - 1)) ∧
      ∀ x : Fin 2 → K, ∀ k, ∑ j, (q (k, j)).eval x * (![binForm N f, binForm N g] j).eval x = x k ^ (N - 1 + N) := by
  obtain ⟨p, q, hp, hq, e⟩ := binForm_bezout hN hf hg
  obtain ⟨p', q', hp', hq', e'⟩ := binForm_bezout hN (natDegree_reflect_le' hf) (natDegree_reflect_le' hg)
  set r := Polynomial.resultant f g N N
  set r' := Polynomial.resultant (f.reflect N) (g.reflect N) N N
  refine ⟨fun ij => ![![C r'⁻¹ * binForm (N - 1) (p'.reflect (N - 1)), C r'⁻¹ * binForm (N - 1) (q'.reflect (N - 1))],
    ![C r⁻¹ * binForm (N - 1) p, C r⁻¹ * binForm (N - 1) q]] ij.1 ij.2, ?_, ?_⟩
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> exact (binForm_hom _ _).C_mul _
  · intro x k
    fin_cases k
    · have h := e' ![x 1, x 0]
      have s : (![(![x 1, x 0] : Fin 2 → K) 1, (![x 1, x 0] : Fin 2 → K) 0] : Fin 2 → K) = x := by
        funext i; fin_cases i <;> rfl
      rw [eval_binForm_reflect N f, eval_binForm_reflect N g, s] at h
      simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, eval_mul, eval_C] at h ⊢
      rw [eval_binForm_reflect, eval_binForm_reflect]
      field_simp
      linear_combination h
    · have h := e x
      simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, eval_mul, eval_C]
      field_simp
      linear_combination h

open Height in
/-- **Every map of `ℙ¹` by coprime forms changes heights by its degree.** -/
theorem abs_logHeight_binForms_sub_le {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : N ≠ 0)
    {f g : Polynomial K} (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hr : Polynomial.resultant f g N N ≠ 0)
    (hr' : Polynomial.resultant (f.reflect N) (g.reflect N) N N ≠ 0) :
    ∃ C, ∀ x : Fin 2 → K, |logHeight (fun j => (![binForm N f, binForm N g] j).eval x) - N * logHeight x| ≤ C := by
  obtain ⟨q, hq, hc⟩ := exists_cert_of_resultant hN hf hg hr hr'
  exact abs_logHeight_eval_sub_le (fun j => by fin_cases j <;> exact binForm_hom _ _) hq hc

end BinForm

/-! ## Every isogeny given by coprime forms -/

section CanonForms

open RH.MordellWeil Alpoge.Corollaries

/-- **`canon ∘ φ = d · canon` for every isogeny by coprime forms.** -/
theorem canon_of_binForms {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    (φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B') {N : ℕ} (hN : N ≠ 0) {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hr : Polynomial.resultant f g N N ≠ 0)
    (hr' : Polynomial.resultant (f.reflect N) (g.reflect N) N N ≠ 0)
    (hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm N f, binForm N g] j).eval P.xRep) = c • (φ P).xRep) :
    (∃ C, ∀ P, |(φ P).naiveHeight - N * P.naiveHeight| ≤ C) ∧ (∀ P, canon (φ P) = N * canon P) ∧
      ∀ P Q, pair (φ P) (φ Q) = N * pair P Q := by
  obtain ⟨q, hq, hc⟩ := exists_cert_of_resultant hN hf hg hr hr'
  obtain ⟨C, hC⟩ := naiveHeight_bound_of_forms φ (fun j => by fin_cases j <;> exact binForm_hom _ _) hq hc hφ
  have hs : ∀ P, canon (φ P) = N * canon P := canon_scale hd hd' φ N C hC
  exact ⟨⟨C, hC⟩, hs, isog_pair_scale φ N hs⟩

/-- **With a dual of the same degree:** the adjunction and `canon ∘ ψ = d · canon`. -/
theorem canon_of_binForms_dual {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    {φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B'}
    {ψ : ShortWeierstrassPoint A' B' →+ ShortWeierstrassPoint A B} {N : ℕ} (hN : N ≠ 0)
    (hdual : AddMonoidHom.IsDualPair φ ψ N) {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ N) (hg : g.natDegree ≤ N) (hr : Polynomial.resultant f g N N ≠ 0)
    (hr' : Polynomial.resultant (f.reflect N) (g.reflect N) N N ≠ 0)
    (hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm N f, binForm N g] j).eval P.xRep) = c • (φ P).xRep) :
    (∀ P, canon (φ P) = N * canon P) ∧ (∀ P Q, pair (φ P) (φ Q) = N * pair P Q) ∧
      (∀ P Q, pair (φ P) Q = pair P (ψ Q)) ∧ ∀ Q, canon (ψ Q) = N * canon Q := by
  obtain ⟨⟨C, hC⟩, -, -⟩ := canon_of_binForms hd hd' φ hN hf hg hr hr' hφ
  have := canon_isog_of_bound hd hd' hdual (by exact_mod_cast hN) C (fun P => by simpa using hC P)
  simpa using this

end CanonForms

/-! ## Vélu's 2-isogeny and a change of variables as maps by forms -/

section Maps

open WeierstrassCurve WeierstrassCurve.Affine

/-- **Vélu's 2-isogeny of any curve is the forms `velu2Forms x₀ g`, `g = veluGx x₀ y₀`.** -/
theorem veluPointMap2_forms {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K} (h2 : (2 : K) ≠ 0)
    {x₀ y₀ : K} (hQ : W.toAffine.Equation x₀ y₀) (hgy : W.veluGy x₀ y₀ = 0) (hΔ : (W.veluQuotient2 x₀ y₀).Δ ≠ 0)
    (hg : W.veluGx x₀ y₀ ≠ 0) (P : W.toAffine.Point) : ∃ c : K, c ≠ 0 ∧
      (fun j => (velu2Forms x₀ (W.veluGx x₀ y₀) j).eval P.xRep) = c • (veluPointMap2 h2 hQ hgy hΔ P).xRep := by
  cases P with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    funext j; fin_cases j <;> simp [velu2Forms, Point.xRep]
  | some x y hxy =>
    by_cases hx : x = x₀
    · rw [veluPointMap2_some_of_eq _ _ _ _ hxy hx]
      refine ⟨W.veluGx x₀ y₀, hg, ?_⟩
      subst hx
      funext j; fin_cases j <;> simp [velu2Forms, Point.xRep]
      all_goals ring
    · rw [veluPointMap2_some_of_ne _ _ _ _ hxy hx]
      have hd0 : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨x - x₀, hd0, ?_⟩
      funext j; fin_cases j
      · simp [velu2Forms, velu2X]
        field_simp
        ring
      · simp [velu2Forms]
        ring

/-- A change of variables is additive (`vcInvFun_add`, transported). -/
theorem vcFun_add' {K : Type*} [Field K] [DecidableEq K] (C : VariableChange K) (W : WeierstrassCurve.Affine K)
    (P Q : (C • W).toAffine.Point) : Point.vcFun C W (P + Q) = Point.vcFun C W P + Point.vcFun C W Q := by
  obtain ⟨P', rfl⟩ : ∃ P', P = Point.vcInvFun C W P' := ⟨Point.vcFun C W P, (Point.vcFun_leftInverse P).symm⟩
  obtain ⟨Q', rfl⟩ : ∃ Q', Q = Point.vcInvFun C W Q' := ⟨Point.vcFun C W Q, (Point.vcFun_leftInverse Q).symm⟩
  rw [← Point.vcInvFun_add, Point.vcFun_rightInverse, Point.vcFun_rightInverse, Point.vcFun_rightInverse]

/-- The change of variables `C • W = V` as an additive map `V → W`. -/
noncomputable def vcHom {K : Type*} [Field K] [DecidableEq K] {C : VariableChange K} {W V : WeierstrassCurve.Affine K}
    (h : C • W = V) : V.Point →+ W.Point where
  toFun := Point.equivOfVariableChangeEq h
  map_zero' := by subst h; rfl
  map_add' P Q := by subst h; exact vcFun_add' C W P Q

/-- The forms of a change of variables: `[u²X + rZ : Z]`. -/
noncomputable def vcForms {K : Type*} [Field K] (C : VariableChange K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![MvPolynomial.C ((C.u : K) ^ 2) * MvPolynomial.X 0 + MvPolynomial.C C.r * MvPolynomial.X 1,
    MvPolynomial.C 1 * MvPolynomial.X 1]

/-- Its certificates (degree `0`). -/
noncomputable def vcCert {K : Type*} [Field K] (C : VariableChange K) : Fin 2 × Fin 2 → MvPolynomial (Fin 2) K :=
  fun ij => ![![MvPolynomial.C ((C.u : K) ^ 2)⁻¹, MvPolynomial.C (-(C.r / (C.u : K) ^ 2))],
    ![0, MvPolynomial.C 1]] ij.1 ij.2

theorem vcForms_hom {K : Type*} [Field K] (C : VariableChange K) (j : Fin 2) : (vcForms C j).IsHomogeneous 1 := by
  fin_cases j
  · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  · exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem vcCert_hom {K : Type*} [Field K] (C : VariableChange K) (a : Fin 2 × Fin 2) : (vcCert C a).IsHomogeneous 0 := by
  obtain ⟨i, j⟩ := a
  fin_cases i <;> fin_cases j
  · exact MvPolynomial.isHomogeneous_C _ _
  · exact MvPolynomial.isHomogeneous_C _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_C _ _

theorem vcCert_spec {K : Type*} [Field K] (C : VariableChange K) (x : Fin 2 → K) (k : Fin 2) :
    ∑ j, (vcCert C (k, j)).eval x * (vcForms C j).eval x = x k ^ (0 + 1) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  fin_cases k <;> simp [vcCert, vcForms, Fin.sum_univ_two]
  field_simp
  ring

theorem vcHom_forms {K : Type*} [Field K] [DecidableEq K] {C : VariableChange K} {W V : WeierstrassCurve.Affine K}
    (h : C • W = V) (P : V.Point) : ∃ c : K, c ≠ 0 ∧
      (fun j => (vcForms C j).eval P.xRep) = c • (vcHom h P).xRep := by
  subst h
  cases P with
  | zero =>
    refine ⟨(C.u : K) ^ 2, pow_ne_zero 2 C.u.ne_zero, ?_⟩
    funext j; fin_cases j <;> simp [vcForms, Point.xRep, vcHom, Point.equivOfVariableChangeEq,
      Point.variableChangeEquiv, Point.vcFun]
  | some x y hxy =>
    refine ⟨1, one_ne_zero, ?_⟩
    funext j; fin_cases j <;> simp [vcForms, Point.xRep, vcHom, Point.equivOfVariableChangeEq,
      Point.variableChangeEquiv, Point.vcFun, vcX]

/-- Composite of two maps with height bounds. -/
theorem naiveHeight_bound_comp {F : Type*} [Field F] [Height.AdmissibleAbsValues F]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine F} (φ₁ : W₁.Point → W₂.Point) (φ₂ : W₂.Point → W₃.Point) {d₁ d₂ C₁ C₂ : ℝ}
    (h₁ : ∀ P, |(φ₁ P).naiveHeight - d₁ * P.naiveHeight| ≤ C₁)
    (h₂ : ∀ P, |(φ₂ P).naiveHeight - d₂ * P.naiveHeight| ≤ C₂) :
    ∀ P, |(φ₂ (φ₁ P)).naiveHeight - (d₂ * d₁) * P.naiveHeight| ≤ C₂ + |d₂| * C₁ := by
  intro P
  have a := h₂ (φ₁ P)
  have b := h₁ P
  calc |(φ₂ (φ₁ P)).naiveHeight - (d₂ * d₁) * P.naiveHeight|
      = |((φ₂ (φ₁ P)).naiveHeight - d₂ * (φ₁ P).naiveHeight) + d₂ * ((φ₁ P).naiveHeight - d₁ * P.naiveHeight)| := by
        ring_nf
    _ ≤ |(φ₂ (φ₁ P)).naiveHeight - d₂ * (φ₁ P).naiveHeight| + |d₂ * ((φ₁ P).naiveHeight - d₁ * P.naiveHeight)| :=
        abs_add_le _ _
    _ ≤ C₂ + |d₂| * C₁ := by
        rw [abs_mul]
        exact add_le_add a (mul_le_mul_of_nonneg_left b (abs_nonneg _))

end Maps

theorem ptCast_symm_ptCast {F : Type*} [Field F] [DecidableEq F] {W W' : WeierstrassCurve F} (h : W = W')
    (R : W.toAffine.Point) : ptCast h.symm (ptCast h R) = R := by
  subst h; rfl

/-! ## The dual of the 2-isogeny -/

section Velu2Dual

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

/-- The discriminant identity over `ℚ`: if `a³ + Aa + B = 0` then `4A³ + 27B² = (3a² + 4A)(3a² + A)²`. -/
theorem disc_of_root {A B a : ℚ} (h : a ^ 3 + A * a + B = 0) :
    4 * A ^ 3 + 27 * B ^ 2 = (3 * a ^ 2 + 4 * A) * (3 * a ^ 2 + A) ^ 2 := by
  have hB : B = -a ^ 3 - A * a := by linarith
  subst hB; ring

/-- **The dual of `velu2Hom`.** Vélu's map on `E_{A',B'}` at its other rational 2-torsion point, followed by the change
of variables back to `E_{A,B}`: `ψ ∘ φ = [2]`, `|h(ψQ) − 2h(Q)| ≤ C`, `canon ∘ ψ = 2 · canon`, the adjunction
`⟨φP, Q⟩ = ⟨P, ψQ⟩`, and `φ(ψQ) − 2Q` is a torsion point (`canon = 0`) killed by `ψ`. -/
theorem velu2_dual {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0) :
    ∃ ψ : ShortWeierstrassPoint (velu2A A a) (velu2B A B a) →+ ShortWeierstrassPoint A B,
      (∀ P, ψ (velu2Hom h hd P) = (2 : ℤ) • P) ∧
      (∃ C, ∀ Q, |(ψ Q).naiveHeight - 2 * Q.naiveHeight| ≤ C) ∧
      (∀ Q, canon (ψ Q) = 2 * canon Q) ∧
      (∀ P Q, pair (velu2Hom h hd P) Q = pair P (ψ Q)) ∧
      ∀ Q, ψ (velu2Hom h hd (ψ Q) - (2 : ℤ) • Q) = 0 ∧ canon (velu2Hom h hd (ψ Q) - (2 : ℤ) • Q) = 0 ∧
        IsOfFinAddOrder (velu2Hom h hd (ψ Q) - (2 : ℤ) • Q) := by
  have hd' := (velu2_disc_ne h hd).1
  have := isElliptic_shortWeierstrass hd
  obtain ⟨x₁, y₁, hQ₁, hgy₁, hΔ₁, C, hC, -, hcomp⟩ :=
    exists_variableChange_eq_veluQuotient2_veluQuotient2_comp_eq_two_smul_of_two_ne_zero two_ne_zero
      (shortWeierstrass A B) (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd)
  have hq := velu2_quotient A B a
  have : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (velu2_Δ h hd)⟩
  obtain ⟨ψ₀, hψ₀⟩ := exists_addMonoidHom_coe_eq_veluPointMap2 _ two_ne_zero hQ₁ hgy₁ hΔ₁
  let ψ : ShortWeierstrassPoint (velu2A A a) (velu2B A B a) →+ ShortWeierstrassPoint A B :=
    ((vcHom hC).comp ψ₀).comp (ptCast hq.symm)
  -- the coefficients of `W'`
  have e1 : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).a₁ = 0 := by rw [hq]; rfl
  have e2 : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).a₂ = 0 := by rw [hq]; rfl
  have e3 : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).a₃ = 0 := by rw [hq]; rfl
  have e4 : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).a₄ = (velu2A A a : ℚ) := by rw [hq]; rfl
  have e6 : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).a₆ = (velu2B A B a : ℚ) := by rw [hq]; rfl
  have hy₁ : y₁ = 0 := by
    simp only [veluGy, e1, e3] at hgy₁
    linarith
  have hroot : x₁ ^ 3 + (velu2A A a : ℚ) * x₁ + (velu2B A B a : ℚ) = 0 := by
    have := (Affine.equation_iff _ _).mp hQ₁
    rw [e1, e2, e3, e4, e6, hy₁] at this
    linear_combination -this
  have hg₁ : ((shortWeierstrass A B).veluQuotient2 (a : ℚ) 0).veluGx x₁ y₁ ≠ 0 := by
    simp only [veluGx, e1, e2, e4]
    intro h0
    have hdq : (4 * (velu2A A a : ℚ) ^ 3 + 27 * (velu2B A B a : ℚ) ^ 2) ≠ 0 := by
      have : ((negCubicDiscr (velu2A A a) (velu2B A B a) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hd'
      simpa [negCubicDiscr] using this
    apply hdq
    rw [disc_of_root hroot]
    have : 3 * x₁ ^ 2 + (velu2A A a : ℚ) = 0 := by linear_combination h0
    rw [this]; ring
  -- `ψ ∘ φ = [2]`
  have hcomp' : ∀ P, ψ (velu2Hom h hd P) = (2 : ℤ) • P := by
    intro P
    have hφ := Classical.choose_spec (exists_addMonoidHom_coe_eq_veluPointMap2
      (shortWeierstrass A B) two_ne_zero (velu2_equation h) (velu2_gy A B a) (velu2_Δ h hd))
    simp only [ψ, velu2Hom, AddMonoidHom.coe_comp, Function.comp_apply, ptCast_symm_ptCast]
    rw [hφ, hψ₀]
    exact hcomp P
  -- the height bound of `ψ`
  obtain ⟨C₁, hC₁⟩ := naiveHeight_bound_of_forms (veluPointMap2 two_ne_zero hQ₁ hgy₁ hΔ₁) (velu2Forms_hom _ _)
    (velu2Cert_hom _ _) (velu2Cert_spec hg₁) (veluPointMap2_forms two_ne_zero hQ₁ hgy₁ hΔ₁ hg₁)
  obtain ⟨C₂, hC₂⟩ := naiveHeight_bound_of_forms (vcHom hC) (vcForms_hom C) (vcCert_hom C) (vcCert_spec C)
    (vcHom_forms hC)
  have hb := naiveHeight_bound_comp _ _ hC₁ hC₂
  have hψb : ∀ Q, |(ψ Q).naiveHeight - 2 * Q.naiveHeight| ≤ C₂ + C₁ := by
    intro Q
    have := hb (ptCast hq.symm Q)
    have hx : (ptCast hq.symm Q).naiveHeight = Q.naiveHeight := by
      rw [Point.naiveHeight_eq_logHeight, Point.naiveHeight_eq_logHeight, xRep_ptCast]
    have key : ψ Q = vcHom hC (ψ₀ (ptCast hq.symm Q)) := rfl
    rw [hx, ← hψ₀] at this
    rw [key]
    simpa using this
  have hsψ : ∀ Q, canon (ψ Q) = 2 * canon Q := canon_scale hd' hd ψ 2 _ hψb
  have hsφ := (velu2_canon h hd).2.2.1
  have hpar := canon_parallelogram hd (A := A) (B := B)
  have hpar' := canon_parallelogram hd' (A := velu2A A a) (B := velu2B A B a)
  -- the adjunction
  have hadj : ∀ P Q, pair (velu2Hom h hd P) Q = pair P (ψ Q) := by
    intro P Q
    have e := isog_pair_scale ψ 2 hsψ (velu2Hom h hd P) Q
    rw [hcomp'] at e
    have e2 : pair ((2 : ℤ) • P) (ψ Q) = (2 : ℤ) * pair P (ψ Q) := polar_zsmul_left hpar P (ψ Q) 2
    push_cast at e2
    simp only [pair] at e e2 ⊢
    linarith
  refine ⟨ψ, hcomp', ⟨_, hψb⟩, hsψ, hadj, fun Q => ?_⟩
  set X := velu2Hom h hd (ψ Q) - (2 : ℤ) • Q with hXdef
  have hψX : ψ X = 0 := by
    rw [hXdef, map_sub, map_zsmul, hcomp', sub_self]
  have hX : X = velu2Hom h hd (ψ Q) + (-2 : ℤ) • Q := by rw [hXdef, neg_zsmul, sub_eq_add_neg]
  have hz : canon (0 : ShortWeierstrassPoint A B) = 0 := par_zero (canon_parallelogram hd)
  have h1 : pair (velu2Hom h hd (ψ Q)) X = 0 := by
    rw [hadj, hψX]
    simp only [pair, polar, add_zero, hz]
    ring
  have h2 : pair Q X = 0 := by
    have z : pair Q ((-2 : ℤ) • Q) = (-2 : ℤ) * pair Q Q := polar_zsmul_right hpar' Q Q (-2)
    rw [hX, pair_add_right hd', z, pair_comm Q, hadj, pair_self hd, pair_self hd', hsψ]
    push_cast; ring
  have hcX : canon X = 0 := by
    have z : pair ((-2 : ℤ) • Q) X = (-2 : ℤ) * pair Q X := polar_zsmul_left hpar' Q X (-2)
    have e : pair X X = pair (velu2Hom h hd (ψ Q) + (-2 : ℤ) • Q) X := by rw [← hX]
    rw [← pair_self hd', e, pair_add_left hd', z, h1, h2]
    ring
  exact ⟨hψX, hcX, (canon_eq_zero_iff hd' X).1 hcX⟩

end Velu2Dual

/-! ## Odd prime degree: FLT's additive Vélu map -/

section OddVelu

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries

/-- **Vélu for a rational point of odd prime order `p`** on any `E_{A,B}`
(`WeierstrassCurve.exists_veluPointHom_oddOrderSummingSet`): an additive map onto Vélu's quotient with kernel `⟨Q⟩`
and `x`-map `veluX S`. -/
theorem odd_velu_point_hom {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : ShortWeierstrassPoint A B) (hQ : addOrderOf Q = p) :
    haveI := isElliptic_shortWeierstrass hd
    ∃ φ : ShortWeierstrassPoint A B →+
        ((shortWeierstrass A B).veluQuotient ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2))).toAffine.Point,
      φ.ker = AddSubgroup.zmultiples Q ∧
      ∀ (x y : ℚ) (h : (shortWeierstrass A B).toAffine.Nonsingular x y),
        (.some x y h : ShortWeierstrassPoint A B) ∉ AddSubgroup.zmultiples Q →
          ∃ h', φ (.some x y h) = .some ((shortWeierstrass A B).veluX ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) x)
            ((shortWeierstrass A B).veluY ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) x y) h' := by
  have := isElliptic_shortWeierstrass hd
  exact exists_veluPointHom_oddOrderSummingSet (shortWeierstrass A B) hp hp2 (by exact_mod_cast hp.ne_zero) Q hQ

/-- **`canon ∘ φ = p · canon` for the odd Vélu map**, when its quotient is a curve `E_{A',B'}` of the family and its
`x`-map `veluX S` is a pair of forms `(F : G)` of degree `p` with nonzero resultants: `F(x, 1) : G(x, 1)` is
`veluX S x : 1` off the kernel, `1 : 0` on it, and `F(1, 0) : G(1, 0) = 1 : 0` (`canon_of_binForms`). -/
theorem canon_odd_velu {A B A' B' : ℤ} (hd : negCubicDiscr A B ≠ 0) (hd' : negCubicDiscr A' B' ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (Q : ShortWeierstrassPoint A B) (hQ : addOrderOf Q = p)
    (hW : (shortWeierstrass A B).veluQuotient ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) =
      shortWeierstrass A' B')
    {f g : Polynomial ℚ} (hf : f.natDegree ≤ p) (hg : g.natDegree ≤ p) (hr : Polynomial.resultant f g p p ≠ 0)
    (hr' : Polynomial.resultant (f.reflect p) (g.reflect p) p p ≠ 0)
    (hoff : ∀ (x y : ℚ) (h : (shortWeierstrass A B).toAffine.Nonsingular x y),
      (.some x y h : ShortWeierstrassPoint A B) ∉ AddSubgroup.zmultiples Q → ∃ c : ℚ, c ≠ 0 ∧
        (fun j => (![binForm p f, binForm p g] j).eval ![x, 1]) =
          c • ![(shortWeierstrass A B).veluX ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) x, 1])
    (hon : ∀ (x y : ℚ) (h : (shortWeierstrass A B).toAffine.Nonsingular x y),
      (.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples Q → ∃ c : ℚ, c ≠ 0 ∧
        (fun j => (![binForm p f, binForm p g] j).eval ![x, 1]) = c • ![1, 0])
    (hinf : ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm p f, binForm p g] j).eval ![1, 0]) = c • ![1, 0]) :
    ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A' B', φ.ker = AddSubgroup.zmultiples Q ∧
      (∀ P, canon (φ P) = p * canon P) ∧ ∀ P Q', pair (φ P) (φ Q') = p * pair P Q' := by
  obtain ⟨φ₀, hker, hφx⟩ := odd_velu_point_hom hd hp hp2 Q hQ
  let φ := (ptCast hW).comp φ₀
  have hc : ∀ R, ptCast hW.symm (ptCast hW R) = R := ptCast_symm_ptCast hW
  have hk : φ.ker = AddSubgroup.zmultiples Q := by
    rw [← hker]
    ext P
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_comp, Function.comp_apply]
    constructor
    · intro h0
      have : ptCast hW.symm (ptCast hW (φ₀ P)) = ptCast hW.symm 0 := by rw [h0]
      rwa [hc, map_zero] at this
    · intro h0; rw [h0, map_zero]
  have hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm p f, binForm p g] j).eval P.xRep) = c • (φ P).xRep := by
    intro P
    have hx : (φ P).xRep = (φ₀ P).xRep := xRep_ptCast hW _
    rw [hx]
    cases P with
    | zero =>
      rw [show (Point.zero : ShortWeierstrassPoint A B) = 0 from rfl, map_zero]
      simpa [Point.xRep] using hinf
    | some x y h =>
      by_cases hm : (.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples Q
      · have h0 : φ₀ (.some x y h) = 0 := by
          rw [← AddMonoidHom.mem_ker, hker]; exact hm
        rw [h0]
        simpa [Point.xRep] using hon x y h hm
      · obtain ⟨h', e⟩ := hφx x y h hm
        rw [e]
        simpa [Point.xRep] using hoff x y h hm
  obtain ⟨-, hs, hpair⟩ := canon_of_binForms hd hd' φ hp.ne_zero hf hg hr hr' hφ
  exact ⟨φ, hk, hs, hpair⟩

end OddVelu

/-! ## The plane and the form -/

section Join

open RH.MordellWeil Alpoge.Corollaries Real RH.D16Rung

/-- **The Kneser step and the 2-isogeny, side by side.** At an odd prime `p` the step's boost has rapidity
`log p = ½ log p²` (`step_rung`) and multiplication by `p` scales `canon` by `p²` (`canon_step_rung`); the 2-isogeny
`φ` with its dual `ψ` (`velu2_dual`) scales the Mordell–Weil form by `d = 2` with `ψ ∘ φ = [2]`, which is the boost
`boostU √2` read on the form: `cosh (log √2) = (√2 + 1/√2)/2` and `log √2 = ½ log 2` (`boost_rapidity`). -/
theorem isogeny_boost_rung {A B a : ℤ} (h : a ^ 3 + A * a + B = 0) (hd : negCubicDiscr A B ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ P : ShortWeierstrassPoint A B, canon ((p : ℤ) • P) = (p : ℝ) ^ 2 * canon P) ∧
      Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) / 2 ∧
      (∀ P Q, pair (velu2Hom h hd P) (velu2Hom h hd Q) = 2 * pair P Q) ∧
      (∃ ψ : ShortWeierstrassPoint (velu2A A a) (velu2B A B a) →+ ShortWeierstrassPoint A B,
        (∀ P, ψ (velu2Hom h hd P) = (2 : ℤ) • P) ∧ ∀ P Q, pair (velu2Hom h hd P) Q = pair P (ψ Q)) ∧
      Real.cosh (Real.log (√2)) = (√2 + (√2)⁻¹) / 2 ∧ Real.log (√2) = RH.BoostRotation.rapidity 2 := by
  obtain ⟨h1, -, -, -, h5⟩ := canon_step_rung hd p hp2 (V := ℚ)
  obtain ⟨ψ, hc, -, -, hadj, -⟩ := velu2_dual h hd
  refine ⟨h1, h5, (velu2_canon h hd).2.2.2.1, ⟨ψ, hc, hadj⟩, (boost_rapidity (by positivity)).1, ?_⟩
  unfold RH.BoostRotation.rapidity
  rw [Real.log_sqrt (by norm_num)]

end Join

/-! ## The degree of `a + bα` -/

section NormForm

open WeierstrassCurve WeierstrassCurve.Affine AlgebraicCurve

/-- **`deg (a + bα) = a² + t a b + n b²` with `α`'s own trace and degree.** For an isogeny endomorphism `α = pointEnd D`
with dual `σ`, `α + σ = [t]`, degree `n` (`endDatum_degree_adjoint`), a datum `D'` with `pointEnd D' = a + bα`, and a
non-negative quadratic height `H` positive somewhere with `H ∘ α = n · H` and `H ∘ (a + bα) = deg D' · H`:
`deg D' = a² + t a b + n b²` (`endo_norm_form`). -/
theorem endDatum_norm_form_degree {F : Type*} [Field F] [DecidableEq F] [IsAlgClosed F] [CharZero F]
    {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    [GenusOnePlaceGate W] [GenusOnePlaceGate.IsCentred W] [AbelTheorem W]
    (hNs : ∀ D : IsogenyEndDatum W, NormFormulaAlong F D.ι D.hfin) (D : IsogenyEndDatum W) :
    ∃ t : ℤ, ∃ σ : AddMonoid.End W.Point,
      ((D.pointEnd (hNs D) : W.Point →+ W.Point) + σ : W.Point →+ W.Point) = (t • AddMonoidHom.id W.Point : W.Point →+ W.Point) ∧
      AddMonoidHom.IsDualPair (D.pointEnd (hNs D)) σ (finrankAlong F D.ι : ℤ) ∧
      ∀ (D' : IsogenyEndDatum W) (a b : ℤ),
        (∀ P, D'.pointEnd (hNs D') P = a • P + b • D.pointEnd (hNs D) P) →
        ∀ H : W.Point → ℝ, (∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) →
          (∀ P, H (D.pointEnd (hNs D) P) = ((finrankAlong F D.ι : ℤ) : ℝ) * H P) →
          (∀ P, H (D'.pointEnd (hNs D') P) = ((finrankAlong F D'.ι : ℤ) : ℝ) * H P) →
          (∃ P, 0 < H P) →
          (finrankAlong F D'.ι : ℤ) = a ^ 2 + t * a * b + (finrankAlong F D.ι : ℤ) * b ^ 2 := by
  obtain ⟨σ, -, t, hdp, htr, hpos, -, -⟩ := endDatum_degree_adjoint hNs D
  refine ⟨t, σ, htr, hdp, fun D' a b hD' H hH hs hs' ⟨P, hP⟩ => ?_⟩
  have hn : ((finrankAlong F D.ι : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have e := endo_norm_form hH hdp hn htr hs P a b
  have k : H (D'.pointEnd (hNs D') P) =
      ((a : ℝ) ^ 2 + t * a * b + ((finrankAlong F D.ι : ℤ) : ℝ) * b ^ 2) * H P := by
    rw [hD' P]; exact e
  rw [hs'] at k
  have := mul_right_cancel₀ hP.ne' k
  exact_mod_cast this

end NormForm

end RH.PlaneJoins

#print axioms RH.PlaneJoins.binForm_hom
#print axioms RH.PlaneJoins.eval_binForm_mul
#print axioms RH.PlaneJoins.eval_binForm_reflect
#print axioms RH.PlaneJoins.exists_cert_of_resultant
#print axioms RH.PlaneJoins.abs_logHeight_binForms_sub_le
#print axioms RH.PlaneJoins.canon_of_binForms
#print axioms RH.PlaneJoins.canon_of_binForms_dual
#print axioms RH.PlaneJoins.veluPointMap2_forms
#print axioms RH.PlaneJoins.vcFun_add'
#print axioms RH.PlaneJoins.vcHom_forms
#print axioms RH.PlaneJoins.vcCert_spec
#print axioms RH.PlaneJoins.naiveHeight_bound_comp
#print axioms RH.PlaneJoins.disc_of_root
#print axioms RH.PlaneJoins.velu2_dual
#print axioms RH.PlaneJoins.odd_velu_point_hom
#print axioms RH.PlaneJoins.canon_odd_velu
#print axioms RH.PlaneJoins.isogeny_boost_rung
#print axioms RH.PlaneJoins.endDatum_norm_form_degree
#print axioms RH.PlaneJoins.eval_binForm
#print axioms RH.PlaneJoins.eval_binForm_of_ne
#print axioms RH.PlaneJoins.eval_binForm_of_eq
#print axioms RH.PlaneJoins.eval_binForm_add
#print axioms RH.PlaneJoins.eval_binForm_C
#print axioms RH.PlaneJoins.natDegree_reflect_le'
#print axioms RH.PlaneJoins.vcForms_hom
#print axioms RH.PlaneJoins.vcCert_hom
#print axioms RH.PlaneJoins.ptCast_symm_ptCast
