import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.IsogenyHeights2
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq

/-!
# Heights under isogenies, III: Vélu of degree 3 with no hypothesis

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; "yeah I wouldn't
just focus on 167 and brandt".

Continues `IsogenyHeights2`.

* `velu3F`, `velu3G`, `velu3F_natDegree`, `velu3G_natDegree`, `velu3F_coeff`, `velu3G_coeff`, `velu3_eval`: the
  degree-3 `x`-map `u²(x(x − x_Q)² + t(x − x_Q) + v) : (x − x_Q)²` as two binary forms of degree 3.
* `velu3_coprime`: they have no common zero (`F(x_Q) = u² v ≠ 0`).
* `den_cast`, `velu3_model`: Vélu's quotient by one point has an integral short model `E_{A'',B''}` (scale by
  `den x_Q · den y_Q`).
* `short_Δ`, `order3_x`, `order3_mem`, `velu3_S`, `velu3_yQ`: the kernel `⟨Q⟩ = {0, Q, −Q}` in coordinates.
* **`canon_velu3`**: for every `E_{A,B}` and every rational point `Q` of order 3, Vélu's 3-isogeny onto an integral
  model, with kernel `⟨Q⟩`, has `canon ∘ φ = 3 · canon` and `⟨φP, φR⟩ = 3⟨P, R⟩`, with no hypothesis
  (`canon_of_binForms_coprime`).

Why it is here: it discharges the hypotheses of `canon_odd_velu` at `p = 3`.

Not here: the odd primes `p ≥ 5` (the forms of `veluX S` for `|S| = (p − 1)/2` points).
-/

set_option autoImplicit false

namespace RH.PlaneJoins

/-! ## Vélu of degree 3, with no hypothesis -/

section Velu3

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries Polynomial

/-- The numerator of the degree-3 `x`-map: `D²(x(x − x_Q)² + t(x − x_Q) + u)`. -/
noncomputable def velu3F (D xQ t u : ℚ) : ℚ[X] :=
  C (D ^ 2) * (X ^ 3 - C (2 * xQ) * X ^ 2 + C (xQ ^ 2 + t) * X + C (u - t * xQ))

/-- The denominator: `(x − x_Q)²`. -/
noncomputable def velu3G (xQ : ℚ) : ℚ[X] := (X - C xQ) ^ 2

theorem velu3F_natDegree {D xQ t u : ℚ} (hD : D ≠ 0) : (velu3F D xQ t u).natDegree = 3 := by
  unfold velu3F; compute_degree!

theorem velu3G_natDegree (xQ : ℚ) : (velu3G xQ).natDegree ≤ 3 := by
  unfold velu3G; compute_degree
  norm_num

theorem velu3F_coeff (D xQ t u : ℚ) : (velu3F D xQ t u).coeff 3 = D ^ 2 := by
  rw [velu3F, coeff_C_mul]
  simp only [coeff_add, coeff_sub, coeff_X_pow_self, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem velu3G_coeff (xQ : ℚ) : (velu3G xQ).coeff 3 = 0 := by
  apply coeff_eq_zero_of_natDegree_lt; unfold velu3G; compute_degree!

theorem velu3_eval (D xQ t u x : ℚ) :
    (velu3F D xQ t u).eval x = D ^ 2 * (x ^ 3 - 2 * xQ * x ^ 2 + (xQ ^ 2 + t) * x + (u - t * xQ)) ∧
      (velu3G xQ).eval x = (x - xQ) ^ 2 := by
  constructor <;> simp [velu3F, velu3G]

/-- **The two forms have no common zero**: `F(x_Q) = D² u ≠ 0`. -/
theorem velu3_coprime {D xQ t u : ℚ} (hD : D ≠ 0) (hu : u ≠ 0) : IsCoprime (velu3F D xQ t u) (velu3G xQ) := by
  have hf : ¬ IsRoot (velu3F D xQ t u) xQ := by
    rw [IsRoot, (velu3_eval D xQ t u xQ).1]
    intro h0
    have : D ^ 2 * u = 0 := by linear_combination h0
    exact mul_ne_zero (pow_ne_zero 2 hD) hu this
  have : IsCoprime (X - C xQ) (velu3F D xQ t u) :=
    (irreducible_X_sub_C xQ).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])
  exact (this.pow_left (m := 2)).symm

theorem den_cast (q r : ℚ) : ((q.num * q.den * r.den ^ 2 : ℤ) : ℚ) = ((q.den * r.den : ℕ) : ℚ) ^ 2 * q ∧
    ((r.num * r.den ^ 2 * q.den ^ 3 : ℤ) : ℚ) = ((q.den * r.den : ℕ) : ℚ) ^ 3 * r := by
  constructor
  · push_cast; linear_combination (-(q.den : ℚ) * r.den ^ 2) * (Rat.mul_den_eq_num q)
  · push_cast; linear_combination (-(q.den : ℚ) ^ 3 * r.den ^ 2) * (Rat.mul_den_eq_num r)

theorem short_Δ (A B : ℤ) : (shortWeierstrass A B).Δ = -16 * (negCubicDiscr A B : ℚ) := by
  simp only [shortWeierstrass, negCubicDiscr, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast; ring

/-- The points of `⟨Q⟩`, `Q` of order 3, are `0, Q, −Q`; so a point of `⟨Q⟩` off `0` has the `x` of `Q`. -/
theorem order3_x {A B : ℤ} {xQ yQ : ℚ} (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ)
    (hQ : addOrderOf (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = 3) {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y)
    (hm : (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples (Point.some xQ yQ hQs)) :
    x = xQ := by
  have hfin : IsOfFinAddOrder (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) :=
    addOrderOf_pos_iff.mp (by rw [hQ]; norm_num)
  classical
  rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hQ] at hm
  simp only [Finset.mem_image, Finset.mem_range] at hm
  obtain ⟨k, hk, e⟩ := hm
  interval_cases k
  · simp at e
  · rw [one_nsmul] at e; injection e with e1; exact e1.symm
  · have h3 : (3 : ℕ) • (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = 0 := by
      rw [← hQ]; exact addOrderOf_nsmul_eq_zero _
    have h2 : (2 : ℕ) • (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = -Point.some xQ yQ hQs := by
      rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]; exact h3
    rw [h2, Point.neg_some] at e
    injection e with e1; exact e1.symm

/-- A point with the `x` of `Q` is `±Q`, so in `⟨Q⟩`. -/
theorem order3_mem {A B : ℤ} {xQ yQ : ℚ} (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ) {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) (hx : x = xQ) :
    (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples (Point.some xQ yQ hQs) := by
  have e1 := short_equation h
  have e2 := short_equation hQs
  subst hx
  have : (y - yQ) * (y + yQ) = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : y = yQ := by linarith
    subst this
    exact AddSubgroup.mem_zmultiples _
  · have : y = -yQ := by linarith
    have hn : (Point.some x y h : ShortWeierstrassPoint A B) = -Point.some x yQ hQs := by
      rw [Point.neg_some]; exact some_congr rfl (by rw [this, short_negY])
    rw [hn]
    exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _)


theorem velu3_S {A B : ℤ} {xQ yQ : ℚ} (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ) :
    (shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2) = {(xQ, yQ)} := by
  rw [show (3 : ℕ) / 2 = 1 by norm_num]
  ext P
  simp only [oddOrderSummingSet, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    obtain rfl : k = 1 := by omega
    rw [one_nsmul]; rfl
  · rintro rfl
    exact ⟨1, ⟨le_rfl, le_rfl⟩, by rw [one_nsmul]; rfl⟩

theorem velu3_yQ {A B : ℤ} {xQ yQ : ℚ} (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ)
    (hQ : addOrderOf (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = 3) : yQ ≠ 0 := by
  intro h0
  have h2 : (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) + Point.some xQ yQ hQs = 0 :=
    Point.add_self_of_Y_eq (by rw [short_negY, h0, neg_zero])
  have : addOrderOf (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h2)
  rw [hQ] at this; norm_num at this

/-- **An integral model of Vélu's quotient** by one point `(x_Q, y_Q)` with `y_Q ≠ 0`: a change of variables
`(x, y) ↦ (u²x, u³y)`, `u = den x_Q · den y_Q`, from `E_{A'',B''}` with `A'', B''` integers. -/
theorem velu3_model (A B : ℤ) (S : Finset (ℚ × ℚ)) {xQ yQ : ℚ} (hS : S = {(xQ, yQ)}) :
    ∃ (A'' B'' : ℤ) (Cv : VariableChange ℚ), Cv • shortWeierstrass A'' B'' = (shortWeierstrass A B).veluQuotient S ∧
      Cv.r = 0 ∧ Cv.s = 0 ∧ Cv.t = 0 := by
  have hD : ((xQ.den * yQ.den : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨hXz, hYz⟩ := den_cast xQ yQ
  refine ⟨((xQ.den * yQ.den : ℕ) : ℤ) ^ 4 * A - 5 * (6 * (xQ.num * xQ.den * yQ.den ^ 2) ^ 2 +
      2 * ((xQ.den * yQ.den : ℕ) : ℤ) ^ 4 * A),
    ((xQ.den * yQ.den : ℕ) : ℤ) ^ 6 * B - 7 * (4 * (yQ.num * yQ.den ^ 2 * xQ.den ^ 3) ^ 2 +
      (xQ.num * xQ.den * yQ.den ^ 2) * (6 * (xQ.num * xQ.den * yQ.den ^ 2) ^ 2 +
        2 * ((xQ.den * yQ.den : ℕ) : ℤ) ^ 4 * A)),
    ⟨Units.mk0 _ hD, 0, 0, 0⟩, ?_, rfl, rfl, rfl⟩
  subst hS
  push_cast at hXz hYz hD
  ext
  · simp [shortWeierstrass, variableChange_a₁]
  · simp [shortWeierstrass, variableChange_a₂]
  · simp [shortWeierstrass, variableChange_a₃]
  · rw [variableChange_a₄, veluQuotient_a₄, veluTSum, Finset.sum_singleton]
    simp only [shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, veluT, veluGx, veluGy]
    push_cast
    rw [hXz]
    field_simp
    ring
  · rw [variableChange_a₆, veluQuotient_a₆, veluTSum, veluWSum, Finset.sum_singleton, Finset.sum_singleton]
    simp only [shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0, veluW, veluU, veluT, veluGx, veluGy,
      WeierstrassCurve.b₂]
    push_cast
    rw [hXz, hYz]
    field_simp
    ring

/-- **The `x`-map of the degree-3 map is the pair of forms** `velu3F`, `velu3G`. -/
theorem velu3_forms {A B A'' B'' : ℤ} {xQ yQ : ℚ} (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ)
    (hQ : addOrderOf (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = 3) {Cv : VariableChange ℚ}
    (hC : Cv • shortWeierstrass A'' B'' = (shortWeierstrass A B).veluQuotient
      ((shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2)))
    (hr : Cv.r = 0)
    (φ₀ : ShortWeierstrassPoint A B →+ ((shortWeierstrass A B).veluQuotient
      ((shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2))).toAffine.Point)
    (hker : φ₀.ker = AddSubgroup.zmultiples (Point.some xQ yQ hQs))
    (hφx : ∀ (x y : ℚ) (h : (shortWeierstrass A B).toAffine.Nonsingular x y),
      (.some x y h : ShortWeierstrassPoint A B) ∉ AddSubgroup.zmultiples (Point.some xQ yQ hQs) →
        ∃ h', φ₀ (.some x y h) = .some ((shortWeierstrass A B).veluX
          ((shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2)) x)
          ((shortWeierstrass A B).veluY ((shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2)) x y) h')
    {t u : ℚ} (hT : (shortWeierstrass A B).veluT xQ yQ = t) (hU : (shortWeierstrass A B).veluU xQ yQ = u)
    (hu0 : u ≠ 0) (φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'') (hφdef : φ = (vcHom hC).comp φ₀) :
    ∀ P, ∃ c : ℚ, c ≠ 0 ∧
      (fun j => (![binForm 3 (velu3F (Cv.u : ℚ) xQ t u), binForm 3 (velu3G xQ)] j).eval P.xRep) =
        c • (φ P).xRep := by
  have hS := velu3_S hQs
  have hD : (Cv.u : ℚ) ≠ 0 := Cv.u.ne_zero
  have hinj : ∀ R, vcHom hC R = 0 ↔ R = 0 := by
    intro R
    constructor
    · intro h0
      have : vcHom hC R = vcHom hC 0 := by rw [h0, map_zero]
      exact (Point.equivOfVariableChangeEq hC).injective this
    · intro h0; rw [h0, map_zero]
  have hk : φ.ker = AddSubgroup.zmultiples (Point.some xQ yQ hQs) := by
    rw [← hker]; ext P
    simp only [AddMonoidHom.mem_ker, hφdef, AddMonoidHom.coe_comp, Function.comp_apply, hinj]
  have hX : ∀ x, (shortWeierstrass A B).veluX ((shortWeierstrass A B).oddOrderSummingSet
      (Point.some xQ yQ hQs) (3 / 2)) x = x + (t / (x - xQ) + u / (x - xQ) ^ 2) := by
    intro x; rw [veluX, hS, Finset.sum_singleton, hT, hU]
  have hvc : ∀ z, Affine.vcX Cv z = (Cv.u : ℚ) ^ 2 * z := by intro z; simp [Affine.vcX, hr]
  intro P
  cases P with
  | zero =>
    refine ⟨(Cv.u : ℚ) ^ 2, pow_ne_zero 2 hD, ?_⟩
    rw [show (Point.zero : ShortWeierstrassPoint A B) = 0 from rfl, map_zero]
    funext j; fin_cases j <;>
      simp [Point.xRep, eval_binForm_of_eq _ _ (rfl : (![1, 0] : Fin 2 → ℚ) 1 = 0), velu3F_coeff, velu3G_coeff]
  | some x y h =>
    by_cases hm : (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples (Point.some xQ yQ hQs)
    · have hx := order3_x hQs hQ h hm
      have h0 : φ (.some x y h) = 0 := by rw [← AddMonoidHom.mem_ker, hk]; exact hm
      refine ⟨(Cv.u : ℚ) ^ 2 * u, mul_ne_zero (pow_ne_zero 2 hD) hu0, ?_⟩
      rw [h0]
      funext j; fin_cases j
      · simp only [Point.xRep, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one]
        rw [eval_binForm_of_ne (velu3F_natDegree hD).le _ (by simp), (velu3_eval _ xQ t u _).1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_pow, one_mul, hx]
        ring
      · simp only [Point.xRep, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_zero]
        rw [eval_binForm_of_ne (velu3G_natDegree xQ) _ (by simp), (velu3_eval (Cv.u : ℚ) xQ t u _).2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_pow, one_mul, hx]
        ring
    · have hx : x ≠ xQ := fun hx => hm (order3_mem hQs h hx)
      have hx' : x - xQ ≠ 0 := sub_ne_zero.mpr hx
      obtain ⟨h', e⟩ := hφx x y h hm
      obtain ⟨h'', e'⟩ := vcHom_some hC h'
      have hφP : φ (.some x y h) = .some _ _ h'' := by
        rw [hφdef, AddMonoidHom.coe_comp, Function.comp_apply, e, e']
      refine ⟨(x - xQ) ^ 2, pow_ne_zero 2 hx', ?_⟩
      rw [hφP]
      funext j; fin_cases j
      · simp only [Point.xRep, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        rw [eval_binForm_of_ne (velu3F_natDegree hD).le _ (by simp), (velu3_eval _ xQ t u _).1, hvc, hX]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_pow, one_mul]
        have key : (x - xQ) ^ 2 * (x + (t / (x - xQ) + u / (x - xQ) ^ 2)) =
            x ^ 3 - 2 * xQ * x ^ 2 + (xQ ^ 2 + t) * x + (u - t * xQ) := by
          field_simp; ring
        linear_combination (Cv.u : ℚ) ^ 2 * key.symm
      · simp only [Point.xRep, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one]
        rw [eval_binForm_of_ne (velu3G_natDegree xQ) _ (by simp), (velu3_eval (Cv.u : ℚ) xQ t u _).2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one, one_pow, one_mul]

/-- **Vélu of degree 3 on the family, with no hypothesis.** For a rational point `Q = (x_Q, y_Q)` of order 3 on
`E_{A,B}`, Vélu's map onto the quotient (`exists_veluPointHom_oddOrderSummingSet`), followed by the change of variables
onto an integral model `E_{A'',B''}` (`velu3_model`), is an additive map with kernel `⟨Q⟩` whose `x`-map is
`u²(x(x − x_Q)² + t(x − x_Q) + v) : (x − x_Q)²` (`t = 6x_Q² + 2A`, `v = 4y_Q²`), a pair of coprime forms of degree 3;
so `canon (φ P) = 3 · canon P` and `⟨φP, φR⟩ = 3⟨P, R⟩`. -/
theorem canon_velu3 {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) {xQ yQ : ℚ}
    (hQs : (shortWeierstrass A B).toAffine.Nonsingular xQ yQ)
    (hQ : addOrderOf (Point.some xQ yQ hQs : ShortWeierstrassPoint A B) = 3) :
    ∃ A'' B'' : ℤ, negCubicDiscr A'' B'' ≠ 0 ∧ ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'',
      φ.ker = AddSubgroup.zmultiples (Point.some xQ yQ hQs) ∧ (∀ P, canon (φ P) = 3 * canon P) ∧
        ∀ P R, pair (φ P) (φ R) = 3 * pair P R := by
  have := isElliptic_shortWeierstrass hd
  obtain ⟨φ₀, hker, hφx⟩ := odd_velu_point_hom hd Nat.prime_three (by norm_num) _ hQ
  have hS := velu3_S hQs
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = 6 * xQ ^ 2 + 2 * A := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = 4 * yQ ^ 2 := ⟨_, rfl⟩
  have hT : (shortWeierstrass A B).veluT xQ yQ = t := by
    rw [ht]; simp [veluT, veluGx, veluGy, shortWeierstrass]; ring
  have hU : (shortWeierstrass A B).veluU xQ yQ = u := by
    rw [hu]; simp [veluU, veluGy, shortWeierstrass]; ring
  have hyQ : yQ ≠ 0 := velu3_yQ hQs hQ
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hyQ)
  obtain ⟨A'', B'', Cv, hC, hr, -, -⟩ := velu3_model A B _ hS
  have hD : (Cv.u : ℚ) ≠ 0 := Cv.u.ne_zero
  have hΔV := veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq (shortWeierstrass A B) 1
    (Point.some xQ yQ hQs) (by rw [hQ])
  have h31 : (shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) 1 =
      (shortWeierstrass A B).oddOrderSummingSet (Point.some xQ yQ hQs) (3 / 2) := by
    rw [show (3 : ℕ) / 2 = 1 by norm_num]
  have hd'' : negCubicDiscr A'' B'' ≠ 0 := by
    intro h0
    apply hΔV
    rw [h31, ← hC, variableChange_Δ, short_Δ, h0]
    simp
  obtain ⟨φ, hφdef⟩ : ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'', φ = (vcHom hC).comp φ₀ :=
    ⟨_, rfl⟩
  have hinj : ∀ R, vcHom hC R = 0 ↔ R = 0 := by
    intro R
    constructor
    · intro h0
      have : vcHom hC R = vcHom hC 0 := by rw [h0, map_zero]
      exact (Point.equivOfVariableChangeEq hC).injective this
    · intro h0; rw [h0, map_zero]
  have hk : φ.ker = AddSubgroup.zmultiples (Point.some xQ yQ hQs) := by
    rw [← hker]; ext P
    simp only [AddMonoidHom.mem_ker, hφdef, AddMonoidHom.coe_comp, Function.comp_apply, hinj]
  have hφ := velu3_forms hQs hQ hC hr φ₀ hker hφx hT hU hu0 φ hφdef
  obtain ⟨hs, hp⟩ := canon_of_binForms_coprime hd hd'' φ (N := 3) (by norm_num) (velu3F_natDegree hD).le
    (velu3G_natDegree xQ) (velu3_coprime hD hu0) (Or.inl (velu3F_natDegree hD)) hφ
  exact ⟨A'', B'', hd'', φ, hk, fun P => by simpa using hs P, fun P R => by simpa using hp P R⟩

end Velu3

end RH.PlaneJoins

#print axioms RH.PlaneJoins.velu3F_natDegree
#print axioms RH.PlaneJoins.velu3G_natDegree
#print axioms RH.PlaneJoins.velu3F_coeff
#print axioms RH.PlaneJoins.velu3G_coeff
#print axioms RH.PlaneJoins.velu3_eval
#print axioms RH.PlaneJoins.velu3_coprime
#print axioms RH.PlaneJoins.den_cast
#print axioms RH.PlaneJoins.short_Δ
#print axioms RH.PlaneJoins.order3_x
#print axioms RH.PlaneJoins.order3_mem
#print axioms RH.PlaneJoins.velu3_S
#print axioms RH.PlaneJoins.velu3_yQ
#print axioms RH.PlaneJoins.velu3_model
#print axioms RH.PlaneJoins.velu3_forms
#print axioms RH.PlaneJoins.canon_velu3
