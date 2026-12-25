import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.IsogenyHeights3
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_isOddVeluSet_oddOrderSummingSet
import Vendor.FLT.P2M.Sol.S_WeierstrassCurve_exists_veluFunctionFieldHom_restrictAlong_placeOfPoint_eq

/-!
# Heights under isogenies, IV: Vélu of every odd prime degree with no hypothesis

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"; "yeah I wouldn't
just focus on 167 and brandt".

Continues `IsogenyHeights3` (degree 3) for every odd prime `p`. Wired from FLT, used by name:
* `veluXDenomPoly S = ∏_{R ∈ S} (X − x_R)`, `veluXClearedPoly W S = X·D² + Σ_R (t_R(X − x_R) + u_R) ∏_{R' ≠ R}(X − x_R')²`,
  `veluXClearedPoly_monic` (monic of degree `2|S| + 1`), `eval_veluXClearedPoly` (`N(x) = D(x)² · veluX S x` off the
  kernel), `kw_eval_veluXClearedPoly_ne_zero_of_mem` (`N(x_R) ≠ 0` at each root of `D`, from `IsOddVeluSet`), all in
  `P2MW.S_WeierstrassCurve_exists_veluFunctionFieldHom_restrictAlong_placeOfPoint_eq`;
* `WeierstrassCurve.isOddVeluSet_oddOrderSummingSet`, `veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq`,
  `exists_veluPointHom_oddOrderSummingSet` (through `odd_velu_point_hom`).

New here (the join):
* `veluOddF`, `veluOddG`, `veluOddF_natDegree`, `veluOddG_natDegree`, `veluOddF_coeff`, `veluOddG_coeff`,
  **`veluOdd_coprime`**: `veluX S` is the pair of coprime forms `u² N : D²` of degree `2|S| + 1`.
* `nsmul_ne_zero_of_lt`, `coords_inj`, `summing_some`, **`summing_card`** (`|S| = p / 2`), **`ker_x`**, **`mem_ker_of_x`**:
  the kernel `⟨Q⟩` in coordinates: a point is in `⟨Q⟩` iff its `x` is some `x_R`, `R ∈ S`.
* **`short_model`**: every curve `y² = x³ + a x + b` over `ℚ` has an integral model `E_{A'',B''}` (scale by
  `den a · den b`); so Vélu's quotient does.
* **`canon_velu_odd`**: for every odd prime `p`, every `E_{A,B}` and every rational point `Q` of order `p`: an additive
  `φ` onto an integral curve of the family with `ker φ = ⟨Q⟩`, `#ker φ = p`, `canon (φ P) = p · canon P`,
  `⟨φP, φR⟩ = p⟨P, R⟩`, with no hypothesis. `canon_velu3` is its case `p = 3`.
* **`isogeny_boost_rung_odd`**: the sentence of `isogeny_boost_rung` at degree `p`.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

section VeluOdd

open WeierstrassCurve WeierstrassCurve.Affine RH.MordellWeil Alpoge.Corollaries Polynomial
open P2MW.S_WeierstrassCurve_exists_veluFunctionFieldHom_restrictAlong_placeOfPoint_eq.WeierstrassCurve
  (veluXDenomPoly veluXClearedPoly veluXDenomPoly_monic natDegree_veluXDenomPoly eval_veluXClearedPoly
    veluXClearedPoly_monic kw_eval_veluXClearedPoly_ne_zero_of_mem)

/-! ## The two forms -/

/-- The numerator form: `u² · N`, `N = veluXClearedPoly W S`. -/
noncomputable def veluOddF (W : WeierstrassCurve ℚ) (D : ℚ) (S : Finset (ℚ × ℚ)) : ℚ[X] :=
  C (D ^ 2) * veluXClearedPoly W S

/-- The denominator form: `∏_{R ∈ S} (X − x_R)²`. -/
noncomputable def veluOddG (S : Finset (ℚ × ℚ)) : ℚ[X] := veluXDenomPoly S ^ 2

theorem veluOddF_natDegree (W : WeierstrassCurve ℚ) {D : ℚ} (hD : D ≠ 0) (S : Finset (ℚ × ℚ)) :
    (veluOddF W D S).natDegree = 2 * S.card + 1 := by
  rw [veluOddF, natDegree_C_mul (pow_ne_zero 2 hD), (veluXClearedPoly_monic W S).2]

theorem veluOddF_coeff (W : WeierstrassCurve ℚ) (D : ℚ) (S : Finset (ℚ × ℚ)) :
    (veluOddF W D S).coeff (2 * S.card + 1) = D ^ 2 := by
  rw [veluOddF, coeff_C_mul, ← (veluXClearedPoly_monic W S).2, (veluXClearedPoly_monic W S).1.coeff_natDegree,
    mul_one]

theorem veluOddG_natDegree (S : Finset (ℚ × ℚ)) : (veluOddG S).natDegree = 2 * S.card := by
  rw [veluOddG, natDegree_pow, natDegree_veluXDenomPoly]

theorem veluOddG_coeff (S : Finset (ℚ × ℚ)) : (veluOddG S).coeff (2 * S.card + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [veluOddG_natDegree]; omega)

theorem veluOddF_eval (W : WeierstrassCurve ℚ) (D : ℚ) (S : Finset (ℚ × ℚ)) (x : ℚ) :
    (veluOddF W D S).eval x = D ^ 2 * (veluXClearedPoly W S).eval x := by
  simp [veluOddF]

theorem veluOddG_eval (S : Finset (ℚ × ℚ)) (x : ℚ) : (veluOddG S).eval x = (veluXDenomPoly S).eval x ^ 2 := by
  simp [veluOddG]

theorem veluDen_eval_root (S : Finset (ℚ × ℚ)) {R : ℚ × ℚ} (hR : R ∈ S) : (veluXDenomPoly S).eval R.1 = 0 := by
  show (∏ P ∈ S, (X - C P.1)).eval R.1 = 0
  rw [eval_prod]
  exact Finset.prod_eq_zero hR (by simp)

theorem veluDen_eval_ne (S : Finset (ℚ × ℚ)) {x : ℚ} (hx : ∀ R ∈ S, x ≠ R.1) : (veluXDenomPoly S).eval x ≠ 0 := by
  show (∏ P ∈ S, (X - C P.1)).eval x ≠ 0
  rw [eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun R hR => by simpa [sub_eq_zero] using hx R hR

/-- **The two forms are coprime**: at each root `x_R` of the denominator the numerator is
`u² · u_R ∏_{R' ≠ R}(x_R − x_R')² ≠ 0` (`kw_eval_veluXClearedPoly_ne_zero_of_mem`). -/
theorem veluOdd_coprime {W : WeierstrassCurve ℚ} {S : Finset (ℚ × ℚ)} (hS : W.IsOddVeluSet S) {D : ℚ} (hD : D ≠ 0) :
    IsCoprime (veluOddF W D S) (veluOddG S) := by
  rw [veluOddF, veluOddG, isCoprime_mul_unit_left_left (isUnit_C.mpr (pow_ne_zero 2 hD).isUnit)]
  refine IsCoprime.pow_right ?_
  show IsCoprime _ (∏ P ∈ S, (X - C P.1))
  refine IsCoprime.prod_right fun R hR => ?_
  refine ((irreducible_X_sub_C R.1).coprime_iff_not_dvd.2 ?_).symm
  rw [dvd_iff_isRoot]
  exact kw_eval_veluXClearedPoly_ne_zero_of_mem W S hS hR

theorem eval_binForm_xy {N : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ N) (x : ℚ) :
    MvPolynomial.eval ![x, 1] (binForm N f) = f.eval x := by
  rw [eval_binForm_of_ne hf _ (by simp)]; simp

theorem eval_binForm_inf {N : ℕ} (f : ℚ[X]) : MvPolynomial.eval ![1, 0] (binForm N f) = f.coeff N := by
  rw [eval_binForm_of_eq _ _ (by simp)]; simp

/-! ## The kernel in coordinates -/

theorem nsmul_ne_zero_of_lt {G : Type*} [AddMonoid G] {Q : G} {p k : ℕ} (hQ : addOrderOf Q = p) (h1 : 1 ≤ k)
    (h2 : k < p) : k • Q ≠ 0 := by
  intro h
  have := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [hQ] at this
  have := Nat.le_of_dvd (by omega) this
  omega

theorem coords_inj {A B : ℤ} {T T' : ShortWeierstrassPoint A B} (h : T ≠ 0) (h' : T' ≠ 0)
    (e : T.coordsOrZero = T'.coordsOrZero) : T = T' := by
  cases T with
  | zero => exact (h rfl).elim
  | some x y hxy =>
    cases T' with
    | zero => exact (h' rfl).elim
    | some x' y' hxy' =>
      simp only [Point.coordsOrZero_some, Prod.mk.injEq] at e
      exact some_congr e.1 e.2

theorem summing_some {A B : ℤ} {Q : ShortWeierstrassPoint A B} {p : ℕ} (hQ : addOrderOf Q = p) {R : ℚ × ℚ}
    (hR : R ∈ (shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p / 2 ∧
      ∃ h : (shortWeierstrass A B).toAffine.Nonsingular R.1 R.2, k • Q = .some R.1 R.2 h := by
  obtain ⟨k, h1, h2, e⟩ := ((shortWeierstrass A B).mem_oddOrderSummingSet).mp hR
  have hne := nsmul_ne_zero_of_lt hQ h1 (by omega)
  refine ⟨k, h1, h2, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = k • Q := ⟨_, rfl⟩
  rw [← hT] at e hne ⊢
  cases T with
  | zero => exact (hne rfl).elim
  | some x y h =>
    simp only [Point.coordsOrZero_some] at e
    subst e
    exact ⟨h, rfl⟩

/-- **`|S| = (p − 1)/2`**: the points `kQ`, `1 ≤ k ≤ p/2`, are distinct and off `0`. -/
theorem summing_card {A B : ℤ} {Q : ShortWeierstrassPoint A B} {p : ℕ} (hQ : addOrderOf Q = p) :
    ((shortWeierstrass A B).oddOrderSummingSet Q (p / 2)).card = p / 2 := by
  have hinj : Set.InjOn (fun k : ℕ => (k • Q).coordsOrZero) (Finset.Icc 1 (p / 2) : Set ℕ) := by
    intro a ha b hb e
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have key : a • Q = b • Q :=
      coords_inj (nsmul_ne_zero_of_lt hQ ha.1 (by omega)) (nsmul_ne_zero_of_lt hQ hb.1 (by omega)) e
    exact nsmul_injOn_Iio_addOrderOf (show a < addOrderOf Q by rw [hQ]; omega)
      (show b < addOrderOf Q by rw [hQ]; omega) key
  have h := Finset.card_image_of_injOn hinj
  rw [Nat.card_Icc] at h
  rw [oddOrderSummingSet]
  convert h using 3; simp

/-- **A point of `⟨Q⟩` off `0` has the `x` of a point of `S`** (`kQ` or `(p − k)Q = −kQ`). -/
theorem ker_x {A B : ℤ} {Q : ShortWeierstrassPoint A B} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hQ : addOrderOf Q = p) {x y : ℚ} (h : (shortWeierstrass A B).toAffine.Nonsingular x y)
    (hm : (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples Q) :
    ∃ R ∈ (shortWeierstrass A B).oddOrderSummingSet Q (p / 2), R.1 = x := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hfin : IsOfFinAddOrder Q := addOrderOf_pos_iff.mp (by rw [hQ]; exact hp.pos)
  classical
  rw [hfin.mem_zmultiples_iff_mem_range_addOrderOf, hQ] at hm
  simp only [Finset.mem_image, Finset.mem_range] at hm
  obtain ⟨k, hk, e⟩ := hm
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_nsmul] at e
    exact (Point.some_ne_zero h) e.symm
  by_cases hkle : k ≤ p / 2
  · refine ⟨(k • Q).coordsOrZero, ((shortWeierstrass A B).mem_oddOrderSummingSet).mpr ⟨k, by omega, hkle, rfl⟩, ?_⟩
    rw [e]; rfl
  · have hj : (p - k) • Q = -(Point.some x y h) := by
      rw [← e, eq_neg_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel hk.le, ← hQ, addOrderOf_nsmul_eq_zero]
    refine ⟨((p - k) • Q).coordsOrZero, ((shortWeierstrass A B).mem_oddOrderSummingSet).mpr ⟨p - k, by omega, by omega, rfl⟩, ?_⟩
    rw [hj, Point.neg_some]; rfl

/-- **A point with the `x` of a point of `S` is in `⟨Q⟩`.** -/
theorem mem_ker_of_x {A B : ℤ} {Q : ShortWeierstrassPoint A B} {p : ℕ} (hQ : addOrderOf Q = p) {R : ℚ × ℚ}
    (hR : R ∈ (shortWeierstrass A B).oddOrderSummingSet Q (p / 2)) {x y : ℚ}
    (h : (shortWeierstrass A B).toAffine.Nonsingular x y) (hx : x = R.1) :
    (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples Q := by
  obtain ⟨k, -, -, hR', e⟩ := summing_some hQ hR
  have := order3_mem hR' h hx
  rw [← e] at this
  exact AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem_zmultiples Q k) this

/-! ## An integral model -/

/-- **Every `y² = x³ + a x + b` over `ℚ` has an integral model**: `(x, y) ↦ (u²x, u³y)`, `u = den a · den b`, from
`E_{A'',B''}`, `A'' = u⁴a`, `B'' = u⁶b`. -/
theorem short_model (V : WeierstrassCurve ℚ) (h1 : V.a₁ = 0) (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) :
    ∃ (A'' B'' : ℤ) (Cv : VariableChange ℚ), Cv • shortWeierstrass A'' B'' = V ∧
      Cv.r = 0 ∧ Cv.s = 0 ∧ Cv.t = 0 := by
  have hD : ((V.a₄.den * V.a₆.den : ℕ) : ℚ) ≠ 0 := by positivity
  have ea : (V.a₄.num : ℚ) = V.a₄ * V.a₄.den := (Rat.mul_den_eq_num V.a₄).symm
  have eb : (V.a₆.num : ℚ) = V.a₆ * V.a₆.den := (Rat.mul_den_eq_num V.a₆).symm
  have ha : (V.a₄.den : ℚ) ≠ 0 := by positivity
  have hb : (V.a₆.den : ℚ) ≠ 0 := by positivity
  refine ⟨V.a₄.num * V.a₄.den ^ 3 * V.a₆.den ^ 4, V.a₆.num * V.a₆.den ^ 5 * V.a₄.den ^ 6,
    ⟨Units.mk0 _ hD, 0, 0, 0⟩, ?_, rfl, rfl, rfl⟩
  ext
  · simp [shortWeierstrass, variableChange_a₁, h1]
  · simp [shortWeierstrass, variableChange_a₂, h2]
  · simp [shortWeierstrass, variableChange_a₃, h3]
  · rw [variableChange_a₄]
    simp only [shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0]
    push_cast
    rw [ea]
    field_simp
    ring
  · rw [variableChange_a₆]
    simp only [shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0]
    push_cast
    rw [eb]
    field_simp
    ring

/-! ## Vélu of every odd prime degree -/

/-- **Vélu of every odd prime degree on the family, with no hypothesis.** For every odd prime `p`, every `E_{A,B}` and
every rational point `Q` of order `p`, Vélu's map onto the quotient (`exists_veluPointHom_oddOrderSummingSet`)
followed by the change of variables onto an integral model `E_{A'',B''}` (`short_model`) is an additive map with
kernel `⟨Q⟩` of order `p`, whose `x`-map is the pair of coprime forms `u² N : D²` of degree `p` (`veluOdd_coprime`);
so `canon (φ P) = p · canon P` and `⟨φP, φR⟩ = p⟨P, R⟩` (`canon_of_binForms_coprime`). -/
theorem canon_velu_odd {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q : ShortWeierstrassPoint A B) (hQ : addOrderOf Q = p) :
    ∃ A'' B'' : ℤ, negCubicDiscr A'' B'' ≠ 0 ∧ ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'',
      φ.ker = AddSubgroup.zmultiples Q ∧ Nat.card φ.ker = p ∧ (∀ P, canon (φ P) = p * canon P) ∧
        ∀ P R, pair (φ P) (φ R) = p * pair P R := by
  have := isElliptic_shortWeierstrass hd
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  set S := (shortWeierstrass A B).oddOrderSummingSet Q (p / 2) with hSdef
  obtain ⟨φ₀, hker, hφx⟩ := odd_velu_point_hom hd hp hp2 Q hQ
  have hset : (shortWeierstrass A B).IsOddVeluSet S := isOddVeluSet_oddOrderSummingSet hp hp2 hQ (by omega)
  have hcard : S.card = p / 2 := summing_card hQ
  obtain ⟨A'', B'', Cv, hC, hr, -, -⟩ := short_model ((shortWeierstrass A B).veluQuotient S) rfl rfl rfl
  have hD : (Cv.u : ℚ) ≠ 0 := Cv.u.ne_zero
  have hΔV : ((shortWeierstrass A B).veluQuotient S).Δ ≠ 0 :=
    veluQuotient_oddOrderSummingSet_discriminant_ne_zero_of_addOrderOf_eq (shortWeierstrass A B) (p / 2) Q
      (by rw [hQ]; omega)
  have hd'' : negCubicDiscr A'' B'' ≠ 0 := by
    intro h0
    apply hΔV
    rw [← hC, variableChange_Δ, short_Δ, h0]
    simp
  have hdeg : 2 * S.card + 1 = p := by omega
  obtain ⟨φ, hφdef⟩ : ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'', φ = (vcHom hC).comp φ₀ :=
    ⟨_, rfl⟩
  have hinj : ∀ R, vcHom hC R = 0 ↔ R = 0 := by
    intro R
    constructor
    · intro h0
      have : vcHom hC R = vcHom hC 0 := by rw [h0, map_zero]
      exact (Point.equivOfVariableChangeEq hC).injective this
    · intro h0; rw [h0, map_zero]
  have hk : φ.ker = AddSubgroup.zmultiples Q := by
    rw [← hker]; ext P
    simp only [AddMonoidHom.mem_ker, hφdef, AddMonoidHom.coe_comp, Function.comp_apply, hinj]
  obtain ⟨F, hF⟩ : ∃ F, F = veluOddF (shortWeierstrass A B) (Cv.u : ℚ) S := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = veluOddG S := ⟨_, rfl⟩
  have hFdeg : F.natDegree = p := by rw [hF, veluOddF_natDegree _ hD, hdeg]
  have hGdeg : G.natDegree ≤ p := by rw [hG, veluOddG_natDegree]; omega
  have hFc : F.coeff p = (Cv.u : ℚ) ^ 2 := by rw [hF, ← hdeg, veluOddF_coeff]
  have hGc : G.coeff p = 0 := by rw [hG, ← hdeg]; exact veluOddG_coeff S
  have hc : IsCoprime F G := by rw [hF, hG]; exact veluOdd_coprime hset hD
  have hFev : ∀ x, F.eval x = (Cv.u : ℚ) ^ 2 * (veluXClearedPoly (shortWeierstrass A B) S).eval x := by
    intro x; rw [hF, veluOddF_eval]
  have hGev : ∀ x, G.eval x = (veluXDenomPoly S).eval x ^ 2 := by
    intro x; rw [hG, veluOddG_eval]
  have hev : ∀ x : ℚ, (fun j => (![binForm p F, binForm p G] j).eval ![x, 1]) = ![F.eval x, G.eval x] := by
    intro x; funext j; fin_cases j
    · exact eval_binForm_xy hFdeg.le x
    · exact eval_binForm_xy hGdeg x
  have hev0 : (fun j => (![binForm p F, binForm p G] j).eval ![1, 0]) = ![F.coeff p, G.coeff p] := by
    funext j; fin_cases j
    · exact eval_binForm_inf F
    · exact eval_binForm_inf G
  have hvc : ∀ z, Affine.vcX Cv z = (Cv.u : ℚ) ^ 2 * z := by intro z; simp [Affine.vcX, hr]
  have hφ : ∀ P, ∃ c : ℚ, c ≠ 0 ∧ (fun j => (![binForm p F, binForm p G] j).eval P.xRep) = c • (φ P).xRep := by
    intro P
    cases P with
    | zero =>
      refine ⟨(Cv.u : ℚ) ^ 2, pow_ne_zero 2 hD, ?_⟩
      rw [show (Point.zero : ShortWeierstrassPoint A B) = 0 from rfl, map_zero,
        show (0 : ShortWeierstrassPoint A B).xRep = ![1, 0] from rfl,
        show (0 : ShortWeierstrassPoint A'' B'').xRep = ![1, 0] from rfl, hev0, hFc, hGc]
      funext j; fin_cases j <;> simp
    | some x y h =>
      rw [show (Point.some x y h : ShortWeierstrassPoint A B).xRep = ![x, 1] from rfl, hev]
      by_cases hm : (Point.some x y h : ShortWeierstrassPoint A B) ∈ AddSubgroup.zmultiples Q
      · obtain ⟨R, hR, hRx⟩ := ker_x hp hp2 hQ h hm
        have h0 : φ (.some x y h) = 0 := by rw [← AddMonoidHom.mem_ker, hk]; exact hm
        have hN : (veluXClearedPoly (shortWeierstrass A B) S).eval x ≠ 0 := by
          rw [← hRx]; exact kw_eval_veluXClearedPoly_ne_zero_of_mem _ S hset hR
        have hG0 : G.eval x = 0 := by rw [hGev, ← hRx, veluDen_eval_root S hR]; simp
        refine ⟨(Cv.u : ℚ) ^ 2 * (veluXClearedPoly (shortWeierstrass A B) S).eval x,
          mul_ne_zero (pow_ne_zero 2 hD) hN, ?_⟩
        rw [h0, show (0 : ShortWeierstrassPoint A'' B'').xRep = ![1, 0] from rfl]
        funext j; fin_cases j <;> simp [hFev, hG0]
      · have hx : ∀ R ∈ S, x ≠ R.1 := fun R hR e => hm (mem_ker_of_x hQ hR h e)
        obtain ⟨h', e⟩ := hφx x y h hm
        obtain ⟨h'', e'⟩ := vcHom_some hC h'
        have hφP : φ (.some x y h) = .some _ _ h'' := by
          rw [hφdef, AddMonoidHom.coe_comp, Function.comp_apply, e, e']
        refine ⟨(veluXDenomPoly S).eval x ^ 2, pow_ne_zero 2 (veluDen_eval_ne S hx), ?_⟩
        rw [hφP]
        have hxR : (Point.some _ _ h'' : ShortWeierstrassPoint A'' B'').xRep =
            ![Affine.vcX Cv ((shortWeierstrass A B).veluX S x), 1] := rfl
        rw [hxR, hvc]
        funext j; fin_cases j
        · simp [hFev, eval_veluXClearedPoly (shortWeierstrass A B) S hx]; ring
        · simp [hGev]
  obtain ⟨hs, hpair⟩ := canon_of_binForms_coprime hd hd'' φ (N := p) hp.ne_zero hFdeg.le hGdeg hc (Or.inl hFdeg) hφ
  refine ⟨A'', B'', hd'', φ, hk, ?_, hs, hpair⟩
  rw [hk, Nat.card_zmultiples, hQ]

/-! ## The plane and the form at degree `p` -/

/-- **The Kneser step and the `p`-isogeny, side by side.** At an odd prime `p` the step's boost has rapidity
`log p = ½ log p²` and multiplication by `p` scales `canon` by `p²` (`canon_step_rung`); Vélu's `p`-isogeny `φ` with
kernel `⟨Q⟩` of order `p` (`canon_velu_odd`) scales the Mordell–Weil form by `p`; and for any `ψ` with `ψ ∘ φ = [p]`
(a dual) the composite scales `canon` by `p²`, the rung `q = p²` of the step. -/
theorem isogeny_boost_rung_odd {A B : ℤ} (hd : negCubicDiscr A B ≠ 0) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (Q : ShortWeierstrassPoint A B) (hQ : addOrderOf Q = p) :
    (∀ P : ShortWeierstrassPoint A B, canon ((p : ℤ) • P) = (p : ℝ) ^ 2 * canon P) ∧
      Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) / 2 ∧
      ∃ A'' B'' : ℤ, negCubicDiscr A'' B'' ≠ 0 ∧ ∃ φ : ShortWeierstrassPoint A B →+ ShortWeierstrassPoint A'' B'',
        φ.ker = AddSubgroup.zmultiples Q ∧ Nat.card φ.ker = p ∧ (∀ P, canon (φ P) = p * canon P) ∧
        (∀ P R, pair (φ P) (φ R) = p * pair P R) ∧
        ∀ ψ : ShortWeierstrassPoint A'' B'' →+ ShortWeierstrassPoint A B, (∀ P, ψ (φ P) = (p : ℤ) • P) →
          ∀ P, canon (ψ (φ P)) = (p : ℝ) ^ 2 * canon P := by
  obtain ⟨h1, -, -, -, h5⟩ := canon_step_rung hd p hp2 (V := ℚ)
  obtain ⟨A'', B'', hd'', φ, hk, hcard, hs, hpair⟩ := canon_velu_odd hd (Fact.out : p.Prime) hp2 Q hQ
  exact ⟨h1, h5, A'', B'', hd'', φ, hk, hcard, hs, hpair, fun ψ hψ P => by rw [hψ, h1]⟩

end VeluOdd

end RH.PlaneJoins

#print axioms RH.PlaneJoins.veluOddF_natDegree
#print axioms RH.PlaneJoins.veluOddF_coeff
#print axioms RH.PlaneJoins.veluOddG_natDegree
#print axioms RH.PlaneJoins.veluOddG_coeff
#print axioms RH.PlaneJoins.veluOddF_eval
#print axioms RH.PlaneJoins.veluOddG_eval
#print axioms RH.PlaneJoins.veluDen_eval_root
#print axioms RH.PlaneJoins.veluDen_eval_ne
#print axioms RH.PlaneJoins.veluOdd_coprime
#print axioms RH.PlaneJoins.eval_binForm_xy
#print axioms RH.PlaneJoins.eval_binForm_inf
#print axioms RH.PlaneJoins.nsmul_ne_zero_of_lt
#print axioms RH.PlaneJoins.coords_inj
#print axioms RH.PlaneJoins.summing_some
#print axioms RH.PlaneJoins.summing_card
#print axioms RH.PlaneJoins.ker_x
#print axioms RH.PlaneJoins.mem_ker_of_x
#print axioms RH.PlaneJoins.short_model
#print axioms RH.PlaneJoins.canon_velu_odd
#print axioms RH.PlaneJoins.isogeny_boost_rung_odd
