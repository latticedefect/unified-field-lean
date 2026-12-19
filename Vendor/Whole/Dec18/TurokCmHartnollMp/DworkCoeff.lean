import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.TraceCoeff
import Vendor.P2M.Theorems.Thm_FiniteFields_dwork_rationality_explicit

/-!
# Rational zeta series as power sums

The trace formula's shape for constant coefficients: a zeta series `Z` with `Z' = C Z` (the log-derivative is the
counting series) that is a ratio of polynomials with constant term `1` gives counts that are power sums of the inverse
roots. This file proves it for P2M's convention, where the counting series has `Nₙ` (the count over the degree-`n + 1`
extension) as its `n`-th coefficient.

* `counts_eq_of_mul_oneSubProd`: if `Z' = C Z` and `Z ∏_B (1 − bX) = ∏_A (1 − aX)`, then
  `Nₙ = ∑_B b^{n+1} − ∑_A a^{n+1}`.
* `poly_eq_prod_one_sub`: a complex polynomial with constant term `1` is `∏_{roots r} (1 − r⁻¹ X)`.
-/

namespace RH.DworkCoeff

open PowerSeries

section Field

variable {K : Type*} [Field K]

/-- `∏_{a ∈ s} (1 − aX)`. -/
noncomputable def oneSubProd (s : Multiset K) : K⟦X⟧ := (s.map fun a => (1 - C a * X : K⟦X⟧)).prod

/-- `∑_{m ≥ 0} (∑_{a ∈ s} a^{m+1}) X^m`. -/
noncomputable def powerSumSeries (s : Multiset K) : K⟦X⟧ := PowerSeries.mk fun m => (s.map (· ^ (m + 1))).sum

theorem constantCoeff_oneSubProd (s : Multiset K) : constantCoeff (oneSubProd s) = 1 := by
  rw [oneSubProd, map_multiset_prod, Multiset.map_map]
  simp

theorem oneSubProd_ne_zero (s : Multiset K) : oneSubProd s ≠ 0 := fun h => by
  simpa [h] using constantCoeff_oneSubProd s

/-- The geometric series: `(∑ a^{m+1} X^m)(1 − aX) = a`. -/
theorem mk_pow_succ_mul_one_sub (a : K) :
    (PowerSeries.mk fun m => a ^ (m + 1)) * (1 - C a * X : K⟦X⟧) = C a := by
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_C, mul_comm (C a) X, ← mul_assoc, coeff_mul_C, coeff_mk]
  rcases m with _ | m
  · simp
  · rw [coeff_succ_mul_X, coeff_mk, if_neg (Nat.succ_ne_zero m)]
    ring

theorem powerSumSeries_cons (a : K) (s : Multiset K) :
    powerSumSeries (a ::ₘ s) = (PowerSeries.mk fun m => a ^ (m + 1)) + powerSumSeries s := by
  ext m
  simp [powerSumSeries]

theorem derivative_oneSubProd (s : Multiset K) :
    d⁄dX K (oneSubProd s) = -(powerSumSeries s * oneSubProd s) := by
  induction s using Multiset.induction_on with
  | empty => ext m; simp [oneSubProd, powerSumSeries]
  | cons a s ih =>
    simp only [oneSubProd] at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, ih, powerSumSeries_cons]
    have hd : d⁄dX K (1 - C a * X : K⟦X⟧) = -C a := by
      rw [map_sub, Derivation.leibniz, derivative_C, derivative_X]
      simp
    rw [hd, smul_eq_mul, smul_eq_mul]
    linear_combination (s.map fun a => (1 - C a * X : K⟦X⟧)).prod * mk_pow_succ_mul_one_sub a

/-- **Logarithmic derivative**: if `Z' = c Z` and `Z ∏_B (1 − bX) = ∏_A (1 − aX)`, then `c = S_B − S_A`. -/
theorem eq_powerSumSeries_sub {Z c : K⟦X⟧} (hZ' : d⁄dX K Z = c * Z) {A B : Multiset K}
    (h : Z * oneSubProd B = oneSubProd A) : c = powerSumSeries B - powerSumSeries A := by
  have hd := congrArg (d⁄dX K) h
  rw [Derivation.leibniz, derivative_oneSubProd, derivative_oneSubProd, hZ', smul_eq_mul, smul_eq_mul] at hd
  have hz : (c - powerSumSeries B + powerSumSeries A) * (Z * oneSubProd B) = 0 := by
    linear_combination hd + powerSumSeries A * h
  rw [h] at hz
  have := (mul_eq_zero.mp hz).resolve_right (oneSubProd_ne_zero A)
  linear_combination this

/-- **Counts from a rational zeta series**: if `Z' = (∑ Nₙ Xⁿ) Z` and `Z ∏_B (1 − bX) = ∏_A (1 − aX)`, then
`Nₙ = ∑_B b^{n+1} − ∑_A a^{n+1}` for every `n`. -/
theorem counts_eq_of_mul_oneSubProd (N : ℕ → K) {Z : K⟦X⟧} (hZ' : d⁄dX K Z = PowerSeries.mk N * Z)
    {A B : Multiset K} (h : Z * oneSubProd B = oneSubProd A) (n : ℕ) :
    N n = (B.map (· ^ (n + 1))).sum - (A.map (· ^ (n + 1))).sum := by
  have hc := congrArg (coeff n) (eq_powerSumSeries_sub hZ' h)
  simpa [powerSumSeries] using hc

end Field

/-! ## 2. Polynomials with constant term `1` -/

/-- For nonzero `rᵢ`, `∏ (X − rᵢ) = (∏ −rᵢ) ∏ (1 − rᵢ⁻¹ X)`. -/
theorem prod_X_sub_C_eq (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r => (Polynomial.X - Polynomial.C r : Polynomial ℂ)).prod =
      Polynomial.C ((s.map fun r => -r).prod) *
        (s.map fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial ℂ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun r hr => hs r (Multiset.mem_cons_of_mem hr),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul]
    have e : (Polynomial.X - Polynomial.C a : Polynomial ℂ) =
        Polynomial.C (-a) * (1 - Polynomial.C a⁻¹ * Polynomial.X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ ha, Polynomial.C_neg,
        Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [e]
    ring

/-- **A complex polynomial with constant term `1` is `∏_{roots r} (1 − r⁻¹ X)`.** -/
theorem poly_eq_prod_one_sub (R : Polynomial ℂ) (h0 : R.eval 0 = 1) :
    R = (R.roots.map fun r => (1 - Polynomial.C r⁻¹ * Polynomial.X : Polynomial ℂ)).prod := by
  have hR : R ≠ 0 := fun h => by simp [h] at h0
  have hr0 : ∀ r ∈ R.roots, r ≠ 0 := fun r hr h => by
    rw [Polynomial.mem_roots hR, Polynomial.IsRoot.def, h, h0] at hr
    exact one_ne_zero hr
  have hfac := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))).symm
  rw [prod_X_sub_C_eq _ hr0, ← mul_assoc, ← Polynomial.C_mul] at hfac
  set c := R.leadingCoeff * (R.roots.map fun r => -r).prod
  have hc : c = 1 := by
    have := congrArg (Polynomial.eval 0) hfac
    rw [h0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map] at this
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, Multiset.map_const', Multiset.prod_replicate,
      one_pow, mul_one] at this
    exact this.symm
  rw [hc, Polynomial.C_1, one_mul] at hfac
  exact hfac

/-- The power series of `∏ (1 − bX)` is `oneSubProd`. -/
theorem coe_prod_one_sub (s : Multiset ℂ) :
    (((s.map fun r => (1 - Polynomial.C r * Polynomial.X : Polynomial ℂ)).prod : Polynomial ℂ) : ℂ⟦X⟧) =
      oneSubProd s := by
  rw [oneSubProd, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro r _
  simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-! ## 3. Dwork's rationality as an exponential sum -/

open RH.TraceCoeff

theorem _root_.RH.TraceCoeff.IsExpSum.of_eq {s t : ℕ → ℂ} (h : ∀ n, s n = t n) (hs : IsExpSum s) : IsExpSum t := by
  obtain ⟨r, c, l, hl⟩ := hs
  exact ⟨r, c, l, fun n => (h n).symm.trans (hl n)⟩

theorem _root_.RH.TraceCoeff.IsExpSum.neg {s : ℕ → ℂ} (hs : IsExpSum s) : IsExpSum fun n => -s n :=
  ((IsExpSum.const_mul_pow (-1) 1).mul hs).of_eq fun n => by ring

/-- `∑_{b ∈ B} b^{n+1}` is an exponential sum. -/
theorem isExpSum_multiset (B : Multiset ℂ) : IsExpSum fun n => (B.map (· ^ (n + 1))).sum := by
  induction B using Multiset.induction_on with
  | empty => exact IsExpSum.zero.of_eq fun n => by simp
  | cons b B ih =>
    exact ((IsExpSum.const_mul_pow b b).add ih).of_eq fun n => by
      rw [Multiset.map_cons, Multiset.sum_cons, pow_succ]; ring

theorem derivative_map_ℚℂ (φ : ℚ⟦X⟧) :
    d⁄dX ℂ (PowerSeries.map (algebraMap ℚ ℂ) φ) = PowerSeries.map (algebraMap ℚ ℂ) (d⁄dX ℚ φ) := by
  ext n
  simp [coeff_derivative]

theorem coe_map_ℚℂ (Q : Polynomial ℚ) :
    ((Q.map (algebraMap ℚ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) = PowerSeries.map (algebraMap ℚ ℂ) (Q : ℚ⟦X⟧) := by
  ext n
  simp

/-- A complex polynomial with constant term `1`, as a power series, is `oneSubProd` of its inverse roots. -/
theorem coe_eq_oneSubProd (R : Polynomial ℂ) (h0 : R.eval 0 = 1) :
    ((R : Polynomial ℂ) : ℂ⟦X⟧) = oneSubProd (R.roots.map (·⁻¹)) := by
  conv_lhs => rw [poly_eq_prod_one_sub R h0]
  rw [← coe_prod_one_sub, Multiset.map_map]
  rfl

open AlgebraicGeometry CategoryTheory in
/-- **Dwork in exponential-sum form**: the point counts over `Extension k p n` of a separated scheme of finite type
over a finite field `k` are an exponential sum in `n`. On the proof path it is the trace formula's shape for constant
coefficients, from P2M's `FiniteFields.dwork_rationality_explicit`. -/
theorem pointCount_isExpSum (k : Type) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme} (π : X ⟶ Spec (.of k)) (hπ : FiniteFields.Schemes.FiniteType π) (hsep : IsSeparated π) :
    IsExpSum fun n => (FiniteFields.pointCount_of_finiteType k p X π hπ n : ℂ) := by
  obtain ⟨P, Q, hQ0, -, hZ, hPQ⟩ := FiniteFields.dwork_rationality_explicit k p π hπ hsep
  set N : ℕ → ℕ := fun n => FiniteFields.pointCount_of_finiteType k p X π hπ n with hN
  set Z := FiniteFields.Dwork.separatedFiniteTypeZetaSeries k p π hπ
  set ZC := PowerSeries.map (algebraMap ℚ ℂ) Z
  have hZ' : d⁄dX ℂ ZC = PowerSeries.mk (fun n => (N n : ℂ)) * ZC := by
    rw [derivative_map_ℚℂ, hZ.2, map_mul]
    congr 1
  have hQC : (Q.map (algebraMap ℚ ℂ)).eval 0 = 1 := by rw [Polynomial.eval_zero_map, hQ0, map_one]
  have hP0 : P.eval 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hPQ
    rw [map_mul, hZ.1, mul_one, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hQ0] at this
    exact this.symm
  have hPC : (P.map (algebraMap ℚ ℂ)).eval 0 = 1 := by rw [Polynomial.eval_zero_map, hP0, map_one]
  have hrel : ZC * oneSubProd ((Q.map (algebraMap ℚ ℂ)).roots.map (·⁻¹)) =
      oneSubProd ((P.map (algebraMap ℚ ℂ)).roots.map (·⁻¹)) := by
    rw [← coe_eq_oneSubProd _ hQC, ← coe_eq_oneSubProd _ hPC, coe_map_ℚℂ, coe_map_ℚℂ, mul_comm, ← map_mul, hPQ]
  have hcount := counts_eq_of_mul_oneSubProd (fun n => (N n : ℂ)) hZ' hrel
  refine ((isExpSum_multiset ((Q.map (algebraMap ℚ ℂ)).roots.map (·⁻¹))).add
    (isExpSum_multiset ((P.map (algebraMap ℚ ℂ)).roots.map (·⁻¹))).neg).of_eq fun n => ?_
  have h := hcount n
  simp only at h
  rw [h]
  ring

/-! ## 4. The Weierstrass family -/

open Classical in
/-- The fibre system with its variables renamed to `Fin d`, `d = #FibreVar j`. -/
noncomputable def fibreSystemFin (k : Type) [Field k] (j : ℕ) :
    Finset (MvPolynomial (Fin (Fintype.card (FibreVar j))) k) :=
  (fibreSystem k j).image (MvPolynomial.rename (Fintype.equivFin (FibreVar j)))

/-- Renaming the variables does not change the solutions. -/
noncomputable def renameSolEquiv (k L : Type) [Field k] [Field L] [Algebra k L] (j : ℕ) :
    {v : Fin (Fintype.card (FibreVar j)) → L // ∀ g ∈ fibreSystemFin k j, MvPolynomial.aeval v g = 0} ≃
      {u : FibreVar j → L // ∀ g ∈ fibreSystem k j, MvPolynomial.aeval u g = 0} where
  toFun v := ⟨v.1 ∘ Fintype.equivFin _, fun g hg => by
    classical
    have := v.2 (MvPolynomial.rename (Fintype.equivFin _) g) (Finset.mem_image_of_mem _ hg)
    rwa [MvPolynomial.aeval_rename] at this⟩
  invFun u := ⟨u.1 ∘ (Fintype.equivFin _).symm, fun g hg => by
    classical
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hg
    rw [MvPolynomial.aeval_rename]
    have hc : (u.1 ∘ (Fintype.equivFin (FibreVar j)).symm) ∘ Fintype.equivFin (FibreVar j) = u.1 := by
      funext x; simp
    rw [hc]
    exact u.2 g0 hg0⟩
  left_inv v := by ext x; simp
  right_inv u := by ext x; simp

open AlgebraicGeometry CategoryTheory in
/-- **The fibre-power counts of the Weierstrass family are exponential sums** along `Extension (ZMod p) p n`: Dwork,
applied to the fibre system. -/
theorem fibreCount_isExpSum (p : ℕ) [Fact p.Prime] (j : ℕ) :
    IsExpSum fun n => (@fibreCount (FiniteFields.Extension (ZMod p) p n) _ (Fintype.ofFinite _)
      (Classical.decEq _) j : ℂ) := by
  classical
  set F := fibreSystemFin (ZMod p) j
  have hπ : FiniteFields.Schemes.FiniteType (FiniteFields.Dwork.affineZeroLocusHom (ZMod p) F) := by
    refine ⟨?_, ?_⟩
    · unfold FiniteFields.Dwork.affineZeroLocusHom FiniteFields.Dwork.affineZeroLocusScheme
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    · unfold FiniteFields.Dwork.affineZeroLocusHom FiniteFields.Dwork.affineZeroLocusScheme
      infer_instance
  have hsep : IsSeparated (FiniteFields.Dwork.affineZeroLocusHom (ZMod p) F) := by
    unfold FiniteFields.Dwork.affineZeroLocusHom FiniteFields.Dwork.affineZeroLocusScheme
    infer_instance
  refine (pointCount_isExpSum (ZMod p) p _ hπ hsep).of_eq fun n => ?_
  congr 1
  let _ : Fintype (FiniteFields.Extension (ZMod p) p n) := Fintype.ofFinite _
  unfold FiniteFields.pointCount_of_finiteType FiniteFields.pointCount
  rw [Nat.card_congr (FiniteFields.Dwork.affineZeroLocusExtensionPointEquiv (ZMod p) p F n)]
  let _ : Algebra (ZMod p) (FiniteFields.Extension (ZMod p) p n) :=
    FiniteField.instAlgebraExtension (ZMod p) p (n + 1)
  refine (Nat.card_congr (renameSolEquiv (ZMod p) (FiniteFields.Extension (ZMod p) p n) j)).trans ?_
  rw [← card_fibreSystem (k := ZMod p), Nat.card_eq_fintype_card]

/-- **Rationality with coefficients for `Sym^m`**: along `Extension (ZMod p) p n` (degree `n + 1`), the `Sym^m` point
sums of the Weierstrass family are exponential sums. On the proof path it is the trace formula's shape for the sheaves of
the tower node: the input that `RH.WeilOne.pointwise_purity` reads, now from Dwork. -/
theorem symSum_tower_isExpSum (p : ℕ) [Fact p.Prime] (m : ℕ) :
    IsExpSum fun n => (@symSumField (FiniteFields.Extension (ZMod p) p n) _ (Fintype.ofFinite _)
      (Classical.decEq _) m : ℂ) := by
  let _ : ∀ n, Fintype (FiniteFields.Extension (ZMod p) p n) := fun n => Fintype.ofFinite _
  let _ : ∀ n, DecidableEq (FiniteFields.Extension (ZMod p) p n) := fun n => Classical.decEq _
  refine symSum_isExpSum (fun n => FiniteFields.Extension (ZMod p) p n) p (fun n => ?_)
    (fibreCount_isExpSum p) m
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_zmod]

end RH.DworkCoeff
