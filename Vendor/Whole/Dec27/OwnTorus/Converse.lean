import Vendor.Whole.Dec27.OwnTorus.Overlap

/-!
# Nothing is lost: the dependence of the two slices is small exactly when the torus is pure

Tom, 2026-12-27: "go please", to one coupling for two volumes.

`purity_ge` bounds `1 − Z(4m)/Z(2m)²` by twice the dependence `dep` of two opposite points of the cycle. Here is the other direction, for a positive operator:

* **`dep_le_purity`**: `dep ≤ 2 √(2 (1 − Z(4m)/Z(2m)²))`.

So asking the two slices to be nearly independent asks no more than the purity of that torus at its own period, up to a square root. Proof: with `a = K_m/√Z(2m)` and `σ(x, z) = √(ρ(x) ρ(z))`, both of norm 1 in `L²`, `dep = ‖a² − σ²‖₁ ≤ 2 ‖a − σ‖₂`, and `⟨a, σ⟩` is at least the purity because
`K_{2m} ≤ Z(2m) σ` point by point and `a² ≤ a` as operators.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory RH.TransferOperator RH.OneBox YMCentre.Unrestricted

/-- A positive symmetric operator with `⟪f, T f⟫ ≤ s ‖f‖²` has `‖T f‖² ≤ s ⟪f, T f⟫`. -/
theorem sq_le_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) (hp : ∀ f, 0 ≤ inner ℝ f (T f)) {s : ℝ} (hs0 : 0 < s)
    (hb : ∀ f, inner ℝ f (T f) ≤ s * ‖f‖ ^ 2) (f : H) : ‖T f‖ ^ 2 ≤ s * inner ℝ f (T f) := by
  have h := hp (f - s⁻¹ • T f)
  have h1 : inner ℝ (T f) (T f) = ‖T f‖ ^ 2 := real_inner_self_eq_norm_sq _
  have h2 : inner ℝ f (T (T f)) = ‖T f‖ ^ 2 := by rw [← h1]; exact (hs f (T f)).symm
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h1, h2] at h
  simp only [conj_trivial] at h
  have h3 := hb (T f)
  have h4 : s⁻¹ * (s⁻¹ * inner ℝ (T f) (T (T f))) ≤ s⁻¹ * ‖T f‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hs0).le
    calc _ ≤ s⁻¹ * (s * ‖T f‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hs0).le
      _ = _ := by field_simp
  have h5 : s⁻¹ * ‖T f‖ ^ 2 ≤ inner ℝ f (T f) := by linarith
  calc ‖T f‖ ^ 2 = s * (s⁻¹ * ‖T f‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hs0.le

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- The form of a kernel is at most its Hilbert–Schmidt norm. -/
theorem form_le_hs (A : C(X × X, ℝ)) {Z : ℝ} (hZ : 0 < Z) (hA : ∫ p, A p ^ 2 ∂(μ.prod μ) = Z) (f : L2 μ) : inner ℝ f (kerOp μ A f) ≤ Real.sqrt Z * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hs : 0 < Real.sqrt Z := Real.sqrt_pos.2 hZ
  have hsq := Real.sq_sqrt hZ.le
  have hi : Integrable (fun x => f x ^ 2) μ := (Lp.memLp f).integrable_sq
  have h1 : ∫ x, f x ^ 2 ∂μ = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])
  have hi2 : Integrable (fun p : X × X => f p.1 ^ 2 * f p.2 ^ 2) (μ.prod μ) := hi.mul_prod hi
  have h2 : ∫ p, f p.1 ^ 2 * f p.2 ^ 2 ∂(μ.prod μ) = ‖f‖ ^ 2 * ‖f‖ ^ 2 := by rw [integral_prod_mul (fun x => f x ^ 2) (fun x => f x ^ 2), h1]
  have hiA : Integrable (fun p : X × X => A p ^ 2) (μ.prod μ) := cint (μ.prod μ) (A.continuous.pow 2)
  set r := ‖f‖ ^ 2 / Real.sqrt Z with hr
  have hr0 : 0 < r := div_pos hn hs
  rw [inner_kerOp]
  calc _ ≤ ∫ p, (r / 2 * A p ^ 2 + 1 / (2 * r) * (f p.1 ^ 2 * f p.2 ^ 2)) ∂(μ.prod μ) := by
        refine integral_mono (integrable_form μ A f f) ((hiA.const_mul _).add (hi2.const_mul _)) fun p => ?_
        show A p * (f p.1 * f p.2) ≤ r / 2 * A p ^ 2 + 1 / (2 * r) * (f p.1 ^ 2 * f p.2 ^ 2)
        have h : 0 ≤ (r * A p - f p.1 * f p.2) ^ 2 / (2 * r) := by positivity
        have e : (r * A p - f p.1 * f p.2) ^ 2 / (2 * r) = r / 2 * A p ^ 2 + 1 / (2 * r) * (f p.1 ^ 2 * f p.2 ^ 2) - A p * (f p.1 * f p.2) := by field_simp; ring
        linarith
    _ = r / 2 * Z + 1 / (2 * r) * (‖f‖ ^ 2 * ‖f‖ ^ 2) := by rw [integral_add (hiA.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul, hA, h2]
    _ = _ := by
        have e1 : r / 2 * Z = Real.sqrt Z * ‖f‖ ^ 2 / 2 := by
          rw [hr]; nth_rewrite 2 [← hsq]; field_simp
        have e2 : 1 / (2 * r) * (‖f‖ ^ 2 * ‖f‖ ^ 2) = Real.sqrt Z * ‖f‖ ^ 2 / 2 := by rw [hr]; field_simp
        rw [e1, e2]; ring

variable [μ.IsOpenPosMeasure] [Nonempty X] (hK0 : ∀ x y, 0 < K (x, y)) (hK : ∀ x y, K (x, y) = K (y, x))

include hK0 hK in
/-- **The dependence is bounded by the impurity.** -/
theorem dep_le_purity (m : ℕ) (hm : 1 ≤ m) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ (iter μ K (m - 1)) f)) :
    dep μ K m ≤ 2 * Real.sqrt (2 * (1 - trZ μ K (2 * (2 * m)) / trZ μ K (2 * m) ^ 2)) := by
  set A := iter μ K (m - 1) with hA
  set B := iter μ K (2 * m - 1) with hB
  set Z := trZ μ K (2 * m) with hZd
  set P := trZ μ K (2 * (2 * m)) / Z ^ 2 with hP
  have hZ : 0 < Z := trZ_pos' μ hK0 _
  have hs : 0 < Real.sqrt Z := Real.sqrt_pos.2 hZ
  have hsq := Real.sq_sqrt hZ.le
  have hA0 : ∀ p, 0 < A p := fun p => iter_pos' μ hK0 _ p.1 p.2
  have hB0 : ∀ p, 0 < B p := fun p => iter_pos' μ hK0 _ p.1 p.2
  have cρ := cont_margD μ K m
  have ρ0 : ∀ x, 0 < margD μ K m x := margD_pos μ hK0 m
  let q : C(X, ℝ) := ⟨fun x => Real.sqrt (margD μ K m x), cρ.sqrt⟩
  have q0 : ∀ x, 0 < q x := fun x => Real.sqrt_pos.2 (ρ0 x)
  have q2 : ∀ x, q x ^ 2 = margD μ K m x := fun x => Real.sq_sqrt (ρ0 x).le
  -- integrals over the pair
  have pr : ∀ F : X × X → ℝ, Continuous F → ∫ p, F p ∂(μ.prod μ) = ∫ x, ∫ z, F (x, z) ∂μ ∂μ := fun F hF => integral_prod F (cint (μ.prod μ) hF)
  have iA : ∫ p, A p ^ 2 ∂(μ.prod μ) = Z := by
    rw [pr (fun p => A p ^ 2) (A.continuous.pow 2)]
    simp only [hA, iter_sq μ hK m hm]; rfl
  have iB : ∫ p, B p ^ 2 ∂(μ.prod μ) = P * Z ^ 2 := by
    rw [pr (fun p => B p ^ 2) (B.continuous.pow 2), hP, div_mul_cancel₀ _ (pow_pos hZ 2).ne']
    simp only [hB, iter_sq μ hK (2 * m) (by omega)]; rfl
  have iσ : ∫ p : X × X, margD μ K m p.1 * margD μ K m p.2 ∂(μ.prod μ) = 1 := by rw [integral_prod_mul, margD_int μ hK0, one_mul]
  -- the state `√ρ`
  let Q : L2 μ := ContinuousMap.toLp 2 μ ℝ q
  have hQ : ∀ᵐ x ∂μ, Q x = q x := ContinuousMap.coeFn_toLp μ q
  have hform : ∀ k : C(X × X, ℝ), inner ℝ Q (kerOp μ k Q) = ∫ p, k p * (q p.1 * q p.2) ∂(μ.prod μ) := fun k => by
    rw [inner_kerOp]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ, Measure.quasiMeasurePreserving_snd.ae hQ] with p a b
    rw [a, b]
  -- `K_{2m} ≤ Z σ`
  have hBσ : ∀ p : X × X, B p ≤ Z * (q p.1 * q p.2) := fun p => by
    have h1 := (midSliceHellingerSq_bounds μ hK0 hK hm p.1 p.2).1
    have h2 := midSlice_bc_eq μ hK0 hK hm p.1 p.2
    rw [← iter_eq] at h2
    have hxx := hB0 (p.1, p.1); have hyy := hB0 (p.2, p.2)
    have h3 : B p / Real.sqrt (B (p.1, p.1) * B (p.2, p.2)) ≤ 1 := by
      have : B p / Real.sqrt (B (p.1, p.1) * B (p.2, p.2)) = 1 - midSliceHellingerSq μ K m p.1 p.2 := h2.symm
      rw [this]; linarith
    rw [div_le_one (Real.sqrt_pos.2 (mul_pos hxx hyy))] at h3
    refine h3.trans (le_of_eq ?_)
    show _ = Z * (Real.sqrt (B (p.1, p.1) / Z) * Real.sqrt (B (p.2, p.2) / Z))
    rw [← Real.sqrt_mul (div_pos hxx hZ).le, show B (p.1, p.1) / Z * (B (p.2, p.2) / Z) = (B (p.1, p.1) * B (p.2, p.2)) / Z ^ 2 by ring, Real.sqrt_div (mul_pos hxx hyy).le, Real.sqrt_sq hZ.le]
    field_simp
  have cq : Continuous fun p : X × X => q p.1 * q p.2 := (q.continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd)
  -- the overlap `c = ⟨a, σ⟩` is at least the purity
  set c := (∫ p, A p * (q p.1 * q p.2) ∂(μ.prod μ)) / Real.sqrt Z with hc
  have hPc : P ≤ c := by
    have hcomp : B = comp μ A A := by
      ext ⟨x, y⟩
      have h := RH.YmChainJoins.iter_add μ K (m - 1) (m - 1) x y
      rw [show m - 1 + (m - 1) + 1 = 2 * m - 1 by omega] at h
      exact h
    have hAs : ∀ x y, A (x, y) = A (y, x) := fun x y => RH.YmChainJoins.iter_symm μ K hK (m - 1) x y
    have hsym := kerOp_symm μ hAs
    have h1 := sq_le_form hsym hpos hs (form_le_hs μ A hZ iA) Q
    have h2 : inner ℝ Q (kerOp μ B Q) = ‖kerOp μ A Q‖ ^ 2 := by
      rw [hcomp, kerOp_comp, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
      exact (hsym Q (kerOp μ A Q)).symm
    have h3 : P * Z ≤ inner ℝ Q (kerOp μ B Q) := by
      rw [hform B]
      have h4 : ∫ p, B p ^ 2 / Z ∂(μ.prod μ) ≤ ∫ p, B p * (q p.1 * q p.2) ∂(μ.prod μ) :=
        integral_mono (cint (μ.prod μ) ((B.continuous.pow 2).div_const _)) (cint (μ.prod μ) (B.continuous.mul cq)) fun p => by
          show B p ^ 2 / Z ≤ B p * (q p.1 * q p.2)
          rw [div_le_iff₀ hZ, sq]
          calc B p * B p ≤ B p * (Z * (q p.1 * q p.2)) := mul_le_mul_of_nonneg_left (hBσ p) (hB0 p).le
            _ = _ := by ring
      rw [integral_div, iB] at h4
      calc P * Z = P * Z ^ 2 / Z := by field_simp
        _ ≤ _ := h4
    rw [h2] at h3
    rw [hform A] at h1
    have h5 : P * Z ≤ c * Z := by
      refine h3.trans (h1.trans (le_of_eq ?_))
      rw [hc]; nth_rewrite 3 [← hsq]; field_simp
    exact le_of_mul_le_mul_right h5 hZ
  -- the bound with a parameter
  have key : ∀ t : ℝ, 0 < t → dep μ K m ≤ t * (1 - P) + 2 / t := fun t ht => by
    have hd : dep μ K m = ∫ p : X × X, |jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2| ∂(μ.prod μ) := (pr _ (cont_gap μ K m)).symm
    have i1 : Integrable (fun p : X × X => A p ^ 2) (μ.prod μ) := cint (μ.prod μ) (A.continuous.pow 2)
    have i2 : Integrable (fun p : X × X => margD μ K m p.1 * margD μ K m p.2) (μ.prod μ) := cint (μ.prod μ) ((cρ.comp continuous_fst).mul (cρ.comp continuous_snd))
    have i3 : Integrable (fun p : X × X => A p * (q p.1 * q p.2)) (μ.prod μ) := cint (μ.prod μ) (A.continuous.mul cq)
    have hpt : ∀ p : X × X, |jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2| ≤
        (t / 2 + 1 / t) / Z * A p ^ 2 + (t / 2 + 1 / t) * (margD μ K m p.1 * margD μ K m p.2) + (-(t / Real.sqrt Z)) * (A p * (q p.1 * q p.2)) := fun p => by
      have e1 : jointD μ K m p.1 p.2 = (A p / Real.sqrt Z) ^ 2 := by rw [div_pow, hsq]; rfl
      have e2 : margD μ K m p.1 * margD μ K m p.2 = (q p.1 * q p.2) ^ 2 := by rw [mul_pow, q2, q2]
      have e3 : (t / 2 + 1 / t) / Z * A p ^ 2 = (t / 2 + 1 / t) * (A p / Real.sqrt Z) ^ 2 := by rw [div_pow, hsq]; ring
      have e4 : (-(t / Real.sqrt Z)) * (A p * (q p.1 * q p.2)) = -(t * (A p / Real.sqrt Z * (q p.1 * q p.2))) := by ring
      rw [e1, e2, e3, e4]
      have ha : 0 < A p / Real.sqrt Z := div_pos (hA0 p) hs
      have hσ : 0 < q p.1 * q p.2 := mul_pos (q0 _) (q0 _)
      generalize A p / Real.sqrt Z = a at *
      generalize q p.1 * q p.2 = σ at *
      have h1 : |a ^ 2 - σ ^ 2| = |a - σ| * (a + σ) := by rw [show a ^ 2 - σ ^ 2 = (a - σ) * (a + σ) by ring, abs_mul, abs_of_pos (add_pos ha hσ)]
      have h2 : |a - σ| * (a + σ) ≤ t / 2 * (a - σ) ^ 2 + 1 / (2 * t) * (a + σ) ^ 2 := by
        have h : 0 ≤ (t * |a - σ| - (a + σ)) ^ 2 / (2 * t) := by positivity
        have e : (t * |a - σ| - (a + σ)) ^ 2 / (2 * t) = t / 2 * |a - σ| ^ 2 + 1 / (2 * t) * (a + σ) ^ 2 - |a - σ| * (a + σ) := by field_simp; ring
        rw [e, sq_abs] at h; linarith
      have h3 : 1 / (2 * t) * (a + σ) ^ 2 ≤ 1 / t * (a ^ 2 + σ ^ 2) := by
        rw [show 1 / t * (a ^ 2 + σ ^ 2) = 1 / (2 * t) * (2 * (a ^ 2 + σ ^ 2)) by field_simp]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a - σ)]) (by positivity)
      rw [h1]
      calc _ ≤ _ := h2.trans (add_le_add_right h3 _)
        _ = _ := by ring
    rw [hd]
    calc _ ≤ _ := integral_mono (cint (μ.prod μ) (cont_gap μ K m)) (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)) hpt
      _ = (t / 2 + 1 / t) / Z * Z + (t / 2 + 1 / t) * 1 + (-(t / Real.sqrt Z)) * (c * Real.sqrt Z) := by
          have j1 := integral_add (μ := μ.prod μ) (f := fun p : X × X => (t / 2 + 1 / t) / Z * A p ^ 2 + (t / 2 + 1 / t) * (margD μ K m p.1 * margD μ K m p.2))
            (g := fun p => (-(t / Real.sqrt Z)) * (A p * (q p.1 * q p.2))) ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _)
          have j2 := integral_add (μ := μ.prod μ) (f := fun p : X × X => (t / 2 + 1 / t) / Z * A p ^ 2) (g := fun p => (t / 2 + 1 / t) * (margD μ K m p.1 * margD μ K m p.2)) (i1.const_mul _) (i2.const_mul _)
          refine j1.trans ?_
          rw [j2, integral_const_mul, integral_const_mul, integral_const_mul, iA, iσ, hc, div_mul_cancel₀ _ hs.ne']
      _ = t * (1 - c) + 2 / t := by field_simp; ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left (by linarith : 1 - c ≤ 1 - P) ht.le; linarith
  -- the best parameter
  rcases le_or_gt (1 - P) 0 with hw | hw
  · refine le_trans ?_ (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (2 * (1 - P)))
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h := key (2 / δ) (by positivity)
    have h1 : 2 / δ * (1 - P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
    have h2 : 2 / (2 / δ) = δ := by field_simp
    rw [h2] at h; linarith
  · set y := Real.sqrt (2 * (1 - P)) with hy
    have hy0 : 0 < y := Real.sqrt_pos.2 (by linarith)
    have hy2 : y ^ 2 = 2 * (1 - P) := Real.sq_sqrt (by linarith)
    have h := key (2 / y) (by positivity)
    have h1 : 2 / y * (1 - P) = y := by rw [show 1 - P = y ^ 2 / 2 by linarith]; field_simp
    have h2 : 2 / (2 / y) = y := by field_simp
    rw [h1, h2] at h; linarith

end RH.OwnTorus

end
