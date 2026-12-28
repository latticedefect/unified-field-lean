import Vendor.Whole.Dec27.PastExtremal.Serre
import Vendor.Whole.Dec14.GapSurvival.GapSurvival

/-!
# Serre's moments from the traces of the Hecke polynomials

Tom, 2026-12-27: "okay chase and prove this", "Build them".

`Serre.lean` reduced `NetworkDense` to `SerreMoments`: the normalized spectra of a sequence of Ramanujan networks of degree
`q` have Serre's law in the limit. Here that limit is reduced to one statement about traces, the form in which Eichler's
trace formula speaks:

* **`trace_heckeMat_eq_sum`**: for a symmetric real matrix `A`, the trace of the Hecke polynomial `p_k(A)`
  (`RH.GapSurvival.heckeMat`: `p₀ = 1`, `p₁ = A`, `p_{k+2} = A p_{k+1} − q p_k`) is `Σᵢ p_k(λᵢ)`, by the spectral theorem
  (`heckeMat_conj`, `heckeMat_diagonal`).
* **`sum_heckePow_netEig`**: for a network, `Σᵢ p_k(netEigᵢ) = Tr p_k(count)`: the symmetrized step is the count matrix
  conjugated by the diagonal of `√mass` (`symStep_eq_conj`).
* **`hPoly`**: `p_k(2√q t)` as a polynomial in `t`, of degree `k` and leading coefficient `(2√q)^k` (`hPoly_degree`); so
  the moment limit for each `p_k` gives it for every polynomial (`momentLim_of_hPoly`).
* **`vac_small`**: the eigenvalues at a point `a > 1` outside the law's support are `o(h)`, from the even moments
  (`planch_pow_le`: the law's `2n`-th moment is at most `1`).
* **`serreMoments_of_trace`**: if `Tr p_k(count)/h → 1` for even `k` and `→ 0` for odd `k` (the law's values,
  `RH.HeckeAngleLaw.average_heckePow`), then `SerreMoments q`. The vacuum `q + 1` sits at `(q + 1)/2√q > 1`.

**Triviality check.** The hypothesis is about the traces of the actual count matrices, and nothing is assumed about the
eigenvalues. Eichler's trace formula gives `Tr p_k = h·[k even] + O(1)` with `h → ∞`; that is the arithmetic input, and it
is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real Filter Topology Matrix YangMills RH.GapSurvival RH.BoostRotation Polynomial

/-! ## Hecke polynomials of a matrix -/

/-- **Conjugation commutes with the Hecke polynomials.** -/
theorem heckeMat_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (q : R)
    (T P Q : Matrix ι ι R) (hQP : Q * P = 1) (hPQ : P * Q = 1) (k : ℕ) :
    heckeMat q (P * T * Q) k = P * heckeMat q T k * Q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckeMat, hPQ]
    | 1, _ => simp [heckeMat]
    | k + 2, ih =>
      simp only [heckeMat]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have e : P * T * Q * (P * heckeMat q T (k + 1) * Q) = P * (T * heckeMat q T (k + 1)) * Q := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **On a diagonal matrix the Hecke polynomial acts entry by entry.** -/
theorem heckeMat_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (d : ι → ℝ) (k : ℕ) :
    heckeMat q (diagonal d) k = diagonal fun i => heckePow q (d i) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckeMat, heckePow]
    | 1, _ => simp [heckeMat, heckePow]
    | k + 2, ih =>
      simp only [heckeMat, heckePow]
      rw [ih (k + 1) (by omega), ih k (by omega), diagonal_mul_diagonal, ← diagonal_smul, ← diagonal_sub]
      congr 1

/-- **The trace of a Hecke polynomial is the sum over the eigenvalues**, for a symmetric real matrix. -/
theorem trace_heckeMat_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (q : ℝ) (k : ℕ) : (heckeMat q A k).trace = ∑ i, heckePow q (hA.eigenvalues i) k := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U := hA.eigenvectorUnitary
  have h1 : (heckeMat q A k).trace =
      (heckeMat q ((U : Matrix ι ι ℝ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U : Matrix ι ι ℝ)) k).trace :=
    congrArg (fun M => (heckeMat q M k).trace) hspec
  rw [h1, heckeMat_conj q _ _ _ (Unitary.coe_star_mul_self U) (Unitary.coe_mul_star_self U), heckeMat_diagonal,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  simp [RCLike.ofReal_real_eq_id]

/-- The count matrix of a family, over `ℝ`. -/
def cntMat {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : Matrix ι ι ℝ := fun i j => (F.count i j : ℝ)

/-- **The symmetrized step is the count matrix conjugated by the masses.** -/
theorem symStep_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) :
    symStep F = diagonal (fun i => √(F.mass i)) * cntMat F * diagonal (fun i => (√(F.mass i))⁻¹) := by
  ext i j
  simp [symStep, cntMat, diagonal_mul, mul_diagonal, div_eq_mul_inv]

/-- **The spectral sum of a Hecke polynomial is the trace of the counts' Hecke polynomial.** -/
theorem sum_heckePow_netEig {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι) (q : ℝ) (k : ℕ) :
    ∑ i, heckePow q (netEig F i) k = (heckeMat q (cntMat F) k).trace := by
  have hQP : diagonal (fun i => (√(F.mass i))⁻¹) * diagonal (fun i => √(F.mass i)) = 1 := by
    rw [diagonal_mul_diagonal]
    conv_rhs => rw [← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (sqrt_mass_pos F i).ne'
  have hPQ : diagonal (fun i => √(F.mass i)) * diagonal (fun i => (√(F.mass i))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    conv_rhs => rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sqrt_mass_pos F i).ne'
  unfold netEig
  rw [← trace_heckeMat_eq_sum (symStep_isHermitian F), symStep_eq_conj, heckeMat_conj q _ _ _ hQP hPQ,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-! ## The Hecke polynomials in the law's variable -/

/-- `p_k(2√q t)`, the Hecke polynomial in the law's variable `t = λ/2√q`. -/
def hPoly (q : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (2 * √q) * X
  | k + 2 => C (2 * √q) * X * hPoly q (k + 1) - C q * hPoly q k

theorem hPoly_eval (q t : ℝ) (k : ℕ) : (hPoly q k).eval t = heckePow q (2 * √q * t) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [hPoly, heckePow]
    | 1, _ => simp [hPoly, heckePow]
    | k + 2, ih =>
      simp only [hPoly, heckePow, eval_sub, eval_mul, eval_C, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- **`p_k(2√q t)` has degree `k` and leading coefficient `(2√q)^k`.** -/
theorem hPoly_degree (q : ℝ) (hq : 0 < q) (k : ℕ) :
    (hPoly q k).natDegree = k ∧ (hPoly q k).leadingCoeff = (2 * √q) ^ k := by
  have hc : (2 * √q) ≠ 0 := by positivity
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [hPoly]
    | 1, _ =>
      refine ⟨?_, ?_⟩
      · show (C (2 * √q) * X).natDegree = 1
        exact natDegree_C_mul_X _ hc
      · show (C (2 * √q) * X).leadingCoeff = (2 * √q) ^ 1
        rw [leadingCoeff_C_mul_X, pow_one]
    | k + 2, ih =>
      obtain ⟨d1, l1⟩ := ih (k + 1) (by omega)
      obtain ⟨d0, -⟩ := ih k (by omega)
      have hne1 : (C (2 * √q) * X : ℝ[X]).leadingCoeff * (hPoly q (k + 1)).leadingCoeff ≠ 0 := by
        rw [leadingCoeff_C_mul_X, l1]
        exact mul_ne_zero hc (pow_ne_zero _ hc)
      have dA : (C (2 * √q) * X * hPoly q (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul' hne1, natDegree_C_mul_X _ hc, d1]
        ring
      have lA : (C (2 * √q) * X * hPoly q (k + 1)).leadingCoeff = (2 * √q) ^ (k + 2) := by
        rw [leadingCoeff_mul' hne1, leadingCoeff_C_mul_X, l1]
        ring
      have dB : (C q * hPoly q k).natDegree < k + 2 :=
        lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [d0]; omega)
      have hlt : (C q * hPoly q k).natDegree < (C (2 * √q) * X * hPoly q (k + 1)).natDegree := by
        rw [dA]
        exact dB
      refine ⟨?_, ?_⟩
      · show (C (2 * √q) * X * hPoly q (k + 1) - C q * hPoly q k).natDegree = k + 2
        rw [natDegree_sub_eq_left_of_natDegree_lt hlt, dA]
      · show (C (2 * √q) * X * hPoly q (k + 1) - C q * hPoly q k).leadingCoeff = (2 * √q) ^ (k + 2)
        rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), lA]

/-! ## Moment limits -/

/-- **The moment limit for one polynomial**: `(1/h) Σᵢ P(xᵢ) → ∫ P dμ_q`. -/
def MomentLim {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ) (q : ℝ) (P : ℝ[X]) : Prop :=
  Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, P.eval (x j i)) atTop (𝓝 (planch q fun t => P.eval t))

theorem planch_poly_integrable {q : ℝ} (hq : 1 < q) (P : ℝ[X]) :
    IntervalIntegrable (fun θ => P.eval (cos θ) * RH.HeckeAngleLaw.plancherel q θ) MeasureTheory.volume 0 π :=
  (planch_integrand_continuous hq P.continuous).intervalIntegrable _ _

theorem planch_add {q : ℝ} (hq : 1 < q) (P Q : ℝ[X]) :
    planch q (fun t => (P + Q).eval t) = planch q (fun t => P.eval t) + planch q (fun t => Q.eval t) := by
  unfold planch
  rw [← intervalIntegral.integral_add (planch_poly_integrable hq P) (planch_poly_integrable hq Q)]
  congr 1
  funext θ
  beta_reduce
  rw [eval_add]
  ring

theorem planch_smul (q c : ℝ) (P : ℝ[X]) :
    planch q (fun t => (c • P).eval t) = c * planch q (fun t => P.eval t) := by
  unfold planch
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  beta_reduce
  rw [eval_smul, smul_eq_mul]
  ring

theorem momentLim_add {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ) {q : ℝ} (hq : 1 < q) {P Q : ℝ[X]}
    (hP : MomentLim x q P) (hQ : MomentLim x q Q) : MomentLim x q (P + Q) := by
  unfold MomentLim at *
  rw [planch_add hq]
  refine (hP.add hQ).congr fun j => ?_
  simp only [eval_add, Finset.sum_add_distrib, mul_add]

theorem momentLim_smul {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ) {q : ℝ} (c : ℝ) {P : ℝ[X]}
    (hP : MomentLim x q P) : MomentLim x q (c • P) := by
  unfold MomentLim at *
  rw [planch_smul]
  refine (hP.const_mul c).congr fun j => ?_
  simp only [eval_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The Hecke polynomials span**: the moment limit for every `p_k(2√q t)` gives it for every polynomial. -/
theorem momentLim_of_hPoly {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ) {q : ℝ} (hq : 1 < q)
    (h : ∀ k, MomentLim x q (hPoly q k)) (P : ℝ[X]) : MomentLim x q P := by
  have hq0 : 0 < q := by linarith
  have hc : (2 * √q) ≠ 0 := by positivity
  suffices H : ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree ≤ n → MomentLim x q P from H _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [eq_C_of_natDegree_le_zero hP]
    have e : C (P.coeff 0) = P.coeff 0 • hPoly q 0 := by
      show C (P.coeff 0) = P.coeff 0 • (1 : ℝ[X])
      rw [smul_eq_C_mul, mul_one]
    rw [e]
    exact momentLim_smul x _ (h 0)
  | succ n ih =>
    intro P hP
    obtain ⟨dH, lH⟩ := hPoly_degree q hq0 (n + 1)
    have hQ : (P - (P.coeff (n + 1) / (2 * √q) ^ (n + 1)) • hPoly q (n + 1)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_ge (n + 1) N with h1 | h1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1),
          coeff_eq_zero_of_natDegree_lt (p := hPoly q (n + 1)) (by rw [dH]; exact h1)]
        ring
      · have hN1 : N = n + 1 := by omega
        subst hN1
        have e : (hPoly q (n + 1)).coeff (n + 1) = (2 * √q) ^ (n + 1) := by
          rw [← lH, leadingCoeff, dH]
        rw [e, div_mul_cancel₀ _ (pow_ne_zero _ hc), sub_self]
    have e : P = (P - (P.coeff (n + 1) / (2 * √q) ^ (n + 1)) • hPoly q (n + 1)) +
        (P.coeff (n + 1) / (2 * √q) ^ (n + 1)) • hPoly q (n + 1) := (sub_add_cancel _ _).symm
    rw [e]
    exact momentLim_add x hq (ih _ hQ) (momentLim_smul x _ (h (n + 1)))

/-! ## The vacuum is negligible -/

/-- **The law's even moments are at most `1`.** -/
theorem planch_pow_le {q : ℝ} (hq : 1 < q) (n : ℕ) : planch q (fun t => t ^ (2 * n)) ≤ 1 := by
  unfold planch
  rw [← RH.HeckeAngleLaw.plancherel_mass hq]
  apply intervalIntegral.integral_mono_on pi_pos.le
  · exact (planch_integrand_continuous hq (continuous_pow (2 * n))).intervalIntegrable _ _
  · exact (plancherel_continuous hq).intervalIntegrable _ _
  · intro θ _
    have h1 : cos θ ^ (2 * n) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (cos_sq_le_one θ)
    exact mul_le_of_le_one_left (plancherel_nonneg hq θ) h1

/-- **The values at a point outside the law's support are `o(h)`.** -/
theorem vac_small {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x : ∀ j, ι j → ℝ) {q : ℝ} (hq : 1 < q)
    (hall : ∀ P : ℝ[X], MomentLim x q P) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ((Finset.univ.filter fun i => x j i = a).card : ℝ)) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha2 : 1 < a ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha2).eventually_gt_atTop (2 / ε)).exists
  have hpow : 0 < (a ^ 2) ^ n := by positivity
  have hlim := hall (X ^ (2 * n))
  unfold MomentLim at hlim
  have hle : planch q (fun t => (X ^ (2 * n) : ℝ[X]).eval t) < 2 := by
    have := planch_pow_le hq n
    simp only [eval_pow, eval_X]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hle))
  refine ⟨N, fun j hj => ?_⟩
  have hb := hN j hj
  simp only [eval_pow, eval_X] at hb
  set h := (Fintype.card (ι j) : ℝ)⁻¹ with hh
  have h0 : 0 ≤ h := inv_nonneg.2 (Nat.cast_nonneg _)
  set m := ((Finset.univ.filter fun i => x j i = a).card : ℝ)
  have hsum : m * (a ^ 2) ^ n ≤ ∑ i, x j i ^ (2 * n) := by
    calc m * (a ^ 2) ^ n = ∑ i ∈ Finset.univ.filter (fun i => x j i = a), x j i ^ (2 * n) := by
          rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, pow_mul],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i, x j i ^ (2 * n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => (even_two_mul n).pow_nonneg _
  have hm0 : 0 ≤ h * m := mul_nonneg h0 (Nat.cast_nonneg _)
  have key : h * m * (a ^ 2) ^ n < 2 := by
    calc h * m * (a ^ 2) ^ n = h * (m * (a ^ 2) ^ n) := by ring
      _ ≤ h * ∑ i, x j i ^ (2 * n) := mul_le_mul_of_nonneg_left hsum h0
      _ < 2 := hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hm0]
  have h2 : 2 < ε * (a ^ 2) ^ n := by
    have := (div_lt_iff₀ hε).1 hn
    linarith
  nlinarith

/-! ## Serre's moments -/

theorem momentLim_hPoly {q : ℕ} (hq : 2 ≤ q) {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (F : ∀ j, HalfStepFamily (ι j))
    (htr : ∀ k, Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * (heckeMat (q : ℝ) (cntMat (F j)) k).trace) atTop
      (𝓝 (if Even k then 1 else 0))) (k : ℕ) :
    MomentLim (fun j i => netEig (F j) i / (2 * √(q : ℝ))) q (hPoly q k) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs : (2 * √(q : ℝ)) ≠ 0 := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < q by linarith)
    positivity
  unfold MomentLim
  have hpl : planch q (fun t => (hPoly q k).eval t) = if Even k then 1 else 0 := by
    unfold planch
    simp only [hPoly_eval]
    exact RH.HeckeAngleLaw.average_heckePow hq1 k
  rw [hpl]
  refine (htr k).congr fun j => ?_
  congr 1
  rw [← sum_heckePow_netEig]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPoly_eval, mul_div_cancel₀ _ hs]

/-- **Serre's moments from the traces.** A sequence of Ramanujan networks of degree `q ≥ 2` whose normalized traces
`Tr p_k(count)/h` tend to the law's values (`1` for even `k`, `0` for odd `k`) satisfies `SerreMoments q`. -/
theorem serreMoments_of_trace {q : ℕ} (hq : 2 ≤ q) (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (F : ∀ j, HalfStepFamily (ι j)) (hFq : ∀ j, (F j).q = q) (hFR : ∀ j, (F j).Ramanujan)
    (htr : ∀ k, Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * (heckeMat (q : ℝ) (cntMat (F j)) k).trace) atTop
      (𝓝 (if Even k then 1 else 0))) :
    SerreMoments q := by
  refine ⟨ι, inferInstance, inferInstance, F, hFq, hFR, fun P => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs : (2 * √(q : ℝ)) ≠ 0 := by positivity
  have hall : ∀ P : ℝ[X], MomentLim (fun j i => netEig (F j) i / (2 * √(q : ℝ))) q P :=
    momentLim_of_hPoly _ hq1 (momentLim_hPoly hq F htr)
  have ha : 1 < ((q : ℝ) + 1) / (2 * √(q : ℝ)) := by
    rw [one_lt_div (by positivity)]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ q by linarith)
    nlinarith [sq_nonneg (√(q : ℝ) - 1)]
  have hvac := vac_small _ hq1 hall ha
  have hsplit : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => netEig (F j) i ≠ (q : ℝ) + 1),
        P.eval (netEig (F j) i / (2 * √(q : ℝ))) =
      ∑ i, P.eval (netEig (F j) i / (2 * √(q : ℝ))) -
        ((Finset.univ.filter fun i => netEig (F j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))).card : ℝ) *
          P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
    intro j
    have hf : (Finset.univ.filter fun i => netEig (F j) i ≠ (q : ℝ) + 1) =
        Finset.univ.filter fun i => ¬ (netEig (F j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
      apply Finset.filter_congr
      intro i _
      rw [div_left_inj' hs]
    have hp : ∑ i ∈ Finset.univ.filter (fun i => netEig (F j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))),
        P.eval (netEig (F j) i / (2 * √(q : ℝ))) =
        ((Finset.univ.filter fun i => netEig (F j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ))).card : ℝ) *
          P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ))) := by
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
    rw [hf, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => netEig (F j) i / (2 * √(q : ℝ)) = ((q : ℝ) + 1) / (2 * √(q : ℝ)))
      (fun i => P.eval (netEig (F j) i / (2 * √(q : ℝ)))), hp]
    ring
  have hlim := (hall P).sub (hvac.mul_const (P.eval (((q : ℝ) + 1) / (2 * √(q : ℝ)))))
  rw [zero_mul, sub_zero] at hlim
  refine hlim.congr fun j => ?_
  rw [hsplit j]
  ring

end RH.PastExtremal

#print axioms RH.PastExtremal.trace_heckeMat_eq_sum
#print axioms RH.PastExtremal.sum_heckePow_netEig
#print axioms RH.PastExtremal.hPoly_degree
#print axioms RH.PastExtremal.momentLim_of_hPoly
#print axioms RH.PastExtremal.vac_small
#print axioms RH.PastExtremal.serreMoments_of_trace
