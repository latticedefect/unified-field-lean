import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# Weil I, the Main Lemma's analytic core: positivity forces purity

Deligne's Main Lemma (*La conjecture de Weil I*, 3.2) gets pointwise purity of a lisse sheaf `F` on a curve from three
inputs:
- **Rankin positivity**: `F` has real traces, so the point sums of `F^{⊗2k}` are sums of `2k`-th powers of reals, `≥ 0`;
- the trace formula, which writes those point sums as an exponential sum over the Frobenius eigenvalues on `H¹_c` and
  `H²_c`;
- the weight `2kβ + 2` of `H²_c(F^{⊗2k})`.

This file proves the analytic part, with the trace formula and the weight of `H²_c` as hypotheses. The lemmas:

* `mean_pow_tendsto_zero`, `mean_sq_tendsto`: for distinct units `uᵢ`, the Cesàro mean of `‖∑ cᵢ uᵢⁿ‖²` is `∑ ‖cᵢ‖²`.
* `norm_pow_le_of_bounded` (**extraction**): if `‖∑ cᵢ λᵢⁿ‖^r ≤ C Rⁿ` for every `n`, with distinct bases and nonzero
  coefficients, then `‖λᵢ‖^r ≤ R` for every `i`. Point sums of size `O(Rⁿ)` bound every eigenvalue.
* `exists_pos_dominant` (**Pringsheim**): a nonnegative real exponential sum has, among its bases of largest modulus, the
  positive real `M` itself, with a positive real coefficient.
* `pointwise_purity` (**the Main Lemma, analytic core**): if every positive real base with positive coefficient in the
  point sums of `F^{⊗2k}` is at most `q^{kβ+1}`, and those sums dominate the `2k`-th powers of the local traces at a
  point, then every local eigenvalue there has `‖α‖² ≤ q^β`.
-/

namespace RH.WeilOne

open Finset Filter Topology

/-! ## 1. Means of unit exponential sums -/

/-- The Cesàro means of the powers of a unit `w ≠ 1` tend to `0`. -/
theorem mean_pow_tendsto_zero (w : ℂ) (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, w ^ n) atTop (𝓝 0) := by
  have hb : ∀ N, ‖∑ n ∈ range N, w ^ n‖ ≤ 2 / ‖w - 1‖ := by
    intro N
    rw [geom_sum_eq h1, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc ‖w ^ N - 1‖ ≤ ‖w ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hw, one_pow, norm_one]; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => (2 / ‖w - 1‖) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖w - 1‖)
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ range N, w ^ n‖ ≤ (N : ℝ)⁻¹ * (2 / ‖w - 1‖) :=
        mul_le_mul_of_nonneg_left (hb N) (by positivity)
    _ = (2 / ‖w - 1‖) * (N : ℝ)⁻¹ := by ring

/-- The Cesàro means of the constant `1` tend to `1`. -/
theorem mean_one_tendsto :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ _n ∈ range N, (1 : ℂ)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀]
  exact_mod_cast (show N ≠ 0 by omega)

/-- **Mean square of a unit exponential sum**: for units `uᵢ`, distinct on `s`, the Cesàro mean of `‖∑ cᵢ uᵢⁿ‖²` tends
to `∑ ‖cᵢ‖²`. -/
theorem mean_sq_tendsto {ι : Type*} (s : Finset ι) (u c : ι → ℂ) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hinj : Set.InjOn u s) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖∑ i ∈ s, c i * u i ^ n‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s, ‖c i‖ ^ 2)) := by
  classical
  -- the complex version
  set G : ℕ → ℂ := fun N => ∑ i ∈ s, ∑ j ∈ s,
    c i * (starRingEnd ℂ) (c j) * ((N : ℂ)⁻¹ * ∑ n ∈ range N, (u i * (starRingEnd ℂ) (u j)) ^ n) with hG
  have hGlim : Tendsto G atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * (if i = j then 1 else 0))) := by
    apply tendsto_finsetSum _ (fun i hi => tendsto_finsetSum _ (fun j hj => ?_))
    apply Tendsto.const_mul
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have : u i * (starRingEnd ℂ) (u i) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i hi]; norm_num
      simp only [this, one_pow]
      exact mean_one_tendsto
    · rw [if_neg hij]
      apply mean_pow_tendsto_zero
      · rw [norm_mul, Complex.norm_conj, hu i hi, hu j hj, one_mul]
      · intro h
        apply hij
        apply hinj hi hj
        have := congrArg (· * u j) h
        rw [mul_assoc, Complex.conj_mul', hu j hj] at this
        simpa using this
  have hval : (∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * (if i = j then (1 : ℂ) else 0)) =
      ((∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hi, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hval] at hGlim
  have hre := (Complex.continuous_re.tendsto _).comp hGlim
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  refine hre.congr (fun N => ?_)
  -- re G N = the real mean
  have key : G N = (((N : ℝ)⁻¹ * ∑ n ∈ range N, ‖∑ i ∈ s, c i * u i ^ n‖ ^ 2 : ℝ) : ℂ) := by
    change (∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) *
      ((N : ℂ)⁻¹ * ∑ n ∈ range N, (u i * (starRingEnd ℂ) (u j)) ^ n)) = _
    push_cast
    rw [mul_sum]
    have : ∀ n, ((‖∑ i ∈ s, c i * u i ^ n‖ : ℝ) : ℂ) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) * (u i * (starRingEnd ℂ) (u j)) ^ n := by
      intro n
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      simp only [map_mul, map_pow]
      ring
    simp only [this, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro n _
    ring
  show (G N).re = _
  rw [key, Complex.ofReal_re]

/-! ## 2. Extraction -/

/-- If `xₙ ≥ 0` and `xₙ^r → 0` with `r ≥ 1`, then `xₙ → 0`. -/
theorem tendsto_zero_of_pow_tendsto_zero {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {r : ℕ}
    (h : Tendsto (fun n => x n ^ r) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε ^ r) (pow_pos hε r)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hx n) r)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
  exact lt_of_pow_lt_pow_left₀ r hε.le this

/-- **Extraction**: if `‖∑ cᵢ λᵢⁿ‖^r ≤ C Rⁿ` for every `n`, with the bases distinct on `s` and every coefficient nonzero,
then `‖λᵢ‖^r ≤ R` for every `i ∈ s`. Point sums of size `O(Rⁿ)` bound every eigenvalue. -/
theorem norm_pow_le_of_bounded {ι : Type*} (s : Finset ι) (lam c : ι → ℂ) (hinj : Set.InjOn lam s)
    (hc : ∀ i ∈ s, c i ≠ 0) {r : ℕ} (hr : 0 < r) {R C : ℝ} (hR : 0 < R)
    (h : ∀ n, ‖∑ i ∈ s, c i * lam i ^ n‖ ^ r ≤ C * R ^ n) : ∀ i ∈ s, ‖lam i‖ ^ r ≤ R := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, hbig⟩ := hcon
  set M : ℝ := s.sup' ⟨i0, hi0⟩ (fun i => ‖lam i‖) with hM
  have hMi : ∀ i ∈ s, ‖lam i‖ ≤ M := fun i hi => le_sup' (fun i => ‖lam i‖) hi
  have hM0 : ‖lam i0‖ ≤ M := hMi i0 hi0
  have hMr : R < M ^ r := lt_of_lt_of_le hbig (pow_le_pow_left₀ (norm_nonneg _) hM0 r)
  have hMpos : 0 < M := by
    by_contra h0
    push Not at h0
    have hM00 : M = 0 := le_antisymm h0 (le_trans (norm_nonneg _) hM0)
    rw [hM00, zero_pow hr.ne'] at hMr
    linarith
  obtain ⟨imax, himax, hmaxeq⟩ := exists_mem_eq_sup' ⟨i0, hi0⟩ (fun i => ‖lam i‖)
  set I := s.filter (fun i => ‖lam i‖ = M) with hI
  have hIne : imax ∈ I := mem_filter.2 ⟨himax, hmaxeq.symm⟩
  set u : ι → ℂ := fun i => lam i / (M : ℂ) with hu
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hsplit : ∀ n, (∑ i ∈ s, c i * lam i ^ n) / (M : ℂ) ^ n =
      (∑ i ∈ I, c i * u i ^ n) + ∑ i ∈ s.filter (fun i => ¬ ‖lam i‖ = M), c i * u i ^ n := by
    intro n
    rw [sum_div, ← sum_filter_add_sum_filter_not s (fun i => ‖lam i‖ = M)]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> simp only [u, div_pow] <;> ring
  have hlow : Tendsto (fun n => ∑ i ∈ s.filter (fun i => ¬ ‖lam i‖ = M), c i * u i ^ n) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ i ∈ s.filter (fun i => ¬ ‖lam i‖ = M), c i * 0 by simp]
    apply tendsto_finsetSum _ (fun i hi => ?_)
    apply Tendsto.const_mul
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    obtain ⟨his, hne⟩ := mem_filter.1 hi
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le, div_lt_one hMpos]
    exact lt_of_le_of_ne (hMi i his) hne
  have hf : Tendsto (fun n => (∑ i ∈ s, c i * lam i ^ n) / (M : ℂ) ^ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_zero_of_pow_tendsto_zero (r := r) (fun n => norm_nonneg _)
    have hq : R / M ^ r < 1 := (div_lt_one (pow_pos hMpos r)).2 hMr
    have hq0 : 0 ≤ R / M ^ r := by positivity
    have hb : Tendsto (fun n : ℕ => C * (R / M ^ r) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul C
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hb
    have hMn : 0 < (M ^ r) ^ n := by positivity
    calc ‖(∑ i ∈ s, c i * lam i ^ n) / (M : ℂ) ^ n‖ ^ r = ‖∑ i ∈ s, c i * lam i ^ n‖ ^ r / (M ^ r) ^ n := by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hMpos.le, div_pow, ← pow_mul,
            ← pow_mul, mul_comm]
      _ ≤ C * R ^ n / (M ^ r) ^ n := div_le_div_of_nonneg_right (h n) hMn.le
      _ = C * (R / M ^ r) ^ n := by rw [div_pow]; ring
  have hg : Tendsto (fun n => ∑ i ∈ I, c i * u i ^ n) atTop (𝓝 0) := by
    have := hf.sub hlow
    rw [sub_zero] at this
    refine this.congr (fun n => ?_)
    rw [hsplit n]; ring
  have hg2 : Tendsto (fun n => ‖∑ i ∈ I, c i * u i ^ n‖ ^ 2) atTop (𝓝 0) := by
    have := (continuous_pow 2).continuousAt.tendsto.comp (tendsto_zero_iff_norm_tendsto_zero.1 hg)
    simpa [Function.comp_def] using this
  have hmean := mean_sq_tendsto I u c (fun i hi => by
      obtain ⟨_, hiM⟩ := mem_filter.1 hi
      rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le, hiM, div_self hMpos.ne'])
    (fun i hi j hj hij => by
      have := (mem_filter.1 hi).1
      have := (mem_filter.1 hj).1
      apply hinj (mem_filter.1 hi).1 (mem_filter.1 hj).1
      simpa [hu, div_left_inj' hMC] using hij)
  have h0 := tendsto_nhds_unique hmean hg2.cesaro
  have hpos : 0 < ∑ i ∈ I, ‖c i‖ ^ 2 :=
    sum_pos' (fun i _ => by positivity) ⟨imax, hIne, by
      have := hc imax himax; positivity⟩
  linarith

/-! ## 3. Pringsheim positivity -/

/-- The Cesàro means of a complex sequence tending to `l` tend to `l`. -/
theorem cesaro_complex {u : ℕ → ℂ} {l : ℂ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, u n) atTop (𝓝 l) := by
  refine (h.cesaro_smul).congr (fun N => ?_)
  rw [Complex.real_smul]
  push_cast
  rfl

/-- **Pringsheim positivity**: let `∑ cᵢ λᵢⁿ` be real and `≥ 0` for every `n`, with the bases distinct and nonzero on a
nonempty `s` and every coefficient nonzero. Then the largest modulus `M` of the bases is itself a base, and its
coefficient is a positive real. On the proof path it is Rankin's positivity in Deligne's Main Lemma: the dominant
eigenvalue of a nonnegative point sum is a positive real with positive multiplicity, so it comes from `H²_c`. -/
theorem exists_pos_dominant {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (lam c : ι → ℂ) (hinj : Set.InjOn lam s)
    (hc : ∀ i ∈ s, c i ≠ 0) (hlam : ∀ i ∈ s, lam i ≠ 0)
    (hpos : ∀ n, ∃ x : ℝ, 0 ≤ x ∧ (∑ i ∈ s, c i * lam i ^ n) = x) :
    ∃ i ∈ s, lam i = ((s.sup' hs fun j => ‖lam j‖ : ℝ) : ℂ) ∧ ∃ z : ℝ, 0 < z ∧ c i = z := by
  classical
  set M : ℝ := s.sup' hs (fun j => ‖lam j‖) with hM
  have hMi : ∀ i ∈ s, ‖lam i‖ ≤ M := fun i hi => le_sup' (fun i => ‖lam i‖) hi
  obtain ⟨imax, himax, hmaxeq⟩ := exists_mem_eq_sup' hs (fun i => ‖lam i‖)
  have hMpos : 0 < M := by rw [hM, hmaxeq]; exact norm_pos_iff.2 (hlam imax himax)
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  set I := s.filter (fun i => ‖lam i‖ = M) with hI
  have himaxI : imax ∈ I := mem_filter.2 ⟨himax, hmaxeq.symm⟩
  set u : ι → ℂ := fun i => lam i / (M : ℂ) with hu
  have huI : ∀ i ∈ I, ‖u i‖ = 1 := fun i hi => by
    obtain ⟨_, hiM⟩ := mem_filter.1 hi
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le, hiM, div_self hMpos.ne']
  have huinj : Set.InjOn u I := fun i hi j hj hij => by
    apply hinj (mem_filter.1 hi).1 (mem_filter.1 hj).1
    simpa [hu, div_left_inj' hMC] using hij
  -- the normalised sums, their real values, and the split
  choose x hx0 hxe using hpos
  set f : ℕ → ℂ := fun n => (∑ i ∈ s, c i * lam i ^ n) / (M : ℂ) ^ n with hf
  have hfr : ∀ n, f n = ((x n / M ^ n : ℝ) : ℂ) := fun n => by rw [hf]; simp only; rw [hxe n]; push_cast; ring
  set g : ℕ → ℂ := fun n => ∑ i ∈ I, c i * u i ^ n with hg
  set lo : ℕ → ℂ := fun n => ∑ i ∈ s.filter (fun i => ¬ ‖lam i‖ = M), c i * u i ^ n with hlo
  have hsplit : ∀ n, f n = g n + lo n := by
    intro n
    simp only [hf, hg, hlo]
    rw [sum_div, ← sum_filter_add_sum_filter_not s (fun i => ‖lam i‖ = M)]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> simp only [u, div_pow] <;> ring
  have hlow : Tendsto lo atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ i ∈ s.filter (fun i => ¬ ‖lam i‖ = M), c i * 0 by simp]
    apply tendsto_finsetSum _ (fun i hi => ?_)
    apply Tendsto.const_mul
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    obtain ⟨his, hne⟩ := mem_filter.1 hi
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le, div_lt_one hMpos]
    exact lt_of_le_of_ne (hMi i his) hne
  -- the mean of g: each base u ≠ 1 averages to 0
  have hmean_g : ∀ (J : Finset ι), J ⊆ I → (∀ i ∈ J, u i ≠ 1) →
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, ∑ i ∈ J, c i * u i ^ n) atTop (𝓝 0) := by
    intro J hJ hJ1
    have : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ range N, ∑ i ∈ J, c i * u i ^ n =
        ∑ i ∈ J, c i * ((N : ℂ)⁻¹ * ∑ n ∈ range N, u i ^ n) := by
      intro N; rw [sum_comm, mul_sum]; apply sum_congr rfl; intro i _; rw [← mul_sum]; ring
    simp only [this]
    rw [show (0 : ℂ) = ∑ i ∈ J, c i * 0 by simp]
    exact tendsto_finsetSum _ fun i hi => (mean_pow_tendsto_zero (u i) (huI i (hJ hi)) (hJ1 i hi)).const_mul _
  by_cases hone : ∃ i ∈ I, u i = 1
  · obtain ⟨i0, hi0I, hu0⟩ := hone
    have hi0s := (mem_filter.1 hi0I).1
    refine ⟨i0, hi0s, ?_, ?_⟩
    · have := congrArg (· * (M : ℂ)) hu0
      simp only [hu, div_mul_cancel₀ _ hMC, one_mul] at this
      exact this
    · -- the mean of f tends to c i0
      have hothers : ∀ i ∈ I.erase i0, u i ≠ 1 := by
        intro i hi h1
        have := huinj (mem_of_mem_erase hi) hi0I (h1.trans hu0.symm)
        exact (ne_of_mem_erase hi) this
      have hmg : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, g n) atTop (𝓝 (c i0)) := by
        have e : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ range N, g n =
            c i0 * ((N : ℂ)⁻¹ * ∑ _n ∈ range N, (1 : ℂ)) +
              (N : ℂ)⁻¹ * ∑ n ∈ range N, ∑ i ∈ I.erase i0, c i * u i ^ n := by
          intro N
          simp only [hg]
          have hsp : ∀ n, ∑ i ∈ I, c i * u i ^ n = c i0 * 1 + ∑ i ∈ I.erase i0, c i * u i ^ n := by
            intro n; rw [← add_sum_erase I _ hi0I, hu0, one_pow]
          simp only [hsp, sum_add_distrib, mul_add, ← mul_sum]
          ring
        simp only [e]
        have := (mean_one_tendsto.const_mul (c i0)).add (hmean_g (I.erase i0) (erase_subset _ _) hothers)
        simpa using this
      have hml : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, lo n) atTop (𝓝 0) := cesaro_complex hlow
      have hmf : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, f n) atTop (𝓝 (c i0)) := by
        have := hmg.add hml
        rw [add_zero] at this
        refine this.congr (fun N => ?_)
        rw [← mul_add, ← sum_add_distrib]
        congr 1; apply sum_congr rfl; intro n _; rw [hsplit n]
      have hreal : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ range N, f n =
          (((N : ℝ)⁻¹ * ∑ n ∈ range N, x n / M ^ n : ℝ) : ℂ) := by
        intro N; simp only [hfr]; push_cast; rfl
      have him := (Complex.continuous_im.tendsto _).comp hmf
      have hre := (Complex.continuous_re.tendsto _).comp hmf
      simp only [Function.comp_def, hreal, Complex.ofReal_im, Complex.ofReal_re] at him hre
      have him0 : (c i0).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
      have hre0 : 0 ≤ (c i0).re := ge_of_tendsto hre (Eventually.of_forall fun N => by
        have : ∀ n ∈ range N, 0 ≤ x n / M ^ n := fun n _ => div_nonneg (hx0 n) (by positivity)
        exact mul_nonneg (by positivity) (sum_nonneg this))
      have hcre : (c i0).re ≠ 0 := by
        intro h0
        exact hc i0 hi0s (Complex.ext h0 him0)
      refine ⟨(c i0).re, lt_of_le_of_ne hre0 (Ne.symm hcre), ?_⟩
      exact Complex.ext rfl (by simp [him0])
  · push Not at hone
    exfalso
    -- mean of g tends to 0, so the mean of f does, so the mean of ‖g‖² does
    have hmg := hmean_g I subset_rfl hone
    have hml := cesaro_complex hlow
    have hmf : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ range N, f n) atTop (𝓝 0) := by
      have := hmg.add hml
      rw [add_zero] at this
      refine this.congr (fun N => ?_)
      rw [← mul_add, ← sum_add_distrib]
      congr 1; apply sum_congr rfl; intro n _; rw [hsplit n]
    have hreal : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ range N, f n =
        (((N : ℝ)⁻¹ * ∑ n ∈ range N, x n / M ^ n : ℝ) : ℂ) := by
      intro N; simp only [hfr]; push_cast; rfl
    have hre := (Complex.continuous_re.tendsto _).comp hmf
    simp only [Function.comp_def, hreal, Complex.ofReal_re, Complex.zero_re] at hre
    have hlo_norm : Tendsto (fun n => ‖lo n‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 hlow
    set K : ℝ := ∑ i ∈ I, ‖c i‖ with hK
    have hgK : ∀ n, ‖g n‖ ≤ K := fun n => by
      simp only [hg]
      refine le_trans (norm_sum_le _ _) (sum_le_sum fun i hi => ?_)
      rw [norm_mul, norm_pow, huI i hi, one_pow, mul_one]
    have hgf : ∀ n, ‖g n‖ ≤ x n / M ^ n + ‖lo n‖ := fun n => by
      have : g n = f n - lo n := by rw [hsplit n]; ring
      rw [this, hfr n]
      refine le_trans (norm_sub_le _ _) ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hx0 n) (by positivity))]
    have hbound : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖g n‖ ^ 2 ≤
        K * ((N : ℝ)⁻¹ * ∑ n ∈ range N, x n / M ^ n + (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖lo n‖) := by
      intro N
      have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      have key : ∑ n ∈ range N, ‖g n‖ ^ 2 ≤
          K * (∑ n ∈ range N, x n / M ^ n + ∑ n ∈ range N, ‖lo n‖) := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_le_sum; intro n _
        rw [sq]
        calc ‖g n‖ * ‖g n‖ ≤ K * ‖g n‖ := mul_le_mul_of_nonneg_right (hgK n) (norm_nonneg _)
          _ ≤ K * (x n / M ^ n + ‖lo n‖) := mul_le_mul_of_nonneg_left (hgf n) (by positivity)
      calc (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖g n‖ ^ 2
          ≤ (N : ℝ)⁻¹ * (K * (∑ n ∈ range N, x n / M ^ n + ∑ n ∈ range N, ‖lo n‖)) :=
            mul_le_mul_of_nonneg_left key hN
        _ = K * ((N : ℝ)⁻¹ * ∑ n ∈ range N, x n / M ^ n + (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖lo n‖) := by ring
    have hsq0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖g n‖ ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => K * ((N : ℝ)⁻¹ * ∑ n ∈ range N, x n / M ^ n +
          (N : ℝ)⁻¹ * ∑ n ∈ range N, ‖lo n‖)) atTop (𝓝 0) := by
        simpa using (hre.add hlo_norm.cesaro).const_mul K
      exact squeeze_zero (fun N => by positivity) hbound hlim
    have hmean := mean_sq_tendsto I u c huI huinj
    have h0 := tendsto_nhds_unique hmean hsq0
    have hpos : 0 < ∑ i ∈ I, ‖c i‖ ^ 2 :=
      sum_pos' (fun i _ => by positivity) ⟨imax, himaxI, by have := hc imax himax; positivity⟩
    linarith

/-! ## 4. The Main Lemma -/

/-- **Deligne's Main Lemma (Weil I 3.2), analytic core.** At a point of degree `1`, let the local Frobenius have
distinct eigenvalues `α_j` with positive multiplicities `μ_j`, so the local traces are `t_m = ∑ μ_j α_jᵐ`. Suppose that
for every `k ≥ 1` the global point sums of `F^{⊗2k}` are an exponential sum `∑ aᵢ λᵢⁿ` with these properties:
- distinct nonzero bases and nonzero coefficients (the trace formula);
- every sum is real and `≥ 0` (Rankin: real traces raised to the power `2k`);
- every positive real base with positive real coefficient is at most `q^{kβ+1}` (the weight of `H²_c`);
- the sums dominate the point's contribution, `‖t_m‖^{2k} ≤ ‖∑ aᵢ λᵢᵐ‖` (Euler).

Then every local eigenvalue has `‖α_j‖² ≤ q^β`: `F` is pure of weight at most `β` at the point. On the proof path it is
the analytic part of Weil I. Positivity puts every `H¹_c` eigenvalue of `F^{⊗2k}` under the `H²_c` ones (Pringsheim),
extraction carries the global bound to the local eigenvalues, and the tensor-power trick removes the `1/(2k)`. -/
theorem pointwise_purity {J : Type*} (t : Finset J) (α : J → ℂ) (μ : J → ℕ) (hαinj : Set.InjOn α t)
    (hμ : ∀ j ∈ t, 0 < μ j) {q β : ℝ} (hq : 1 < q)
    (hglobal : ∀ k : ℕ, 1 ≤ k → ∃ (ι : Type) (s : Finset ι) (lam a : ι → ℂ),
      Set.InjOn lam s ∧ (∀ i ∈ s, a i ≠ 0) ∧ (∀ i ∈ s, lam i ≠ 0) ∧
      (∀ n, ∃ y : ℝ, 0 ≤ y ∧ (∑ i ∈ s, a i * lam i ^ n) = y) ∧
      (∀ i ∈ s, ∀ y z : ℝ, 0 < y → 0 < z → lam i = y → a i = z → y ≤ q ^ ((k : ℝ) * β + 1)) ∧
      (∀ m, 1 ≤ m → ‖∑ j ∈ t, (μ j : ℂ) * α j ^ m‖ ^ (2 * k) ≤ ‖∑ i ∈ s, a i * lam i ^ m‖)) :
    ∀ j ∈ t, ‖α j‖ ^ 2 ≤ q ^ β := by
  intro j hj
  have hq0 : (0 : ℝ) < q := by linarith
  have hk : ∀ k : ℕ, 1 ≤ k → (‖α j‖ ^ 2) ^ k ≤ q * (q ^ β) ^ k := by
    intro k hk1
    obtain ⟨ι, s, lam, a, hinj, ha, hlam, hpos, hH2, hdom⟩ := hglobal k hk1
    set R : ℝ := q ^ ((k : ℝ) * β + 1) with hRdef
    have hRpos : 0 < R := Real.rpow_pos_of_pos hq0 _
    -- every base is at most R: the dominant one is a positive real with positive coefficient
    have hall : ∀ i ∈ s, ‖lam i‖ ≤ R := by
      by_cases hs : s.Nonempty
      · obtain ⟨i0, hi0, he, z, hz, haz⟩ := exists_pos_dominant s hs lam a hinj ha hlam hpos
        have hMpos : 0 < s.sup' hs (fun j => ‖lam j‖) := by
          have := hlam i0 hi0
          rw [he] at this
          exact lt_of_le_of_ne (le_trans (norm_nonneg _) (le_sup' (fun j => ‖lam j‖) hi0))
            (fun h => this (by rw [← h]; simp))
        have hMR := hH2 i0 hi0 _ z hMpos hz he haz
        intro i hi
        exact le_trans (le_sup' (fun j => ‖lam j‖) hi) hMR
      · intro i hi
        exact absurd ⟨i, hi⟩ hs
    set K : ℝ := ∑ i ∈ s, ‖a i‖ with hK
    have hglob : ∀ n, ‖∑ i ∈ s, a i * lam i ^ n‖ ≤ K * R ^ n := by
      intro n
      refine le_trans (norm_sum_le _ _) ?_
      rw [hK, sum_mul]
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hall i hi) n) (norm_nonneg _)
    set T0 : ℝ := ‖∑ j ∈ t, (μ j : ℂ) * α j ^ 0‖ ^ (2 * k)
    have hloc : ∀ m, ‖∑ j ∈ t, (μ j : ℂ) * α j ^ m‖ ^ (2 * k) ≤ max K T0 * R ^ m := by
      intro m
      rcases Nat.eq_zero_or_pos m with h0 | hm
      · subst h0
        rw [pow_zero, mul_one]
        exact le_max_right K T0
      · calc ‖∑ j ∈ t, (μ j : ℂ) * α j ^ m‖ ^ (2 * k) ≤ ‖∑ i ∈ s, a i * lam i ^ m‖ := hdom m hm
          _ ≤ K * R ^ m := hglob m
          _ ≤ max K T0 * R ^ m := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hext := norm_pow_le_of_bounded t α (fun j => (μ j : ℂ)) hαinj
      (fun j hj => by exact_mod_cast (hμ j hj).ne') (by omega : 0 < 2 * k) hRpos hloc j hj
    rw [pow_mul] at hext
    calc (‖α j‖ ^ 2) ^ k ≤ R := hext
      _ = q * (q ^ β) ^ k := by
        rw [hRdef, Real.rpow_add hq0, Real.rpow_one, mul_comm ((k : ℝ)) β, Real.rpow_mul hq0.le,
          Real.rpow_natCast]
        ring
  exact RH.RankinPower.tensor_power_trick (Real.rpow_pos_of_pos hq0 β) hk

end RH.WeilOne
