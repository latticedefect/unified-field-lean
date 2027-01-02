import Mathlib

/-!
# Lerch's formula for the Hurwitz zeta function, ported from OpenAI

Tom, 2027-01-01: "port Lerch and Cheeger, then join them".

Source: `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185` (Apache-2.0), the files
`lean/OAI/NumberTheory/Langlands/Canonical.lean` (up to the convergence of the product) and
`lean/OAI/NumberTheory/Langlands/EulerData/ZetaReg/{Binomial, Series, ShiftFamily, Lerch}.lean`, in that order. Read whole and
copied; the namespace `OAI.NumberTheory.Langlands` is `RH.LerchPort` here, and the module-system keywords are dropped.

* `HasZeta m x g`: the Dirichlet series `∑ m_i x_i^(−u)` is `g(u)/(u − 1)` for `Re u > 1`, with `g` entire: the continuation.
* `det g = exp(−∂_u (g(u)/(u − 1)) at 0)`: the regularised determinant.
* `SequenceHyp.shift`: how value, residue and determinant change when the sequence is moved by a constant.
* **`lerch`**: for `Re z > 0` the sequence `z, z + 1, z + 2, …` has such a `g`, with `ζ(0, z) = ½ − z` and
  `det g = √(2π)/Γ(z)`.

The join to Mathlib's `hurwitzZeta` and to `RH.Lerch.OddLerch` is `OddJoin.lean`.
-/

set_option autoImplicit false

noncomputable section

/-! ## `Canonical.lean` -/

section

open Complex Filter Topology

namespace RH.LerchPort.Canonical

variable {ι : Type*}

/-- Counting hypothesis for exponent `a`. -/
def Count (m : ι → ℕ) (r : ι → ℂ) (a : ℝ) : Prop :=
  Summable fun i ↦ (m i : ℝ) * (1 + ‖r i‖) ^ (-a)

variable {m : ι → ℕ} {r : ι → ℂ} {a : ℝ}

lemma Count.summable (h : Count m r a) :
    Summable fun i ↦ (m i : ℝ) * (1 + ‖r i‖) ^ (-a) := h

lemma Count.mono_exponent (h : Count m r a) {b : ℝ} (hab : a ≤ b) : Count m r b := by
  apply h.summable.of_nonneg_of_le (fun _ ↦ by positivity)
  intro i
  gcongr
  simp

lemma Count.eventually (h : Count m r a) (R : ℝ) :
    ∀ᶠ i in cofinite, m i ≠ 0 → R < ‖r i‖ := by
  by_cases hR : R < 0
  · exact .of_forall fun _ _ ↦ hR.trans_le (norm_nonneg _)
  obtain ⟨b, hab, hb⟩ : ∃ b, a ≤ b ∧ 0 ≤ b := ⟨_, le_max_left .., le_max_right ..⟩
  filter_upwards [(h.mono_exponent hab).summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < (1+R) ^ (-b) by
      have := le_of_not_gt hR; positivity))] with i hi hmi
  by_contra! hiR
  exact (hi.not_ge) (calc
    (1+R) ^ (-b) ≤ (1 + ‖r i‖) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by simpa)
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmi))

lemma Count.mono (h : Count m r a) {m' : ι → ℕ} (hle : ∀ i, m' i ≤ m i) :
    Count m' r a := by
  apply h.summable.of_nonneg_of_le (fun _ ↦ by positivity)
  intro i
  gcongr
  exact hle i

/-- Main comparison test. -/
lemma Count.summable_of_le (h : Count m r a) (ha : 0 ≤ a) {f : ι → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hf : ∀ᶠ i in cofinite, m i ≠ 0 → 1 + ‖r i‖ ≤ K * f i) :
    Summable fun i ↦ (m i : ℝ) * f i ^ (-a) := by
  apply (h.summable.mul_right (K ^ a)).of_norm_bounded_eventually
  filter_upwards [hf] with i hi
  by_cases hmi : m i = 0
  · simp [hmi]
  have hfi : 0 < f i :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (hi hmi)) hK.le
  rw [Real.norm_of_nonneg (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← inv_inv (K ^ a), ← Real.rpow_neg hK.le, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity : 0 ≤ 1 + ‖r i‖) hK.le (-a)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) ((div_le_iff₀' hK).mpr (hi hmi)) (by simpa)

lemma Count.summable_norm (h : Count m r a) (ha : 0 ≤ a) :
    Summable fun i ↦ (m i : ℝ) * ‖r i‖ ^ (-a) := by
  apply h.summable_of_le ha (K := 2) (by norm_num)
  filter_upwards [h.eventually 1] with i hi hmi
  linarith [hi hmi]

/-- Scale, with the origin treated separately. -/
def radius (w : ℂ) : ℝ := if w = 0 then 1 else ‖w‖

lemma radius_pos (w : ℂ) : 0 < radius w := by
  unfold radius
  split <;> positivity

lemma Count.summable_radius (h : Count m r a) (ha : 0 ≤ a) :
    Summable fun i ↦ (m i : ℝ) * radius (r i) ^ (-a) := by
  apply h.summable_of_le ha (K := 2) (by norm_num)
  filter_upwards [h.eventually 1] with i hi hmi
  unfold radius
  split
  · next e => rw [e]; norm_num
  · linarith [hi hmi]

/-- Genus-one factor with zero at `w`. -/
def factor (w z : ℂ) : ℂ :=
  if w = 0 then z else (1 - z / w) * exp (z / w)

lemma differentiable_factor (w : ℂ) : Differentiable ℂ (factor w) := by
  unfold factor
  split <;> fun_prop

lemma factor_ne_zero {w z : ℂ} (h : z ≠ w) : factor w z ≠ 0 := by
  by_cases hw : w = 0
  · simpa [factor, hw] using h
  simp [factor, hw, sub_eq_zero, eq_div_iff hw, Ne.symm h]

private lemma log_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖log (1-z) + z‖ ≤ ‖z‖^2 := by
  have h := norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hi : (1-‖z‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  exact h.trans (by nlinarith [sq_nonneg ‖z‖])

private lemma exp_factor {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    (1 - z) * exp z = exp (log (1-z) + z) := by
  rw [exp_add, exp_log]
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  norm_num at hz

private lemma factor_bound {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) (w z : ℂ) :
    ‖factor w z‖ ≤ Real.exp ((2*(1+‖z‖)) ^ a * radius w ^ (-a)) := by
  rw [Real.rpow_neg (radius_pos _).le, ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (radius_pos _).le]
  unfold factor radius
  by_cases hw : w = 0
  · rw [if_pos hw, if_pos hw, div_one]
    have : 2 * (1 + ‖z‖) ≤ _ :=
      Real.self_le_rpow_of_one_le (by linarith [norm_nonneg z]) ha
    exact (by linarith [norm_nonneg z] : ‖z‖ ≤ _).trans (Real.add_one_le_exp _)
  rw [if_neg hw, if_neg hw]
  let u := z / w
  have hu : 2*‖u‖ ≤ 2*(1+‖z‖)/‖w‖ := by
    rw [show ‖u‖ = _ from norm_div z w, ← mul_div_assoc]
    gcongr
    linarith
  change ‖(1-u)*exp u‖ ≤ _
  by_cases h : ‖u‖ ≤ 1/2
  · rw [exp_factor h, norm_exp, Real.exp_le_exp]
    refine (re_le_norm _).trans ((log_bound h).trans ?_)
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg u)
      (by linarith) ha' (by intros; linarith)).trans
      (Real.rpow_le_rpow (norm_nonneg u) (by linarith [norm_nonneg u]) (by linarith))
  calc
    _ ≤ Real.exp ‖u‖ * Real.exp ‖u‖ := by
      rw [norm_mul, norm_exp]
      gcongr
      · exact (norm_sub_le ..).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
      · exact re_le_norm _
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, ← two_mul]
      exact hu.trans (Real.self_le_rpow_of_one_le (by linarith) ha)

/-- Genus-one product. -/
def canon (m : ι → ℕ) (r : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, factor (r i) z ^ m i

private lemma majorant (h : Count m r 2) {K : Set ℂ} (hK : IsCompact K) :
    ∃ u : ι → ℝ, Summable u ∧
      ∀ᶠ i in cofinite, ∀ z ∈ K, ‖factor (r i) z ^ m i - 1‖ ≤ u i := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  let v i := (m i : ℝ) * (R / ‖r i‖)^2
  have hv : Summable v := by
    refine ((h.summable_norm (by norm_num)).mul_left (R^2)).congr fun i ↦ ?_
    dsimp only [v]
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_pow, div_eq_mul_inv]
    exact mul_left_comm _ _ _
  refine ⟨_, hv.mul_left 2, ?_⟩
  filter_upwards [h.eventually (2*R), hv.tendsto_cofinite_zero.eventually
    (ge_mem_nhds zero_lt_one)] with i hi hvi z hz
  by_cases hm : m i = 0
  · simp [hm, v]
  have hr := hi hm
  have hr' : 0 < ‖r i‖ := by linarith
  have hz' : ‖z / r i‖ ≤ 1/2 := by
    rw [norm_div, div_le_iff₀ hr']; linarith [hb z hz]
  have hl : ‖(m i : ℂ) * (log (1-z/r i) + z/r i)‖ ≤ v i := by
    rw [norm_mul, norm_natCast]
    refine mul_le_mul_of_nonneg_left ((log_bound hz').trans ?_) (by positivity)
    rw [norm_div]
    gcongr
    exact hb z hz
  rw [factor, if_neg (norm_pos_iff.mp hr'), exp_factor hz', ← exp_nat_mul]
  exact (norm_exp_sub_one_le (hl.trans hvi)).trans (by gcongr)

lemma Count.hasProdUniformlyOn (h : Count m r 2) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun i z ↦ factor (r i) z ^ m i) (canon m r) K := by
  obtain ⟨u, hu, hb⟩ := majorant h hK
  have := hu.hasProdUniformlyOn_one_add hK (f := fun i z ↦ factor (r i) z ^ m i - 1) hb
    (fun i ↦ ((((differentiable_factor _).pow _).continuous).sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using! this

lemma Count.hasProd (h : Count m r 2) (z : ℂ) :
    HasProd (fun i ↦ factor (r i) z ^ m i) (canon m r z) :=
  (h.hasProdUniformlyOn isCompact_singleton).hasProd (Set.mem_singleton z)

end RH.LerchPort.Canonical

end

/-! ## `Binomial.lean` -/

section

namespace RH.LerchPort.EulerData

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace ZetaReg

/-- Remainder after the first k shifted powers. -/
def rem (k : ℕ) (x a u : ℂ) : ℂ :=
  (x+a) ^ (-u) - ∑ j ∈ Finset.range k,
    Ring.choose (-u) j * a ^ j * x ^ (-(u + j))

variable {x a u : ℂ}

lemma choose_succ (z : ℂ) (j : ℕ) :
    Ring.choose z (j+1) = Ring.choose z j * ((z-j)/(j+1)) := by
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j), mul_comm]
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose z (Nat.le_succ j)

lemma diff_choose (j : ℕ) : Differentiable ℂ (fun z : ℂ ↦ Ring.choose z j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [choose_succ]
    exact ih.mul ((differentiable_id.sub_const _).div_const _)

variable {B : ℝ}

private lemma norm_choose (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (j : ℕ) :
    ‖Ring.choose (-u) j‖ ≤ B^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_succ, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    rw [norm_div, show ‖(j : ℂ) + 1‖ = j + (1 : ℝ) by exact_mod_cast norm_natCast (α := ℂ) (j+1),
      div_le_iff₀ (by positivity)]
    apply (norm_sub_le ..).trans
    rw [norm_neg, norm_natCast]
    nlinarith [(by positivity : (0 : ℝ) ≤ j)]

private lemma hasSum_binomial (u : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j ↦ Ring.choose (-u) j * w^j) ((1+w)^(-u)) := by
  simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] using
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -u)).hasSum (y := w)
      (by rwa [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)])

private lemma norm_tail (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) {w : ℂ}
    (hw : B * ‖w‖ ≤ 1/2) (k : ℕ) :
    ‖(1+w)^(-u) - ∑ j ∈ Finset.range k, Ring.choose (-u) j * w^j‖ ≤ (B * ‖w‖)^k * 2 := by
  have h := hasSum_binomial u (w := w) (by nlinarith [norm_nonneg w])
  refine (HasSum.norm_le_of_bounded
    ((hasSum_nat_add_iff (f := fun j ↦ Ring.choose (-u) j * w^j) k).mpr ?_)
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      ((B * ‖w‖)^k)) ?_).trans (le_of_eq (by ring))
  · rw [sub_add_cancel]
    exact h
  · intro j
    rw [norm_mul, norm_pow]
    apply (mul_le_mul_of_nonneg_right (norm_choose hB hu _) (by positivity)).trans
    rw [← mul_pow, pow_add]
    gcongr

lemma log_mul (hx : x ≠ 0) (hxr : 0 ≤ x.re) {y : ℂ} (hy : 0 < y.re) :
    log (x*y) = log x + log y := by
  rw [log_mul_eq_add_log_iff hx (by intro e; simp [e] at hy)]
  have hx₁ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hxr)
  have hy₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hy))
  exact ⟨by linarith, by linarith⟩

lemma mul_cpow (hx : x ≠ 0) (hxr : 0 ≤ x.re) {y : ℂ} (hy : 0 < y.re) (u : ℂ) :
    (x*y)^u = x^u * y^u := by
  have hy' : y ≠ 0 := by intro e; simp [e] at hy
  rw [cpow_def_of_ne_zero (mul_ne_zero hx hy'), cpow_def_of_ne_zero hx,
    cpow_def_of_ne_zero hy', log_mul hx hxr hy, add_mul, exp_add]

private lemma rem_eq (hx : x ≠ 0) (hxr : 0 ≤ x.re) (ha : ‖a/x‖ < 1) (k : ℕ) (u : ℂ) :
    rem k x a u =
      x^(-u) * ((1+a/x)^(-u) - ∑ j ∈ Finset.range k, Ring.choose (-u) j * (a/x)^j) := by
  have hy : 0 < (1+a/x).re := by rw [add_re, one_re]; linarith [abs_le.mp (abs_re_le_norm (a/x))]
  rw [rem, show x+a = x*(1+a/x) by field_simp, mul_cpow hx hxr hy, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [neg_add, cpow_add _ _ hx, cpow_neg _ (j : ℂ), cpow_natCast, div_pow]
  ring

lemma norm_cpow (x : ℂ) (hu : ‖u‖ ≤ B) :
    ‖x ^ (-u)‖ ≤ ‖x‖ ^ (-u.re) * Real.exp (Real.pi * B) := by
  apply (norm_cpow_le x _).trans
  rw [neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (abs_arg_le_pi x) ((abs_im_le_norm u).trans hu)
    (abs_nonneg _) Real.pi_pos.le

/-- Binomial remainder bound, uniform on bounded sets of powers and shifts. -/
lemma norm_rem (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (hxr : 0 ≤ x.re)
    {A : ℝ} (ha : ‖a‖ ≤ A) (hx : 2 * B * A < ‖x‖) (k : ℕ) :
    ‖rem k x a u‖ ≤ Real.exp (Real.pi * B) * 2 * (B*A)^k * ‖x‖ ^ (-(u.re + k)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hx' : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
  have hw : B * ‖a/x‖ ≤ 1/2 := by
    rw [norm_div, ← mul_div_assoc, div_le_iff₀ hx']
    nlinarith
  rw [rem_eq (norm_pos_iff.mp hx') hxr (by nlinarith [norm_nonneg (a/x)]), norm_mul]
  apply (mul_le_mul (norm_cpow x hu) (norm_tail hB hu hw k) (norm_nonneg _) (by positivity)).trans
  rw [norm_div, neg_add, Real.rpow_add hx', Real.rpow_neg hx'.le k, Real.rpow_natCast]
  apply le_trans (b := _ * ((B * (A / ‖x‖))^k * 2))
  · exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  · rw [← mul_div_assoc, div_pow]
    exact le_of_eq (by ring)

lemma rem_two (x a u : ℂ) :
    rem 2 x a u = (x+a) ^ (-u) - x ^ (-u) + u * (a * x ^ (-(u+1))) := by
  simp [rem, Finset.sum_range_succ]
  ring

lemma rem_two_zero (x a : ℂ) : rem 2 x a 0 = 0 := by simp [rem_two]

lemma deriv_rem_two (hx : x ≠ 0) (ha : x+a ≠ 0) :
    deriv (rem 2 x a) 0 = -log (x+a) + log x + a/x := by
  have h (z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun u : ℂ ↦ z ^ (-u)) (-log z) 0 := by
    simp_rw [cpow_def_of_ne_zero hz]
    simpa using (((hasDerivAt_id' (0 : ℂ)).neg).const_mul (log z)).cexp
  have hd : DifferentiableAt ℂ (fun u : ℂ ↦ a * x ^ (-(u+1))) 0 := by
    simp_rw [cpow_def_of_ne_zero hx]
    fun_prop
  rw [show rem 2 x a = _ from funext (rem_two x a)]
  refine (((h _ ha).sub (h _ hx)).add ((hasDerivAt_id' _).mul hd.hasDerivAt)).deriv.trans ?_
  simp [cpow_neg, div_eq_mul_inv]

end ZetaReg
end RH.LerchPort.EulerData

end

/-! ## `Series.lean` -/

section

namespace RH.LerchPort.EulerData.ZetaReg

open Set Filter Complex Metric Canonical
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Terms are holomorphic and admit a summable bound on a neighborhood. -/
def SeriesAt (F : ι → E → ℂ) (x : E) : Prop :=
  ∃ b : ι → ℝ, Summable b ∧
    ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (F i) y ∧ ‖F i y‖ ≤ b i

section

variable {F : ι → E → ℂ} {x : E}

lemma seriesAt (hd : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (F i) y)
    {U : Set E} (hU : U ∈ 𝓝 x)
    {b : ι → ℝ} (hb : Summable b)
    (h : ∀ᶠ i in cofinite, ∀ y ∈ U, ‖F i y‖ ≤ b i) :
    SeriesAt F x := by
  classical
  let S := {i | ∀ y ∈ U, ‖F i y‖ ≤ b i}
  have hf : Sᶜ.Finite := h
  have ha : ∀ᶠ y in 𝓝 x, ∀ i ∈ Sᶜ, ‖F i y‖ ≤ ‖F i x‖ + 1 :=
    hf.eventually_all.mpr (fun i _ ↦
      (hd.self_of_nhds i).continuousAt.norm.eventually (ge_mem_nhds (by linarith)))
  refine ⟨fun i ↦ if i ∈ S then b i else ‖F i x‖ + 1, hb.congr_cofinite ?_, ?_⟩
  · exact h.mono (fun i hi ↦ (if_pos (show i ∈ S from hi)).symm)
  · filter_upwards [hd, hU, ha] with y hy hu ha' i
    refine ⟨hy i, ?_⟩
    split
    · exact ‹i ∈ S› y hu
    · exact ha' i ‹i ∉ S›

namespace SeriesAt

lemma hasSum (h : SeriesAt F x) : HasSum (fun i ↦ F i x) (∑' i, F i x) :=
  (h.choose_spec.1.of_norm_bounded (fun i ↦ (h.choose_spec.2.self_of_nhds i).2)).hasSum

lemma fderiv_sum (h : SeriesAt F x) :
    DifferentiableAt ℂ (fun y ↦ ∑' i, F i y) x ∧
    HasSum (fun i ↦ fderiv ℂ (F i) x) (fderiv ℂ (fun y ↦ ∑' i, F i y) x) := by
  have hs := h.hasSum.summable
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  have hx := mem_ball_self (x := x) (half_pos hr)
  have hs' := (hb.add hb).div_const (r/2)
  have hd (i : ι) (y : E) (hy : y ∈ ball x (r/2)) :
      ‖fderiv ℂ (F i) y‖ ≤ (b i + b i) / (r/2) := by
    have sub : ball y (r/2) ⊆ ball x r :=
      ball_subset_ball' (by linarith [mem_ball.mp hy])
    apply norm_fderiv_le_div_of_mapsTo_ball
      (fun z hz ↦ (h (sub hz) i).1.differentiableWithinAt) _ (half_pos hr)
    intro z hz
    exact (dist_le_norm_add_norm ..).trans (add_le_add (h (sub hz) i).2
      (h (sub (mem_ball_self (half_pos hr))) i).2)
  have d := hasFDerivAt_tsum_of_isPreconnected hs' isOpen_ball (convex_ball x _).isPreconnected
    (fun i y hy ↦ (h (ball_subset_ball (half_le_self hr.le) hy) i).1.hasFDerivAt)
    hd hx hs hx
  rw [d.fderiv]
  exact ⟨d.differentiableAt, (hs'.of_norm_bounded (fun i ↦ hd i x hx)).hasSum⟩

variable {G : ι → ℂ → ℂ} {z : ℂ}

lemma analytic (h : SeriesAt G z) : AnalyticAt ℂ (fun u ↦ ∑' i, G i u) z := by
  obtain ⟨b,hb,he⟩ := h
  exact DifferentiableOn.analyticAt
    (fun u hu ↦ (fderiv_sum (show SeriesAt G u from ⟨b,hb,hu⟩)).1.differentiableWithinAt)
    he.eventually_nhds

lemma deriv (h : SeriesAt G z) : HasSum (fun i ↦ deriv (G i) z) (deriv (fun u ↦ ∑' i, G i u) z) :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).hasSum h.fderiv_sum.2

end SeriesAt

private lemma diff_rem_at (k : ℕ) {z : ℂ} {u a : E → ℂ} (hz : z ≠ 0)
    (hu : DifferentiableAt ℂ u x) (ha : DifferentiableAt ℂ a x)
    (hne : z + a x ≠ 0) (hl : DifferentiableAt ℂ (fun t ↦ log (z + a t)) x) :
    DifferentiableAt ℂ (fun t ↦ rem k z (a t) (u t)) x := by
  unfold rem
  apply DifferentiableAt.sub
  · refine ((hl.mul hu.neg).cexp).congr_of_eventuallyEq ?_
    filter_upwards [(ha.continuousAt.const_add z).eventually_ne hne] with t ht
    rw [cpow_def_of_ne_zero ht]
    rfl
  · apply DifferentiableAt.fun_sum
    intro j _
    simp_rw [cpow_def_of_ne_zero hz]
    have hd := (diff_choose j _).comp x hu.neg
    exact (hd.mul (ha.pow _)).mul (by fun_prop)

end

def CountOne (m : ι → ℕ) (x : ι → ℂ) : Prop :=
  ∀ ⦃magnitude : ℝ⦄, 1 < magnitude → Count m x magnitude

/-- Nonzero sequence in the closed right half-plane. Only indices of nonzero
multiplicity matter. -/
structure SequenceHyp (m : ι → ℕ) (x : ι → ℂ) : Prop where
  count : CountOne m x
  ne (i : ι) : m i ≠ 0 → x i ≠ 0
  re (i : ι) : m i ≠ 0 → 0 ≤ (x i).re

variable {m : ι → ℕ} {x a : ι → ℂ}

lemma CountOne.eventually (h : CountOne m x) (R : ℝ) :
    ∀ᶠ i in cofinite, m i ≠ 0 → R < ‖x i‖ :=
  (h (by norm_num : (1 : ℝ) < 2)).eventually R

lemma CountOne.mono (h : CountOne m x) {n : ι → ℕ} (hn : ∀ i, n i ≤ m i) :
    CountOne n x :=
  fun _ hs ↦ (h hs).mono hn

lemma CountOne.of_le (h : CountOne m x) {y : ι → ℂ} {A B : ℝ}
    (hle : ∀ i, m i ≠ 0 → ‖x i‖ ≤ A + B * ‖y i‖) : CountOne m y := by
  intro s hs
  refine (h hs).summable_of_le (by linarith) (K := 1 + |A| + |B|) (by positivity)
    (Eventually.of_forall (fun i hi ↦ ?_))
  calc
    1 + ‖x i‖ ≤ 1 + (A + B * ‖y i‖) := by gcongr; exact hle i hi
    _ = 1 + A + B * ‖y i‖ := by ring
    _ ≤ _ := by
      nlinarith [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B, norm_nonneg (y i)]

private lemma SequenceHyp.series_rem_family (h : SequenceHyp m x)
    {u : E → ℂ} {a : ι → E → ℂ} {w : ι → ℂ} {t : E} {A : ℝ} {k : ℕ}
    (hu : 1 < (u t).re + k)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hd : ∀ᶠ y in 𝓝 t, DifferentiableAt ℂ u y ∧ ∀ i, m i ≠ 0 →
      DifferentiableAt ℂ (a i) y ∧ x i + a i y ≠ 0 ∧
      DifferentiableAt ℂ (fun z ↦ log (x i + a i z)) y ∧ ‖a i y‖ ≤ A) :
    SeriesAt (fun i z ↦ m i * w i * rem k (x i) (a i z) (u z)) t := by
  obtain ⟨s, hs, hs'⟩ := exists_between hu
  let B := ‖u t‖ + 1
  have hB : 1 ≤ B := by simp [B]
  have hU := hd.and (hd.self_of_nhds.1.continuousAt.eventually
    (((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_re.add continuous_const))).eventually_mem
      (show ‖u t‖ < B ∧ s < (u t).re + k from ⟨by simp [B], hs'⟩)))
  let C := Real.exp (Real.pi * B) * 2 * (B*A)^k
  refine seriesAt ?_ hU (((h.count hs).summable_norm (by linarith)).mul_left C) ?_
  · filter_upwards [hd] with y hy i
    by_cases hm : m i = 0
    · simp [hm]
    obtain ⟨ha,hne,hl,-⟩ := hy.2 i hm
    exact (diff_rem_at k (h.ne i hm) hy.1 ha hne hl).const_mul _
  · filter_upwards [h.count.eventually 1, h.count.eventually (2*B*A)] with i hi hi' z hz
    by_cases hm : m i = 0
    · simp [hm]
    have hA : 0 ≤ A := (norm_nonneg _).trans (hz.1.2 i hm).2.2.2
    rw [norm_mul, norm_mul, norm_natCast, mul_left_comm C]
    refine mul_le_mul (mul_le_of_le_one_right (by positivity) (hw i)) ?_ (norm_nonneg _) (by positivity)
    apply (norm_rem hB (le_of_lt hz.2.1) (h.re i hm) (hz.1.2 i hm).2.2.2 (hi' hm) k).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hi hm).le (neg_le_neg (le_of_lt hz.2.2))) (by positivity)

lemma SequenceHyp.weighted_rem (h : SequenceHyp m x) {w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hne : ∀ i, m i ≠ 0 → x i + a i ≠ 0)
    {A : ℝ} (ha : ∀ i, m i ≠ 0 → ‖a i‖ ≤ A)
    {k : ℕ} {u : ℂ} (hu : 1 < u.re + k) :
    SeriesAt (fun i z ↦ m i * w i * rem k (x i) (a i) z) u := by
  exact h.series_rem_family (u := id) (a := fun i _ ↦ a i) hu hw (A := A)
    (Eventually.of_forall fun _ ↦ ⟨differentiableAt_id, fun i hm ↦
      ⟨differentiableAt_const _, hne i hm, differentiableAt_const _, ha i hm⟩⟩)

lemma SequenceHyp.series_rem (h : SequenceHyp m x)
    (hne : ∀ i, m i ≠ 0 → x i + a i ≠ 0)
    {A : ℝ} (ha : ∀ i, m i ≠ 0 → ‖a i‖ ≤ A)
    {k : ℕ} {u : ℂ} (hu : 1 < u.re + k) :
    SeriesAt (fun i z ↦ m i * rem k (x i) (a i) z) u := by
  simpa only [mul_one] using h.weighted_rem (w := fun _ ↦ 1) (by simp) hne ha hu

lemma SequenceHyp.series (h : SequenceHyp m x) {u : ℂ} (hu : 1 < u.re) :
    SeriesAt (fun i z ↦ m i * x i ^ (-z)) u := by
  simpa [rem] using h.series_rem (a := fun _ ↦ 0)
    (by simpa using h.ne) (A := 0) (by simp) (k := 0) (u := u) (by simpa using hu)

def remSum (m : ι → ℕ) (x : ι → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  ∑' i, m i * rem k (x i) w u

lemma SequenceHyp.exp_deriv_remSum (h : SequenceHyp m x)
    {w : ℂ} (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    exp (-deriv (remSum m x w 2) 0) = canon m x (-w) := by
  have hd := (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl)
    (u := 0) (k := 2) (by norm_num)).deriv.neg.cexp
  apply HasProd.unique _ ((h.count (by norm_num)).hasProd _)
  refine hd.congr_fun (fun i ↦ ?_)
  change factor (x i) (-w) ^ m i = exp (-deriv _ _)
  rw [deriv_const_mul_field, ← mul_neg, exp_nat_mul]
  by_cases hm : m i = 0
  · simp [hm]
  rw [deriv_rem_two (h.ne i hm) (hne i hm), neg_add, neg_add, neg_neg,
    exp_add, exp_add, exp_neg (log _), exp_log (hne i hm), exp_log (h.ne i hm),
    factor, if_neg (h.ne i hm), neg_div, sub_neg_eq_add,
    add_mul (x i), mul_inv_cancel₀ (h.ne i hm), div_eq_mul_inv]

/-- Variable-parameter setup for a constant-across-indices shift `w`. -/
structure ShiftFamily (m : ι → ℕ) (x : ι → ℂ) (u w : E → ℂ) (t : E) : Prop where
  diff_u : DifferentiableAt ℂ u t
  diff_w : DifferentiableAt ℂ w t
  ne (i : ι) : m i ≠ 0 → x i + w t ≠ 0
  branch (i : ι) : m i ≠ 0 → DifferentiableAt ℂ (fun y ↦ log (x i + w y)) t

lemma SequenceHyp.rem_shift (h : SequenceHyp m x) {k : ℕ} {t : E} {u w : E → ℂ}
    (hd : ∀ᶠ y in 𝓝 t, ShiftFamily m x u w y)
    (hu : 1 < (u t).re + k) :
    SeriesAt (fun i z ↦ m i * rem k (x i) (w z) (u z)) t := by
  have hb := hd.self_of_nhds.diff_w.continuousAt.norm.eventually
    (ge_mem_nhds (show ‖w t‖ < ‖w t‖ + 1 by linarith))
  simpa only [mul_one] using
    h.series_rem_family hu (a := fun _ ↦ w) (w := fun _ ↦ 1) (by simp)
      ((hd.and hb).mono (fun y hy ↦
        ⟨hy.1.diff_u, fun i hm ↦ ⟨hy.1.diff_w, hy.1.ne i hm, hy.1.branch i hm, hy.2⟩⟩))

end RH.LerchPort.EulerData.ZetaReg

end

/-! ## `ShiftFamily.lean` -/

section

namespace RH.LerchPort.EulerData

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace ZetaReg

open Canonical

variable {ι : Type}

variable {m : ι → ℕ} {x : ι → ℂ}

def zeta (g : ℂ → ℂ) (u : ℂ) : ℂ := g u / (u-1)

/-- Regularized spectral zeta, encoded by its numerator `g`. -/
structure HasZeta (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ g
  hasSum (u : ℂ) (hu : 1 < u.re) :
    HasSum (fun i ↦ m i * x i ^ (-u)) (zeta g u)

def det (g : ℂ → ℂ) : ℂ := exp (-deriv (zeta g) 0)

variable {g : ℂ → ℂ} {w : ℂ}

lemma diff_zeta_zero (hg : Differentiable ℂ g) : DifferentiableAt ℂ (zeta g) 0 :=
  (hg 0).div (differentiableAt_id.sub_const _) (by norm_num)

lemma one_sub_ne {u : ℂ} (hu : 1 < u.re) : u - 1 ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hu

lemma HasZeta.unique (hg : HasZeta m x g) {f : ℂ → ℂ} (hf : HasZeta m x f) : g = f := by
  have e : g =ᶠ[𝓝 2] f := by
    filter_upwards [((isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num))] with u hu
    exact (div_left_inj' (one_sub_ne hu)).mp ((hg.hasSum u hu).unique (hf.hasSum u hu))
  exact AnalyticOnNhd.eq_of_eventuallyEq
    (fun _ _ ↦ hg.diff.analyticAt _) (fun _ _ ↦ hf.diff.analyticAt _) e

-- `corr` is the j=k+1 coefficient times the respective power of the shift,
-- with the apparent zeta pole canceled explicitly.
private def corr (g : ℂ → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  -(Ring.choose (-u) k * w^(k+1) / (k+1) * g (u+(k+1)))

private def stage (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  g u + (u-1) * (remSum m x w (k+1) u + ∑ j ∈ Finset.range k, corr g w j u)

private lemma stage_succ (h : SequenceHyp m x) (hg : HasZeta m x g)
    (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0)
    (k : ℕ) {u : ℂ} (hu : 1 < u.re + (k+1)) :
    stage m x g w (k+1) u = stage m x g w k u := by
  have huz : 1 < (u + (k+1)).re := by simpa using hu
  have hc : corr g w k u = Ring.choose (-u) (k+1) * w^(k+1) * zeta g (u+(k+1)) := by
    rw [corr, choose_succ, zeta]
    have := one_sub_ne huz
    field_simp
    ring
  have hr (j : ℕ) (hj : 1 < u.re + j) :
      HasSum (fun i ↦ m i * rem j (x i) w u) (remSum m x w j u) :=
    (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) hj).hasSum
  have hs : remSum m x w (k+1+1) u + corr g w k u = remSum m x w (k+1) u := by
    rw [hc]
    refine HasSum.unique ?_ (hr _ (by simpa using hu))
    refine ((hr _ (by push_cast; linarith)).add
      ((hg.hasSum _ huz).mul_left _)).congr_fun (fun i ↦ ?_)
    rw [rem, rem, Finset.sum_range_succ _ (k+1), Nat.cast_add, Nat.cast_one]
    ring
  rw [stage, stage, Finset.sum_range_succ, ← hs]
  ring

private lemma high (u : ℂ) : ∃ k : ℕ, 1 < u.re + (k+1 : ℕ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-u.re)
  exact ⟨k, by push_cast; linarith⟩

/-- Zeta numerator for a shifted sequence via binomial expansion to
sufficient order. -/
def shiftNum (m : ι → ℕ) (x : ι → ℂ) (g : ℂ → ℂ) (w u : ℂ) : ℂ :=
  stage m x g w (high u).choose u

namespace SequenceHyp

variable (h : SequenceHyp m x) (hg : HasZeta m x g)

include h hg

private lemma shiftNum_eq (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0)
    (u : ℂ) (k : ℕ) (hu : 1 < u.re + (k+1 : ℕ)) :
    shiftNum m x g w u = stage m x g w k u := by
  rw [shiftNum]
  have step (i : ℕ) (hi : 1 < u.re + (i+1 : ℕ)) (j : ℕ) (hj : i ≤ j) :
      stage m x g w j u = stage m x g w i u := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      refine (stage_succ h hg hne j ?_).trans ih
      push_cast at hi
      exact hi.trans_le (by gcongr)
  rcases le_total (high u).choose k with hk'|hk'
  · exact (step _ (high u).choose_spec k hk').symm
  exact step k hu _ hk'

lemma shiftNum_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u a : E → ℂ} {t : E} (hd : ∀ᶠ y in 𝓝 t, ShiftFamily m x u a y) :
    DifferentiableAt ℂ (fun y ↦ shiftNum m x g (a y) (u y)) t := by
  obtain ⟨k, hk⟩ := high (u t)
  have du := hd.self_of_nhds.diff_u
  have ee : (fun y ↦ shiftNum m x g (a y) (u y)) =ᶠ[𝓝 t]
      fun y ↦ stage m x g (a y) k (u y) := by
    filter_upwards [hd, du.continuousAt.eventually
      ((isOpen_lt continuous_const (continuous_re.add continuous_const)).eventually_mem hk)]
      with y hy hk'
    exact h.shiftNum_eq hg hy.ne _ _ hk'
  have hc (j : ℕ) : DifferentiableAt ℂ (fun y ↦ corr g (a y) j (u y)) t := by
    unfold corr
    simp_rw [div_eq_mul_inv]
    exact (((((diff_choose j _).comp t du.neg).mul (hd.self_of_nhds.diff_w.pow _)).mul_const _).mul
      ((hg.diff _).comp t (du.add_const _))).neg
  have hr := (h.rem_shift hd hk).fderiv_sum.1
  refine DifferentiableAt.congr_of_eventuallyEq ?_ ee
  exact ((hg.diff _).comp t du).add ((du.sub_const _).mul
    (hr.add (DifferentiableAt.fun_sum (fun j _ ↦ hc j))))

private lemma shiftNum_zeta (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    HasZeta m (fun i ↦ x i + w) (shiftNum m x g w) := by
  refine ⟨fun u ↦ h.shiftNum_diff hg (u := id) (a := fun _ ↦ w)
    (Eventually.of_forall fun _ ↦ ⟨differentiableAt_id, differentiableAt_const _,
      hne, fun _ _ ↦ differentiableAt_const _⟩), fun u hu ↦ ?_⟩
  have hu' : 1 < u.re + (0+1 : ℕ) := by push_cast; linarith
  have hr := (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) hu').hasSum
  have he : zeta (shiftNum m x g w) u = zeta g u + remSum m x w (0+1) u := by
    rw [zeta, zeta, h.shiftNum_eq hg hne u 0 hu', stage, Finset.range_zero, Finset.sum_empty,
      add_zero, add_div, mul_div_cancel_left₀ _ (one_sub_ne hu)]
  rw [he]
  refine ((hg.hasSum _ hu).add hr).congr_fun (fun i ↦ ?_)
  simp [rem]
  ring

/-- Shifting a spectral sequence by a constant. The residue is unchanged;
the zeta value at zero is affine-linear, and the determinant varies by
a genus-one product and an exponential in the finite part at one. -/
lemma shift (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    let f := shiftNum m x g w
    HasZeta m (fun i ↦ x i + w) f ∧
      f 1 = g 1 ∧
      zeta f 0 = zeta g 0 - w * g 1 ∧
      det f = det g * exp (w * deriv g 1) * canon m x (-w) := by
  intro f
  have he (u) := h.shiftNum_eq hg hne u
  change ∀ u k, _ → f u = _ at he
  have ee : zeta f =ᶠ[𝓝 0]
      (fun u ↦ zeta g u - w * g (u + 1) + remSum m x w 2 u) := by
    have hu : 1 < (0 : ℂ).re + (1+1 : ℕ) := by norm_num
    filter_upwards [((isOpen_lt continuous_const (continuous_re.add continuous_const)).mem_nhds
      hu), eventually_ne_nhds zero_ne_one] with u hu hu'
    rw [zeta, zeta, he u 1 hu, stage, add_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hu')]
    simp [corr]
    ring
  refine ⟨h.shiftNum_zeta hg hne, ?_, ?_, ?_⟩
  · rw [he 1 0 (by norm_num), stage]
    simp
  · simpa [remSum, rem_two_zero] using ee.self_of_nhds
  · have hd : deriv (zeta f) 0 =
        deriv (zeta g) 0 - w * deriv g 1 + deriv (remSum m x w 2) 0 := by
      have hr : DifferentiableAt ℂ (remSum m x w 2) 0 :=
        (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl) (by norm_num)).analytic.differentiableAt
      rw [ee.deriv_eq, deriv_fun_add _ hr, deriv_fun_sub (diff_zeta_zero hg.diff),
        deriv_const_mul_field, deriv_comp_add_const, zero_add]
      · exact (((hg.diff.comp (differentiable_id.add_const 1)) _).const_mul _)
      · exact (diff_zeta_zero hg.diff).sub
          (((hg.diff.comp (differentiable_id.add_const 1)) _).const_mul _)
    rw [det, det, hd, neg_add, neg_sub', sub_neg_eq_add, exp_add, exp_add, h.exp_deriv_remSum hne]

end SequenceHyp
end ZetaReg
end RH.LerchPort.EulerData

end

/-! ## `Lerch.lean` -/

section

namespace RH.LerchPort.EulerData

open Set Filter Complex
open scoped Topology Real

namespace ZetaReg

open Canonical

private def succSeq (n : ℕ) : ℂ := n + 1

private lemma hyp_succ : SequenceHyp (fun _ ↦ 1) succSeq where
  ne i _ := by unfold succSeq; exact_mod_cast i.succ_ne_zero
  re i _ := by simp [succSeq]; positivity
  count := by
    intro a ha
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-a)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ((summable_nat_add_iff 2).mpr h).congr (fun n ↦ ?_)
    rw [succSeq, ← Nat.cast_add_one, norm_natCast]
    push_cast
    rw [one_mul]
    congr 1
    ring

private lemma zeta_one {u : ℂ} (hu : u ≠ 1) :
    zeta riemannZeta₁ u = riemannZeta u := by
  rw [riemannZeta_eq_inv_sub_mul hu, zeta, div_eq_mul_inv, mul_comm]

private lemma hasZeta_one : HasZeta (fun _ ↦ 1) succSeq riemannZeta₁ where
  diff := differentiable_riemannZeta₁
  hasSum u hu := by
    rw [zeta_one (sub_ne_zero.mp (one_sub_ne hu)),
      zeta_eq_tsum_one_div_nat_add_one_cpow hu]
    simpa [succSeq, cpow_neg] using (hyp_succ.series hu).hasSum

private lemma det_one : det riemannZeta₁ = exp (log (2*π) / 2) := by
  have e : zeta riemannZeta₁ =ᶠ[𝓝 0] riemannZeta :=
    (eventually_ne_nhds zero_ne_one).mono (fun _ h ↦ zeta_one h)
  rw [det, e.deriv_eq, deriv_riemannZeta_zero, neg_div, neg_neg]

private lemma partial_canon (w : ℂ) (n : ℕ) :
    ∏ i ∈ Finset.range n, factor (succSeq i) (-w) =
      (∏ i ∈ Finset.range n, (w + (i + 1))) / n.factorial *
        exp (-w * harmonic n) := by
  have he (i : ℕ) : factor (succSeq i) (-w) =
      (w + (i + 1)) / (i + 1) * exp (-w * (i + 1 : ℂ)⁻¹) := by
    have hi : succSeq i ≠ 0 := hyp_succ.ne _ one_ne_zero
    rw [factor, if_neg hi, neg_div, sub_neg_eq_add, succSeq, add_div,
      div_self (show (i+1 : ℂ) ≠ 0 from hi), add_comm 1, neg_mul, div_eq_mul_inv]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← exp_sum, ← Finset.mul_sum,
    Nat.factorial_eq_prod_range_add_one, harmonic]
  push_cast
  rfl

private lemma partial_eq (w : ℂ) (hw : w ≠ 0)
    (hne : ∀ i, succSeq i + w ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    w * GammaSeq w n * ∏ i ∈ Finset.range n, factor (succSeq i) (-w) =
      exp (-w * ((harmonic n : ℂ) - log n)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : ∏ i ∈ Finset.range n, (w + (i + 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [add_comm]
    exact hne i
  have nf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [GammaSeq, partial_canon, Finset.prod_range_succ', cpow_def_of_ne_zero hn']
  push_cast
  rw [add_zero,
    show -w * ((harmonic n : ℂ) - log n) = log n * w + -w * harmonic n by ring, exp_add]
  field_simp

private lemma gamma_mul_canon (w : ℂ) (hne : ∀ i, succSeq i + w ≠ 0) :
    Gamma (w+1) * canon (fun _ ↦ 1) succSeq (-w) =
      exp (-w * Real.eulerMascheroniConstant) := by
  have hp := (hyp_succ.count (by norm_num)).hasProd (-w)
  simp only [pow_one] at hp
  by_cases hw : w = 0
  · subst w
    have h (i : ℕ) : factor (succSeq i) (-0) = 1 := by
      simp [factor, hyp_succ.ne i one_ne_zero]
    simp_rw [h] at hp
    rw [← hp.tprod_eq]
    simp
  rw [Gamma_add_one w hw]
  apply tendsto_nhds_unique
    ((tendsto_const_nhds.mul (GammaSeq_tendsto_Gamma w)).mul hp.tendsto_prod_nat)
  have h := (Real.tendsto_harmonic_sub_log.ofReal.const_mul (-w)).cexp
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [partial_eq w hw hne n hn, ofReal_sub, ofReal_log (by positivity)]
  push_cast
  rfl

/-- Hurwitz zeta at zero and Lerch's formula. -/
lemma lerch (z : ℂ) (hz : 0 < z.re) :
    ∃ g, HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ z+n) g ∧
      g 1 = 1 ∧ zeta g 0 = 1/2 - z ∧
      det g = exp (log (2*π)/2) / Gamma z := by
  let w := z - 1
  have e (i : ℕ) : succSeq i + w = z+i := by unfold succSeq w; ring
  have hne (i : ℕ) : succSeq i + w ≠ 0 := by
    rw [e]
    apply ne_of_apply_ne re
    simp
    positivity
  obtain ⟨hg, h1, h0, hd⟩ := hyp_succ.shift hasZeta_one (fun i _ ↦ hne i)
  rw [funext e] at hg
  rw [riemannZeta₁_one] at h0 h1
  refine ⟨_, hg, h1, ?_, ?_⟩
  · rw [h0, zeta_one zero_ne_one, riemannZeta_zero]
    unfold w
    ring
  · rw [hd, det_one, deriv_riemannZeta₁_one, eq_div_iff (Gamma_ne_zero_of_re_pos hz),
      mul_assoc, mul_comm _ (Gamma z)]
    have eq := gamma_mul_canon w hne
    rw [show w+1 = z from sub_add_cancel ..] at eq
    rw [eq, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

lemma norm_power (x u : ℂ) {c : ℝ} (hc : 0 < c) :
    (x/c) ^ (-u) = (c : ℂ) ^ u * x ^ (-u) := by
  by_cases hx : x = 0
  · subst x
    by_cases hu : u = 0 <;> simp [hu]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cpow_def_of_ne_zero (div_ne_zero hx hc'), cpow_def_of_ne_zero hc',
    cpow_def_of_ne_zero hx, div_eq_mul_inv, ← ofReal_inv,
    log_mul_ofReal _ (by positivity) _ hx, Real.log_inv, ofReal_neg,
    ofReal_log hc.le, add_mul, neg_mul_neg, exp_add]

/-- Numerator `(u-1)ζ(u,a)` (used for `0 < a.re`). -/
def hurwitzNum (a : ℂ) : ℂ → ℂ :=
  if h : 0 < a.re then (lerch a h).choose else 0

lemma hurwitzNum_spec (z : ℂ) (hz : 0 < z.re) :
    HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ z+n) (hurwitzNum z) ∧
      hurwitzNum z 1 = 1 ∧ zeta (hurwitzNum z) 0 = 1/2 - z ∧
      det (hurwitzNum z) = exp (log (2*π)/2) / Gamma z := by
  rw [hurwitzNum, dif_pos hz]
  exact (lerch z hz).choose_spec

lemma lerch_normalized (z : ℂ) (hz : 0 < z.re) :
    let g := fun u ↦ (π : ℂ) ^ u * hurwitzNum (z/2) u
    HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ (z+2*n)/(2*π)) g ∧
      g 1 = π ∧ zeta g 0 = 1/2 - z/2 ∧
      (det g)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ * Gammaℝ z := by
  have hz' : 0 < (z/2).re := by simp [hz]
  generalize hf : hurwitzNum (z/2) = f
  have h := hurwitzNum_spec (z/2) hz'
  rw [hf] at h
  obtain ⟨hf, f1, f0, fd⟩ := h
  intro g
  have he : zeta g = fun u ↦ (π : ℂ) ^ u * zeta f u := by
    ext u : 1
    exact mul_div_assoc _ _ _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨⟨?_, ?_⟩, by simp [g, f1], by simp [he, f0], ?_⟩
  · unfold g
    simp_rw [cpow_def_of_ne_zero hπ]
    exact Differentiable.mul (by fun_prop) hf.diff
  · intro u hu
    rw [he]
    refine ((hf.hasSum _ hu).mul_left _).congr_fun (fun n ↦ ?_)
    rw [Nat.cast_one, one_mul, one_mul,
      show (z+2*n)/(2*π) = (z/2+n)/π by field_simp,
      norm_power _ _ Real.pi_pos]
  · have hd : HasDerivAt (fun u : ℂ ↦ (π : ℂ)^u) (log π) 0 := by
      simp_rw [cpow_def_of_ne_zero hπ]
      simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (log π)).cexp
    rw [det, he, (hd.fun_mul (diff_zeta_zero hf.diff).hasDerivAt).deriv,
        cpow_zero, one_mul, neg_add, exp_add, ← det, fd, f0]
    have hs : (Real.sqrt 2 : ℂ) = exp (log 2 / 2) := by
      have h := (Real.exp_log (show 0 < Real.sqrt 2 by positivity)).symm
      rw [Real.log_sqrt (by norm_num)] at h
      conv_lhs => rw [h, ofReal_exp, ofReal_div, ofReal_log (by norm_num), ofReal_ofNat]
    rw [← mul_div_assoc, inv_div, div_eq_mul_inv, ← exp_add, ← exp_neg,
      log_mul_ofReal _ Real.pi_pos _ (by norm_num), ofReal_log Real.pi_pos.le,
      hs, Gammaℝ, cpow_def_of_ne_zero hπ,
      ← mul_assoc, ← exp_neg, ← exp_add, mul_comm (Gamma _)]
    congr 2
    ring

end ZetaReg
end RH.LerchPort.EulerData

end

