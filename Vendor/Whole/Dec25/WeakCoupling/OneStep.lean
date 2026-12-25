import Vendor.Whole.Dec25.WeakCoupling.BlockCheck

/-!
# The comparison of gaps as a statement about one doubling of scale

* `OneStepAbove β₀` (**a hypothesis, not proved**): along the blocking flow from Wilson's weight at each `β ≥ β₀`, at every step **before** the
  weight enters the region of the gap, a ratio `e^{-δ}` of the blocked theory on the side `⌊L/2⌋` gives the ratio `e^{-(1-η)δ/2}` of the
  theory before that step on the side `L`, for large `L`. The corrections `η` depend on the number of steps still to go, and their product
  `∏ (1 - η)` stays above one `κ > 0`. The shape is that of ym_gap's `FoldBlock.RatioCompressionCorrAt`.
* **`blockRateAbove_of_oneStep`**: `OneStepAbove β₀ → BlockRateAbove β₀`, by iteration; `uniformGap_weak_of_oneStep`: and the gap of Wilson's
  theory at weak coupling.

The checks:
* `blockSteps_eq_zero`, `oneStep_vacuous`: for `0 ≤ β ≤ 1/14` there is no step before the entry, so the hypothesis asks nothing there.
* **`not_oneStepAll_of_finiteMass`**: asked at **every** step, without the stop at the entry, the statement is false at each `β ≥ 0` where
  Wilson's theory has a finite mass (`FiniteMass β`: some ratio `ρ > 0` that the transfer operator does not have, on arbitrarily large sides).
  In the region of the gap the exponent of the blocked weight is multiplied by at least `3` at each step (`near_mkStep`), and the side is only
  halved. `FiniteMass` is **a hypothesis, not proved here**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator RH.SpectralWeight

/-! ## A constant factor of the weight -/

theorem hasRatio_of_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {C r : ℝ} (hC : 0 < C)
    (h : HasRatio (C • T) r) : HasRatio T r := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h
  refine ⟨lam / C, Ω, div_pos hl hC, hΩ, ?_, fun f h0 => ?_⟩
  · have h1 : C • T Ω = lam • Ω := hT
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  · have h1 : ‖C • T f‖ ≤ r * lam * ‖f‖ := hf f h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC] at h1
    calc ‖T f‖ = C * ‖T f‖ / C := by field_simp
      _ ≤ r * lam * ‖f‖ / C := div_le_div_of_nonneg_right h1 hC.le
      _ = _ := by ring

theorem kerOp_smul {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (C : ℝ) (K : C(X × X, ℝ)) : kerOp μ (C • K) = C • kerOp μ K := by
  ext1 f
  apply Lp.ext
  have h3 : ((C • kerOp μ K) f : X → ℝ) =ᵐ[μ] fun x => C * (kerOp μ K f) x := by
    filter_upwards [Lp.coeFn_smul C (kerOp μ K f)] with x hx
    exact hx
  filter_upwards [kerOp_ae μ (C • K) f, kerOp_ae μ K f, h3] with x h1 h2 h4
  rw [h1, h4, h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Dividing the weight by its maximum multiplies the transfer operator by a constant. -/
theorem transferW_renorm (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : ∃ C : ℝ, 0 < C ∧ transferW (renorm ω) L = C • transferW ω L := by
  set M := ω.w (exists_max ω).choose with hM
  have hM0 : 0 < M := ω.w_pos _
  set a : ℝ := ∏ _x : SliceSite L, ∏ _j : Fin 3, (Real.sqrt M)⁻¹ with ha
  set b : ℝ := ∏ _x : SliceSite L, ∏ _i : Fin 3, M⁻¹ with hb
  have ha0 : 0 < a := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => inv_pos.2 (Real.sqrt_pos.2 hM0)
  have hb0 : 0 < b := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => inv_pos.2 hM0
  have hS : ∀ U : SliceConfig 2 L, sliceW (renorm ω) U = a * sliceW ω U := fun U => by
    unfold sliceW
    rw [ha, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    show Real.sqrt (ω.w _ / M) = (Real.sqrt M)⁻¹ * Real.sqrt (ω.w _)
    rw [Real.sqrt_div (ω.w_pos _).le, div_eq_inv_mul]
  have hT : ∀ (U V : SliceConfig 2 L) W, timeW (renorm ω) U W V = b * timeW ω U W V := fun U V W => by
    unfold timeW
    rw [hb, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    show ω.w _ / M = M⁻¹ * ω.w _
    rw [div_eq_inv_mul]
  refine ⟨a * b * a, by positivity, ?_⟩
  unfold transferW
  rw [← kerOp_smul]
  congr 1
  ext ⟨U, V⟩
  rw [ContinuousMap.smul_apply, smul_eq_mul, kernelW_apply, kernelW_apply, hS, hS]
  have hl : linkW (renorm ω) U V = b * linkW ω U V := by
    unfold linkW
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun W => hT U V W)
  rw [hl]; ring

theorem hasRatio_of_renorm {ω : PlaqWeight 2} {L : ℕ} [NeZero L] {r : ℝ} (h : HasRatio (transferW (renorm ω) L) r) :
    HasRatio (transferW ω L) r := by
  obtain ⟨C, hC, e⟩ := transferW_renorm ω L
  rw [e] at h
  exact hasRatio_of_smul hC h

theorem transferW_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] : transferW (wilson 2 hβ) L = transfer 2 L β := by
  unfold transferW transfer
  rw [kernelW_wilson]

/-! ## Iteration -/

/-- The ratio `r` on the side `n`, when `n` is a side. -/
def RatioAt (ω : PlaqWeight 2) (n : ℕ) (r : ℝ) : Prop := ∀ _ : NeZero n, HasRatio (transferW ω n) r

/-- One doubling of scale between the weights `ω` (fine) and `ω'` (coarse), with the factor `f`, from the side `N` on. -/
def Doubles (ω ω' : PlaqWeight 2) (f : ℝ) (N : ℕ) : Prop :=
  ∀ (L : ℕ) [NeZero L] [NeZero (L / 2)], N ≤ L → ∀ δ : ℝ, 0 < δ →
    HasRatio (transferW ω' (L / 2)) (Real.exp (-δ)) → HasRatio (transferW ω L) (Real.exp (-(f * δ / 2)))

/-- **The doublings compose.** -/
theorem doubles_iterate (K : ℕ) : ∀ (ω : ℕ → PlaqWeight 2) (f : ℕ → ℝ) (N : ℕ → ℕ), (∀ i, 0 < f i) →
    (∀ i, i < K → Doubles (ω i) (ω (i + 1)) (f i) (N i)) → ∀ L : ℕ, (∀ i, i < K → N i ≤ L / 2 ^ i) → 1 ≤ L / 2 ^ K →
      ∀ δ : ℝ, 0 < δ → RatioAt (ω K) (L / 2 ^ K) (Real.exp (-δ)) →
        RatioAt (ω 0) L (Real.exp (-((∏ i ∈ Finset.range K, f i) * δ / 2 ^ K))) := by
  induction K with
  | zero =>
    intro ω f N _ _ L _ _ δ _ h
    simpa using h
  | succ K ih =>
    intro ω f N hf hd L hN hL δ hδ h
    have e : ∀ i, L / 2 / 2 ^ i = L / 2 ^ (i + 1) := fun i => by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have h1 := ih (fun i => ω (i + 1)) (fun i => f (i + 1)) (fun i => N (i + 1)) (fun i => hf _)
      (fun i hi => hd (i + 1) (by omega)) (L / 2) (fun i hi => by rw [e]; exact hN (i + 1) (by omega)) (by rw [e]; exact hL) δ hδ
      (by rw [e]; exact h)
    intro _
    have hL2 : 1 ≤ L / 2 := by
      have h2 : L / 2 ^ (K + 1) ≤ L / 2 := Nat.div_le_div_left (by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)) (by norm_num)
      omega
    have : NeZero (L / 2) := ⟨by omega⟩
    set P := ∏ i ∈ Finset.range K, f (i + 1) with hP
    have hP0 : 0 < P := Finset.prod_pos fun i _ => hf _
    have h3 := hd 0 (by omega) L (by simpa using hN 0 (by omega)) (P * δ / 2 ^ K) (by positivity) (h1 inferInstance)
    have e2 : f 0 * (P * δ / 2 ^ K) / 2 = (∏ i ∈ Finset.range (K + 1), f i) * δ / 2 ^ (K + 1) := by
      rw [Finset.prod_range_succ', ← hP, pow_succ]; field_simp
    rw [e2] at h3
    exact h3

/-- A side large enough for finitely many conditions on its halvings. -/
theorem exists_side (K : ℕ) (N : ℕ → ℕ) : ∃ M : ℕ, ∀ L, M ≤ L → (∀ i, i < K → N i ≤ L / 2 ^ i) ∧ 1 ≤ L / 2 ^ K := by
  refine ⟨∑ i ∈ Finset.range K, 2 ^ i * N i + 2 ^ K, fun L hL => ⟨fun i hi => ?_, ?_⟩⟩
  · rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    have h1 : 2 ^ i * N i ≤ ∑ i ∈ Finset.range K, 2 ^ i * N i :=
      Finset.single_le_sum (f := fun i => 2 ^ i * N i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    exact h1.trans ((Nat.le_add_right _ _).trans hL)
  · rw [Nat.le_div_iff_mul_le (by positivity)]; omega

/-! ## The one-step hypothesis -/

/-- **One doubling of scale (a hypothesis, not proved)**, at the couplings `β ≥ β₀` and the steps before the entry into the region of the gap.
`η j` is the correction at the step with `j` steps still to go after it. -/
def OneStepAbove (β₀ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ →
      ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N

/-- **The comparison over all the scales from the comparison over one.** -/
theorem blockRateAbove_of_oneStep {β₀ : ℝ} (h : OneStepAbove β₀) : BlockRateAbove β₀ := by
  obtain ⟨η, κ, hκ, hη, hprod, h⟩ := h
  refine ⟨κ, hκ, fun β hβ hβ₀ => ?_⟩
  set K := blockSteps hβ with hK
  have h' : ∀ i, ∃ N : ℕ, i < K → Doubles (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (K - 1 - i)) N := fun i => by
    by_cases hi : i < K
    · obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using h'
  obtain ⟨M, hM⟩ := exists_side K N
  refine ⟨M, fun L _ _ hL δ hδ hr => ?_⟩
  have h1 := doubles_iterate K (fun i => mkIter i (wilson 2 hβ)) (fun i => 1 - η (K - 1 - i)) N (fun i => by linarith [hη (K - 1 - i)])
    (fun i hi => hN i hi) L (hM L hL).1 (hM L hL).2 δ hδ (fun _ => hasRatio_of_renorm hr)
  have h2 : HasRatio (transfer 2 L β) (Real.exp (-((∏ i ∈ Finset.range K, (1 - η (K - 1 - i))) * δ / 2 ^ K))) := by
    rw [← transferW_wilson hβ]; exact h1 inferInstance
  refine h2.mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [Finset.prod_range_reflect (fun j => 1 - η j) K]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod K) hδ.le) (by positivity)

/-- The gap of Wilson's theory at weak coupling from the one-step hypothesis. -/
theorem uniformGap_weak_of_oneStep (h : ∃ β₁ : ℝ, OneStepAbove β₁) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap 2 β :=
  uniformGap_weak_of_blockRateAbove (h.imp fun _ => blockRateAbove_of_oneStep)

/-! ## Check: small coupling -/

open Classical in
/-- For `β ≤ 1/14` Wilson's weight is in the region at the start. -/
theorem blockSteps_eq_zero {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) : blockSteps hβ = 0 := by
  refine (Nat.find_eq_zero _).2 (entered_of_floor ?_)
  show 13 / 15 < (wilson 2 hβ).w _ / (wilson 2 hβ).w _
  have hpos := (wilson 2 hβ).w_pos (exists_max (wilson 2 hβ)).choose
  have hE : 13 / 15 < Real.exp (-(2 * β)) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (by linarith : -(1 / 7 : ℝ) ≤ -(2 * β)))
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  refine hE.trans_le ((le_div_iff₀ hpos).2 ?_)
  have h1 : Real.exp (-(2 * β)) ≤ (wilson 2 hβ).w (exists_min (wilson 2 hβ)).choose := (wilson 2 hβ).lo _
  exact (mul_le_of_le_one_right (Real.exp_pos _).le ((wilson 2 hβ).hi _)).trans h1

/-- So the hypothesis asks nothing for `β ≤ 1/14`. -/
theorem oneStep_vacuous {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) (i : ℕ) : ¬ i < blockSteps hβ := by
  rw [blockSteps_eq_zero hβ h]; omega

/-! ## Check: the statement without the stop -/

/-- The values of the weight are within the share `ε` of each other. -/
def Near (ε : ℝ) (ω : PlaqWeight 2) : Prop := ∀ x y, (1 - ε) * ω.w y ≤ ω.w x

theorem near_pow {ε : ℝ} (h1 : ε ≤ 1) {ω : PlaqWeight 2} (h : Near ε ω) : Near (4 * ε) (powW ω) := fun x y => by
  show (1 - 4 * ε) * ω.w y ^ 4 ≤ ω.w x ^ 4
  have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (ω.w_pos y).le) (h x y) 4
  have h3 := one_add_mul_le_pow (a := -ε) (by linarith) 4
  rw [mul_pow] at h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_pos (ω.w_pos y) 4).le) h2
  push_cast at h3
  calc 1 - 4 * ε = 1 + 4 * -ε := by ring
    _ ≤ (1 + -ε) ^ 4 := h3
    _ = _ := by ring

/-- **A convolution squares the deviation from the constant.** -/
theorem near_conv {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) {ω : PlaqWeight 2} (h : Near ε ω) : Near (8 * ε ^ 2) (convW ω) := by
  obtain ⟨m, hm⟩ := exists_max ω
  set M := ω.w m
  have hM : 0 < M := ω.w_pos m
  set a := ∫ g, ω.w g ∂sunHaar 2 with ha
  have a1 : (1 - ε) * M ≤ a := by
    have := integral_mono (μ := sunHaar 2) (integrable_const ((1 - ε) * M)) (int_c ω.cont) fun g => h g m
    simpa using this
  have hφ : ∀ g, |ω.w g - a| ≤ ε * M := fun g => by
    have a2 : a ≤ M := by
      have := integral_mono (μ := sunHaar 2) (int_c ω.cont) (integrable_const M) hm
      simpa using this
    rw [abs_le]; constructor <;> linarith [hm g, h g m]
  have key : ∀ x, |(convW ω).w x - a ^ 2| ≤ ε ^ 2 * M ^ 2 := fun x => by
    have c2 : Continuous fun g : SUN 2 => ω.w (g⁻¹ * x) := ω.cont.comp (by fun_prop)
    have i2 : ∫ g, ω.w (g⁻¹ * x) ∂sunHaar 2 = a := by
      rw [integral_inv_eq_self (fun g => ω.w (g * x)), integral_mul_right_eq_self (fun g => ω.w g)]
    have j1 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (ω.cont.mul c2)
    have j2 : Integrable (fun g => a * ω.w g) (sunHaar 2) := int_c (continuous_const.mul ω.cont)
    have j3 : Integrable (fun g => a * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (continuous_const.mul c2)
    have j4 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - a * ω.w g) (sunHaar 2) := j1.sub j2
    have j5 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - a * ω.w g - a * ω.w (g⁻¹ * x)) (sunHaar 2) := j4.sub j3
    have e : ∫ g, (ω.w g - a) * (ω.w (g⁻¹ * x) - a) ∂sunHaar 2 = (convW ω).w x - a ^ 2 := by
      have e1 : ∀ g, (ω.w g - a) * (ω.w (g⁻¹ * x) - a) =
          ω.w g * ω.w (g⁻¹ * x) - a * ω.w g - a * ω.w (g⁻¹ * x) + a ^ 2 := fun g => by ring
      simp only [e1]
      rw [integral_add j5 (integrable_const _), integral_sub j4 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, i2,
        ← ha, convW_w]
      simp; ring
    rw [← e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε ^ 2 * M ^ 2) (Eventually.of_forall fun g => ?_)).trans (by simp)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ω.w g - a| * |ω.w (g⁻¹ * x) - a| ≤ (ε * M) * (ε * M) := mul_le_mul (hφ _) (hφ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  intro x y
  have k1 := (abs_le.1 (key x)).1
  have k2 := (abs_le.1 (key y)).2
  have a3 : M ^ 2 / 4 ≤ a ^ 2 := by
    have : M / 2 ≤ a := by nlinarith
    nlinarith
  by_cases hε : 8 * ε ^ 2 ≤ 1
  · have k3 : (1 - 8 * ε ^ 2) * (convW ω).w y ≤ (1 - 8 * ε ^ 2) * (a ^ 2 + ε ^ 2 * M ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k4 : 2 * (ε ^ 2 * M ^ 2) ≤ 8 * ε ^ 2 * a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left a3 (sq_nonneg ε)]
    nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg ε) (sq_nonneg M))]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((convW ω).w_pos y).le).trans ((convW ω).w_pos x).le

/-- The deviation from which on the flow falls faster than the side. -/
def e₀ : ℝ := 1 / 131072

/-- **Near the constant weight one step at least cubes the deviation.** -/
theorem near_mkStep {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ e₀) {ω : PlaqWeight 2} (h : Near ε ω) : Near (ε ^ 3) (mkStep ω) := by
  unfold e₀ at h1
  have h2 := near_conv (by linarith) (by linarith) (near_pow (by linarith) h)
  have h3 : 8 * (4 * ε) ^ 2 ≤ 1 / 2 := by nlinarith
  have h4 := near_conv (by positivity) h3 h2
  intro x y
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((mkStep ω).w_pos y).le) (h4 x y)
  have h5 : 8 * (8 * (4 * ε) ^ 2) ^ 2 = 131072 * ε * ε ^ 3 := by ring
  have h6 : 131072 * ε * ε ^ 3 ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem near_iterate {ω : PlaqWeight 2} (h : Near e₀ ω) (j : ℕ) : Near (e₀ ^ 3 ^ j) (mkIter j ω) := by
  have he : 0 < e₀ := by unfold e₀; norm_num
  induction j with
  | zero =>
    rw [pow_zero, pow_one]; exact h
  | succ j ih =>
    rw [mkIter_succ, pow_succ, pow_mul]
    exact near_mkStep (by positivity) (pow_le_of_le_one he.le (by unfold e₀; norm_num) (by positivity)) ih

/-- The ratio of the 4D theory with a weight near the constant. -/
theorem hasRatio_of_near {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ e₀) {ω : PlaqWeight 2} (h : Near ε ω) {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    HasRatio (transferW ω L) (2 * ε) := by
  unfold e₀ at h1
  refine hasRatio_of_renorm ?_
  have hc : 1 - ε ≤ (renorm ω).c := (le_div_iff₀ (ω.w_pos _)).2 (h _ _)
  have hc1 := (renorm ω).c_le_one
  have hτ : (1 - (renorm ω).c) / (1 + (renorm ω).c) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hs : (1 : ℝ) ≤ (2 * ε)⁻¹ := (one_le_inv₀ (by positivity)).2 (by linarith)
  have h2 := infl_hasRatio (renorm ω) hL (infl_floor (renorm ω)) hs (by
    rw [inv_inv]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hτ (by positivity)) ?_
    have e : ε * ((2 * ε)⁻¹ + 2 * ε + 12) = 1 / 2 + 2 * ε ^ 2 + 12 * ε := by field_simp
    rw [e]; nlinarith)
  rwa [inv_inv] at h2

/-- **Wilson's theory at `β` has a finite mass (a hypothesis, not proved)**: some `ρ > 0` is not a ratio of its transfer operator on arbitrarily
large sides. -/
def FiniteMass (β : ℝ) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ ∀ L₀ : ℕ, ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ¬ HasRatio (transfer 2 L β) ρ

/-- The one-step statement at **every** step of the flow from `β`, without the stop at the entry. -/
def OneStepAll {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ i, ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η i) N

/-- **Without the stop at the entry the one-step statement fails wherever Wilson's theory has a finite mass.** -/
theorem not_oneStepAll_of_finiteMass {β : ℝ} (hβ : 0 ≤ β) (hm : FiniteMass β) : ¬ OneStepAll hβ := by
  rintro ⟨η, κ, hκ, hη, hprod, h⟩
  obtain ⟨ρ, hρ, hm⟩ := hm
  choose N hN using h
  have he : 0 < e₀ := by unfold e₀; norm_num
  obtain ⟨k₀, hk₀⟩ := mk_reaches hβ (by linarith : 1 - e₀ < 1)
  have hnear : Near e₀ (mkIter k₀ (wilson 2 hβ)) := hk₀ k₀ le_rfl
  -- a number of further steps that beats `ρ`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -Real.log ρ ≤ κ * 3 ^ j / 2 ^ (k₀ + j) := by
    have ht : Tendsto (fun j : ℕ => κ / 2 ^ k₀ * (3 / 2 : ℝ) ^ j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by positivity)
    obtain ⟨j, hj⟩ := (ht.eventually (eventually_ge_atTop (-Real.log ρ))).exists
    refine ⟨j, hj.trans (le_of_eq ?_)⟩
    rw [div_pow, pow_add]; field_simp
  set K := k₀ + j with hK
  obtain ⟨M, hM⟩ := exists_side K N
  obtain ⟨L, hL0, hL, hno⟩ := hm (max M (2 ^ K * 2))
  obtain ⟨h1, h2⟩ := hM L ((le_max_left _ _).trans hL)
  have hL2 : 2 ≤ L / 2 ^ K := (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm]; exact (le_max_right _ _).trans hL)
  have hnearK : Near (e₀ ^ 3 ^ j) (mkIter K (wilson 2 hβ)) := by
    have e : mkIter K (wilson 2 hβ) = mkIter j (mkIter k₀ (wilson 2 hβ)) := by
      unfold mkIter; rw [hK, add_comm, Function.iterate_add_apply]
    rw [e]; exact near_iterate hnear j
  have h3j : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  have hrat : RatioAt (mkIter K (wilson 2 hβ)) (L / 2 ^ K) (Real.exp (-(3 ^ j : ℝ))) := by
    intro _
    refine (hasRatio_of_near (by positivity) (pow_le_of_le_one he.le (by unfold e₀; norm_num) (by positivity)) hnearK hL2).mono ?_
    have a1 : e₀ ≤ Real.exp (-2) := by
      have b1 : Real.exp 2 ≤ 131072 := by
        have := Real.exp_one_lt_d9
        calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le this.le 2
          _ ≤ _ := by norm_num
      unfold e₀
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) b1
    have a2 : e₀ ^ 3 ^ j ≤ Real.exp (-(2 * 3 ^ j : ℝ)) := by
      calc e₀ ^ 3 ^ j ≤ Real.exp (-2) ^ 3 ^ j := pow_le_pow_left₀ he.le a1 _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have a3 : (2 : ℝ) ≤ Real.exp (3 ^ j) := by
      have := Real.add_one_le_exp (3 ^ j : ℝ)
      linarith
    calc 2 * e₀ ^ 3 ^ j ≤ Real.exp (3 ^ j) * Real.exp (-(2 * 3 ^ j : ℝ)) := mul_le_mul a3 a2 (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h4 := doubles_iterate K (fun i => mkIter i (wilson 2 hβ)) (fun i => 1 - η i) N (fun i => by linarith [hη i])
    (fun i _ => hN i) L h1 h2 (3 ^ j) (by positivity) hrat
  have h5 : HasRatio (transfer 2 L β) (Real.exp (-((∏ i ∈ Finset.range K, (1 - η i)) * 3 ^ j / 2 ^ K))) := by
    rw [← transferW_wilson hβ]; exact h4 inferInstance
  refine hno (h5.mono ?_)
  rw [← Real.log_le_log_iff (Real.exp_pos _) hρ, Real.log_exp]
  have h6 : κ * 3 ^ j / 2 ^ K ≤ (∏ i ∈ Finset.range K, (1 - η i)) * 3 ^ j / 2 ^ K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod K) (by positivity)) (by positivity)
  linarith

end RH.WeakCoupling

#print axioms RH.WeakCoupling.transferW_renorm
#print axioms RH.WeakCoupling.doubles_iterate
#print axioms RH.WeakCoupling.blockRateAbove_of_oneStep
#print axioms RH.WeakCoupling.uniformGap_weak_of_oneStep
#print axioms RH.WeakCoupling.blockSteps_eq_zero
#print axioms RH.WeakCoupling.near_mkStep
#print axioms RH.WeakCoupling.not_oneStepAll_of_finiteMass
