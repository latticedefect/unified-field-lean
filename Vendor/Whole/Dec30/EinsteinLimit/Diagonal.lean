import Vendor.Whole.Dec30.EinsteinLimit.Defs
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundState

/-!
# A choice of the number of points that serves countably many demands, and fields in a state near a configuration

* **`diagonal`**: countably many properties of `(n, ħ)`, each true for all large `n` and then all small `ħ`, are all true along one choice `n = N ħ → ∞`.
* **`expect_near`**: in a unit state that is within `η` of a configuration up to a part of norm `η`, the exponential of a function `s` that is within `ε` of a number `Φ` there has an expectation within `ε + 2η` of `e^{iΦ}`.
* `modulus`: a continuous function on the half plane is uniformly continuous near a compact set. `tendsto_riemann`: the sums over the points of the lattice tend to the integral over the circle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace

/-! ## 1. The diagonal -/

theorem diagonal_nat {P : ℕ → ℕ → ℝ → Prop} (h : ∀ i, ∃ n₀, ∀ n ≥ n₀, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), P i n ħ) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ i, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), P i (N ħ) ħ := by
  classical
  choose n₀ hn₀ using h
  set G : ℕ → ℝ → Prop := fun n ħ => ∀ i ≤ n, n₀ i ≤ n → P i n ħ with hG
  have hGe : ∀ n, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), G n ħ := fun n => by
    have : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (n + 1), n₀ i ≤ n → P i n ħ := by
      refine (Filter.eventually_all_finset _).2 fun i _ => ?_
      by_cases hi : n₀ i ≤ n
      · filter_upwards [hn₀ i n hi] with ħ hħ _ using hħ
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [this] with ħ hħ i hi using hħ i (Finset.mem_range.2 (by omega))
  have hbig : ∀ M : ℕ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), M ≤ ⌈1 / ħ⌉₊ := fun M => by
    have h1 : Tendsto (fun ħ : ℝ => 1 / ħ) (𝓝[>] 0) atTop := by simpa using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    exact (tendsto_nat_ceil_atTop.comp h1).eventually_ge_atTop M
  have hN : ∀ M : ℕ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), M ≤ Nat.findGreatest (fun n => G n ħ) ⌈1 / ħ⌉₊ := fun M => by
    filter_upwards [hGe M, hbig M] with ħ a b using Nat.le_findGreatest b a
  refine ⟨fun ħ => Nat.findGreatest (fun n => G n ħ) ⌈1 / ħ⌉₊, tendsto_atTop.2 hN, fun i => ?_⟩
  filter_upwards [hN (max i (n₀ i)), hGe 0] with ħ a b
  have hs : G (Nat.findGreatest (fun n => G n ħ) ⌈1 / ħ⌉₊) ħ := Nat.findGreatest_spec (P := fun n => G n ħ) (m := 0) (Nat.zero_le _) b
  exact hs i ((le_max_left _ _).trans a) ((le_max_right _ _).trans a)

/-- **One choice for countably many demands.** -/
theorem diagonal {ι : Type*} [Countable ι] {P : ι → ℕ → ℝ → Prop} (h : ∀ i, ∃ n₀, ∀ n ≥ n₀, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), P i n ħ) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ i, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), P i (N ħ) ħ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨N, h1, h2⟩ := diagonal_nat (P := fun k n ħ => ∀ i, e i = k → P i n ħ) fun k => by
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, hi⟩ := hk
      obtain ⟨n₀, hn₀⟩ := h i
      refine ⟨n₀, fun n hn => ?_⟩
      filter_upwards [hn₀ n hn] with ħ hħ j hj
      rwa [he (hj.trans hi.symm)]
    · exact ⟨0, fun n _ => Eventually.of_forall fun ħ i hi => absurd ⟨i, hi⟩ hk⟩
  exact ⟨N, h1, fun i => (h2 (e i)).mono fun ħ hħ => hħ i rfl⟩

/-! ## 2. The expectation of a field -/

theorem expect_near {N : ℕ} {ψ : HN N} (hψ : ‖ψ‖ = 1) {η ε Φ : ℝ} (hε : 0 ≤ ε) {q : Fin N → ℂ} (hfar : ‖indV (measurableSet_far η q) ψ‖ ≤ η) {s : C(Fin N → ℍ, ℝ)}
    (hs : ∀ z, z ∉ far η q → |s z - Φ| ≤ ε) : ‖⟪ψ, phaseOp s ψ⟫_ℂ - Complex.exp ((Φ : ℂ) * Complex.I)‖ ≤ ε + 2 * η := by
  set hA := measurableSet_far η q
  set d : HN N := phaseOp s ψ - Complex.exp ((Φ : ℂ) * Complex.I) • ψ with hd
  have dz : ∀ᵐ z ∂muN N, d z = (Complex.exp ((s z : ℂ) * Complex.I) - Complex.exp ((Φ : ℂ) * Complex.I)) * ψ z := by
    filter_upwards [Lp.coeFn_sub (phaseOp s ψ) (Complex.exp ((Φ : ℂ) * Complex.I) • ψ), Lp.coeFn_smul (Complex.exp ((Φ : ℂ) * Complex.I)) ψ, phaseOp_ae s ψ] with z a b c
    rw [a, Pi.sub_apply, b, Pi.smul_apply, c, smul_eq_mul]; ring
  have e1 : ‖indV hA d‖ ≤ 2 * ‖indV hA ψ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [indV_ae hA d, indV_ae hA ψ, dz] with z a b c
    rw [a, b]
    by_cases hz : z ∈ far η q
    · rw [indicator_of_mem hz, indicator_of_mem hz, c, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_phase, norm_phase]; norm_num
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  have e2 : ‖d - indV hA d‖ ≤ ε * ‖ψ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub d (indV hA d), indV_ae hA d, dz] with z a b c
    rw [a, Pi.sub_apply, b]
    by_cases hz : z ∈ far η q
    · rw [indicator_of_mem hz, sub_self, norm_zero]; positivity
    · rw [indicator_of_notMem hz, sub_zero, c, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have e : Complex.exp ((s z : ℂ) * Complex.I) - Complex.exp ((Φ : ℂ) * Complex.I) =
          Complex.exp ((Φ : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s z - Φ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e, norm_mul, norm_phase, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hs z hz)
  have e3 : ‖d‖ ≤ ε + 2 * η := by
    calc ‖d‖ = ‖(d - indV hA d) + indV hA d‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε * ‖ψ‖ + 2 * ‖indV hA ψ‖ := add_le_add e2 e1
      _ ≤ _ := by rw [hψ, mul_one]; linarith
  have e4 : ⟪ψ, phaseOp s ψ⟫_ℂ - Complex.exp ((Φ : ℂ) * Complex.I) = ⟪ψ, d⟫_ℂ := by
    rw [hd, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [e4]
  exact (norm_inner_le_norm _ _).trans (by rw [hψ, one_mul]; exact e3)

/-- The far part is monotone. -/
theorem norm_indV_mono {N : ℕ} {A B : Set (Fin N → ℍ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A ⊆ B) (ψ : HN N) : ‖indV hA ψ‖ ≤ ‖indV hB ψ‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [indV_ae hA ψ, indV_ae hB ψ] with z a b
  rw [a, b]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem (h hz)]
  · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _

/-! ## 3. Continuity and sums -/

/-- A continuous function on the half plane is uniformly continuous near a compact set, in the coordinate. -/
theorem modulus {f : ℍ → ℝ} (hf : Continuous f) {K : Set ℍ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ K, ∀ z : ℍ, ‖(z : ℂ) - w‖ < η → |f z - f w| < ε := by
  have hKc : IsCompact (UpperHalfPlane.coe '' K) := hK.image continuous_coe
  have hg : ∀ a ∈ UpperHalfPlane.coe '' K, ContinuousAt (fun w : ℂ => f (ofComplex w)) a := by
    rintro _ ⟨w, -, rfl⟩
    exact hf.continuousAt.comp (contMDiffAt_ofComplex (n := 0) w.im_pos).continuousAt
  have h1 := hKc.uniformContinuousAt_of_continuousAt _ hg (Metric.dist_mem_uniformity hε)
  obtain ⟨η, hη, h2⟩ := Metric.mem_uniformity_dist.1 h1
  refine ⟨η, hη, fun w hw z hz => ?_⟩
  have h3 := h2 (a := (w : ℂ)) (b := (z : ℂ)) (by rw [dist_comm, dist_eq_norm]; exact hz) ⟨w, hw, rfl⟩
  rw [mem_ofPred_eq] at h3
  simp only [ofComplex_apply] at h3
  rw [dist_comm, Real.dist_eq] at h3
  exact h3

/-- The sums over the points of the lattice tend to the integral over the circle. -/
theorem tendsto_riemann {L : ℝ} (hL : 0 < L) {G : ℝ → ℝ} (hG : Continuous G) :
    Tendsto (fun n : ℕ => ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * G (i * (L / (n + 1)))) atTop (𝓝 (∫ x in (0 : ℝ)..L, G x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) L) hG.continuousOn
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * L)) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (L / δ)
  refine ⟨n₀, fun n hn => ?_⟩
  set a := L / ((n : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  have haδ : a < δ := by
    rw [ha, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hna : ((n + 1 : ℕ) : ℝ) * a = L := by rw [ha]; push_cast; field_simp
  have e1 : ∫ x in (0 : ℝ)..L, G x = ∑ i ∈ Finset.range (n + 1), ∫ x in (i * a)..((i + 1 : ℕ) * a), G x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := G) (a := fun i : ℕ => (i : ℝ) * a) (n := n + 1) fun i _ => hG.intervalIntegrable _ _
    rw [this, hna]; simp
  have e2 : ∑ i : Fin (n + 1), a * G (i * a) = ∑ i ∈ Finset.range (n + 1), ∫ x in (i * a)..((i + 1 : ℕ) * a), G (i * a) := by
    rw [Fin.sum_univ_eq_sum_range fun i => a * G (i * a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  rw [Real.dist_eq, e1, e2, ← Finset.sum_sub_distrib]
  have e3 : ∀ i ∈ Finset.range (n + 1), |(∫ x in (i * a)..((i + 1 : ℕ) * a), G (i * a)) - ∫ x in (i * a)..((i + 1 : ℕ) * a), G x| ≤ ε / (2 * L) * a := fun i hi => by
    rw [← intervalIntegral.integral_sub (by simp) (hG.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have hle : (i : ℝ) * a ≤ (i + 1 : ℕ) * a := by push_cast; nlinarith
    have hiN : ((i + 1 : ℕ) : ℝ) * a ≤ L := by
      rw [← hna]
      have : ((i + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.1 hi
      exact mul_le_mul_of_nonneg_right this ha0.le
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => G (i * a) - G x) (a := (i : ℝ) * a) (b := (i + 1 : ℕ) * a) (C := ε / (2 * L)) fun x hx => by
      rw [uIoc_of_le hle] at hx
      have h0 : 0 ≤ (i : ℝ) * a := by positivity
      have := h1 (i * a) ⟨h0, hle.trans hiN⟩ x ⟨h0.trans hx.1.le, hx.2.trans hiN⟩ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
        have := hx.2
        push_cast at this
        linarith)
      rw [Real.dist_eq] at this
      exact this.le
    refine h2.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]; push_cast; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum e3).trans_lt ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show ((n + 1 : ℕ) : ℝ) * (ε / (2 * L) * a) = ε / (2 * L) * (((n + 1 : ℕ) : ℝ) * a) by ring, hna]
  have : ε / (2 * L) * L = ε / 2 := by field_simp
  rw [this]; linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.diagonal
#print axioms RH.GravityLaw.EinsteinLimit.expect_near
#print axioms RH.GravityLaw.EinsteinLimit.tendsto_riemann
