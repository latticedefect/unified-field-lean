import Vendor.Whole.Jan01.ShrinkingPair.ElectronHole

/-!
# A large charged hole makes as many electrons as the uniform field, for each volume and time

Tom, 2027-01-02: "Yes, go", to the electron at the charged hole. `ElectronHole.rate_there` adds up the pairs over all the ways an electron's wave can turn, `4k` of them for each `k`. Here that sum is done for a large hole, and it is the rate of `HowOften.lean`.

* `few`: each number is at most the chance in a uniform field, `e^(−π(m² + (k/M)²)/ε)`, for every hole.
* `steps`: a sum over whole numbers is an integral.
* **`all_ways`**: with the force `ε` at the edge held, the sum over all the ways to turn, over `M²`, goes to `(2ε/π) e^(−πm²/ε)`.
* **`same_rate`**: so the pairs for each time from within `r₀`, over the volume `4πM² r₀` of space and time there, go to **`ε²/(4π³) · e^(−πm²/ε)`**, which is the number of `HowOften.how_often`.

**What it teaches.** Two counts of the waves agree: the momenta in a flat box, counted by Riemann and Roch's theorem, and the ways to turn round a hole. The count of `4k`, which `ElectronHole.lean` puts in, is right for a large hole.

**Triviality check.** The sum is a Riemann sum with a bound. New in the tree.

**Put in.** The volume: a piece of space and time at the edge is `V² = M²/r²` times the flat one (`Throat.rest_parts`), and that within `r₀` is `4πM² r₀` for each unit of time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.HoleCount

open MeasureTheory Set Filter Topology RH.ShrinkingPair.SpinWave RH.ShrinkingPair.ElectronHole

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. Each number -/

/-- **Each number is at most the chance in a uniform field.** -/
theorem few {ε m M : ℝ} (hε : 0 < ε) (hM : 0 < M) {k : ℝ} (big : (m * M) ^ 2 + k ^ 2 < (ε * M * M) ^ 2) :
    0 ≤ numberE (ε * M * M) √((ε * M * M) ^ 2 - (m * M) ^ 2 - k ^ 2) ∧ numberE (ε * M * M) √((ε * M * M) ^ 2 - (m * M) ^ 2 - k ^ 2) ≤ Real.exp (-(Real.pi * ((m ^ 2 + (k / M) ^ 2) / ε))) := by
  have L0 : 0 < ε * M * M := by positivity
  have pos : 0 < (ε * M * M) ^ 2 - (m * M) ^ 2 - k ^ 2 := by linarith
  have u0 := Real.sqrt_pos.2 pos
  have us := Real.sq_sqrt pos.le
  have uL : √((ε * M * M) ^ 2 - (m * M) ^ 2 - k ^ 2) ≤ ε * M * M := by
    refine le_of_sq_le_sq ?_ L0.le
    rw [us]; nlinarith [sq_nonneg (m * M), sq_nonneg k]
  have e0 : (m ^ 2 + (k / M) ^ 2) / ε * (ε * M * M) = (m * M) ^ 2 + k ^ 2 := by fsr
  generalize √((ε * M * M) ^ 2 - (m * M) ^ 2 - k ^ 2) = u at *
  generalize ε * M * M = L at *
  have pi0 := Real.pi_pos
  set t := (m ^ 2 + (k / M) ^ 2) / ε with ht
  have tl : t ≤ 2 * (L - u) := by
    refine le_of_mul_le_mul_right ?_ L0
    rw [e0]; nlinarith
  have y1 : Real.exp (-(2 * (Real.pi * (L + u)))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by have := mul_pos pi0 (add_pos L0 u0); linarith)
  have y0 := Real.exp_pos (-(2 * (Real.pi * (L + u))))
  have a1 : Real.exp (-(2 * (Real.pi * (L - u)))) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg pi0.le (sub_nonneg.2 uL); linarith)
  have ya : Real.exp (-(2 * (Real.pi * (L + u)))) ≤ Real.exp (-(2 * (Real.pi * (L - u)))) := Real.exp_le_exp.2 (by nlinarith [mul_pos pi0 u0])
  have at' : Real.exp (-(2 * (Real.pi * (L - u)))) ≤ Real.exp (-(Real.pi * t)) := Real.exp_le_exp.2 (by nlinarith)
  rw [number_both]
  have d0 : 0 < 1 - Real.exp (-(2 * (Real.pi * (L + u)))) := by linarith
  refine ⟨div_nonneg (by linarith) d0.le, le_trans ?_ at'⟩
  rw [div_le_iff₀ d0]
  nlinarith [mul_le_mul_of_nonneg_right a1 y0.le]

/-- **For a large hole it is that chance.** -/
theorem goes_to {ε : ℝ} (hε : 0 < ε) (m : ℝ) {p : ℝ} {κ : ℝ → ℝ} (hκ : Tendsto κ atTop (𝓝 p)) :
    Tendsto (fun M : ℝ => numberE (ε * M * M) √((ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2)) atTop (𝓝 (Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε))))) ∧ ∀ᶠ M : ℝ in atTop, (m * M) ^ 2 + (κ M * M) ^ 2 < (ε * M * M) ^ 2 := by
  have M2 : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hg : Tendsto (fun M => m ^ 2 + κ M ^ 2) atTop (𝓝 (m ^ 2 + p ^ 2)) := (hκ.pow 2).const_add _
  have h0 : Tendsto (fun M => (m ^ 2 + κ M ^ 2) / M ^ 2) atTop (𝓝 0) := hg.div_atTop M2
  set s : ℝ → ℝ := fun M => √(ε ^ 2 - (m ^ 2 + κ M ^ 2) / M ^ 2) with hs
  have s1 : Tendsto s atTop (𝓝 ε) := by
    have h2 := (h0.const_sub (ε ^ 2)).sqrt
    rwa [sub_zero, Real.sqrt_sq hε.le] at h2
  have root : ∀ᶠ M : ℝ in atTop, √((ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2) = M ^ 2 * s M ∧ s M ^ 2 = ε ^ 2 - (m ^ 2 + κ M ^ 2) / M ^ 2 ∧ 0 < M ∧ (m ^ 2 + κ M ^ 2) / M ^ 2 < ε ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, h0.eventually (gt_mem_nhds (pow_pos hε 2))] with M hM h4
    refine ⟨?_, Real.sq_sqrt (by linarith), hM, h4⟩
    rw [hs, show (ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2 = (M ^ 2) ^ 2 * (ε ^ 2 - (m ^ 2 + κ M ^ 2) / M ^ 2) by fsr, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have a1 : Tendsto (fun M : ℝ => Real.exp (-(2 * (Real.pi * (ε * M * M - √((ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2)))))) atTop (𝓝 (Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε))))) := by
    have h1 : Tendsto (fun M => -(2 * (Real.pi * ((m ^ 2 + κ M ^ 2) / (ε + s M))))) atTop (𝓝 (-(2 * (Real.pi * ((m ^ 2 + p ^ 2) / (ε + ε)))))) := (((hg.div (s1.const_add ε) (by positivity)).const_mul Real.pi).const_mul 2).neg
    have e : -(2 * (Real.pi * ((m ^ 2 + p ^ 2) / (ε + ε)))) = -(Real.pi * ((m ^ 2 + p ^ 2) / ε)) := by fsr
    rw [e] at h1
    refine ((Real.continuous_exp.tendsto _).comp h1).congr' ?_
    filter_upwards [root] with M ⟨r1, r2, r3, r4⟩
    have hp : 0 < ε + s M := add_pos_of_pos_of_nonneg hε (Real.sqrt_nonneg _)
    show Real.exp (-(2 * (Real.pi * ((m ^ 2 + κ M ^ 2) / (ε + s M))))) = _
    rw [r1]
    congr 4
    rw [div_eq_iff hp.ne']
    have : M ^ 2 * ((m ^ 2 + κ M ^ 2) / M ^ 2) = m ^ 2 + κ M ^ 2 := by field_simp
    linear_combination (M ^ 2) * r2 - this
  have a2 : Tendsto (fun M : ℝ => Real.exp (-(2 * (Real.pi * (ε * M * M + √((ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2)))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => 2 * (Real.pi * (ε * M ^ 2))) atTop atTop := ((M2.const_mul_atTop hε).const_mul_atTop Real.pi_pos).const_mul_atTop two_pos
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine squeeze_zero (fun M => (Real.exp_pos _).le) (fun M => Real.exp_le_exp.2 ?_) h2
    have := Real.sqrt_nonneg ((ε * M * M) ^ 2 - (m * M) ^ 2 - (κ M * M) ^ 2)
    have := Real.pi_pos
    nlinarith
  constructor
  · have h := (a1.sub a2).div (a2.const_sub 1) (by norm_num)
    rw [sub_zero, sub_zero, div_one] at h
    exact h.congr fun M => (number_both _ _).symm
  · filter_upwards [root] with M ⟨_, _, r3, r4⟩
    rw [div_lt_iff₀ (by positivity)] at r4
    nlinarith [mul_lt_mul_of_pos_right r4 (pow_pos r3 2)]

/-! ## 2. A sum is an integral -/

/-- **A sum over whole numbers is the integral of its steps.** -/
theorem steps (S : Finset ℕ) (h0 : 0 ∉ S) (g : ℕ → ℝ) : ∫ t in Ioi (0 : ℝ), (if ⌈t⌉₊ ∈ S then g ⌈t⌉₊ else 0) = ∑ k ∈ S, g k := by
  have e : ∀ t : ℝ, (if ⌈t⌉₊ ∈ S then g ⌈t⌉₊ else 0) = ∑ k ∈ S, (Ioc ((k : ℝ) - 1) k).indicator (fun _ => g k) t := fun t => by
    have : ∀ k ∈ S, (Ioc ((k : ℝ) - 1) k).indicator (fun _ => g k) t = if ⌈t⌉₊ = k then g k else 0 := fun k hk => by
      have k0 : k ≠ 0 := fun h => h0 (h ▸ hk)
      have iff : t ∈ Ioc ((k : ℝ) - 1) k ↔ ⌈t⌉₊ = k := by
        rw [Nat.ceil_eq_iff k0, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 k0), Nat.cast_one]; rfl
      by_cases h : ⌈t⌉₊ = k
      · rw [if_pos h, indicator_of_mem (iff.2 h)]
      · rw [if_neg h, indicator_of_notMem fun h' => h (iff.1 h')]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp only [e]
  have int : ∀ k ∈ S, IntegrableOn ((Ioc ((k : ℝ) - 1) k).indicator fun _ => g k) (Ioi 0) := fun k _ =>
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn
  rw [integral_finset_sum S int]
  refine Finset.sum_congr rfl fun k hk => ?_
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => h0 (h ▸ hk)
  rw [setIntegral_indicator measurableSet_Ioc, show Ioi (0 : ℝ) ∩ Ioc ((k : ℝ) - 1) k = Ioc ((k : ℝ) - 1) k from inter_eq_right.2 fun t ht => lt_of_le_of_lt (by linarith) ht.1, setIntegral_const, Measure.real, Real.volume_Ioc]
  norm_num

/-- The integral at the end. -/
theorem at_end {ε : ℝ} (hε : 0 < ε) (m : ℝ) : ∫ p in Ioi (0 : ℝ), 4 * p * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε))) = 2 * ε / Real.pi * Real.exp (-(Real.pi * (m ^ 2 / ε))) := by
  have pi0 := Real.pi_pos
  have b0 : 0 < Real.pi / ε := by positivity
  have hd : ∀ p ∈ Ioi (0 : ℝ), HasDerivAt (fun p : ℝ => -(2 * ε / Real.pi) * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε)))) (4 * p * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε)))) p := fun p _ => by
    have h1 : HasDerivAt (fun p : ℝ => -(Real.pi * ((m ^ 2 + p ^ 2) / ε))) (-(Real.pi * (2 * p / ε))) p := by
      have h2 : HasDerivAt (fun p : ℝ => p ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
      exact (((h2.const_add (m ^ 2)).div_const ε).const_mul Real.pi).neg
    refine (h1.exp.const_mul (-(2 * ε / Real.pi))).congr_deriv ?_
    fsr
  have hc : ContinuousWithinAt (fun p : ℝ => -(2 * ε / Real.pi) * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε)))) (Ici 0) 0 := by
    have : Continuous fun p : ℝ => -(2 * ε / Real.pi) * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε))) := by fun_prop
    exact this.continuousWithinAt
  have hl : Tendsto (fun p : ℝ => -(2 * ε / Real.pi) * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε)))) atTop (𝓝 (-(2 * ε / Real.pi) * 0)) := by
    have h1 : Tendsto (fun p : ℝ => Real.pi * ((m ^ 2 + p ^ 2) / ε)) atTop atTop := ((tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).atTop_div_const hε).const_mul_atTop pi0
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul _
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hc hd (fun p hp => by have : (0 : ℝ) < p := hp; positivity) hl
  rw [h, mul_zero, zero_sub, zero_pow two_ne_zero, add_zero]; ring

/-! ## 3. All the ways to turn -/

/-- The ways to turn that the charge allows. -/
def ways (ε m M : ℝ) : Finset ℕ := (Finset.range ⌈ε * M * M⌉₊).filter fun k : ℕ => 0 < k ∧ (m * M) ^ 2 + (k : ℝ) ^ 2 < (ε * M * M) ^ 2

/-- **All the ways an electron can turn at a large hole.** With the force `ε = q/M` at the edge held, their numbers add up to `(2ε/π) e^(−πm²/ε)` times `M²`. -/
theorem all_ways {ε : ℝ} (hε : 0 < ε) (m : ℝ) : Tendsto (fun M : ℝ => allSpins (ε * M) m M / M ^ 2) atTop (𝓝 (2 * ε / Real.pi * Real.exp (-(Real.pi * (m ^ 2 / ε))))) := by
  have pi0 := Real.pi_pos
  set φ : ℝ → ℝ → ℝ := fun M p => if ⌈p * M⌉₊ ∈ ways ε m M then 4 * ((⌈p * M⌉₊ : ℝ) / M) * numberE (ε * M * M) (sizeE (ε * M) m M ⌈p * M⌉₊) else 0 with hφ
  have e1 : ∀ M : ℝ, 0 < M → allSpins (ε * M) m M / M ^ 2 = ∫ p in Ioi (0 : ℝ), φ M p := fun M hM => by
    have h1 := steps (ways ε m M) (fun h => absurd (Finset.mem_filter.1 h).2.1 (lt_irrefl 0)) fun k => 4 * ((k : ℝ) / M) * numberE (ε * M * M) (sizeE (ε * M) m M k)
    have h2 := integral_comp_mul_right_Ioi (fun t : ℝ => if ⌈t⌉₊ ∈ ways ε m M then 4 * ((⌈t⌉₊ : ℝ) / M) * numberE (ε * M * M) (sizeE (ε * M) m M ⌈t⌉₊) else 0) 0 hM
    rw [zero_mul, h1] at h2
    refine Eq.trans ?_ h2.symm
    rw [allSpins, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    fsr
  rw [← at_end hε m]
  have key : Tendsto (fun M : ℝ => ∫ p in Ioi (0 : ℝ), φ M p) atTop (𝓝 (∫ p in Ioi (0 : ℝ), 4 * p * Real.exp (-(Real.pi * ((m ^ 2 + p ^ 2) / ε))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p : ℝ => 4 * (p * Real.exp (-(Real.pi / ε) * p ^ 2)) + 4 * Real.exp (-(Real.pi / ε) * p ^ 2)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun M => Measurable.aestronglyMeasurable ?_
      exact (measurable_from_nat (f := fun k : ℕ => if k ∈ ways ε m M then 4 * ((k : ℝ) / M) * numberE (ε * M * M) (sizeE (ε * M) m M k) else 0)).comp (Nat.measurable_ceil.comp (measurable_id.mul_const M))
    · filter_upwards [eventually_ge_atTop 1] with M hM1
      have hM : 0 < M := by linarith
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with p hp
      have hp' : (0 : ℝ) < p := hp
      have b0 : 0 ≤ 4 * (p * Real.exp (-(Real.pi / ε) * p ^ 2)) + 4 * Real.exp (-(Real.pi / ε) * p ^ 2) := by positivity
      rw [hφ]
      by_cases h : ⌈p * M⌉₊ ∈ ways ε m M
      · show ‖if ⌈p * M⌉₊ ∈ ways ε m M then _ else _‖ ≤ _
        rw [if_pos h]
        obtain ⟨f1, f2⟩ := few hε hM (Finset.mem_filter.1 h).2.2
        have k1 : p ≤ (⌈p * M⌉₊ : ℝ) / M := by rw [le_div_iff₀ hM]; exact Nat.le_ceil _
        have k2 : (⌈p * M⌉₊ : ℝ) / M ≤ p + 1 := by
          rw [div_le_iff₀ hM]
          have := (Nat.ceil_lt_add_one (mul_pos hp' hM).le).le
          nlinarith
        have f3 : numberE (ε * M * M) (sizeE (ε * M) m M ⌈p * M⌉₊) ≤ Real.exp (-(Real.pi / ε) * p ^ 2) := by
          refine f2.trans (Real.exp_le_exp.2 ?_)
          have h3 : p ^ 2 ≤ m ^ 2 + ((⌈p * M⌉₊ : ℝ) / M) ^ 2 := by nlinarith [sq_nonneg m]
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Real.pi / ε by positivity)
          have h5 : Real.pi * ((m ^ 2 + ((⌈p * M⌉₊ : ℝ) / M) ^ 2) / ε) = Real.pi / ε * (m ^ 2 + ((⌈p * M⌉₊ : ℝ) / M) ^ 2) := by ring
          rw [h5]; linarith
        have f1' : 0 ≤ numberE (ε * M * M) (sizeE (ε * M) m M ⌈p * M⌉₊) := f1
        have k0 : 0 ≤ (⌈p * M⌉₊ : ℝ) / M := by positivity
        rw [Real.norm_of_nonneg (by positivity)]
        calc 4 * ((⌈p * M⌉₊ : ℝ) / M) * numberE (ε * M * M) (sizeE (ε * M) m M ⌈p * M⌉₊) ≤ 4 * (p + 1) * Real.exp (-(Real.pi / ε) * p ^ 2) := by gcongr
          _ = _ := by ring
      · show ‖if ⌈p * M⌉₊ ∈ ways ε m M then _ else _‖ ≤ _
        rw [if_neg h, norm_zero]; exact b0
    · have b0 : 0 < Real.pi / ε := by positivity
      exact (((integrable_mul_exp_neg_mul_sq b0).const_mul 4).add ((integrable_exp_neg_mul_sq b0).const_mul 4)).integrableOn
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with p hp
      have hp' : (0 : ℝ) < p := hp
      have c := tendsto_nat_ceil_mul_div_atTop hp'.le
      obtain ⟨n1, n2⟩ := goes_to hε m c
      have h := (c.const_mul 4).mul n1
      refine h.congr' ?_
      filter_upwards [n2, eventually_gt_atTop 0] with M h2 hM
      have e2 : (⌈p * M⌉₊ : ℝ) / M * M = ⌈p * M⌉₊ := div_mul_cancel₀ _ hM.ne'
      rw [e2] at h2 ⊢
      have mem : ⌈p * M⌉₊ ∈ ways ε m M := none_left (by positivity) (Nat.ceil_pos.2 (mul_pos hp' hM)) h2
      show _ = if ⌈p * M⌉₊ ∈ ways ε m M then _ else _
      rw [if_pos mem]; rfl
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM using (e1 M hM).symm

/-- **The same rate.** The pairs for each time that come from within `r₀` of a charged hole (`ElectronHole.rate_there`), over the volume of space and time there, go to the rate of the uniform field (`HowOften.how_often`) as the hole grows with the force `ε` at its edge held. -/
theorem same_rate {ε r₀ : ℝ} (hε : 0 < ε) (hr : 0 < r₀) (m : ℝ) :
    Tendsto (fun M : ℝ => ε * M * r₀ / (2 * Real.pi * M) * allSpins (ε * M) m M / (4 * Real.pi * M ^ 2 * r₀)) atTop (𝓝 (ε ^ 2 / (4 * Real.pi ^ 3) * Real.exp (-(Real.pi * (m ^ 2 / ε))))) := by
  have pi0 := Real.pi_pos
  have h := (all_ways hε m).const_mul (ε / (8 * Real.pi ^ 2))
  rw [show ε / (8 * Real.pi ^ 2) * (2 * ε / Real.pi * Real.exp (-(Real.pi * (m ^ 2 / ε)))) = ε ^ 2 / (4 * Real.pi ^ 3) * Real.exp (-(Real.pi * (m ^ 2 / ε))) by fsr] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  fsr

end RH.ShrinkingPair.HoleCount

end

#print axioms RH.ShrinkingPair.HoleCount.few
#print axioms RH.ShrinkingPair.HoleCount.goes_to
#print axioms RH.ShrinkingPair.HoleCount.steps
#print axioms RH.ShrinkingPair.HoleCount.all_ways
#print axioms RH.ShrinkingPair.HoleCount.same_rate
