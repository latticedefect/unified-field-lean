import Vendor.Whole.Dec30.EinsteinLimit.GaussForm
import Vendor.Whole.Dec30.EinsteinLimit.Follow

/-!
# The error of a packet relative to the packet

In `Bounds.lean` the packet and its error are compared with `ħ^N`, with constants that lose a factor `e^{−C n²}`. Here the error is compared with the packet itself, and the factors that are exponential in the number of points cancel.

* `qF M ξ = ∑ ξ_i (Im M_ij) ξ_j`; `normSq_expPhs`: `|e^{i phs}|² = e^{−2 Im β} e^{−qF M/ħ}`.
* **`err_rel`**: a state of size `(K/ħ)(‖ξ‖³ + ħ‖ξ‖)|e^{i phs}|` on the ball of radius `r` has `‖R‖² ≤ 4e² K² ħ (6(N+1)³/c³ + (N+1)/c) ‖packet‖²`, if `8 N r ≤ 1` and `ħ ≤ c r²/(8e(N + 1))`.

The comparison of the two evolutions with such an error is `track_rel` (`TrackRel.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology ContDiff InnerProductSpace ENNReal ComplexConjugate

variable {N : ℕ} {ħ : ℝ} {χ : (Fin N → ℂ) → ℝ} {r B c : ℝ}

/-! ## 1. The size of the packet as a Gaussian -/

/-- The form of the imaginary part of the width. -/
def qF (M : Fin N × Bool → Fin N × Bool → ℂ) (ξ : Fin N → ℂ) : ℝ := ∑ i, ∑ j, crd i ξ * (M i j).im * crd j ξ

theorem isForm2_qF {M : Fin N × Bool → Fin N × Bool → ℂ} (hc : 0 < c) (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (M i j).im * v j) : IsForm2 (qF M) c where
  cont := by
    unfold qF
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (((crdL i).continuous).mul continuous_const).mul (crdL j).continuous
  homog s ξ := by
    have h : ∀ j : Fin N × Bool, crd j (s • ξ) = s * crd j ξ := fun j => (crdL j).map_smul s ξ
    simp only [qF, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  pos := hc
  ge ξ := (mul_le_mul_of_nonneg_left (norm_sq_le_sum ξ) hc.le).trans (hpos fun j => crd j ξ)

theorem normSq_expPhs {S β : ℂ} {p : Fin N × Bool → ℝ} {M : Fin N × Bool → Fin N × Bool → ℂ} (hS : S.im = 0) (ξ : Fin N → ℂ) :
    ‖Complex.exp (Complex.I * phs ħ S β p M ξ)‖ ^ 2 = Real.exp (-2 * β.im) * Real.exp (-(1 / ħ) * qF M ξ) := by
  rw [norm_expPhs, im_phs hS, ← Real.exp_nat_mul, ← Real.exp_add, qF]
  congr 1; push_cast; ring

theorem enorm_sq_eq (f : HN N) : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂muN N := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_sq_Lp]
  exact lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ## 2. The error against the packet -/

theorem lintegral_shift (F : (Fin N → ℂ) → ℝ≥0∞) (q : Fin N → ℂ) : ∫⁻ ζ, F (ζ - q) = ∫⁻ ξ, F ξ := lintegral_sub_right_eq_self F q

/-- The packet from below: half of its Gaussian. -/
theorem packet_ge (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) :
    ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * gI (qF u.2.2.2.1) (1 / ħ) ≤ 2 * (ENNReal.ofReal (∏ i, ((u.2.2.2.2 i).im + r) ^ 2) * ENNReal.ofReal (‖pkS ħ hχ u‖ ^ 2)) := by
  set q := u.2.2.2.2 with hq
  have hQ := isForm2_qF hc hpos
  have hκ : 0 < 1 / ħ := by positivity
  have h1 := ball_ge hQ hN hκ (ρ := r / 2) (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) hħ]; nlinarith)
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q (r / 2)).indicator fun ζ => ENNReal.ofReal (Real.exp (-2 * u.2.1.im) * Real.exp (-(1 / ħ) * qF u.2.2.2.1 (ζ - q))) with hG
  have hB : MeasurableSet (Metric.closedBall q (r / 2)) := Metric.isClosed_closedBall.measurableSet
  have hcQ := hQ.cont
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hB
  have h2 := centre_le_lintegral (r := r) hr.le hin hGm fun ζ hζ => by
    rw [hG, indicator_of_notMem]; exact fun h => hζ (Metric.closedBall_subset_closedBall (by linarith) h)
  have h3 : ∫⁻ z, G (cz z) ∂muN N ≤ ENNReal.ofReal (‖pkS ħ hχ u‖ ^ 2) := by
    rw [enorm_sq_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [(memLp_pkF ħ hχ u).coeFn_toLp] with z hz
    rw [show pkS ħ hχ u z = pkF ħ χ u (cz z) from hz]
    by_cases hb : cz z ∈ Metric.closedBall q (r / 2)
    · rw [hG, indicator_of_mem hb]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Metric.mem_closedBall, dist_eq_norm] at hb
      rw [pkF, pk, norm_mul, hχ.one _ hb, Complex.ofReal_one, norm_one, one_mul, normSq_expPhs hS]
    · rw [hG, indicator_of_notMem hb]; exact bot_le
  have h4 : ∫⁻ ζ, G ζ = ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) (r / 2), ENNReal.ofReal (Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ)) := by
    have e : G = fun ζ => (Metric.closedBall (0 : Fin N → ℂ) (r / 2)).indicator (fun ξ => ENNReal.ofReal (Real.exp (-2 * u.2.1.im) * Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ))) (ζ - q) := funext fun ζ => by
      have hiff : ζ ∈ Metric.closedBall q (r / 2) ↔ ζ - q ∈ Metric.closedBall (0 : Fin N → ℂ) (r / 2) := by rw [Metric.mem_closedBall, dist_eq_norm, mem_closedBall_zero_iff]
      by_cases h : ζ ∈ Metric.closedBall q (r / 2)
      · rw [hG, indicator_of_mem h, indicator_of_mem (hiff.1 h)]
      · rw [hG, indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.2 h')]
    rw [e, lintegral_shift, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    simp only [ENNReal.ofReal_mul (Real.exp_pos (-2 * u.2.1.im)).le]
    exact lintegral_const_mul _ (by fun_prop)
  calc _ ≤ ENNReal.ofReal (Real.exp (-2 * u.2.1.im)) * (2 * ∫⁻ ξ in Metric.closedBall (0 : Fin N → ℂ) (r / 2), ENNReal.ofReal (Real.exp (-(1 / ħ) * qF u.2.2.2.1 ξ))) := mul_le_mul_right h1 _
    _ = 2 * ∫⁻ ζ, G ζ := by rw [h4]; ring
    _ ≤ _ := mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _

/-- **The error is small compared with the packet**, with powers of the number of points only. -/
theorem err_rel (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * N * r ≤ 1) {K : ℝ} (hK : 0 ≤ K) (R : HN N)
    (hR : ∀ᵐ z ∂muN N, ‖R z‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then K / ħ * (‖cz z - u.2.2.2.2‖ ^ 3 + ħ * ‖cz z - u.2.2.2.2‖) *
      ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0) :
    ‖R‖ ^ 2 ≤ 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) * ‖pkS ħ hχ u‖ ^ 2 := by
  set q := u.2.2.2.2 with hq
  set M := u.2.2.2.1 with hM
  have hQ := isForm2_qF hc hpos
  have hcQ := hQ.cont
  have hκ : 0 < 1 / ħ := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqt : q ∈ tc N := hin (Metric.mem_closedBall_self hr.le)
  have hr8 : r ≤ 1 / 4 := by nlinarith
  set E0 := Real.exp (-2 * u.2.1.im) with hE0
  have hE00 : 0 < E0 := Real.exp_pos _
  -- the majorant
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q r).indicator fun ζ => ENNReal.ofReal ((K / ħ * (‖ζ - q‖ ^ 3 + ħ * ‖ζ - q‖)) ^ 2 * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q)))) with hG
  have hB : MeasurableSet (Metric.closedBall q r) := Metric.isClosed_closedBall.measurableSet
  have hGm : Measurable G := Measurable.indicator (by fun_prop) hB
  have h1 : ENNReal.ofReal (‖R‖ ^ 2) ≤ ∫⁻ z, G (cz z) ∂muN N := by
    rw [enorm_sq_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [hR] with z hz
    by_cases hb : ‖cz z - q‖ ≤ r
    · rw [if_pos hb] at hz
      have hm : cz z ∈ Metric.closedBall q r := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hb
      rw [hG, indicator_of_mem hm]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (le_of_eq ?_))
      rw [mul_pow, normSq_expPhs hS]
    · rw [if_neg hb] at hz
      have : R z = 0 := norm_le_zero_iff.1 hz
      rw [this]; simp
  have h2 := lintegral_le_centre (q := q) (r := r) (fun i => by linarith [height_ge hqt i]) hGm fun ζ hζ => by rw [hG, indicator_of_notMem hζ]
  have hc3 : ∀ ξ, ‖ξ‖ ^ 2 ≤ qF M ξ / c := fun ξ => by rw [le_div_iff₀ hc, mul_comm]; exact hQ.ge ξ
  set Fm : (Fin N → ℂ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3 * (qF M ξ ^ 3 * Real.exp (-(1 / ħ) * qF M ξ))) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c * (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ))) with hFm
  have h3 : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal (2 * Real.exp 1 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) * E0) * gI (qF M) (1 / ħ) := by
    calc _ ≤ ∫⁻ ζ, Fm (ζ - q) := by
          refine lintegral_mono fun ζ => (indicator_le_self' (fun _ _ => bot_le) ζ).trans ?_
          have hQ0 := hQ.nonneg (ζ - q)
          simp only [hFm]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          set x := ‖ζ - q‖ with hx
          have hx0 : 0 ≤ x := norm_nonneg _
          set Q := qF M (ζ - q) with hQdef
          have a1 : x ^ 2 ≤ Q / c := hc3 _
          have a2 : (x ^ 2) ^ 3 ≤ (Q / c) ^ 3 := pow_le_pow_left₀ (by positivity) a1 3
          have a3 : (x ^ 3 + ħ * x) ^ 2 ≤ 2 * ((Q / c) ^ 3 + ħ ^ 2 * (Q / c)) := by
            have : (x ^ 3 + ħ * x) ^ 2 ≤ 2 * ((x ^ 2) ^ 3 + ħ ^ 2 * x ^ 2) := by nlinarith [sq_nonneg (x ^ 3 - ħ * x)]
            refine this.trans ?_
            have := mul_le_mul_of_nonneg_left a1 (sq_nonneg ħ)
            linarith
          calc _ = (K / ħ) ^ 2 * (E0 * Real.exp (-(1 / ħ) * Q)) * (x ^ 3 + ħ * x) ^ 2 := by ring
            _ ≤ (K / ħ) ^ 2 * (E0 * Real.exp (-(1 / ħ) * Q)) * (2 * ((Q / c) ^ 3 + ħ ^ 2 * (Q / c))) := mul_le_mul_of_nonneg_left a3 (by positivity)
            _ = _ := by rw [pow_one, div_pow]; ring
      _ = ∫⁻ ξ, Fm ξ := lintegral_shift Fm q
      _ = ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3) * (∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 3 * Real.exp (-(1 / ħ) * qF M ξ))) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c) * ∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ)) := by
          simp only [hFm]
          rw [lintegral_add_left (by fun_prop)]
          congr 1
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * (K / ħ) ^ 2 * E0 / c ^ 3 by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 / c ^ 3) * (ENNReal.ofReal (Real.exp 1 * (3 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 3) * gI (qF M) (1 / ħ)) +
            ENNReal.ofReal (2 * (K / ħ) ^ 2 * E0 * ħ ^ 2 / c) * (ENNReal.ofReal (Real.exp 1 * (1 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 1) * gI (qF M) (1 / ħ)) :=
          add_le_add (mul_le_mul_right (moment_le hQ hN hκ 3) _) (mul_le_mul_right (moment_le hQ hN hκ 1) _)
      _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          rw [show (3 : ℕ).factorial = 6 by rfl, Nat.factorial_one, pow_one]
          push_cast
          field_simp
  have h4 := packet_ge hχ hr hN hħ hS hc hpos hin hħr
  rw [← hq, ← hM, ← hE0] at h4
  -- together
  set P1 := ∏ i, (((q i).im - r) ^ 2)⁻¹ with hP1
  set P2 := ∏ i, ((q i).im + r) ^ 2 with hP2
  have hP10 : 0 ≤ P1 := Finset.prod_nonneg fun i _ => by positivity
  have hP20 : 0 ≤ P2 := Finset.prod_nonneg fun i _ => by positivity
  have h5 : P1 * P2 ≤ Real.exp 1 := ratio_le hr.le hrN hr8 (height_ge hqt)
  set A := 2 * Real.exp 1 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) with hA
  have hA0 : 0 ≤ A := by positivity
  have h6 : ENNReal.ofReal (‖R‖ ^ 2) ≤ ENNReal.ofReal (4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * (6 * ((N : ℝ) + 1) ^ 3 / c ^ 3 + ((N : ℝ) + 1) / c) * ‖pkS ħ hχ u‖ ^ 2) := by
    calc _ ≤ ENNReal.ofReal P1 * (ENNReal.ofReal (A * E0) * gI (qF M) (1 / ħ)) := h1.trans (h2.trans (mul_le_mul_right h3 _))
      _ = ENNReal.ofReal P1 * ENNReal.ofReal A * (ENNReal.ofReal E0 * gI (qF M) (1 / ħ)) := by rw [ENNReal.ofReal_mul hA0]; ring
      _ ≤ ENNReal.ofReal P1 * ENNReal.ofReal A * (2 * (ENNReal.ofReal P2 * ENNReal.ofReal (‖pkS ħ hχ u‖ ^ 2))) := mul_le_mul_right h4 _
      _ = ENNReal.ofReal ((P1 * P2) * (2 * A) * ‖pkS ħ hχ u‖ ^ 2) := by
          have key : ∀ y : ℝ, ENNReal.ofReal P1 * ENNReal.ofReal A * (2 * (ENNReal.ofReal P2 * ENNReal.ofReal y)) = ENNReal.ofReal ((P1 * P2) * (2 * A) * y) := fun y => by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hP20, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul hP10, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          exact key _
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          calc _ ≤ Real.exp 1 * (2 * A) := mul_le_mul_of_nonneg_right h5 (by positivity)
            _ = _ := by rw [hA]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.err_rel
