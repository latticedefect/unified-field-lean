import Vendor.Whole.Dec30.EinsteinLimit.StepRate
import Vendor.Whole.Dec25.RootIILimit.FlipLaw
import Vendor.Whole.Dec25.RootIILimit.SpeedGround

/-!
# The energy of a packet, against its own norm

* `dist_sq_le_coord`, `coupling_le`: on the ball of radius `r ≤ 1/4` round a point of the table whose neighbours are at most `s` apart the coupling is at most `4 N (s + 2r)²`.
* `rel_linear`: a state of size `(a + K‖ξ‖)|e^{i phs}|` on the ball of radius `r` has `‖R‖² ≤ (4e a² + 4e² K² ħ (N + 1)/c) ‖packet‖²`.
* `comp_pkF_le`: `ħ` times a component of the gradient of the packet has that form, with `a = y_j |p_j|`: the classical momentum.
* **`energy_packet`**: `ħ²` times the energy of the packet is at most the classical energy up to the constant `4e`, plus a power of the data times `ħ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ENNReal

variable {N : ℕ} {ħ : ℝ} {χ : (Fin N → ℂ) → ℝ} {r B c : ℝ}

/-! ## 1. The coupling on the support -/

theorem one_add_half_sq_le_cosh {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h2 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero] at this
    rw [this, Real.cosh_sq]; ring
  have h3 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  rw [h2]; linarith

theorem dist_sq_le_coord {z w : ℍ} (hz : 1 / 2 ≤ z.im) (hw : 1 / 2 ≤ w.im) : dist z w ^ 2 ≤ 4 * ‖(w : ℂ) - z‖ ^ 2 := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := z) (y := w))
  rw [cosh_dist, dist_comm (z : ℂ) w, dist_eq_norm] at h1
  have h2 : ‖(w : ℂ) - z‖ ^ 2 / (2 * z.im * w.im) ≤ ‖(w : ℂ) - z‖ ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
  linarith

theorem coupling_le {q : Fin N → ℂ} {s : ℝ} (hq : q ∈ tc N) (hr : r ≤ 1 / 4) (hs : ∀ i, ‖q (finRotate N i) - q i‖ ≤ s) {z : Fin N → ℍ} (hz : ‖cz z - q‖ ≤ r) :
    coupling z ≤ 4 * N * (s + 2 * r) ^ 2 := by
  have h1 : ∀ i, ‖(z i : ℂ) - q i‖ ≤ r := fun i => (norm_le_pi_norm (cz z - q) i).trans hz
  have h2 : ∀ i, 1 / 2 ≤ (z i).im := fun i => by
    have a := (Complex.abs_im_le_norm ((z i : ℂ) - q i)).trans (h1 i)
    rw [Complex.sub_im, coe_im] at a
    linarith [height_ge hq i, (abs_le.1 a).1]
  have h3 : ∀ i, gap i z ^ 2 ≤ 4 * (s + 2 * r) ^ 2 := fun i => by
    refine (dist_sq_le_coord (h2 i) (h2 _)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by norm_num))
    calc ‖(z (finRotate N i) : ℂ) - z i‖ = ‖(q (finRotate N i) - q i) + ((z (finRotate N i) : ℂ) - q (finRotate N i)) - ((z i : ℂ) - q i)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := by linarith [hs i, h1 i, h1 (finRotate N i)]
  calc coupling z ≤ ∑ _i : Fin N, 4 * (s + 2 * r) ^ 2 := Finset.sum_le_sum fun i _ => h3 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## 2. A state with a constant and a linear part -/

theorem rel_linear (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * N * r ≤ 1) {a K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (R : HN N)
    (hR : ∀ᵐ z ∂muN N, ‖R z‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then (a + K * ‖cz z - u.2.2.2.2‖) *
      ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0) :
    ‖R‖ ^ 2 ≤ (4 * Real.exp 1 * a ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * ((N : ℝ) + 1) / c) * ‖pkS ħ hχ u‖ ^ 2 := by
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
  set G : (Fin N → ℂ) → ℝ≥0∞ := (Metric.closedBall q r).indicator fun ζ => ENNReal.ofReal ((a + K * ‖ζ - q‖) ^ 2 * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q)))) with hG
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
  set Fm : (Fin N → ℂ) → ℝ≥0∞ := fun ξ => ENNReal.ofReal (2 * a ^ 2 * E0 * Real.exp (-(1 / ħ) * qF M ξ)) + ENNReal.ofReal (2 * K ^ 2 * E0 / c * (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ))) with hFm
  have h3 : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal ((2 * a ^ 2 + 2 * Real.exp 1 * K ^ 2 * ħ * ((N : ℝ) + 1) / c) * E0) * gI (qF M) (1 / ħ) := by
    calc _ ≤ ∫⁻ ζ, Fm (ζ - q) := by
          refine lintegral_mono fun ζ => (indicator_le_self' (fun _ _ => bot_le) ζ).trans ?_
          have hQ0 := hQ.nonneg (ζ - q)
          simp only [hFm]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have a1 := hc3 (ζ - q)
          have a3 : (a + K * ‖ζ - q‖) ^ 2 ≤ 2 * a ^ 2 + 2 * K ^ 2 * (qF M (ζ - q) / c) := by
            have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * K ^ 2 by positivity)
            nlinarith [sq_nonneg (a - K * ‖ζ - q‖)]
          calc _ ≤ (2 * a ^ 2 + 2 * K ^ 2 * (qF M (ζ - q) / c)) * (E0 * Real.exp (-(1 / ħ) * qF M (ζ - q))) := mul_le_mul_of_nonneg_right a3 (by positivity)
            _ = _ := by rw [pow_one]; ring
      _ = ∫⁻ ξ, Fm ξ := lintegral_shift Fm q
      _ = ENNReal.ofReal (2 * a ^ 2 * E0) * gI (qF M) (1 / ħ) + ENNReal.ofReal (2 * K ^ 2 * E0 / c) * ∫⁻ ξ, ENNReal.ofReal (qF M ξ ^ 1 * Real.exp (-(1 / ħ) * qF M ξ)) := by
          simp only [hFm]
          rw [lintegral_add_left (by fun_prop), gI]
          congr 1
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * a ^ 2 * E0 by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
          · simp only [ENNReal.ofReal_mul (show 0 ≤ 2 * K ^ 2 * E0 / c by positivity)]
            exact lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (2 * a ^ 2 * E0) * gI (qF M) (1 / ħ) +
            ENNReal.ofReal (2 * K ^ 2 * E0 / c) * (ENNReal.ofReal (Real.exp 1 * (1 : ℕ).factorial * (((N : ℝ) + 1) / (1 / ħ)) ^ 1) * gI (qF M) (1 / ħ)) :=
          add_le_add le_rfl (mul_le_mul_right (moment_le hQ hN hκ 1) _)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          rw [Nat.factorial_one, pow_one]
          push_cast
          field_simp
  have h4 := packet_ge hχ hr hN hħ hS hc hpos hin hħr
  rw [← hq, ← hM, ← hE0] at h4
  set P1 := ∏ i, (((q i).im - r) ^ 2)⁻¹ with hP1
  set P2 := ∏ i, ((q i).im + r) ^ 2 with hP2
  have hP10 : 0 ≤ P1 := Finset.prod_nonneg fun i _ => by positivity
  have hP20 : 0 ≤ P2 := Finset.prod_nonneg fun i _ => by positivity
  have h5 : P1 * P2 ≤ Real.exp 1 := ratio_le hr.le hrN hr8 (height_ge hqt)
  set A := 2 * a ^ 2 + 2 * Real.exp 1 * K ^ 2 * ħ * ((N : ℝ) + 1) / c with hA
  have hA0 : 0 ≤ A := by positivity
  have h6 : ENNReal.ofReal (‖R‖ ^ 2) ≤ ENNReal.ofReal ((4 * Real.exp 1 * a ^ 2 + 4 * Real.exp 1 ^ 2 * K ^ 2 * ħ * ((N : ℝ) + 1) / c) * ‖pkS ħ hχ u‖ ^ 2) := by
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

/-! ## 3. The gradient of the packet -/

/-- A component of the gradient is the height times the derivative along the basis vector. -/
theorem comp_some_eq {F : (Fin N → ℂ) → ℂ} (h : ContDiff ℝ 1 F) (j : Fin N × Bool) (z : Fin N → ℍ) : comp F (some j) z = ((z j.1).im : ℂ) * fderiv ℝ F (cz z) (bv j) := by
  obtain ⟨i, _ | _⟩ := j
  · rw [bv_false]; exact Dy_eq h.contDiffOn i z
  · rw [bv_true]; exact Dx_eq h.contDiffOn i z

theorem comp_pkF_le (hχ : Cut r B χ) (hr1 : r ≤ 1) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {A : ℝ} (hA : 0 ≤ A) {u : Data N} (hq : ‖u.2.2.2.2‖ ≤ A) (hin : ∀ i, 0 ≤ (u.2.2.2.2 i).im) (hp : ∀ j, |u.2.2.1 j| ≤ A)
    (hM : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A) (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) (j : Fin N × Bool) (z : Fin N → ℍ) :
    ħ * ‖comp (pkF ħ χ u) (some j) z‖ ≤ if ‖cz z - u.2.2.2.2‖ ≤ r then
      ((u.2.2.2.2 j.1).im * |u.2.2.1 j| + (A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B)) * ‖cz z - u.2.2.2.2‖) *
        ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 (cz z - u.2.2.2.2))‖ else 0 := by
  set q := u.2.2.2.2 with hqd
  set ξ := cz z - q with hξ
  set n : ℝ := ((Fintype.card (Fin N × Bool) : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hB := hχ.B_nonneg
  have e1 : comp (pkF ħ χ u) (some j) z = ((z j.1).im : ℂ) * (((fderiv ℝ χ ξ (bv j) : ℝ) + (χ ξ : ℂ) * (Complex.I * (mom u.2.2.1 u.2.2.2.1 j ξ / (ħ : ℂ)))) *
      Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 ξ)) := by
    rw [comp_some_eq ((contDiff_pkF ħ hχ.smooth u).of_le (by norm_num)) j z, ← pk_first ħ u.1 u.2.1 u.2.2.1 hs hχ.smooth j ξ]
    rw [show pkF ħ χ u = fun ζ => pk ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 χ (ζ - q) from rfl, fderiv_shift]
  rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (z j.1).im_pos.le]
  set X := ‖Complex.exp (Complex.I * phs ħ u.1 u.2.1 u.2.2.1 u.2.2.2.1 ξ)‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  by_cases hur : ‖ξ‖ ≤ r
  swap
  · have hur := not_le.1 hur
    rw [if_neg (not_le.2 hur), hχ.d1_zero ξ hur, hχ.zero ξ hur.le]; simp
  rw [if_pos hur]
  set v := ‖ξ‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  have hv1 : v ≤ 1 := hur.trans hr1
  have hbv : ‖bv j‖ ≤ 1 := by rw [bv, Pi.norm_single]; split_ifs <;> simp
  have b1 : ‖((fderiv ℝ χ ξ (bv j) : ℝ) : ℂ)‖ ≤ B * v := by
    rw [Complex.norm_real]
    refine ((fderiv ℝ χ ξ).le_opNorm _).trans ((mul_le_mul (hχ.d1 ξ) hbv (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one]
    have : v ^ 3 ≤ v := by nlinarith [mul_nonneg hv0 (show 0 ≤ 1 - v by linarith), mul_nonneg (mul_nonneg hv0 hv0) (show 0 ≤ 1 - v by linarith)]
    exact mul_le_mul_of_nonneg_left this hB
  have b2 : ‖mom u.2.2.1 u.2.2.2.1 j ξ‖ ≤ |u.2.2.1 j| + n * A * v := by
    rw [mom]
    refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (?_ : _ ≤ A * v)).trans (le_of_eq ?_))
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hM j k) (abs_crd_le k ξ) (norm_nonneg _) hA
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, mul_assoc]
  have b3 : ‖((χ ξ : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (hχ.nonneg ξ)]; exact hχ.le_one ξ
  have b4 : ħ * ‖((fderiv ℝ χ ξ (bv j) : ℝ) : ℂ) + (χ ξ : ℂ) * (Complex.I * (mom u.2.2.1 u.2.2.2.1 j ξ / (ħ : ℂ)))‖ ≤ B * v + (|u.2.2.1 j| + n * A * v) := by
    have c1 : ‖(χ ξ : ℂ) * (Complex.I * (mom u.2.2.1 u.2.2.2.1 j ξ / (ħ : ℂ)))‖ ≤ (|u.2.2.1 j| + n * A * v) / ħ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real ħ, Real.norm_of_nonneg hħ.le]
      calc _ ≤ 1 * (‖mom u.2.2.1 u.2.2.2.1 j ξ‖ / ħ) := mul_le_mul_of_nonneg_right b3 (by positivity)
        _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_right b2 hħ.le
    calc _ ≤ ħ * (B * v + (|u.2.2.1 j| + n * A * v) / ħ) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 c1)) hħ.le
      _ = ħ * (B * v) + (|u.2.2.1 j| + n * A * v) := by field_simp
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hħ1 (mul_nonneg hB hv0); linarith
  have b5 : (z j.1).im ≤ (q j.1).im + v := by
    have a := (Complex.abs_im_le_norm (ξ j.1)).trans (norm_le_pi_norm ξ j.1)
    have e : (ξ j.1).im = (z j.1).im - (q j.1).im := by rw [hξ]; simp [cz]
    rw [e] at a; linarith [(abs_le.1 a).2]
  have b6 : (q j.1).im ≤ A := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ((norm_le_pi_norm q j.1).trans hq)
  have hy := hin j.1
  have hpj := hp j
  have hp0 := abs_nonneg (u.2.2.1 j)
  set P := |u.2.2.1 j| with hP
  set y := (q j.1).im with hy'
  calc _ = (z j.1).im * (ħ * ‖((fderiv ℝ χ ξ (bv j) : ℝ) : ℂ) + (χ ξ : ℂ) * (Complex.I * (mom u.2.2.1 u.2.2.2.1 j ξ / (ħ : ℂ)))‖) * X := by ring
    _ ≤ ((y + v) * (B * v + (P + n * A * v))) * X := mul_le_mul_of_nonneg_right (mul_le_mul b5 b4 (by positivity) (by positivity)) hX0
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        have k1 : (y + v) * ((n * A + B) * v) ≤ (A + 1) * ((n * A + B) * v) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have k2 : v * P ≤ v * A := mul_le_mul_of_nonneg_left hpj hv0
        linarith

/-! ## 4. The energy -/

/-- The mean of the coupling in the packet. -/
theorem meanV_pkS_le (hχ : Cut r B χ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) {u : Data N} (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N) {s : ℝ} (hs : ∀ i, ‖u.2.2.2.2 (finRotate N i) - u.2.2.2.2 i‖ ≤ s) :
    meanV (pkS ħ hχ u) ≤ 4 * N * (s + 2 * r) ^ 2 * ‖pkS ħ hχ u‖ ^ 2 := by
  have hqt : u.2.2.2.2 ∈ tc N := hin (Metric.mem_closedBall_self hr0)
  have hint : Integrable (fun z => ‖pkS ħ hχ u z‖ ^ 2) (muN N) := by
    have := (Lp.memLp (pkS ħ hχ u)).integrable_norm_pow (p := 2) two_ne_zero
    simpa using this
  rw [meanV, ← integral_norm_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (coupling_nonneg N z) (by positivity)) (hint.const_mul _) ?_
  filter_upwards [(memLp_pkF ħ hχ u).coeFn_toLp] with z hz
  by_cases hb : cz z ∈ Metric.closedBall u.2.2.2.2 r
  · rw [Metric.mem_closedBall, dist_eq_norm] at hb
    exact mul_le_mul_of_nonneg_right (coupling_le hqt hr hs hb) (by positivity)
  · have : pkS ħ hχ u z = 0 := by rw [show pkS ħ hχ u z = pkF ħ χ u (cz z) from hz, pkF_zero ħ hχ u hb]
    simp only [this, norm_zero]; simp

/-- **The energy of the packet**: `ħ²` times it is at most `4e` times the sum of the squares of the momenta `y_j |p_j|`, plus the coupling, plus a power of the data times `ħ`. -/
theorem energy_packet (hχ : Cut r B χ) (hr : 0 < r) (hN : 1 ≤ N) (hħ : 0 < ħ) (hħ1 : ħ ≤ 1) {A : ℝ} (hA : 0 ≤ A) {u : Data N} (hS : u.1.im = 0) (hc : 0 < c)
    (hpos : ∀ v : Fin N × Bool → ℝ, c * ∑ j, v j ^ 2 ≤ ∑ i, ∑ j, v i * (u.2.2.2.1 i j).im * v j) (hin : Metric.closedBall u.2.2.2.2 r ⊆ tc N)
    (hħr : 8 * Real.exp 1 * ((N : ℝ) + 1) * ħ ≤ c * r ^ 2) (hrN : 8 * N * r ≤ 1) (hq : ‖u.2.2.2.2‖ ≤ A) (hp : ∀ j, |u.2.2.1 j| ≤ A) (hM : ∀ j k, ‖u.2.2.2.1 j k‖ ≤ A)
    (hs : ∀ j k, u.2.2.2.1 j k = u.2.2.2.1 k j) {s : ℝ} (hd : ∀ i, ‖u.2.2.2.2 (finRotate N i) - u.2.2.2.2 i‖ ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    ħ ^ 2 * energyN N ε (toQ ⟨pkF ħ χ u, core_pkF ħ hχ u hin⟩) ≤
      (∑ j, (4 * Real.exp 1 * ((u.2.2.2.2 j.1).im * |u.2.2.1 j|) ^ 2 + 4 * Real.exp 1 ^ 2 * (A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B)) ^ 2 * ħ * ((N : ℝ) + 1) / c) +
        ħ ^ 2 * ε * (4 * N * (s + 2 * r) ^ 2)) * ‖pkS ħ hχ u‖ ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hqt : u.2.2.2.2 ∈ tc N := hin (Metric.mem_closedBall_self hr.le)
  have hr8 : r ≤ 1 / 4 := by nlinarith
  have hr1 : r ≤ 1 := by linarith
  have hB := hχ.B_nonneg
  have hy : ∀ i, 0 ≤ (u.2.2.2.2 i).im := fun i => by linarith [height_ge hqt i]
  obtain ⟨F, hF⟩ : ∃ F : Core N, F = ⟨pkF ħ χ u, core_pkF ħ hχ u hin⟩ := ⟨_, rfl⟩
  have hF1 : F.1 = pkF ħ χ u := by rw [hF]
  have hF2 : cv none F = pkS ħ hχ u := by rw [hF]; exact (pkS_eq ħ hχ u hin).symm
  rw [← hF]
  have k1 : ∀ j, ħ ^ 2 * ‖cv (some j) F‖ ^ 2 ≤ (4 * Real.exp 1 * ((u.2.2.2.2 j.1).im * |u.2.2.1 j|) ^ 2 +
      4 * Real.exp 1 ^ 2 * (A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B)) ^ 2 * ħ * ((N : ℝ) + 1) / c) * ‖pkS ħ hχ u‖ ^ 2 := fun j => by
    have h1 := rel_linear hχ hr hN hħ hS hc hpos hin hħr hrN (a := (u.2.2.2.2 j.1).im * |u.2.2.1 j|) (K := A + (A + 1) * (((Fintype.card (Fin N × Bool) : ℕ) : ℝ) * A + B))
      (mul_nonneg (hy _) (abs_nonneg _)) (by positivity) ((ħ : ℂ) • cv (some j) F) (by
        filter_upwards [Lp.coeFn_smul (ħ : ℂ) (cv (some j) F), cv_ae (some j) F] with z a1 a2
        rw [a1, Pi.smul_apply, a2, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hħ.le, hF1]
        exact comp_pkF_le hχ hr1 hħ hħ1 hA hq hy hp hM hs j z)
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hħ.le, mul_pow] at h1
  have k2 := meanV_pkS_le (ħ := ħ) hχ hr.le hr8 hin hd
  have e : energyN N ε (toQ F) = ∑ j, ‖cv (some j) F‖ ^ 2 + ε * meanV (pkS ħ hχ u) := by
    rw [sum_bool, ← hF2]; rfl
  rw [e, mul_add, Finset.mul_sum, add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun j _ => k1 j) ?_
  calc _ = ħ ^ 2 * ε * meanV (pkS ħ hχ u) := by ring
    _ ≤ ħ ^ 2 * ε * (4 * N * (s + 2 * r) ^ 2 * ‖pkS ħ hχ u‖ ^ 2) := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = _ := by ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.energy_packet
#print axioms RH.GravityLaw.EinsteinLimit.coupling_le
#print axioms RH.GravityLaw.EinsteinLimit.rel_linear
#print axioms RH.GravityLaw.EinsteinLimit.comp_pkF_le
