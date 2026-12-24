import Vendor.Whole.Dec14.KerrCFT.KerrCFT
open Real RH.KerrComplexTime RH.KerrCFT
#check @RH.KerrComplexTime.D
#print RH.KerrComplexTime.D
#print RH.KerrComplexTime.rp
#print RH.KerrComplexTime.rm

theorem ratio {M a : ℝ} (hM : 0 < M) (ha : 0 < a) : tR M a / tL M a = √(1 - (a / M) ^ 2) := by
  have h1 : 1 - (a / M) ^ 2 = (M ^ 2 - a ^ 2) / M ^ 2 := by field_simp
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hM.le]
  have hp : π ≠ 0 := Real.pi_ne_zero
  have h2 : rp M a - rm M a = 2 * √(M ^ 2 - a ^ 2) := by unfold rp rm D; ring
  have h3 : rp M a + rm M a = 2 * M := by unfold rp rm; ring
  unfold tR tL
  rw [h2, h3, div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ two_ne_zero]

theorem photon {q : ℝ} (hq : 1 < q) : √(1 - ((√q / 2) / ((q + 1) / 4)) ^ 2) = (q - 1) / (q + 1) := by
  have h0 : (0:ℝ) < q := by linarith
  have h : 1 - ((√q / 2) / ((q + 1) / 4)) ^ 2 = ((q - 1) / (q + 1)) ^ 2 := by
    have hs : √q ^ 2 = q := Real.sq_sqrt h0.le
    field_simp
    nlinarith [hs]
  rw [h, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]

/-- Smarr's bound for the horizon in Euclidean 3-space, `a/M ≤ √3/2`, on the photon's hole. -/
theorem embeds {q : ℝ} (hq : 1 < q) : (√q / 2) / ((q + 1) / 4) ≤ √3 / 2 ↔ 3 ≤ q := by
  have h0 : (0:ℝ) < q := by linarith
  have hs : √q ^ 2 = q := Real.sq_sqrt h0.le
  have h3 : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have e : (√q / 2) / ((q + 1) / 4) = 2 * √q / (q + 1) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by linarith) (by norm_num)]
  constructor
  · intro h
    have h' : (2 * √q * 2) ^ 2 ≤ (√3 * (q + 1)) ^ 2 := by gcongr
    have : 0 ≤ (3 * q - 1) * (q - 3) := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 3 * q - 1 by linarith) (show (0:ℝ) ≤ q - 3 by linarith)]

#print axioms ratio
#print axioms photon
#print axioms embeds
