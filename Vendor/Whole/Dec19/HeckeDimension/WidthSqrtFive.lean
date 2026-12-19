import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.Widths
import Vendor.Whole.Nov12.P2Theta.ThetaZerosLattice

/-!
# Hecke's spaces above the cusp: an invariant function at width `√5`

With `w = τ/√5`, `Q = e^{2πiw}`, `ζ = e^{2πi/5}`, `φ` the golden ratio and `Σ = logSum`, let
`A_g(w) = Σ_{m ≥ 1} [log(1 − ζ^g Qᵐ) + log(1 − ζ^{−g} Qᵐ)]` (`sfA (g/5)`) and
`B_g(w) = Σ_{m ≥ 0} [log(1 − Q^{5m+g}) + log(1 − Q^{5m+5−g})]` (`sfB g (5 − g)`), all series of the form `twLog`. Then
`U(τ) = 20 log φ − 6 log 5 + 20 (B₁ − B₂ − A₁ + A₂)(w) + 24 (Σ(w) − Σ(5w))` (`sqrtFiveLog`)
has period `√5` (`sqrtFiveLog_vadd`), changes sign under `τ ↦ −1/τ` (`sqrtFiveLog_S`), vanishes at `i`
(`sqrtFiveLog_I`), and grows at most like `(Im τ)^{-2}`; its square is a Hecke form of width `√5`, weight `0` and sign
`1` (`sqrtFiveForm_mem`), not constant because `20 log φ − 6 log 5 ≠ 0` (`sqrtFiveConst_ne_zero`). So
`HasWeightZeroForm (√5)` (`hasWeightZeroForm_sqrtFive`) and `M(√5, 0, 1)` is not finite-dimensional
(`not_finite_heckeSpace_zero_sqrtFive`).

The sign law comes from the exchange law of the theta product `P(t, z)` under `t ↦ −1/t`
(`thetaProd_cross_S`, `thetaProd_ratio_S`), read off `jacobiTheta₂ = c(t) · P(t, ·)` and Mathlib's
`jacobiTheta₂_functional_equation`: `P(5w, −g w + ½ + 5w/2) = exp B_g(w)` (`thetaProd_eps`) and
`P(s, g/5 + ½ + s/2) = (1 − ζ^{−g}) exp A_g(s)` (`thetaProd_kappa`) give
`φ e^{2πiw/5} e^{B₁(w) − B₂(w)} = e^{A₁(s) − A₂(s)}` with `s = −1/(5w)` (`sqrtFive_exchange`), and with
`Δ(−1/τ) = τ¹² Δ(τ)` this gives `e^{U(−1/τ)} e^{U(τ)} = 1` (`exp_sqrtFiveLogW_S_mul`).

On the proof path: the units of level `5` reach the prime width `√5`, which the divisor scalings of `Δ` in
`hasWeightZeroForm_sqrt` cannot, and so the invariant function that the reduction above the cusp needs at that width;
the non-constancy is `φ²⁰ ≠ 5⁶`.
-/

set_option autoImplicit false

open Complex
open UpperHalfPlane hiding I
open scoped Real
open RH.Thesis.ThetaZerosLattice (thetaFactor thetaProd thetaProd_add_one plusFactor minusFactor
  jacobiTheta₂_eq_const_mul_thetaProd)

namespace RH.HeckeDimension

/-! ## The theta product: evenness and the exchange law -/

theorem thetaFactor_neg (t z : ℂ) (m : ℕ) : thetaFactor t (-z) m = thetaFactor t z m := by
  unfold thetaFactor
  rw [mul_comm]
  congr 3 <;> ring

theorem thetaProd_neg (t z : ℂ) : thetaProd t (-z) = thetaProd t z := by
  unfold thetaProd
  exact tprod_congr fun m => thetaFactor_neg t z m

theorem im_neg_one_div_pos {t : ℂ} (ht : 0 < t.im) : 0 < (-1 / t).im := by
  have := im_neg_inv_pos ht
  rwa [neg_div, one_div]

/-- The exchange law of the theta product, multiplied out. -/
theorem thetaProd_cross_S {t : ℂ} (ht : 0 < t.im) (z₁ z₂ : ℂ) :
    thetaProd t z₁ * thetaProd (-1 / t) (z₂ / t) =
      cexp (-π * I * (z₁ ^ 2 - z₂ ^ 2) / t) * thetaProd (-1 / t) (z₁ / t) * thetaProd t z₂ := by
  obtain ⟨c, hc, hθ⟩ := jacobiTheta₂_eq_const_mul_thetaProd ht
  obtain ⟨c', hc', hθ'⟩ := jacobiTheta₂_eq_const_mul_thetaProd (im_neg_one_div_pos ht)
  have f1 := jacobiTheta₂_functional_equation z₁ t
  have f2 := jacobiTheta₂_functional_equation z₂ t
  rw [hθ, hθ'] at f1 f2
  have ht0 : t ≠ 0 := fun h => by rw [h, zero_im] at ht; exact lt_irrefl 0 ht
  have hK : 1 / (-I * t) ^ (1 / 2 : ℂ) ≠ 0 := by
    refine one_div_ne_zero ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h, -⟩
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht0 h
  set K := 1 / (-I * t) ^ (1 / 2 : ℂ) with hKdef
  set e1 := cexp (-π * I * z₁ ^ 2 / t) with he1
  set e2 := cexp (-π * I * z₂ ^ 2 / t) with he2
  have key : c * K * c' * (e2 * (thetaProd t z₁ * thetaProd (-1 / t) (z₂ / t)) -
      e1 * thetaProd (-1 / t) (z₁ / t) * thetaProd t z₂) = 0 := by
    linear_combination (K * e2 * c' * thetaProd (-1 / t) (z₂ / t)) * f1 -
      (K * e1 * c' * thetaProd (-1 / t) (z₁ / t)) * f2
  have hcKc : c * K * c' ≠ 0 := mul_ne_zero (mul_ne_zero hc hK) hc'
  have h2 := (mul_eq_zero.mp key).resolve_left hcKc
  have hexp : cexp (-π * I * (z₁ ^ 2 - z₂ ^ 2) / t) = e1 / e2 := by
    rw [he1, he2, ← Complex.exp_sub]
    congr 1
    ring
  have he2' : e2 ≠ 0 := Complex.exp_ne_zero _
  rw [hexp, eq_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff he2']
  linear_combination -h2

/-- **The exchange law of the theta product** under `t ↦ −1/t`: for `Im t > 0`,
`P(t, z₁)/P(t, z₂) = exp(−πi (z₁² − z₂²)/t) · P(−1/t, z₁/t)/P(−1/t, z₂/t)`. -/
theorem thetaProd_ratio_S {t : ℂ} (ht : 0 < t.im) (z₁ z₂ : ℂ) (h₂ : thetaProd t z₂ ≠ 0)
    (h₂' : thetaProd (-1 / t) (z₂ / t) ≠ 0) :
    thetaProd t z₁ / thetaProd t z₂ =
      cexp (-π * I * (z₁ ^ 2 - z₂ ^ 2) / t) *
        (thetaProd (-1 / t) (z₁ / t) / thetaProd (-1 / t) (z₂ / t)) := by
  have h := thetaProd_cross_S ht z₁ z₂
  rw [div_eq_iff h₂, ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff h₂']
  linear_combination h

/-! ## The twisted series -/

/-- `e^{2πi(a + (k m + r) w)}`. -/
noncomputable def twTerm (a : ℝ) (k r : ℕ) (w : ℂ) (m : ℕ) : ℂ :=
  cexp (2 * π * I * ((a : ℂ) + ((k * m + r : ℕ) : ℂ) * w))

/-- `Σ_{m ≥ 0} log(1 − e^{2πi(a + (k m + r) w)})`. -/
noncomputable def twLog (a : ℝ) (k r : ℕ) (w : ℂ) : ℂ :=
  ∑' m : ℕ, Complex.log (1 - twTerm a k r w m)

theorem norm_twTerm (a : ℝ) (k r : ℕ) (w : ℂ) (m : ℕ) :
    ‖twTerm a k r w m‖ = qAbs w ^ (k * m + r) := by
  rw [twTerm, Complex.norm_exp, qAbs, ← Real.exp_nat_mul]
  congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, add_re, add_im,
    natCast_re, natCast_im, Complex.re_ofNat, Complex.im_ofNat]
  push_cast
  ring

theorem norm_twTerm_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ} (hw : 0 < w.im) (m : ℕ) :
    ‖twTerm a k r w m‖ ≤ qAbs w ^ (m + 1) := by
  rw [norm_twTerm]
  exact pow_le_pow_of_le_one (qAbs_pos w).le (qAbs_lt_one hw).le (by nlinarith)

theorem norm_twTerm_lt_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ} (hw : 0 < w.im)
    (m : ℕ) : ‖twTerm a k r w m‖ < 1 :=
  lt_of_le_of_lt ((norm_twTerm_le hk hr a hw m).trans
    (pow_le_of_le_one (qAbs_pos w).le (qAbs_lt_one hw).le (Nat.succ_ne_zero m))) (qAbs_lt_one hw)

theorem one_sub_twTerm_ne_zero {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ}
    (hw : 0 < w.im) (m : ℕ) : 1 - twTerm a k r w m ≠ 0 := by
  intro h
  have h1 := norm_twTerm_lt_one hk hr a hw m
  rw [← sub_eq_zero.mp h, norm_one] at h1
  exact lt_irrefl 1 h1

theorem one_sub_twTerm_mem_slitPlane {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ}
    (hw : 0 < w.im) (m : ℕ) : 1 - twTerm a k r w m ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := Complex.re_le_norm (twTerm a k r w m)
  have h2 := norm_twTerm_lt_one hk hr a hw m
  simp only [sub_re, one_re]
  linarith

theorem norm_log_twTerm_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ} (hw : 0 < w.im)
    (m : ℕ) : ‖Complex.log (1 - twTerm a k r w m)‖ ≤ qAbs w ^ (m + 1) / (1 - qAbs w) := by
  have hx0 := qAbs_pos w
  have hx1 := qAbs_lt_one hw
  have hle := norm_twTerm_le hk hr a hw m
  have hpow : qAbs w ^ (m + 1) ≤ qAbs w := pow_le_of_le_one hx0.le hx1.le (Nat.succ_ne_zero m)
  refine (norm_log_one_sub_le (norm_twTerm_lt_one hk hr a hw m)).trans ?_
  exact div_le_div₀ (pow_pos hx0 _).le hle (by linarith) (by linarith)

theorem summable_log_twTerm {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    Summable fun m : ℕ => Complex.log (1 - twTerm a k r w m) :=
  Summable.of_norm_bounded (summable_qAbs_pow hw) fun m => norm_log_twTerm_le hk hr a hw m

/-- A series whose terms are bounded by `xᵐ⁺¹/(1 − x)` is bounded by `x/(1 − x)²`. -/
theorem norm_tsum_le_qAbs {f : ℕ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (hf : ∀ m, ‖f m‖ ≤ qAbs z ^ (m + 1) / (1 - qAbs z)) : ‖∑' m, f m‖ ≤ qAbs z / (1 - qAbs z) ^ 2 := by
  have hx0 := qAbs_pos z
  have hx1 := qAbs_lt_one hz
  have hs : HasSum (fun n : ℕ => qAbs z ^ (n + 1) / (1 - qAbs z)) (qAbs z / (1 - qAbs z) ^ 2) := by
    have h := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (qAbs z / (1 - qAbs z))
    have e1 : (fun n : ℕ => qAbs z ^ (n + 1) / (1 - qAbs z)) =
        fun i : ℕ => qAbs z / (1 - qAbs z) * qAbs z ^ i := by
      funext n; rw [pow_succ]; ring
    have e2 : qAbs z / (1 - qAbs z) ^ 2 = qAbs z / (1 - qAbs z) * (1 - qAbs z)⁻¹ := by
      rw [div_mul_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow]
    rw [e1, e2]; exact h
  exact tsum_of_norm_bounded hs hf

theorem norm_twLog_le {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖twLog a k r w‖ ≤ qAbs w / (1 - qAbs w) ^ 2 :=
  norm_tsum_le_qAbs hw fun m => norm_log_twTerm_le hk hr a hw m

/-- `x/(1 − x)² ≤ (1 + s)/s²` with `x = e^{−s}`, `s = 2π Im z`. -/
theorem le_of_le_qAbs {X : ℝ} {z : ℂ} (hz : 0 < z.im) (h : X ≤ qAbs z / (1 - qAbs z) ^ 2) :
    X ≤ (1 + 2 * Real.pi * z.im) / (2 * Real.pi * z.im) ^ 2 := by
  set s := 2 * Real.pi * z.im with hs
  have hs0 : 0 < s := by positivity
  have hx0 := qAbs_pos z
  have hx1 := qAbs_lt_one hz
  have hes : qAbs z * Real.exp s = 1 := by
    rw [qAbs, ← Real.exp_add, hs]; ring_nf; simp
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hx : qAbs z * (1 + s) ≤ 1 := by nlinarith
  refine h.trans ?_
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h1 : s ≤ (1 + s) * (1 - qAbs z) := by nlinarith
  have h2 : s ^ 2 ≤ (1 + s) ^ 2 * (1 - qAbs z) ^ 2 := by
    have := mul_le_mul h1 h1 hs0.le (by nlinarith)
    nlinarith
  nlinarith

/-- If `0 < y ≤ 2π Im z`, the bound `x/(1 − x)²` gives `2 (1 + y⁻²)`. -/
theorem le_two_of_le_qAbs {X : ℝ} {z : ℂ} {y : ℝ} (hy : 0 < y) (hyz : y ≤ 2 * Real.pi * z.im)
    (h : X ≤ qAbs z / (1 - qAbs z) ^ 2) : X ≤ 2 * (1 + (y⁻¹) ^ 2) := by
  have hz : 0 < z.im := by
    by_contra h'
    have h'' := not_lt.mp h'
    nlinarith [Real.pi_pos]
  refine (le_of_le_qAbs hz h).trans ?_
  set s := 2 * Real.pi * z.im with hs
  have hs0 : 0 < s := by linarith
  have e : (1 + s) / s ^ 2 = (s⁻¹) ^ 2 + s⁻¹ := by field_simp
  rw [e]
  have h1 : s⁻¹ ≤ y⁻¹ := inv_anti₀ hy hyz
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  nlinarith [sq_nonneg (y⁻¹ - 1), mul_le_mul h1 h1 h0 (h0.trans h1)]

/-- For `Im z ≥ 1`, the bound `x/(1 − x)²` gives `(Im z)⁻¹`. -/
theorem le_inv_im_of_le_qAbs {X : ℝ} {z : ℂ} (hz : 1 ≤ z.im) (h : X ≤ qAbs z / (1 - qAbs z) ^ 2) :
    X ≤ z.im⁻¹ := by
  have hz0 : 0 < z.im := by linarith
  refine (le_of_le_qAbs hz0 h).trans ?_
  have hpi := Real.pi_gt_three
  set s := 2 * Real.pi * z.im with hs
  have hs6 : 6 * z.im ≤ s := by rw [hs]; nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hz0]
  nlinarith

theorem differentiableOn_twLog {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) :
    DifferentiableOn ℂ (twLog a k r) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  set w₀ : ℂ := ((z.im / 2 : ℝ) : ℂ) * Complex.I with hw₀
  have hw₀im : w₀.im = z.im / 2 := by simp [hw₀]
  have hw₀pos : 0 < w₀.im := by rw [hw₀im]; positivity
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ (twLog a k r) {w : ℂ | z.im / 2 < w.im} := by
    refine differentiableOn_tsum_of_summable_norm (summable_qAbs_pow hw₀pos) (fun m => ?_) hU ?_
    · intro w hw
      have hw' : z.im / 2 < w.im := hw
      have hwpos : 0 < w.im := by linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.clog ?_ (one_sub_twTerm_mem_slitPlane hk hr a hwpos m)
      unfold twTerm
      fun_prop
    · intro m w hw
      have hw' : z.im / 2 < w.im := hw
      have hwpos : 0 < w.im := by linarith
      refine (norm_log_twTerm_le hk hr a hwpos m).trans ?_
      have hle : qAbs w ≤ qAbs w₀ := qAbs_le_of_le (by rw [hw₀im]; exact hw'.le)
      have h0 := qAbs_pos w
      have h1 := qAbs_lt_one hw₀pos
      exact div_le_div₀ (pow_pos (qAbs_pos _) _).le (pow_le_pow_left₀ h0.le hle _) (by linarith)
        (by linarith)
  exact (hd.differentiableAt (hU.mem_nhds (by show z.im / 2 < z.im; linarith))).differentiableWithinAt

theorem twTerm_add_one (a : ℝ) (k r : ℕ) (w : ℂ) (m : ℕ) : twTerm a k r (w + 1) m = twTerm a k r w m := by
  unfold twTerm
  rw [show 2 * (π : ℂ) * I * ((a : ℂ) + ((k * m + r : ℕ) : ℂ) * (w + 1)) =
      2 * π * I * ((a : ℂ) + ((k * m + r : ℕ) : ℂ) * w) + ((k * m + r : ℕ) : ℂ) * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem twLog_add_one (a : ℝ) (k r : ℕ) (w : ℂ) : twLog a k r (w + 1) = twLog a k r w := by
  unfold twLog
  simp only [twTerm_add_one]

/-- `exp` of a sum of two twisted series is the product of the factors. -/
theorem exp_twLog_add {k r k' r' : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hk' : 1 ≤ k') (hr' : 1 ≤ r')
    (a a' : ℝ) {w : ℂ} (hw : 0 < w.im) :
    cexp (twLog a k r w + twLog a' k' r' w) =
      ∏' m : ℕ, ((1 - twTerm a k r w m) * (1 - twTerm a' k' r' w m)) := by
  have hs := (summable_log_twTerm hk hr a hw).add (summable_log_twTerm hk' hr' a' hw)
  rw [twLog, twLog, ← (summable_log_twTerm hk hr a hw).tsum_add (summable_log_twTerm hk' hr' a' hw),
    hs.hasSum.cexp.tprod_eq.symm]
  refine tprod_congr fun m => ?_
  simp only [Function.comp_apply, Complex.exp_add,
    Complex.exp_log (one_sub_twTerm_ne_zero hk hr a hw m),
    Complex.exp_log (one_sub_twTerm_ne_zero hk' hr' a' hw m)]

/-- On the imaginary axis, conjugation reverses the twist. -/
theorem conj_twLog {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (twLog a k r ((c : ℂ) * I)) = twLog (-a) k r ((c : ℂ) * I) := by
  have hw : 0 < ((c : ℂ) * I).im := by simpa using hc
  rw [twLog, Complex.conj_tsum, twLog]
  refine tsum_congr fun m => ?_
  rw [← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (one_sub_twTerm_mem_slitPlane hk hr a hw m)),
    map_sub, map_one, twTerm, twTerm, ← Complex.exp_conj]
  congr 3
  simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  push_cast
  ring

/-! ## The theta product as twisted series -/

theorem one_add_exp_of_eq_add {A B : ℂ} (h : A = B + π * I) : 1 + cexp A = 1 - cexp B := by
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem one_add_exp_of_eq_sub {A B : ℂ} (h : A = B - π * I) : 1 + cexp A = 1 - cexp B := by
  rw [h, Complex.exp_sub, Complex.exp_pi_mul_I]; ring

/-- `P(5w, −r w + ½ + 5w/2) = exp(Σ_m log(1 − Q^{5m+r}) + Σ_m log(1 − Q^{5m+s}))` for `r + s = 5`. -/
theorem thetaProd_eps {w : ℂ} (hw : 0 < w.im) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s = 5) :
    thetaProd (5 * w) (-(r : ℂ) * w + 1 / 2 + 5 * w / 2) = cexp (twLog 0 5 r w + twLog 0 5 s w) := by
  rw [exp_twLog_add (by norm_num) hr (by norm_num) hs 0 0 hw]
  unfold thetaProd
  refine tprod_congr fun m => ?_
  have hC : (r : ℂ) + s = 5 := by exact_mod_cast hrs
  rw [mul_comm (1 - twTerm 0 5 r w m)]
  unfold thetaFactor twTerm
  congr 1
  · refine one_add_exp_of_eq_add ?_
    push_cast
    linear_combination (-2 * π * I * w) * hC
  · refine one_add_exp_of_eq_sub ?_
    push_cast
    ring

/-- The factors `1 − e^{2πi(−x + m s)}`. -/
noncomputable def kapMinus (x : ℝ) (s : ℂ) (m : ℕ) : ℂ := 1 - cexp (2 * π * I * (-(x : ℂ) + m * s))

theorem kapMinus_succ (x : ℝ) (s : ℂ) (m : ℕ) : kapMinus x s (m + 1) = 1 - twTerm (-x) 1 1 s m := by
  unfold kapMinus twTerm
  push_cast
  ring_nf

theorem multipliable_one_sub_twTerm {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (a : ℝ) {w : ℂ}
    (hw : 0 < w.im) : Multipliable fun m => 1 - twTerm a k r w m :=
  Complex.multipliable_of_summable_log (summable_log_twTerm hk hr a hw)

theorem multipliable_kapMinus (x : ℝ) {s : ℂ} (hs : 0 < s.im) : Multipliable (kapMinus x s) := by
  refine Complex.multipliable_of_summable_log ?_
  refine (summable_nat_add_iff 1).mp ?_
  simp only [kapMinus_succ]
  exact summable_log_twTerm le_rfl le_rfl (-x) hs

/-- `P(s, x + ½ + s/2) = (1 − e^{−2πix}) exp(Σ_m log(1 − e^{2πix} q^{m+1}) + Σ_m log(1 − e^{−2πix} q^{m+1}))`,
`q = e^{2πis}`. -/
theorem thetaProd_kappa {s : ℂ} (hs : 0 < s.im) (x : ℝ) :
    thetaProd s ((x : ℂ) + 1 / 2 + s / 2) =
      (1 - cexp (2 * π * I * (-(x : ℂ)))) * cexp (twLog x 1 1 s + twLog (-x) 1 1 s) := by
  have hP := multipliable_one_sub_twTerm le_rfl le_rfl x hs
  have hQ := multipliable_one_sub_twTerm le_rfl le_rfl (-x) hs
  have hM := multipliable_kapMinus x hs
  have hM' : Multipliable fun m => kapMinus x s (m + 1) := by
    simp only [kapMinus_succ]; exact hQ
  have h1 : thetaProd s ((x : ℂ) + 1 / 2 + s / 2) =
      ∏' m : ℕ, ((1 - twTerm x 1 1 s m) * kapMinus x s m) := by
    unfold thetaProd
    refine tprod_congr fun m => ?_
    unfold thetaFactor twTerm kapMinus
    congr 1
    · refine one_add_exp_of_eq_add ?_
      push_cast
      ring
    · refine one_add_exp_of_eq_sub ?_
      ring
  rw [h1, hP.tprod_mul hM, tprod_eq_zero_mul' hM', exp_twLog_add le_rfl le_rfl le_rfl le_rfl x (-x) hs,
    hP.tprod_mul hQ]
  simp only [kapMinus_succ]
  have h0 : kapMinus x s 0 = 1 - cexp (2 * π * I * (-(x : ℂ))) := by
    simp [kapMinus]
  rw [h0]
  ring

/-! ## The series at width `√5` and the exchange identity -/

/-- `A(x, w) = Σ_{m ≥ 1} [log(1 − e^{2πix} Qᵐ) + log(1 − e^{−2πix} Qᵐ)]`, `Q = e^{2πiw}`. -/
noncomputable def sfA (x : ℝ) (w : ℂ) : ℂ := twLog x 1 1 w + twLog (-x) 1 1 w

/-- `B(r, s, w) = Σ_{m ≥ 0} [log(1 − Q^{5m+r}) + log(1 − Q^{5m+s})]`, `Q = e^{2πiw}`. -/
noncomputable def sfB (r s : ℕ) (w : ℂ) : ℂ := twLog 0 5 r w + twLog 0 5 s w

/-- `1 + e^{−2πi/5} = φ e^{−πi/5}`. -/
theorem one_add_zeta_inv :
    1 + cexp (2 * π * I * (-((1 / 5 : ℝ) : ℂ))) = (Real.goldenRatio : ℂ) * cexp (-(π * I / 5)) := by
  have hφ : Real.goldenRatio = 2 * Real.cos (π / 5) := by
    rw [Real.cos_pi_div_five]; ring
  have h2 : ((2 * Real.cos (π / 5) : ℝ) : ℂ) = cexp ((π / 5 : ℂ) * I) + cexp (-(π / 5 : ℂ) * I) := by
    push_cast; exact Complex.two_cos _
  rw [hφ, h2, add_mul, ← Complex.exp_add, ← Complex.exp_add,
    show (π / 5 : ℂ) * I + -(π * I / 5) = 0 by ring, Complex.exp_zero]
  congr 2
  push_cast
  ring

theorem one_sub_zeta_inv_ne_zero : 1 - cexp (2 * π * I * (-((1 / 5 : ℝ) : ℂ))) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h).symm
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h5 : (-(1 / 5 : ℂ)) = n := by
    have := hn
    push_cast at this
    have h2 : (2 * π * I : ℂ) * (-(1 / 5) - n) = 0 := by linear_combination this
    have := (mul_eq_zero.mp h2).resolve_left hpi
    linear_combination this
  have h5' : ((5 * n : ℤ) : ℂ) = -1 := by push_cast; rw [← h5]; ring
  have h5'' : 5 * n = -1 := by exact_mod_cast h5'
  omega

theorem zeta_two : cexp (2 * π * I * (-((2 / 5 : ℝ) : ℂ))) =
    cexp (2 * π * I * (-((1 / 5 : ℝ) : ℂ))) ^ 2 := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `P(−1/t, z_g/t)` for `t = 5w`, `z_g = −g w + ½ + 5w/2`, is `P(s, g/5 + ½ + s/2)` with `s = −1/t`. -/
theorem thetaProd_inv_point {w : ℂ} (hw : 0 < w.im) (g : ℕ) :
    thetaProd (-1 / (5 * w)) ((-(g : ℂ) * w + 1 / 2 + 5 * w / 2) / (5 * w)) =
      thetaProd (-1 / (5 * w)) ((((g / 5 : ℝ)) : ℂ) + 1 / 2 + (-1 / (5 * w)) / 2) := by
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_im] at hw; exact lt_irrefl 0 hw
  have e : (-(g : ℂ) * w + 1 / 2 + 5 * w / 2) / (5 * w) =
      -((((g / 5 : ℝ)) : ℂ) + 1 / 2 + (-1 / (5 * w)) / 2 - 1) := by
    push_cast
    field_simp
    ring
  rw [e, thetaProd_neg, ← thetaProd_add_one, sub_add_cancel]

/-- **The exchange identity at width `√5`**: with `s = −1/(5w)`,
`φ e^{2πiw/5} exp B(1,4,w) exp A(2/5, s) = exp A(1/5, s) exp B(2,3,w)`. -/
theorem sqrtFive_exchange {w : ℂ} (hw : 0 < w.im) :
    (Real.goldenRatio : ℂ) * cexp (2 * π * I * w / 5) * cexp (sfB 1 4 w) * cexp (sfA (2 / 5) (-1 / (5 * w))) =
      cexp (sfA (1 / 5) (-1 / (5 * w))) * cexp (sfB 2 3 w) := by
  have hw0 : w ≠ 0 := fun h => by rw [h, zero_im] at hw; exact lt_irrefl 0 hw
  have ht : 0 < (5 * w).im := by simpa using hw
  have hs : 0 < (-1 / (5 * w)).im := im_neg_one_div_pos ht
  set ζ := cexp (2 * π * I * (-((1 / 5 : ℝ) : ℂ))) with hζ
  have cross := thetaProd_cross_S ht (-((1 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2)
    (-((2 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2)
  have p1 : thetaProd (5 * w) (-((1 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) = cexp (sfB 1 4 w) :=
    thetaProd_eps hw le_rfl (by norm_num) (by norm_num)
  have p2 : thetaProd (5 * w) (-((2 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) = cexp (sfB 2 3 w) :=
    thetaProd_eps hw (by norm_num) (by norm_num) (by norm_num)
  have k1 : thetaProd (-1 / (5 * w)) ((-((1 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) / (5 * w)) =
      (1 - ζ) * cexp (sfA (1 / 5) (-1 / (5 * w))) := by
    rw [thetaProd_inv_point hw 1, thetaProd_kappa hs]
    simp only [Nat.cast_one]
    rfl
  have k2 : thetaProd (-1 / (5 * w)) ((-((2 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) / (5 * w)) =
      (1 - ζ ^ 2) * cexp (sfA (2 / 5) (-1 / (5 * w))) := by
    rw [thetaProd_inv_point hw 2, thetaProd_kappa hs]
    simp only [Nat.cast_ofNat]
    rw [zeta_two]
    rfl
  have hE : cexp (-π * I * ((-((1 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) ^ 2 -
      (-((2 : ℕ) : ℂ) * w + 1 / 2 + 5 * w / 2) ^ 2) / (5 * w)) =
      cexp (-(2 * π * I * w / 5)) * cexp (-(π * I / 5)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [p1, p2, k1, k2, hE] at cross
  have hz := one_add_zeta_inv
  rw [← hζ] at hz
  have hqq : cexp (2 * π * I * w / 5) * cexp (-(2 * π * I * w / 5)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  set q := cexp (2 * π * I * w / 5)
  set η := cexp (-(π * I / 5))
  have key : ((1 - ζ) * η) * ((Real.goldenRatio : ℂ) * q * cexp (sfB 1 4 w) *
      cexp (sfA (2 / 5) (-1 / (5 * w))) - cexp (sfA (1 / 5) (-1 / (5 * w))) * cexp (sfB 2 3 w)) = 0 := by
    linear_combination q * cross - ((1 - ζ) * q * cexp (sfB 1 4 w) * cexp (sfA (2 / 5) (-1 / (5 * w)))) * hz +
      (η * (1 - ζ) * cexp (sfA (1 / 5) (-1 / (5 * w))) * cexp (sfB 2 3 w)) * hqq
  have hne : (1 - ζ) * η ≠ 0 := mul_ne_zero one_sub_zeta_inv_ne_zero (Complex.exp_ne_zero _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hne)

/-! ## The logarithm `U`, read in `w = τ/√5` -/

/-- `20 log φ − 6 log 5`. -/
noncomputable def sqrtFiveConst : ℝ := 20 * Real.log Real.goldenRatio - 6 * Real.log 5

/-- `U` in the variable `w = τ/√5`:
`20 log φ − 6 log 5 + 20 (B₁ − B₂ − A₁ + A₂)(w) + 24 (Σ(w) − Σ(5w))`. -/
noncomputable def sqrtFiveLogW (w : ℂ) : ℂ :=
  (sqrtFiveConst : ℂ) + 20 * (sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w + sfA (2 / 5) w) +
    24 * (logSum w - logSum (5 * w))

/-- `e^{20 log φ − 6 log 5} = φ²⁰/5⁶`. -/
theorem five_pow_mul_exp_sqrtFiveConst :
    (5 : ℂ) ^ 6 * cexp (sqrtFiveConst : ℂ) = (Real.goldenRatio : ℂ) ^ 20 := by
  have e1 : Real.exp (20 * Real.log Real.goldenRatio) = Real.goldenRatio ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log Real.goldenRatio_pos]
  have e5 : Real.exp (6 * Real.log 5) = 5 ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← Complex.ofReal_exp, sqrtFiveConst, Real.exp_sub, e1, e5]
  push_cast
  field_simp

/-- The point `5w`. -/
noncomputable def fiveH (w : ℍ) : ℍ := UpperHalfPlane.mk (5 * (w : ℂ)) (by simpa using w.im_pos)

@[simp] theorem coe_fiveH (w : ℍ) : (fiveH w : ℂ) = 5 * (w : ℂ) := rfl

theorem coe_S_fiveH (w : ℍ) : ((ModularGroup.S • fiveH w : ℍ) : ℂ) = -1 / (5 * (w : ℂ)) := by
  rw [coe_S_smul, coe_fiveH, neg_div, one_div]

theorem fiveH_S_fiveH (w : ℍ) : fiveH (ModularGroup.S • fiveH w) = ModularGroup.S • w := by
  ext1
  rw [coe_fiveH, coe_S_fiveH, coe_S_smul]
  have : (w : ℂ) ≠ 0 := w.ne_zero
  field_simp

theorem S_fiveH_S_fiveH (w : ℍ) : ModularGroup.S • fiveH (ModularGroup.S • fiveH w) = w := by
  ext1
  rw [coe_S_fiveH, coe_S_fiveH]
  have : (w : ℂ) ≠ 0 := w.ne_zero
  field_simp

/-- **`exp U` through `Δ`**: with `s = −1/(5w)`, `A_g = sfA (g/5)`,
`e^{U(w)} 5⁶ e^{20 A₁(w)} e^{20 A₂(s)} Δ(5w) = e^{20 A₁(s)} e^{20 A₂(w)} Δ(w)`. -/
theorem exp_sqrtFiveLogW (w : ℍ) :
    cexp (sqrtFiveLogW w) * 5 ^ 6 * cexp (sfA (1 / 5) w) ^ 20 *
        cexp (sfA (2 / 5) (-1 / (5 * (w : ℂ)))) ^ 20 * ModularForm.discriminant (fiveH w) =
      cexp (sfA (1 / 5) (-1 / (5 * (w : ℂ)))) ^ 20 * cexp (sfA (2 / 5) w) ^ 20 *
        ModularForm.discriminant w := by
  have h20 : ∀ x : ℂ, cexp (20 * x) = cexp x ^ 20 := fun x => by
    rw [← Complex.exp_nat_mul]; norm_num
  have hsum : sqrtFiveLogW w + 20 * sfA (1 / 5) w + 20 * sfB 2 3 w + 24 * logSum (5 * (w : ℂ)) =
      (sqrtFiveConst : ℂ) + 20 * sfB 1 4 w + 20 * sfA (2 / 5) w + 24 * logSum w := by
    unfold sqrtFiveLogW; ring
  have F1 := congrArg cexp hsum
  simp only [Complex.exp_add, h20] at F1
  have hc := five_pow_mul_exp_sqrtFiveConst
  have C := sqrtFive_exchange w.im_pos
  have C20 := congrArg (· ^ 20) C
  set q := cexp (2 * π * I * (w : ℂ) / 5) with hq
  have hD1 : ModularForm.discriminant w = q ^ 5 * cexp (24 * logSum w) := by
    rw [discriminant_eq_exp, hq, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hD5 : ModularForm.discriminant (fiveH w) = q ^ 25 * cexp (24 * logSum (5 * (w : ℂ))) := by
    rw [discriminant_eq_exp, hq, ← Complex.exp_nat_mul, coe_fiveH]
    congr 2
    push_cast
    ring
  set E := cexp (sqrtFiveLogW w)
  set a1 := cexp (sfA (1 / 5) w)
  set a2 := cexp (sfA (2 / 5) w)
  set f1 := cexp (sfA (1 / 5) (-1 / (5 * (w : ℂ))))
  set f2 := cexp (sfA (2 / 5) (-1 / (5 * (w : ℂ))))
  set b1 := cexp (sfB 1 4 w)
  set b2 := cexp (sfB 2 3 w)
  set L1 := cexp (24 * logSum w)
  set L5 := cexp (24 * logSum (5 * (w : ℂ)))
  set ec := cexp (sqrtFiveConst : ℂ)
  have key : (E * 5 ^ 6 * a1 ^ 20 * f2 ^ 20 * ModularForm.discriminant (fiveH w) -
      f1 ^ 20 * a2 ^ 20 * ModularForm.discriminant w) * b2 ^ 20 = 0 := by
    linear_combination (E * 5 ^ 6 * a1 ^ 20 * f2 ^ 20 * b2 ^ 20) * hD5 -
      (f1 ^ 20 * a2 ^ 20 * b2 ^ 20) * hD1 + (5 ^ 6 * q ^ 25 * f2 ^ 20) * F1 +
      (q ^ 25 * f2 ^ 20 * b1 ^ 20 * a2 ^ 20 * L1) * hc + (q ^ 5 * a2 ^ 20 * L1) * C20
  have hb2 : b2 ^ 20 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hb2)

/-- `e^{U(−1/(5w))} e^{U(w)} = 1`. -/
theorem exp_sqrtFiveLogW_S_mul (w : ℍ) :
    cexp (sqrtFiveLogW (-1 / (5 * (w : ℂ)))) * cexp (sqrtFiveLogW w) = 1 := by
  set w' := ModularGroup.S • fiveH w with hw'
  have P := exp_sqrtFiveLogW w
  have P' := exp_sqrtFiveLogW w'
  have hc' : (w' : ℂ) = -1 / (5 * (w : ℂ)) := coe_S_fiveH w
  have hcc : -1 / (5 * (w' : ℂ)) = (w : ℂ) := by
    rw [hw', ← coe_S_fiveH, S_fiveH_S_fiveH]
  rw [hcc, hc'] at P'
  have hΔa : ModularForm.discriminant w' = (5 * (w : ℂ)) ^ 12 * ModularForm.discriminant (fiveH w) := by
    rw [hw', discriminant_S_smul, coe_fiveH]
  have hΔb : ModularForm.discriminant (fiveH w') = (w : ℂ) ^ 12 * ModularForm.discriminant w := by
    rw [hw', fiveH_S_fiveH, discriminant_S_smul]
  rw [hΔa, hΔb] at P'
  set E := cexp (sqrtFiveLogW w)
  set E' := cexp (sqrtFiveLogW (-1 / (5 * (w : ℂ))))
  set X := cexp (sfA (1 / 5) w) ^ 20 * cexp (sfA (2 / 5) (-1 / (5 * (w : ℂ)))) ^ 20
  set Y := cexp (sfA (1 / 5) (-1 / (5 * (w : ℂ)))) ^ 20 * cexp (sfA (2 / 5) w) ^ 20
  set D1 := ModularForm.discriminant w
  set D5 := ModularForm.discriminant (fiveH w)
  have key : (E' * E - 1) * ((5 : ℂ) ^ 12 * X * Y * D5 * (w : ℂ) ^ 12 * D1) = 0 := by
    linear_combination (E * 5 ^ 6 * X * D5) * P' + (cexp (sfA (1 / 5) w) ^ 20 *
      cexp (sfA (2 / 5) (-1 / (5 * (w : ℂ)))) ^ 20 * (5 * (w : ℂ)) ^ 12 * D5) * P
  have hX : X ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hY : Y ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hK : (5 : ℂ) ^ 12 * X * Y * D5 * (w : ℂ) ^ 12 * D1 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hX) hY)
      (ModularForm.discriminant_ne_zero _)) (pow_ne_zero _ w.ne_zero)) (ModularForm.discriminant_ne_zero _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hK)

/-! ## Holomorphy, period, value at `i`, the sign under `S` -/

theorem differentiableOn_sfA (x : ℝ) : DifferentiableOn ℂ (sfA x) {z : ℂ | 0 < z.im} :=
  (differentiableOn_twLog le_rfl le_rfl x).add (differentiableOn_twLog le_rfl le_rfl (-x))

theorem differentiableOn_sfB {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    DifferentiableOn ℂ (sfB r s) {z : ℂ | 0 < z.im} :=
  (differentiableOn_twLog (by norm_num) hr 0).add (differentiableOn_twLog (by norm_num) hs 0)

theorem differentiableOn_sqrtFiveLogW : DifferentiableOn ℂ sqrtFiveLogW {z : ℂ | 0 < z.im} := by
  have h5 : DifferentiableOn ℂ (fun w : ℂ => logSum (5 * w)) {z : ℂ | 0 < z.im} :=
    differentiableOn_logSum.comp (by fun_prop) fun z hz => by
      have hz' : 0 < z.im := hz
      show 0 < (5 * z).im
      simpa using hz'
  unfold sqrtFiveLogW
  exact (differentiableOn_const _).add ((differentiableOn_const _).mul
    ((((differentiableOn_sfB le_rfl (by norm_num)).sub (differentiableOn_sfB (by norm_num) (by norm_num))).sub
      (differentiableOn_sfA _)).add (differentiableOn_sfA _))) |>.add
    ((differentiableOn_const _).mul (differentiableOn_logSum.sub h5))

theorem sqrtFiveLogW_add_one (w : ℂ) : sqrtFiveLogW (w + 1) = sqrtFiveLogW w := by
  have h1 := logSum_add_nat w 1
  have h5 := logSum_add_nat (5 * w) 5
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h5
  simp only [sqrtFiveLogW, sfA, sfB, twLog_add_one, h1, mul_add, mul_one, h5]

theorem conj_sfA (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (sfA x ((c : ℂ) * I)) = sfA x ((c : ℂ) * I) := by
  rw [sfA, map_add, conj_twLog le_rfl le_rfl x hc, conj_twLog le_rfl le_rfl (-x) hc, neg_neg, add_comm]

theorem conj_sfB {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (sfB r s ((c : ℂ) * I)) = sfB r s ((c : ℂ) * I) := by
  rw [sfB, map_add, conj_twLog (by norm_num) hr 0 hc, conj_twLog (by norm_num) hs 0 hc, neg_zero]

theorem conj_logSum {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (logSum ((c : ℂ) * I)) = logSum ((c : ℂ) * I) := by
  rw [logSum_ofReal_mul_I hc, Complex.conj_ofReal]

/-- On the imaginary axis `U` is real. -/
theorem conj_sqrtFiveLogW {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (sqrtFiveLogW ((c : ℂ) * I)) = sqrtFiveLogW ((c : ℂ) * I) := by
  have e5 : 5 * ((c : ℂ) * I) = ((5 * c : ℝ) : ℂ) * I := by push_cast; ring
  have h5 := conj_logSum (show 0 < 5 * c by linarith)
  rw [← e5] at h5
  simp only [sqrtFiveLogW, map_add, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, conj_sfA _ hc,
    conj_sfB (r := 1) (s := 4) le_rfl (by norm_num) hc, conj_sfB (r := 2) (s := 3) (by norm_num) (by norm_num) hc, conj_logSum hc, h5]

theorem sqrt_five_ne_zero : (Real.sqrt 5 : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast this.ne'

theorem sqrt_five_sq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  exact_mod_cast this

/-- The point `i/√5`, fixed by `w ↦ −1/(5w)`. -/
noncomputable def iSqrtFive : ℍ := UpperHalfPlane.mk (I / (Real.sqrt 5 : ℂ)) (by
  rw [Complex.div_ofReal_im, Complex.I_im]
  exact div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)))

theorem neg_one_div_five_iSqrtFive : -1 / (5 * (iSqrtFive : ℂ)) = (iSqrtFive : ℂ) := by
  show -1 / (5 * (I / (Real.sqrt 5 : ℂ))) = I / (Real.sqrt 5 : ℂ)
  have h := sqrt_five_ne_zero
  have h2 := sqrt_five_sq
  field_simp
  linear_combination (-1 : ℂ) * h2 - 5 * Complex.I_sq

/-- `U(i/√5) = 0`. -/
theorem sqrtFiveLogW_iSqrtFive : sqrtFiveLogW (iSqrtFive : ℂ) = 0 := by
  have hprod := exp_sqrtFiveLogW_S_mul iSqrtFive
  rw [neg_one_div_five_iSqrtFive] at hprod
  have hc : 0 < (Real.sqrt 5)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hpt : (iSqrtFive : ℂ) = (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * I := by
    show I / (Real.sqrt 5 : ℂ) = _
    push_cast
    ring
  have hreal := conj_sqrtFiveLogW hc
  rw [← hpt, Complex.conj_eq_iff_re] at hreal
  rw [← hreal, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add] at hprod
  have h0 := Complex.ofReal_injective (hprod.trans Complex.ofReal_one.symm)
  rw [Real.exp_eq_one_iff] at h0
  rw [← hreal]
  exact_mod_cast (by linarith : (sqrtFiveLogW (iSqrtFive : ℂ)).re = 0)

/-- `U(−1/(5w)) = −U(w)`. -/
theorem sqrtFiveLogW_S {w : ℂ} (hw : 0 < w.im) : sqrtFiveLogW (-1 / (5 * w)) = -sqrtFiveLogW w := by
  set g : ℂ → ℂ := fun z => sqrtFiveLogW (-1 / (5 * z)) + sqrtFiveLogW z with hg
  have hmap : Set.MapsTo (fun z : ℂ => -1 / (5 * z)) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
    fun z hz => im_neg_one_div_pos (show 0 < (5 * z).im by have hz' : 0 < z.im := hz; simpa using hz')
  have hcont : ContinuousOn g {z : ℂ | 0 < z.im} := by
    have hc := differentiableOn_sqrtFiveLogW.continuousOn
    have hinv : ContinuousOn (fun z : ℂ => -1 / (5 * z)) {z : ℂ | 0 < z.im} := by
      refine continuousOn_const.div (by fun_prop) fun z hz => ?_
      have hz' : 0 < z.im := hz
      intro h0
      have : (5 * z).im = 0 := by rw [h0, zero_im]
      simp at this
      linarith
    exact (hc.comp hinv hmap).add hc
  have h1 : ∀ z : ℂ, 0 < z.im → cexp (g z) = 1 := by
    intro z hz
    rw [hg, Complex.exp_add]
    exact exp_sqrtFiveLogW_S_mul (UpperHalfPlane.mk z hz)
  -- `g` vanishes at `i/√5`; transport the base point to `i`
  set g' : ℂ → ℂ := fun z => g (z / (Real.sqrt 5 : ℂ)) with hg'
  have hdiv : Set.MapsTo (fun z : ℂ => z / (Real.sqrt 5 : ℂ)) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
    fun z hz => by
      show 0 < (z / (Real.sqrt 5 : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos hz (Real.sqrt_pos.mpr (by norm_num))
  have hcont' : ContinuousOn g' {z : ℂ | 0 < z.im} := hcont.comp (by fun_prop) hdiv
  have h1' : ∀ z : ℂ, 0 < z.im → cexp (g' z) = 1 := fun z hz => h1 _ (hdiv hz)
  have hI : g' I = 0 := by
    show sqrtFiveLogW (-1 / (5 * (I / (Real.sqrt 5 : ℂ)))) + sqrtFiveLogW (I / (Real.sqrt 5 : ℂ)) = 0
    have e : (I / (Real.sqrt 5 : ℂ)) = (iSqrtFive : ℂ) := rfl
    rw [e, neg_one_div_five_iSqrtFive, sqrtFiveLogW_iSqrtFive, add_zero]
  have hz : 0 < (w * (Real.sqrt 5 : ℂ)).im := by
    rw [Complex.im_mul_ofReal]; exact mul_pos hw (Real.sqrt_pos.mpr (by norm_num))
  have h := eq_zero_of_exp_eq_one hcont' h1' hI hz
  simp only [hg', hg, mul_div_assoc, div_self sqrt_five_ne_zero, mul_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ## Growth and a point where `U` does not vanish -/

/-- `‖U(w) − (20 log φ − 6 log 5)‖ ≤ 208 M` when every series in `U(w)` is bounded by `M`. -/
theorem norm_sqrtFiveLogW_sub_le {w : ℂ} {M : ℝ}
    (h : ∀ (a : ℝ) (k r : ℕ), 1 ≤ k → 1 ≤ r → ‖twLog a k r w‖ ≤ M) (h1 : ‖logSum w‖ ≤ M)
    (h5 : ‖logSum (5 * w)‖ ≤ M) : ‖sqrtFiveLogW w - sqrtFiveConst‖ ≤ 208 * M := by
  have e : sqrtFiveLogW w - sqrtFiveConst =
      20 * (sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w + sfA (2 / 5) w) + 24 * (logSum w - logSum (5 * w)) := by
    unfold sqrtFiveLogW; ring
  rw [e]
  have b14 : ‖sfB 1 4 w‖ ≤ 2 * M := (norm_add_le _ _).trans
    (by linarith [h 0 5 1 (by norm_num) le_rfl, h 0 5 4 (by norm_num) (by norm_num)])
  have b23 : ‖sfB 2 3 w‖ ≤ 2 * M := (norm_add_le _ _).trans
    (by linarith [h 0 5 2 (by norm_num) (by norm_num), h 0 5 3 (by norm_num) (by norm_num)])
  have a1 : ‖sfA (1 / 5) w‖ ≤ 2 * M := (norm_add_le _ _).trans
    (by linarith [h (1 / 5) 1 1 le_rfl le_rfl, h (-(1 / 5)) 1 1 le_rfl le_rfl])
  have a2 : ‖sfA (2 / 5) w‖ ≤ 2 * M := (norm_add_le _ _).trans
    (by linarith [h (2 / 5) 1 1 le_rfl le_rfl, h (-(2 / 5)) 1 1 le_rfl le_rfl])
  have hX : ‖sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w + sfA (2 / 5) w‖ ≤ 8 * M := by
    have := norm_add_le (sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w) (sfA (2 / 5) w)
    have := norm_sub_le (sfB 1 4 w - sfB 2 3 w) (sfA (1 / 5) w)
    have := norm_sub_le (sfB 1 4 w) (sfB 2 3 w)
    linarith
  have hZ : ‖logSum w - logSum (5 * w)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
  have n20 : ‖(20 : ℂ) * (sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w + sfA (2 / 5) w)‖ =
      20 * ‖sfB 1 4 w - sfB 2 3 w - sfA (1 / 5) w + sfA (2 / 5) w‖ := by
    rw [norm_mul]; norm_num
  have n24 : ‖(24 : ℂ) * (logSum w - logSum (5 * w))‖ = 24 * ‖logSum w - logSum (5 * w)‖ := by
    rw [norm_mul]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [n20, n24]
  linarith

theorem sqrt_five_lt_two_pi : Real.sqrt 5 ≤ 2 * Real.pi := by
  have h1 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [Real.pi_gt_three]

/-- `‖U(τ/√5)‖ ≤ C (1 + (Im τ)^{-2})`. -/
theorem norm_sqrtFiveLogW_le :
    ∃ C : ℝ, ∀ τ : ℍ, ‖sqrtFiveLogW ((τ : ℂ) / (Real.sqrt 5 : ℂ))‖ ≤ C * (1 + (τ.im⁻¹) ^ 2) := by
  refine ⟨|sqrtFiveConst| + 416, fun τ => ?_⟩
  set w : ℂ := (τ : ℂ) / (Real.sqrt 5 : ℂ) with hw
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hy := τ.im_pos
  have hwim : w.im = τ.im / Real.sqrt 5 := by rw [hw, Complex.div_ofReal_im, UpperHalfPlane.coe_im]
  have hw0 : 0 < w.im := by rw [hwim]; exact div_pos hy hs5
  have hyz : τ.im ≤ 2 * Real.pi * w.im := by
    rw [hwim, ← mul_div_assoc, le_div_iff₀ hs5]
    nlinarith [sqrt_five_lt_two_pi]
  have hyz5 : τ.im ≤ 2 * Real.pi * (5 * w).im := by
    have : (5 * w).im = 5 * w.im := by simp
    rw [this]; nlinarith [Real.pi_gt_three]
  set B := 2 * (1 + (τ.im⁻¹) ^ 2) with hB
  have hT : ∀ (a : ℝ) (k r : ℕ), 1 ≤ k → 1 ≤ r → ‖twLog a k r w‖ ≤ B := fun a k r hk hr =>
    le_two_of_le_qAbs hy hyz (norm_twLog_le hk hr a hw0)
  have h1 : ‖logSum w‖ ≤ B := norm_logSum_le_of hy hyz
  have h5 : ‖logSum (5 * w)‖ ≤ B := norm_logSum_le_of hy hyz5
  have hsub := norm_sqrtFiveLogW_sub_le hT h1 h5
  have hc : ‖(sqrtFiveConst : ℂ)‖ = |sqrtFiveConst| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖sqrtFiveLogW w‖ ≤ ‖sqrtFiveLogW w - sqrtFiveConst‖ + ‖(sqrtFiveConst : ℂ)‖ := by
    simpa using norm_add_le (sqrtFiveLogW w - sqrtFiveConst) (sqrtFiveConst : ℂ)
  have ht0 : 0 ≤ (τ.im⁻¹) ^ 2 := sq_nonneg _
  have hca : 0 ≤ |sqrtFiveConst| := abs_nonneg _
  nlinarith

/-- `20 log φ − 6 log 5 ≠ 0`: `φ²⁰ = 6765 φ + 4181 ≠ 5⁶`. -/
theorem sqrtFiveConst_ne_zero' : sqrtFiveConst ≠ 0 := by
  have key : ∀ x : ℝ, x ^ 2 = x + 1 → x ^ 20 ≠ 5 ^ 6 := by
    intro x hsq h
    have h4 : x ^ 4 = 3 * x + 2 := by linear_combination (x ^ 2 + x + 2) * hsq
    have h5 : x ^ 5 = 5 * x + 3 := by linear_combination x * h4 + 3 * hsq
    have h10 : x ^ 10 = 55 * x + 34 := by linear_combination (x ^ 5 + 5 * x + 3) * h5 + 25 * hsq
    have h20 : x ^ 20 = 6765 * x + 4181 := by
      linear_combination (x ^ 10 + 55 * x + 34) * h10 + 3025 * hsq
    have hx : x = 11444 / 6765 := by linarith
    rw [hx] at hsq
    norm_num at hsq
  intro h
  unfold sqrtFiveConst at h
  have hlog : Real.log (Real.goldenRatio ^ 20) = Real.log (5 ^ 6) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have hpow := Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos Real.goldenRatio_pos 20))
    (Set.mem_Ioi.mpr (by norm_num)) hlog
  exact key _ Real.goldenRatio_sq hpow

/-- `U` does not vanish at `Y i` for `Y = 1 + 208/|20 log φ − 6 log 5|`. -/
theorem exists_sqrtFiveLogW_ne_zero : ∃ Y : ℝ, 0 < Y ∧ sqrtFiveLogW ((Y : ℂ) * I) ≠ 0 := by
  have hc0 : 0 < |sqrtFiveConst| := abs_pos.mpr sqrtFiveConst_ne_zero'
  set Y := 1 + 208 / |sqrtFiveConst| with hY
  have hY1 : 1 ≤ Y := by rw [hY]; linarith [div_pos (by norm_num : (0 : ℝ) < 208) hc0]
  have hY0 : 0 < Y := by linarith
  refine ⟨Y, hY0, fun h0 => ?_⟩
  have him : ((Y : ℂ) * I).im = Y := by simp
  have him5 : (5 * ((Y : ℂ) * I)).im = 5 * Y := by simp
  have hT : ∀ (a : ℝ) (k r : ℕ), 1 ≤ k → 1 ≤ r → ‖twLog a k r ((Y : ℂ) * I)‖ ≤ Y⁻¹ := by
    intro a k r hk hr
    have := le_inv_im_of_le_qAbs (z := (Y : ℂ) * I) (by rw [him]; exact hY1)
      (norm_twLog_le hk hr a (by rw [him]; exact hY0))
    rwa [him] at this
  have h1 : ‖logSum ((Y : ℂ) * I)‖ ≤ Y⁻¹ := by
    have := norm_logSum_le_inv_im (z := (Y : ℂ) * I) (by rw [him]; exact hY1)
    rwa [him] at this
  have h5 : ‖logSum (5 * ((Y : ℂ) * I))‖ ≤ Y⁻¹ := by
    have := norm_logSum_le_inv_im (z := 5 * ((Y : ℂ) * I)) (by rw [him5]; linarith)
    rw [him5] at this
    exact this.trans (inv_anti₀ hY0 (by linarith))
  have hsub := norm_sqrtFiveLogW_sub_le hT h1 h5
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hsub
  have hlt : 208 * Y⁻¹ < |sqrtFiveConst| := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hY0, hY, mul_add, mul_one, mul_div_cancel₀ _ hc0.ne']
    linarith
  linarith

/-! ## The form -/

/-- `U`, the logarithm at width `√5` (see the module docstring for the formula). -/
noncomputable def sqrtFiveLog (τ : ℍ) : ℂ :=
  ((20 * Real.log Real.goldenRatio - 6 * Real.log 5 : ℝ) : ℂ) +
    20 * (sfB 1 4 ((τ : ℂ) / (Real.sqrt 5 : ℂ)) - sfB 2 3 ((τ : ℂ) / (Real.sqrt 5 : ℂ)) -
      sfA (1 / 5) ((τ : ℂ) / (Real.sqrt 5 : ℂ)) + sfA (2 / 5) ((τ : ℂ) / (Real.sqrt 5 : ℂ))) +
    24 * (logSum ((τ : ℂ) / (Real.sqrt 5 : ℂ)) - logSum (5 * ((τ : ℂ) / (Real.sqrt 5 : ℂ))))

/-- The function `U²`. -/
noncomputable def sqrtFiveForm : ℍ → ℂ := fun τ => sqrtFiveLog τ ^ 2

theorem sqrtFiveLog_vadd (τ : ℍ) : sqrtFiveLog ((Real.sqrt 5) +ᵥ τ) = sqrtFiveLog τ := by
  show sqrtFiveLogW ((((Real.sqrt 5) +ᵥ τ : ℍ) : ℂ) / (Real.sqrt 5 : ℂ)) =
    sqrtFiveLogW ((τ : ℂ) / (Real.sqrt 5 : ℂ))
  rw [UpperHalfPlane.coe_vadd, add_div, div_self sqrt_five_ne_zero, add_comm, sqrtFiveLogW_add_one]

theorem sqrtFiveLog_S (τ : ℍ) : sqrtFiveLog (ModularGroup.S • τ) = -sqrtFiveLog τ := by
  show sqrtFiveLogW (((ModularGroup.S • τ : ℍ) : ℂ) / (Real.sqrt 5 : ℂ)) =
    -sqrtFiveLogW ((τ : ℂ) / (Real.sqrt 5 : ℂ))
  have hw : 0 < ((τ : ℂ) / (Real.sqrt 5 : ℂ)).im := by
    rw [Complex.div_ofReal_im]; exact div_pos τ.im_pos (Real.sqrt_pos.mpr (by norm_num))
  have e : ((ModularGroup.S • τ : ℍ) : ℂ) / (Real.sqrt 5 : ℂ) = -1 / (5 * ((τ : ℂ) / (Real.sqrt 5 : ℂ))) := by
    rw [coe_S_smul]
    have h := sqrt_five_ne_zero
    have h2 := sqrt_five_sq
    have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
    field_simp
    linear_combination h2
  rw [e, sqrtFiveLogW_S hw]

theorem sqrtFiveLog_I : sqrtFiveLog UpperHalfPlane.I = 0 := by
  show sqrtFiveLogW (((UpperHalfPlane.I : ℍ) : ℂ) / (Real.sqrt 5 : ℂ)) = 0
  rw [UpperHalfPlane.coe_I]
  exact sqrtFiveLogW_iSqrtFive

/-- `20 log φ − 6 log 5 ≠ 0`. -/
theorem sqrtFiveConst_ne_zero : 20 * Real.log Real.goldenRatio - 6 * Real.log 5 ≠ 0 :=
  sqrtFiveConst_ne_zero'

theorem sqrtFiveForm_mem : IsHeckeForm (Real.sqrt 5) 0 1 sqrtFiveForm := by
  refine ⟨?_, fun τ => ?_, fun τ => ?_, ?_⟩
  · have hdiv : Set.MapsTo (fun z : ℂ => z / (Real.sqrt 5 : ℂ)) {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} :=
      fun z hz => by
        show 0 < (z / (Real.sqrt 5 : ℂ)).im
        rw [Complex.div_ofReal_im]
        exact div_pos hz (Real.sqrt_pos.mpr (by norm_num))
    have hd : DifferentiableOn ℂ (fun z : ℂ => sqrtFiveLogW (z / (Real.sqrt 5 : ℂ)) ^ 2) {z : ℂ | 0 < z.im} :=
      (differentiableOn_sqrtFiveLogW.comp (by fun_prop) hdiv).pow 2
    refine hd.congr fun z hz => ?_
    show sqrtFiveLog (UpperHalfPlane.ofComplex z) ^ 2 = sqrtFiveLogW (z / (Real.sqrt 5 : ℂ)) ^ 2
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    rfl
  · simp only [sqrtFiveForm, sqrtFiveLog_vadd]
  · simp only [sqrtFiveForm, sqrtFiveLog_S, Complex.ofReal_zero, Complex.cpow_zero, one_mul, neg_sq]
  · obtain ⟨C, hC⟩ := norm_sqrtFiveLogW_le
    refine ⟨2 * C ^ 2, 4, fun τ => ?_⟩
    have h : ‖sqrtFiveLog τ‖ ≤ C * (1 + (τ.im⁻¹) ^ 2) := hC τ
    set t := (τ.im⁻¹) ^ 2 with ht
    have ht0 : 0 ≤ t := sq_nonneg _
    have h4 : (τ.im⁻¹) ^ 4 = t ^ 2 := by rw [ht, ← pow_mul]
    have hn := norm_nonneg (sqrtFiveLog τ)
    have hsq : ‖sqrtFiveLog τ‖ ^ 2 ≤ (C * (1 + t)) ^ 2 := pow_le_pow_left₀ hn h 2
    rw [sqrtFiveForm, norm_pow, h4]
    nlinarith [sq_nonneg (1 - t), sq_nonneg C, mul_nonneg (sq_nonneg C) (sq_nonneg (1 - t))]

theorem isWeightZeroForm_sqrtFive : IsWeightZeroForm (Real.sqrt 5) sqrtFiveForm := by
  refine ⟨sqrtFiveForm_mem, fun ⟨c, hc⟩ => ?_⟩
  have h1 := hc UpperHalfPlane.I
  rw [sqrtFiveForm, sqrtFiveLog_I] at h1
  obtain ⟨Y, hY0, hY⟩ := exists_sqrtFiveLogW_ne_zero
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < (((Real.sqrt 5 * Y : ℝ) : ℂ) * I).im := by simpa using mul_pos hs5 hY0
  set τ₀ : ℍ := UpperHalfPlane.mk (((Real.sqrt 5 * Y : ℝ) : ℂ) * I) hpos
  have hval : sqrtFiveLog τ₀ = sqrtFiveLogW ((Y : ℂ) * I) := by
    show sqrtFiveLogW ((((Real.sqrt 5 * Y : ℝ) : ℂ) * I) / (Real.sqrt 5 : ℂ)) = _
    congr 1
    have h := sqrt_five_ne_zero
    push_cast
    field_simp
  have h2 := hc τ₀
  rw [sqrtFiveForm, ← h1, hval] at h2
  exact hY (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [h2]; ring))

/-- **At width `√5` there is a non-constant invariant function.** -/
theorem hasWeightZeroForm_sqrtFive : HasWeightZeroForm (Real.sqrt 5) :=
  ⟨sqrtFiveForm, isWeightZeroForm_sqrtFive⟩

/-- At width `√5` the space of weight zero and sign one is not finite-dimensional. -/
theorem not_finite_heckeSpace_zero_sqrtFive : ¬ Module.Finite ℂ (heckeSpace (Real.sqrt 5) 0 1) :=
  not_finite_of_weightZero hasWeightZeroForm_sqrtFive
    ((Submodule.ne_bot_iff _).mpr ⟨1, mem_heckeSpace.mpr (isHeckeForm_one _), one_ne_zero⟩)

end RH.HeckeDimension
