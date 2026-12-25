import Vendor.Whole.Dec24.GravityLaw.Greybody.Whiting.Contour

/-!
# The far end of the contour

For the Kerr hole with `0 ≤ a < M`, real `ω > 0`, `m`, `lam`, and a continuation `R`, `P` (`Continued`) of a pair `u`, `u′` on the line
that is purely outgoing at infinity (`Asymp atTop ω 0 B u u′`): `‖R(r₊ + it)‖ + ‖P(r₊ + it)‖ ≤ C t^N e^{−ωt}` for `t ≥ 1`
(`contour_decay`). The case `a = 0` is included.

Method. Let `x(r)` be the tortoise coordinate with principal logarithms (`xC`), `s = √(r² + a²)` (`sC`), `υ = s R` (`uF`),
`υ₁ = P/s + (r Δ/(r² + a²)) R/s` (`vF`): on the real ray they are `r*`, `√(r² + a²)`, `u(r*)`, `u′(r*)`. The amplitudes
`b = e^{−iωx}(υ₁ + iωυ)`, `c = e^{iωx}(υ₁ − iωυ)` satisfy `b′ = −W (b − c/q)`, `c′ = −W (q b − c)`, `q = e^{2iωx}`, where `W` is rational
in `r` and `|W| ≤ L/|r|²` on `Re r ≥ r₊`, `|r − r₊| ≥ 1`. On the real ray `b → 2iωB`, `c → 0`. Gronwall along vertical segments
(`norm_sub_le_of_segment`) gives the same limits at every fixed height `t`, because the coefficient there is `O(1/τ²)`. At height `t` the
pair `(b, e^{2ωt} c)` satisfies a system whose coefficient is at most `L′/(r₊ + τ)²` with `L′` independent of `t`, because
`Im x − Im r` is bounded; so `(‖b‖² + ‖e^{2ωt} c‖²) e^{−4L′/(r₊ + τ)}` is nondecreasing in `τ`, and its limit at `τ = ∞` bounds the
amplitudes on the contour. Then `R` and `P` are recovered from `b` and `c`.

On the proof path: `ModeStability.lean` combines `contour_decay` with `horizon_limits` (`Whiting/HorizonEnd.lean`) into a `ContourMode`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex RH.GravityLaw.Bogoliubov RH.GravityLaw.Greybody
open RH.GravityLaw.Horizon (Del Del_eq rm_lt_rp rp_pos')
open RH.KerrComplexTime (rp rm kp km rp_add_rm rp_mul_rm rp_sq_add)

namespace InfinityEnd

variable {M a : ℝ}

/-! ## The tortoise coordinate and the square root at complex `r` -/

/-- `c₊ = 1/(2κ₊)`. -/
def cp (M a : ℝ) : ℝ := 1 / (2 * kp M a)

/-- `c₋ = 1/(2κ₋)` (zero for `a = 0`). -/
def cm (M a : ℝ) : ℝ := 1 / (2 * km M a)

theorem cp_eq (M a : ℝ) : cp M a = (rp M a ^ 2 + a ^ 2) / (rp M a - rm M a) := by
  unfold cp kp; rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, one_div_div]

theorem cm_eq (M a : ℝ) : cm M a = (rm M a ^ 2 + a ^ 2) / (rp M a - rm M a) := by
  unfold cm km; rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, one_div_div]

/-- The tortoise coordinate with principal logarithms. -/
def xC (M a : ℝ) (r : ℂ) : ℂ := r + cp M a * Complex.log (r - rp M a) - cm M a * Complex.log (r - rm M a)

/-- `√(r² + a²)` with the principal logarithm. -/
def sC (a : ℝ) (r : ℂ) : ℂ := cexp (1 / 2 * Complex.log (r ^ 2 + a ^ 2))

theorem rho_mem {r : ℂ} (hr : 0 < r.re) : r ^ 2 + (a : ℂ) ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have e1 : (r ^ 2 + (a : ℂ) ^ 2).re = r.re ^ 2 - r.im ^ 2 + a ^ 2 := by simp [pow_two]
  have e2 : (r ^ 2 + (a : ℂ) ^ 2).im = 2 * r.re * r.im := by simp [pow_two]; ring
  rw [e1, e2] at hc
  have h2 : r.im = 0 := by
    have := hc.2
    simpa [hr.ne'] using this
  rw [h2] at hc
  nlinarith [hc.1, sq_nonneg a]

theorem sC_sq {r : ℂ} (hr : 0 < r.re) : r ^ 2 + (a : ℂ) ^ 2 = sC a r ^ 2 := by
  unfold sC
  rw [← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (1 / 2 * Complex.log (r ^ 2 + a ^ 2)) = Complex.log (r ^ 2 + a ^ 2) by push_cast; ring,
    Complex.exp_log (slitPlane_ne_zero (rho_mem hr))]

theorem sC_ne (a : ℝ) (r : ℂ) : sC a r ≠ 0 := Complex.exp_ne_zero _

theorem sC_hasDerivAt {r : ℂ} (hr : 0 < r.re) : HasDerivAt (sC a) (r / sC a r) r := by
  have h1 : HasDerivAt (fun r : ℂ => r ^ 2 + (a : ℂ) ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const ((a : ℂ) ^ 2)
  refine ((h1.clog (rho_mem hr)).const_mul (1 / 2 : ℂ)).cexp.congr_deriv ?_
  change sC a r * _ = _
  rw [sC_sq hr]
  have := sC_ne a r
  field_simp

theorem sC_ofReal {r : ℝ} (hr : 0 < r) : sC a r = ((√(r ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have h1 : √(r ^ 2 + a ^ 2) = Real.exp (1 / 2 * Real.log (r ^ 2 + a ^ 2)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq h0.le (Real.exp_pos _).le, ← Real.exp_add]
    rw [show 1 / 2 * Real.log (r ^ 2 + a ^ 2) + 1 / 2 * Real.log (r ^ 2 + a ^ 2) = Real.log (r ^ 2 + a ^ 2) by ring,
      Real.exp_log h0]
  rw [h1, sC]
  push_cast
  rw [Complex.ofReal_log h0.le]
  push_cast
  rfl

theorem xC_ofReal (ha : 0 ≤ a) (h : a < M) {r : ℝ} (hr : rp M a < r) : xC M a r = (tort M a r : ℂ) := by
  have h1 := rm_lt_rp ha h
  unfold xC tort cp cm
  rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_log (by linarith),
    Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_sub]

theorem xC_hasDerivAt (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (xC M a) ((r ^ 2 + (a : ℂ) ^ 2) / DelC M a r) r := by
  have p := sub_rp_mem_of_Hdom hr
  have q := sub_rm_mem_of_Hdom ha h hr
  have p0 := slitPlane_ne_zero p
  have q0 := slitPlane_ne_zero q
  have i := hasDerivAt_id' r
  refine ((i.fun_add (((i.sub_const (rp M a : ℂ)).clog p).const_mul (cp M a : ℂ))).fun_sub
    (((i.sub_const (rm M a : ℂ)).clog q).const_mul (cm M a : ℂ))).congr_deriv ?_
  have hg : (rp M a : ℂ) - rm M a ≠ 0 := by
    have := (sub_pos.2 (rm_lt_rp ha h)).ne'
    exact_mod_cast this
  have hA : (a : ℂ) ^ 2 = rp M a * rm M a := by exact_mod_cast (rp_mul_rm h.le ha).symm
  rw [cp_eq, cm_eq]
  unfold DelC
  push_cast
  rw [hA]
  field_simp
  ring

/-! ## The amplitudes and their system -/

/-- `υ = s R`. -/
def uF (a : ℝ) (R : ℂ → ℂ) (r : ℂ) : ℂ := sC a r * R r

/-- `υ₁ = P/s + (r Δ/(r² + a²)) R/s`. -/
def vF (M a : ℝ) (R P : ℂ → ℂ) (r : ℂ) : ℂ := (P r + r * DelC M a r / (r ^ 2 + a ^ 2) * R r) / sC a r

/-- `x′ (Q − ω²)`, a rational function of `r` that is `O(|r|⁻²)`. -/
def wF (M a om m lam : ℝ) (r : ℂ) : ℂ :=
  (-(2 * (a * m * om)) + (a * m) ^ 2 / (r ^ 2 + a ^ 2)) / DelC M a r -
    (lam + (DelC M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * DelC M a r / (r ^ 2 + a ^ 2) ^ 2) / (r ^ 2 + a ^ 2)

theorem DelC_hasDerivAt (M a : ℝ) (r : ℂ) : HasDerivAt (DelC M a) (2 * (r - M)) r := by
  have i := hasDerivAt_id' r
  refine ((i.sub_const (rp M a : ℂ)).fun_mul (i.sub_const (rm M a : ℂ))).congr_deriv ?_
  have : (2 * M : ℂ) = rp M a + rm M a := by exact_mod_cast (rp_add_rm (M := M) (a := a)).symm
  linear_combination this

variable {om m lam : ℝ} {u u' : ℝ → ℂ} {R P : ℂ → ℂ}

theorem uF_hasDerivAt (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (uF a R) ((r ^ 2 + (a : ℂ) ^ 2) / DelC M a r * vF M a R P r) r := by
  refine ((sC_hasDerivAt (a := a) hr.1).fun_mul (hc.hR r hr)).congr_deriv ?_
  have hD := DelC_ne_zero_of_Hdom ha h hr
  have hs := sC_ne a r
  unfold vF
  rw [sC_sq hr.1]
  field_simp
  ring

theorem vF_hasDerivAt (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : r ∈ Hdom M a) :
    HasDerivAt (vF M a R P) (-(((r ^ 2 + (a : ℂ) ^ 2) / DelC M a r * om ^ 2 + wF M a om m lam r) * uF a R r)) r := by
  have hD := DelC_ne_zero_of_Hdom ha h hr
  have hs := sC_ne a r
  have hρ : r ^ 2 + (a : ℂ) ^ 2 ≠ 0 := slitPlane_ne_zero (rho_mem hr.1)
  have h1 : HasDerivAt (fun r : ℂ => r ^ 2 + (a : ℂ) ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const ((a : ℂ) ^ 2)
  refine (((hc.hP r hr).fun_add ((((hasDerivAt_id' r).fun_mul (DelC_hasDerivAt M a r)).fun_div h1 hρ).fun_mul
    (hc.hR r hr))).fun_div (sC_hasDerivAt (a := a) hr.1) hs).congr_deriv ?_
  unfold wF uF Kc
  rw [sC_sq hr.1]
  generalize DelC M a r = D at *
  generalize sC a r = s at *
  field_simp
  ring

/-- `q = e^{2iωx}`. -/
def qF (M a om : ℝ) (r : ℂ) : ℂ := cexp (I * om * xC M a r) ^ 2

/-- `b = e^{−iωx}(υ₁ + iωυ)`. -/
def bF (M a om : ℝ) (R P : ℂ → ℂ) (r : ℂ) : ℂ := (cexp (I * om * xC M a r))⁻¹ * (vF M a R P r + I * om * uF a R r)

/-- `c = e^{iωx}(υ₁ − iωυ)`. -/
def cF (M a om : ℝ) (R P : ℂ → ℂ) (r : ℂ) : ℂ := cexp (I * om * xC M a r) * (vF M a R P r - I * om * uF a R r)

/-- The coefficient `W = x′(Q − ω²)/(2iω)`. -/
def WF (M a om m lam : ℝ) (r : ℂ) : ℂ := wF M a om m lam r / (2 * I * om)

theorem bF_hasDerivAt (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {r : ℂ}
    (hr : r ∈ Hdom M a) :
    HasDerivAt (bF M a om R P) (-WF M a om m lam r * (bF M a om R P r - (qF M a om r)⁻¹ * cF M a om R P r)) r := by
  have ho : (om : ℂ) ≠ 0 := by exact_mod_cast hom.ne'
  have he := Complex.exp_ne_zero (I * om * xC M a r)
  refine ((((xC_hasDerivAt ha h hr).const_mul (I * om : ℂ)).cexp.fun_inv he).fun_mul
    ((vF_hasDerivAt hc ha h hr).fun_add ((uF_hasDerivAt hc ha h hr).const_mul (I * om : ℂ)))).congr_deriv ?_
  unfold bF cF qF WF
  generalize cexp (I * om * xC M a r) = e at *
  generalize (r ^ 2 + (a : ℂ) ^ 2) / DelC M a r = x'
  generalize vF M a R P r = v
  generalize uF a R r = y
  generalize wF M a om m lam r = w
  field_simp
  linear_combination (-(2 * I * om ^ 3 * x' * y)) * I_sq

theorem cF_hasDerivAt (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {r : ℂ}
    (hr : r ∈ Hdom M a) :
    HasDerivAt (cF M a om R P) (-WF M a om m lam r * (qF M a om r * bF M a om R P r - cF M a om R P r)) r := by
  have ho : (om : ℂ) ≠ 0 := by exact_mod_cast hom.ne'
  have he := Complex.exp_ne_zero (I * om * xC M a r)
  refine ((((xC_hasDerivAt ha h hr).const_mul (I * om : ℂ)).cexp).fun_mul
    ((vF_hasDerivAt hc ha h hr).fun_sub ((uF_hasDerivAt hc ha h hr).const_mul (I * om : ℂ)))).congr_deriv ?_
  unfold bF cF qF WF
  generalize cexp (I * om * xC M a r) = e at *
  generalize (r ^ 2 + (a : ℂ) ^ 2) / DelC M a r = x'
  generalize vF M a R P r = v
  generalize uF a R r = y
  generalize wF M a om m lam r = w
  field_simp
  linear_combination (-(2 * I * om ^ 3 * x' * y)) * I_sq

/-! ## Estimates -/

theorem M_lt_rp (ha : 0 ≤ a) (h : a < M) : M < rp M a := by
  have h1 := rm_lt_rp ha h
  have h2 := rp_add_rm (M := M) (a := a)
  linarith

theorem rm_nonneg (ha : 0 ≤ a) (h : a < M) : 0 ≤ rm M a := by
  have h1 := rp_mul_rm h.le ha
  have h2 := rp_pos' ha h
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg a, mul_neg_of_pos_of_neg h2 hc]

theorem norm_ge_re {r : ℂ} {p : ℝ} (hr : p ≤ r.re) : p ≤ ‖r‖ := hr.trans (Complex.re_le_norm r)

theorem norm_rho_ge (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : rp M a ≤ r.re) : ‖r‖ ^ 2 ≤ 4 * ‖r ^ 2 + (a : ℂ) ^ 2‖ := by
  have hap : a ≤ rp M a := (h.trans (M_lt_rp ha h)).le
  have key : ∀ z : ℂ, ‖z‖ = a → z.re = 0 → ‖r‖ ≤ 2 * ‖r - z‖ := fun z hz hz0 => by
    have h1 : a ≤ ‖r - z‖ := norm_ge_re (by rw [Complex.sub_re, hz0]; linarith)
    have h2 : ‖r‖ ≤ ‖r - z‖ + ‖z‖ := by simpa using norm_add_le (r - z) z
    linarith
  have k1 := key (I * a) (by simp [abs_of_nonneg ha]) (by simp)
  have k2 := key (-(I * a)) (by simp [abs_of_nonneg ha]) (by simp)
  have e : r ^ 2 + (a : ℂ) ^ 2 = (r - I * a) * (r - -(I * a)) := by linear_combination (a : ℂ) ^ 2 * I_sq
  rw [e, norm_mul]
  nlinarith [mul_le_mul k1 k2 (norm_nonneg _) (by positivity)]

theorem norm_DelC_le (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : rp M a ≤ r.re) : ‖DelC M a r‖ ≤ 4 * ‖r‖ ^ 2 := by
  have h0 := norm_ge_re hr
  have hm := rm_nonneg ha h
  have hl := rm_lt_rp ha h
  have k1 : ‖r - rp M a‖ ≤ 2 * ‖r‖ := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  have k2 : ‖r - rm M a‖ ≤ 2 * ‖r‖ := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  unfold DelC
  rw [norm_mul]
  nlinarith [mul_le_mul k1 k2 (norm_nonneg _) (by positivity)]

theorem norm_DelC_ge (ha : 0 ≤ a) (h : a < M) {r : ℂ} (hr : rp M a ≤ r.re) (h1 : 1 ≤ ‖r - rp M a‖) :
    ‖r‖ ^ 2 ≤ (1 + rp M a) ^ 2 * ‖DelC M a r‖ := by
  have hp := rp_pos' ha h
  have hl := rm_lt_rp ha h
  have k1 : ‖r‖ ≤ (1 + rp M a) * ‖r - rp M a‖ := by
    have h2 : ‖r‖ ≤ ‖r - rp M a‖ + ‖(rp M a : ℂ)‖ := by simpa using norm_add_le (r - rp M a) (rp M a : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h2
    nlinarith
  have k2 : ‖r - rp M a‖ ≤ ‖r - rm M a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  have k3 : ‖r‖ ≤ (1 + rp M a) * ‖r - rm M a‖ := k1.trans (by gcongr)
  unfold DelC
  rw [norm_mul]
  nlinarith [mul_le_mul k1 k3 (norm_nonneg _) (by positivity)]

/-- The constant of `norm_wF_le`. -/
def Lw (M a om m lam : ℝ) : ℝ :=
  (2 * |a * m * om| + (a * m) ^ 2 * (4 / rp M a ^ 2)) * (1 + rp M a) ^ 2 + (|lam| + 224) * 4

theorem Lw_nonneg (M a om m lam : ℝ) : 0 ≤ Lw M a om m lam := by unfold Lw; positivity

/-- **`x′(Q − ω²) = O(|r|⁻²)`** on `Re r ≥ r₊`, `|r − r₊| ≥ 1`. -/
theorem norm_wF_le (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {r : ℂ} (hr : rp M a ≤ r.re) (h1 : 1 ≤ ‖r - rp M a‖) :
    ‖wF M a om m lam r‖ ≤ Lw M a om m lam / r.re ^ 2 := by
  have hp := rp_pos' ha h
  have hn := norm_ge_re hr
  have hre : 0 < r.re := hp.trans_le hr
  have hn0 : 0 < ‖r‖ := hp.trans_le hn
  have b1 := norm_rho_ge ha h hr
  have b2 := norm_DelC_le ha h hr
  have b3 := norm_DelC_ge ha h hr h1
  have hM : ‖r - M‖ ≤ 2 * ‖r‖ := (norm_sub_le _ _).trans (by
    have := M_lt_rp ha h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  have hρ0 : 0 < ‖r ^ 2 + (a : ℂ) ^ 2‖ := by nlinarith [pow_pos hn0 2]
  have hD0 : 0 < ‖DelC M a r‖ := by
    by_contra hc
    have : ‖DelC M a r‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this] at b3
    nlinarith [pow_pos hn0 2]
  have iρ : ‖r ^ 2 + (a : ℂ) ^ 2‖⁻¹ ≤ 4 / ‖r‖ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hρ0 (by positivity)]; linarith
  have iD : ‖DelC M a r‖⁻¹ ≤ (1 + rp M a) ^ 2 / ‖r‖ ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hD0 (by positivity)]; linarith
  have t1 : ‖(-(2 * (a * m * om)) + (a * m) ^ 2 / (r ^ 2 + (a : ℂ) ^ 2) : ℂ)‖ ≤
      2 * |a * m * om| + (a * m) ^ 2 * (4 / rp M a ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [norm_neg, norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; simp
    · rw [div_eq_mul_inv, norm_mul, norm_inv, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact iρ.trans (by gcongr)
  have t2 : ‖(DelC M a r + 2 * r * (r - M)) / (r ^ 2 + (a : ℂ) ^ 2)‖ ≤ 32 := by
    rw [norm_div, div_le_iff₀ hρ0]
    have : ‖DelC M a r + 2 * r * (r - M)‖ ≤ 4 * ‖r‖ ^ 2 + 2 * ‖r‖ * (2 * ‖r‖) := by
      refine (norm_add_le _ _).trans (add_le_add b2 ?_)
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      gcongr
    nlinarith
  have t3 : ‖3 * r ^ 2 * DelC M a r / (r ^ 2 + (a : ℂ) ^ 2) ^ 2‖ ≤ 192 := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity), norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have k1 : 3 * ‖r‖ ^ 2 * ‖DelC M a r‖ ≤ 3 * ‖r‖ ^ 2 * (4 * ‖r‖ ^ 2) := by gcongr
    have k2 := pow_le_pow_left₀ (by positivity) b1 2
    nlinarith
  have t4 : ‖(lam + (DelC M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * DelC M a r / (r ^ 2 + a ^ 2) ^ 2 : ℂ)‖ ≤
      |lam| + 224 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have main : ‖wF M a om m lam r‖ ≤ Lw M a om m lam / ‖r‖ ^ 2 := by
    unfold wF
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, div_eq_mul_inv, div_eq_mul_inv _ ‖r ^ 2 + (a : ℂ) ^ 2‖]
    refine (add_le_add (mul_le_mul t1 iD (by positivity) (by positivity))
      (mul_le_mul t4 iρ (by positivity) (by positivity))).trans (le_of_eq ?_)
    unfold Lw; ring
  refine main.trans ?_
  have := Lw_nonneg M a om m lam
  have := Complex.re_le_norm r
  gcongr

theorem norm_WF_le (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) (m lam : ℝ) {r : ℂ} (hr : rp M a ≤ r.re) (h1 : 1 ≤ ‖r - rp M a‖) :
    ‖WF M a om m lam r‖ ≤ Lw M a om m lam / (2 * om) / r.re ^ 2 := by
  have h2 : ‖(2 * I * om : ℂ)‖ = 2 * om := by simp [abs_of_pos hom]
  unfold WF
  rw [norm_div, h2, div_right_comm]
  gcongr
  exact norm_wF_le ha h om m lam hr h1

/-- The bound of `|Im x − Im r|`. -/
def Tx (M a : ℝ) : ℝ := (|cp M a| + |cm M a|) * Real.pi

theorem im_xC (M a : ℝ) (r : ℂ) : |(xC M a r).im - r.im| ≤ Tx M a := by
  have e : (xC M a r).im - r.im = cp M a * (r - rp M a).arg - cm M a * (r - rm M a).arg := by
    unfold xC
    rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.log_im, Complex.log_im]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, Tx, add_mul]
  gcongr <;> exact Complex.abs_arg_le_pi _

theorem norm_e (M a om : ℝ) (r : ℂ) : ‖cexp (I * om * xC M a r)‖ = Real.exp (-(om * (xC M a r).im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_assoc]

theorem norm_e_le (hom : 0 < om) (r : ℂ) :
    ‖cexp (I * om * xC M a r)‖ ≤ Real.exp (om * Tx M a) * Real.exp (-(om * r.im)) := by
  rw [norm_e, ← Real.exp_add]
  have := (abs_le.1 (im_xC M a r)).1
  gcongr
  nlinarith

theorem norm_e_inv_le (hom : 0 < om) (r : ℂ) :
    ‖(cexp (I * om * xC M a r))⁻¹‖ ≤ Real.exp (om * Tx M a) * Real.exp (om * r.im) := by
  rw [norm_inv, norm_e, ← Real.exp_neg, ← Real.exp_add]
  have := (abs_le.1 (im_xC M a r)).2
  gcongr
  nlinarith

/-- The bound of `|q|^{±1}` up to the factor `e^{∓2ω Im r}`. -/
def kap (M a om : ℝ) : ℝ := Real.exp (om * Tx M a) ^ 2

theorem one_le_kap (hom : 0 < om) : 1 ≤ kap M a om := by
  have : 0 ≤ Tx M a := by unfold Tx; positivity
  exact one_le_pow₀ (Real.one_le_exp (by positivity))

theorem norm_q_le (hom : 0 < om) (r : ℂ) : ‖qF M a om r‖ ≤ kap M a om * Real.exp (-(om * r.im)) ^ 2 := by
  unfold qF kap; rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_e_le hom r) 2

theorem norm_q_inv_le (hom : 0 < om) (r : ℂ) : ‖(qF M a om r)⁻¹‖ ≤ kap M a om * Real.exp (om * r.im) ^ 2 := by
  unfold qF kap; rw [← inv_pow, norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_e_inv_le hom r) 2

/-! ## The limits at a fixed height -/

/-- The system of `(b, c)` as a linear map. -/
def AF (M a om m lam : ℝ) (r : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (-WF M a om m lam r) • ((ContinuousLinearMap.fst ℂ ℂ ℂ - (qF M a om r)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (qF M a om r • ContinuousLinearMap.fst ℂ ℂ ℂ - ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem AF_apply (r : ℂ) (Y : ℂ × ℂ) : AF M a om m lam r Y =
    (-WF M a om m lam r * (Y.1 - (qF M a om r)⁻¹ * Y.2), -WF M a om m lam r * (qF M a om r * Y.1 - Y.2)) := by
  simp [AF]

theorem norm_AF_le {r : ℂ} {K : ℝ} (h1 : ‖qF M a om r‖ ≤ K) (h2 : ‖(qF M a om r)⁻¹‖ ≤ K) :
    ‖AF M a om m lam r‖ ≤ ‖WF M a om m lam r‖ * (1 + K) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  have y1 := norm_fst_le Y
  have y2 := norm_snd_le Y
  rw [AF_apply, Prod.norm_def, mul_assoc]
  refine max_le ?_ ?_
  · rw [norm_mul, norm_neg]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul, one_mul]
    gcongr
  · rw [norm_mul, norm_neg]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul, one_mul, add_comm]
    gcongr

theorem pair_hasDerivAt (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) :
    ∀ r ∈ Hdom M a, HasDerivAt (fun r => (bF M a om R P r, cF M a om R P r))
      (AF M a om m lam r (bF M a om R P r, cF M a om R P r)) r := fun r hr => by
  rw [AF_apply]
  exact (bF_hasDerivAt hc ha h hom hr).prodMk (cF_hasDerivAt hc ha h hom hr)

/-- On the real ray the amplitudes tend to `2iωB` and `0`. -/
theorem real_limits (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) {B : ℂ}
    (hp : Asymp atTop om 0 B u u') :
    Tendsto (fun τ : ℝ => bF M a om R P τ) atTop (𝓝 (2 * I * om * B)) ∧
      Tendsto (fun τ : ℝ => cF M a om R P τ) atTop (𝓝 0) := by
  have hu := (hp.1.comp (tort_atTop ha h)).const_mul (I * om : ℂ)
  have hv := hp.2.comp (tort_atTop ha h)
  have hs := hv.add hu
  have hd := hv.sub hu
  simp only [mul_zero, add_zero, sub_zero, Function.comp_apply] at hs hd
  have hE : ∀ x : ℝ, cexp (I * om * x) = outProfile om x := fun x => rfl
  have hE' : ∀ x : ℝ, (outProfile om x)⁻¹ = outProfile (-om) x := fun x =>
    inv_eq_of_mul_eq_one_left (outProfile_mul om x)
  have hval : ∀ τ : ℝ, rp M a < τ → uF a R τ = u (tort M a τ) ∧ vF M a R P τ = u' (tort M a τ) := fun τ hτ => by
    have h0 : 0 < τ := (rp_pos' ha h).trans hτ
    have hr0 : 0 < τ ^ 2 + a ^ 2 := by positivity
    have hq : ((√(τ ^ 2 + a ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr0).ne'
    have hr1 : (τ : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr0.ne'
    unfold uF vF
    rw [hc.real_R τ hτ, hc.real_P τ hτ, sC_ofReal h0, DelC_ofReal ha h.le]
    unfold Rr Pr
    push_cast
    constructor
    · field_simp
    · field_simp
      ring
  constructor
  · have k := (isBoundedUnder_le_mul_tendsto_zero (f := fun τ : ℝ => outProfile (-om) (tort M a τ))
      (isBoundedUnder_of ⟨1, fun τ => by simp [norm_outProfile]⟩) hs).add_const (2 * I * om * B)
    rw [zero_add] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop (rp M a)] with τ hτ
    have hm := outProfile_mul om (tort M a τ)
    rw [bF, (hval τ hτ).1, (hval τ hτ).2, xC_ofReal ha h hτ, hE, hE']
    unfold wave wave'
    linear_combination (-(2 * I * om * B)) * hm
  · refine (isBoundedUnder_le_mul_tendsto_zero (f := fun τ : ℝ => outProfile om (tort M a τ))
      (isBoundedUnder_of ⟨1, fun τ => by simp [norm_outProfile]⟩) hd).congr' ?_
    filter_upwards [eventually_gt_atTop (rp M a)] with τ hτ
    rw [cF, (hval τ hτ).1, (hval τ hτ).2, xC_ofReal ha h hτ, hE]
    unfold wave wave'
    ring

/-- **The same limits at every fixed height `t ≥ 0`**: Gronwall along the vertical segment from `τ` to `τ + it`. -/
theorem height_limits (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {B : ℂ}
    (hp : Asymp atTop om 0 B u u') {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ : ℝ => bF M a om R P (τ + I * t)) atTop (𝓝 (2 * I * om * B)) ∧
      Tendsto (fun τ : ℝ => cF M a om R P (τ + I * t)) atTop (𝓝 0) := by
  obtain ⟨l1, l2⟩ := real_limits hc ha h hp
  have l := l1.prodMk_nhds l2
  set Y : ℂ → ℂ × ℂ := fun r => (bF M a om R P r, cF M a om R P r) with hY
  set K : ℝ := kap M a om * Real.exp (om * t) ^ 2 with hK
  set L : ℝ := Lw M a om m lam / (2 * om) with hL
  have hL0 : 0 ≤ L := div_nonneg (Lw_nonneg _ _ _ _ _) (by positivity)
  have hk0 : 0 ≤ kap M a om := zero_le_one.trans (one_le_kap hom)
  have hE : Tendsto (fun τ : ℝ => ‖Y τ‖ * (Real.exp (L / τ ^ 2 * (1 + K) * t) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => L / τ ^ 2 * (1 + K) * t) atTop (𝓝 0) := by
      have : Tendsto (fun τ : ℝ => L / τ ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      simpa using (this.mul_const (1 + K)).mul_const t
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
    rw [Real.exp_zero, sub_self] at h2
    have h3 := l.norm.mul h2
    rw [mul_zero] at h3
    exact h3
  have hdiff : Tendsto (fun τ : ℝ => Y (τ + I * t) - Y τ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [eventually_ge_atTop (rp M a + 1)] with τ hτ
    have hseg : ∀ z ∈ segment ℝ (τ : ℂ) (τ + I * t), z.re = τ ∧ 0 ≤ z.im ∧ z.im ≤ t := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      refine ⟨by simp, ?_, ?_⟩
      · simpa using mul_nonneg hθ.1 ht
      · simpa using mul_le_of_le_one_left ht hθ.2
    have hn : ‖(τ : ℂ) + I * t - τ‖ = t := by simp [abs_of_nonneg ht]
    have g := (norm_sub_le_of_segment (pair_hasDerivAt hc ha h hom) (z := (τ : ℂ)) (w := τ + I * t)
      (L := L / τ ^ 2 * (1 + K)) (fun z hz => ?_) (fun z hz => ?_)).1
    · rwa [hn] at g
    · obtain ⟨e1, e2, -⟩ := hseg z hz
      exact ⟨by rw [e1]; linarith [rp_pos' ha h], by rw [e1]; linarith⟩
    · obtain ⟨e1, e2, e3⟩ := hseg z hz
      have hone : 1 ≤ Real.exp (om * t) := Real.one_le_exp (by positivity)
      refine (norm_AF_le (K := K) ?_ ?_).trans ?_
      · refine (norm_q_le hom z).trans ?_
        rw [hK]
        gcongr
        nlinarith [mul_nonneg hom.le e2, mul_nonneg hom.le ht]
      · refine (norm_q_inv_le hom z).trans ?_
        rw [hK]
        gcongr
      · have hw := norm_WF_le ha h hom m lam (r := z) (by rw [e1]; linarith)
          (norm_ge_re (by rw [Complex.sub_re, e1, Complex.ofReal_re]; linarith))
        rw [e1] at hw
        have : 0 ≤ K := by positivity
        gcongr
  have hf := hdiff.add l
  rw [zero_add] at hf
  have hf' : Tendsto (fun τ : ℝ => Y (τ + I * t)) atTop (𝓝 (2 * I * om * B, 0)) :=
    hf.congr fun τ => by simp [hY]
  exact ⟨(continuous_fst.tendsto _).comp hf', (continuous_snd.tendsto _).comp hf'⟩

/-! ## Gronwall from infinity -/

/-- **Gronwall from `τ = ∞`** for a pair with `0 < p`, `0 ≤ L`, `‖b′‖, ‖c′‖ ≤ L (‖b‖ + ‖c‖)/(p + τ)²` on `[0, ∞)`, `b → β`, `c → 0`:
`‖b(0)‖² + ‖c(0)‖² ≤ ‖β‖² e^{4L/p}`. -/
theorem gronwall_from_infinity {b c b' c' : ℝ → ℂ} {p L : ℝ} {β : ℂ} (hp : 0 < p) (hL : 0 ≤ L)
    (hb : ∀ τ, 0 ≤ τ → HasDerivAt b (b' τ) τ) (hc : ∀ τ, 0 ≤ τ → HasDerivAt c (c' τ) τ)
    (hb' : ∀ τ, 0 ≤ τ → ‖b' τ‖ ≤ L / (p + τ) ^ 2 * (‖b τ‖ + ‖c τ‖))
    (hc' : ∀ τ, 0 ≤ τ → ‖c' τ‖ ≤ L / (p + τ) ^ 2 * (‖b τ‖ + ‖c τ‖))
    (lb : Tendsto b atTop (𝓝 β)) (lc : Tendsto c atTop (𝓝 0)) :
    ‖b 0‖ ^ 2 + ‖c 0‖ ^ 2 ≤ ‖β‖ ^ 2 * Real.exp (4 * L / p) := by
  set F : ℝ → ℝ := fun τ => (‖b τ‖ ^ 2 + ‖c τ‖ ^ 2) * Real.exp (-(4 * L / (p + τ))) with hF
  have hd : ∀ τ, 0 ≤ τ → HasDerivAt F
      ((2 * inner ℝ (b τ) (b' τ) + 2 * inner ℝ (c τ) (c' τ)) * Real.exp (-(4 * L / (p + τ))) +
        (‖b τ‖ ^ 2 + ‖c τ‖ ^ 2) * (Real.exp (-(4 * L / (p + τ))) * (4 * L / (p + τ) ^ 2))) τ := fun τ hτ => by
    have h0 : p + τ ≠ 0 := by positivity
    have h1 : HasDerivAt (fun τ : ℝ => -(4 * L / (p + τ))) (4 * L / (p + τ) ^ 2) τ := by
      refine (((hasDerivAt_id' τ).const_add p).fun_inv h0 |>.const_mul (4 * L)).fun_neg.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · ring
      · exact Eventually.of_forall fun s => by simp [div_eq_mul_inv]
    exact ((hb τ hτ).norm_sq.fun_add (hc τ hτ).norm_sq).fun_mul h1.exp
  have hmono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    have hτ0 : 0 ≤ τ := interior_subset hτ
    rw [(hd τ hτ0).deriv]
    have k1 := (abs_le.1 (abs_real_inner_le_norm (b τ) (b' τ))).1
    have k2 := (abs_le.1 (abs_real_inner_le_norm (c τ) (c' τ))).1
    have k3 := mul_le_mul_of_nonneg_left (hb' τ hτ0) (norm_nonneg (b τ))
    have k4 := mul_le_mul_of_nonneg_left (hc' τ hτ0) (norm_nonneg (c τ))
    have hE := Real.exp_pos (-(4 * L / (p + τ)))
    generalize Real.exp (-(4 * L / (p + τ))) = E at *
    have hw : 0 ≤ L / (p + τ) ^ 2 := by positivity
    rw [mul_div_assoc]
    generalize L / (p + τ) ^ 2 = w at *
    generalize ‖b τ‖ = x at *
    generalize ‖c τ‖ = y at *
    have k5 : 0 ≤ 2 * inner ℝ (b τ) (b' τ) + 2 * inner ℝ (c τ) (c' τ) + 4 * w * (x ^ 2 + y ^ 2) := by
      nlinarith [mul_nonneg hw (sq_nonneg (x - y))]
    linarith [mul_nonneg k5 hE.le]
  have hlim : Tendsto F atTop (𝓝 (‖β‖ ^ 2)) := by
    have h1 : Tendsto (fun τ : ℝ => -(4 * L / (p + τ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 4 * L)).div_atTop (tendsto_atTop_add_const_left _ p tendsto_id) |>.neg
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    simpa using ((lb.norm.pow 2).add (lc.norm.pow 2)).mul h2
  have h0 : F 0 ≤ ‖β‖ ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    exact hmono (mem_Ici.2 le_rfl) hτ hτ
  have h1 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (4 * L / p)).le
  rw [hF] at h1
  simp only [add_zero] at h1
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1

/-! ## The amplitudes on the contour -/

/-- **The amplitudes on the contour are bounded for `t ≥ 1`**: `‖b‖ ≤ C`, `‖c‖ ≤ C e^{−2ωt}`, `C` independent of `t`. -/
theorem amplitudes_bounded (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {B : ℂ}
    (hp : Asymp atTop om 0 B u u') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → ‖bF M a om R P (cpt M a t)‖ ≤ C ∧
      ‖cF M a om R P (cpt M a t)‖ ≤ C * Real.exp (-(om * t)) ^ 2 := by
  have hp0 := rp_pos' ha h
  set κ : ℝ := kap M a om with hκ
  have hκ1 : 1 ≤ κ := one_le_kap hom
  set L : ℝ := Lw M a om m lam / (2 * om) with hL
  have hL0 : 0 ≤ L := div_nonneg (Lw_nonneg _ _ _ _ _) (by positivity)
  refine ⟨√(‖2 * I * om * B‖ ^ 2 * Real.exp (4 * (L * κ) / rp M a)), Real.sqrt_nonneg _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  set g : ℝ := Real.exp (om * t) ^ 2 with hg
  have hg0 : 0 < g := by positivity
  have hgi : Real.exp (-(om * t)) ^ 2 = g⁻¹ := by rw [Real.exp_neg, inv_pow]
  have hmem : ∀ τ : ℝ, 0 ≤ τ → cpt M a t + τ ∈ Hdom M a := fun τ hτ => by
    refine ⟨?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, cpt_re, cpt_im, Complex.ofReal_re, Complex.ofReal_im] <;> linarith
  have hre : ∀ τ : ℝ, (cpt M a t + τ).re = rp M a + τ := fun τ => by simp [cpt_re]
  have him : ∀ τ : ℝ, (cpt M a t + τ).im = t := fun τ => by simp [cpt_im]
  have hW : ∀ τ : ℝ, 0 ≤ τ → ‖WF M a om m lam (cpt M a t + τ)‖ ≤ L / (rp M a + τ) ^ 2 := fun τ hτ => by
    rw [← hre τ]
    refine norm_WF_le ha h hom m lam (by rw [hre]; linarith) ?_
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, him, Complex.ofReal_im, sub_zero, abs_of_nonneg ht0]
    exact ht
  have hq : ∀ τ : ℝ, ‖(g : ℂ) * qF M a om (cpt M a t + τ)‖ ≤ κ := fun τ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg0]
    have := norm_q_le (M := M) (a := a) hom (cpt M a t + τ)
    rw [him, hgi] at this
    refine (mul_le_mul_of_nonneg_left this hg0.le).trans (le_of_eq ?_)
    rw [hκ]; field_simp
  have hqi : ∀ τ : ℝ, ‖(qF M a om (cpt M a t + τ))⁻¹ * (g : ℂ)⁻¹‖ ≤ κ := fun τ => by
    rw [norm_mul, norm_inv (g : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg0]
    have := norm_q_inv_le (M := M) (a := a) hom (cpt M a t + τ)
    rw [him, ← hg] at this
    exact (mul_le_mul_of_nonneg_right this (inv_nonneg.2 hg0.le)).trans (le_of_eq (mul_inv_cancel_right₀ hg0.ne' _))
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hY : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt (fun s : ℝ => cpt M a t + (s : ℂ)) 1 τ := fun τ _ => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_add (cpt M a t)
  have hcomp : ∀ (F : ℂ → ℂ) (D : ℂ) (τ : ℝ), 0 ≤ τ → HasDerivAt F D (cpt M a t + τ) →
      HasDerivAt (fun s : ℝ => F (cpt M a t + s)) D τ := fun F D τ hτ hF => by
    have := HasDerivAt.scomp (h := fun s : ℝ => cpt M a t + (s : ℂ)) τ hF (hY τ hτ)
    rw [one_smul] at this
    exact this
  obtain ⟨l1, l2⟩ := height_limits hc ha h hom hp ht0
  have hsh : Tendsto (fun τ : ℝ => rp M a + τ) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hcp : ∀ τ : ℝ, (((rp M a + τ : ℝ) : ℂ) + I * t) = cpt M a t + τ := fun τ => by unfold cpt; push_cast; ring
  have m1 := l1.comp hsh
  have m2 := (l2.comp hsh).const_mul (g : ℂ)
  simp only [Function.comp_def, hcp, mul_zero] at m1 m2
  have key := gronwall_from_infinity (L := L * κ) hp0 (by positivity)
    (b := fun τ : ℝ => bF M a om R P (cpt M a t + τ)) (c := fun τ : ℝ => (g : ℂ) * cF M a om R P (cpt M a t + τ))
    (fun τ hτ => hcomp _ _ τ hτ (bF_hasDerivAt hc ha h hom (hmem τ hτ)))
    (fun τ hτ => (hcomp _ _ τ hτ (cF_hasDerivAt hc ha h hom (hmem τ hτ))).const_mul (g : ℂ))
    (fun τ hτ => ?_) (fun τ hτ => ?_) m1 m2
  · simp only [Complex.ofReal_zero, add_zero] at key
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg0] at key
    constructor
    · exact Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_right (by positivity)) key)
    · have := Real.le_sqrt_of_sq_le (le_trans (le_add_of_nonneg_left (by positivity)) key)
      rw [hgi, ← div_eq_mul_inv, le_div_iff₀ hg0, mul_comm]
      exact this
  · have e : bF M a om R P (cpt M a t + τ) - (qF M a om (cpt M a t + τ))⁻¹ * cF M a om R P (cpt M a t + τ) =
        bF M a om R P (cpt M a t + τ) -
          ((qF M a om (cpt M a t + τ))⁻¹ * (g : ℂ)⁻¹) * ((g : ℂ) * cF M a om R P (cpt M a t + τ)) := by
      field_simp
    rw [e, norm_mul, norm_neg, mul_div_right_comm, mul_assoc (L / (rp M a + τ) ^ 2) κ]
    refine mul_le_mul (hW τ hτ) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    rw [mul_add, norm_mul (_ * _)]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) hκ1) (mul_le_mul_of_nonneg_right (hqi τ) (norm_nonneg _))
  · have e : (g : ℂ) * (-WF M a om m lam (cpt M a t + τ) *
        (qF M a om (cpt M a t + τ) * bF M a om R P (cpt M a t + τ) - cF M a om R P (cpt M a t + τ))) =
        -WF M a om m lam (cpt M a t + τ) * (((g : ℂ) * qF M a om (cpt M a t + τ)) * bF M a om R P (cpt M a t + τ) -
          (g : ℂ) * cF M a om R P (cpt M a t + τ)) := by ring
    rw [e, norm_mul, norm_neg, mul_div_right_comm, mul_assoc (L / (rp M a + τ) ^ 2) κ]
    refine mul_le_mul (hW τ hτ) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    rw [mul_add, norm_mul (_ * _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hq τ) (norm_nonneg _)) (le_mul_of_one_le_left (norm_nonneg _) hκ1)

/-- `υ` and `υ₁` on the contour are `O(e^{−ωt})`. -/
theorem uv_decay (hc : Continued M a om m lam u u' R P) (ha : 0 ≤ a) (h : a < M) (hom : 0 < om) {B : ℂ}
    (hp : Asymp atTop om 0 B u u') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 1 ≤ t → ‖uF a R (cpt M a t)‖ ≤ C * Real.exp (-(om * t)) ∧
      ‖vF M a R P (cpt M a t)‖ ≤ C * Real.exp (-(om * t)) := by
  obtain ⟨C, hC, hb⟩ := amplitudes_bounded hc ha h hom hp
  set T : ℝ := Real.exp (om * Tx M a) with hT
  refine ⟨C * T / om + C * T, by positivity, fun t ht => ?_⟩
  obtain ⟨b1, b2⟩ := hb t ht
  have e1 := norm_e_le (M := M) (a := a) hom (cpt M a t)
  have e2 := norm_e_inv_le (M := M) (a := a) hom (cpt M a t)
  rw [cpt_im] at e1 e2
  have he := Complex.exp_ne_zero (I * om * xC M a (cpt M a t))
  have ho : (om : ℂ) ≠ 0 := by exact_mod_cast hom.ne'
  have r1 : cexp (I * om * xC M a (cpt M a t)) * bF M a om R P (cpt M a t) =
      vF M a R P (cpt M a t) + I * om * uF a R (cpt M a t) := by unfold bF; rw [mul_inv_cancel_left₀ he]
  have r2 : (cexp (I * om * xC M a (cpt M a t)))⁻¹ * cF M a om R P (cpt M a t) =
      vF M a R P (cpt M a t) - I * om * uF a R (cpt M a t) := by unfold cF; rw [inv_mul_cancel_left₀ he]
  have n1 : ‖vF M a R P (cpt M a t) + I * om * uF a R (cpt M a t)‖ ≤ C * T * Real.exp (-(om * t)) := by
    rw [← r1, norm_mul]
    refine (mul_le_mul e1 b1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have n2 : ‖vF M a R P (cpt M a t) - I * om * uF a R (cpt M a t)‖ ≤ C * T * Real.exp (-(om * t)) := by
    rw [← r2, norm_mul]
    refine (mul_le_mul e2 b2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have : Real.exp (om * t) * Real.exp (-(om * t)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (T * C * Real.exp (-(om * t))) * this
  generalize vF M a R P (cpt M a t) = v at *
  generalize uF a R (cpt M a t) = y at *
  have hx := Real.exp_pos (-(om * t))
  generalize Real.exp (-(om * t)) = x at *
  have hT0 : 0 < T := Real.exp_pos _
  constructor
  · have k : ‖(2 * om : ℂ) * y‖ ≤ 2 * (C * T * x) := by
      have : ‖(2 * om : ℂ) * y‖ = ‖(v + I * om * y) - (v - I * om * y)‖ := by
        rw [show (v + I * om * y) - (v - I * om * y) = I * ((2 * om : ℂ) * y) by ring, norm_mul I, Complex.norm_I, one_mul]
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hom] at k
    have k' : ‖y‖ ≤ C * T / om * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hom]; linarith
    have : 0 ≤ C * T * x := by positivity
    rw [add_mul]; linarith
  · have k : ‖(2 : ℂ) * v‖ ≤ 2 * (C * T * x) := by
      rw [show (2 : ℂ) * v = (v + I * om * y) + (v - I * om * y) by ring]; exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, Complex.norm_ofNat] at k
    have : 0 ≤ C * T / om * x := by positivity
    rw [add_mul]; linarith

end InfinityEnd

open InfinityEnd in
/-- **Step 3. The far end of the contour.** If the solution on the line is purely outgoing at infinity (`Asymp atTop ω 0 B`, `ω > 0`),
its continuation decays along the contour `r₊ + i t`: `‖R‖ + ‖P‖ ≤ C t^N e^{-ω t}` for `t ≥ 1`. -/
theorem contour_decay {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} (hom : 0 < om) {u u' : ℝ → ℂ} {B : ℂ} {R P : ℂ → ℂ}
    (hc : Continued M a om m lam u u' R P) (hp : Asymp atTop om 0 B u u') :
    ∃ (C : ℝ) (N : ℕ), ∀ t, 1 ≤ t → ‖R (cpt M a t)‖ + ‖P (cpt M a t)‖ ≤ C * t ^ N * Real.exp (-(om * t)) := by
  obtain ⟨C, hC, hb⟩ := uv_decay hc ha h hom hp
  have hp0 := rp_pos' ha h
  set p : ℝ := rp M a with hpdef
  refine ⟨2 / p * C + 2 * (p + 1) * C + 16 * (p + 1) * (2 / p * C), 1, fun t ht => ?_⟩
  obtain ⟨b1, b2⟩ := hb t ht
  have hre : (cpt M a t).re = p := cpt_re M a t
  have hge : rp M a ≤ (cpt M a t).re := hre.ge
  have hpos : 0 < (cpt M a t).re := hre ▸ hp0
  have c1 := norm_rho_ge ha h hge
  have c2 := norm_DelC_le ha h hge
  have c0 : p ≤ ‖cpt M a t‖ := norm_ge_re hge
  have c3 : ‖cpt M a t‖ ≤ (p + 1) * t := by
    have : ‖cpt M a t‖ ≤ p + t := by
      unfold cpt
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hp0, abs_of_nonneg (by linarith)]
    nlinarith
  have hap : a ≤ p := (h.trans (M_lt_rp ha h)).le
  have c4 : ‖cpt M a t ^ 2 + (a : ℂ) ^ 2‖ ≤ 2 * ‖cpt M a t‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    nlinarith
  have hs := sC_ne a (cpt M a t)
  have hsq := sC_sq (a := a) hpos
  have hR : R (cpt M a t) = uF a R (cpt M a t) / sC a (cpt M a t) := by unfold uF; field_simp
  have hP : P (cpt M a t) = sC a (cpt M a t) * vF M a R P (cpt M a t) -
      cpt M a t * DelC M a (cpt M a t) / (cpt M a t ^ 2 + (a : ℂ) ^ 2) * R (cpt M a t) := by
    unfold vF; field_simp; ring
  rw [hsq, norm_pow] at c1 c4
  have hn0 : 0 < ‖cpt M a t‖ := hp0.trans_le c0
  have hs0 : 0 < ‖sC a (cpt M a t)‖ := norm_pos_iff.2 hs
  have s1 : ‖cpt M a t‖ ≤ 2 * ‖sC a (cpt M a t)‖ :=
    le_of_sq_le_sq (by nlinarith) (by positivity)
  have s2 : ‖sC a (cpt M a t)‖ ≤ 2 * ‖cpt M a t‖ := le_of_sq_le_sq (by nlinarith) (by positivity)
  have hx := Real.exp_pos (-(om * t))
  have nR : ‖R (cpt M a t)‖ ≤ 2 / p * C * Real.exp (-(om * t)) := by
    rw [hR, norm_div, div_le_iff₀ hs0]
    refine b1.trans ?_
    have : 1 ≤ 2 / p * ‖sC a (cpt M a t)‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
    nlinarith [mul_nonneg hC hx.le]
  have nq : ‖cpt M a t * DelC M a (cpt M a t) / (cpt M a t ^ 2 + (a : ℂ) ^ 2)‖ ≤ 16 * (p + 1) * t := by
    rw [hsq, norm_div, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
    have k1 : ‖cpt M a t‖ * ‖DelC M a (cpt M a t)‖ ≤ ‖cpt M a t‖ * (16 * ‖sC a (cpt M a t)‖ ^ 2) := by
      gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right c3 (by positivity : 0 ≤ 16 * ‖sC a (cpt M a t)‖ ^ 2)]
  have nP : ‖P (cpt M a t)‖ ≤ 2 * ((p + 1) * t) * (C * Real.exp (-(om * t))) +
      16 * (p + 1) * t * (2 / p * C * Real.exp (-(om * t))) := by
    rw [hP]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    exact s2.trans (by linarith)
  have l1 : 2 / p * C * Real.exp (-(om * t)) ≤ 2 / p * C * Real.exp (-(om * t)) * t :=
    le_mul_of_one_le_right (by positivity) ht
  rw [pow_one]
  refine (add_le_add (nR.trans l1) nP).trans (le_of_eq (by ring))

end RH.GravityLaw.Greybody.Whiting
