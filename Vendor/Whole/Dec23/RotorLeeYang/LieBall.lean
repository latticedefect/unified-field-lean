import Mathlib

/-!
# The Lie ball and the tube of the complex sphere

A point of the null cone `Y₀² = Y₁² + Y_⊥ · Y_⊥` of `ℂ^{D+1}`, `D = m + 2`, is parametrised by `q ∈ ℂ^{m+1}` as
`conePt q = (1 + q·q, 1 - q·q, 2q)`. The Lie ball is `|q|² < 1`, `2|q|² < 1 + |q·q|²` (`Ball`), its closure `CBall`.

* `ball_mix`: for `q` in the closed ball and `|w| < 1/3`, `(1 - ε) q + ε w` is in the open ball (`0 < ε ≤ 1`);
* `isCompact_cball`;
* `exists_ball_of_cone`: a null vector with `|Y₀|² + |Y₁|² > |Y_⊥|²` and `Re (Y₁ conj Y₀) > 0` is a multiple of `conePt q`
  with `q` in the ball;
* `cone_field_ne_zero`, `cone_pair_ne_zero`: on the ball `Y₀ + ζ Y₁ ≠ 0` for `Re ζ ≥ 0`, and `Y₀Y₀' + ε Y·Y' ≠ 0` for
  `0 ≤ ε ≤ 1`.

Why it is here: the zero-free region of the rotor weights in one spin is this ball; `ball_mix` and compactness are what the
heat flow argument uses of it.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Complex

variable {m : ℕ}

/-- The coordinates `(X₀, X)` of `ℂ^{D+1}`; `none` is the index of `X₀`. -/
abbrev Idx (m : ℕ) : Type := Option (Fin (m + 2))

/-- `q · q`, bilinear. -/
def qq (q : Fin (m + 1) → ℂ) : ℂ := ∑ i, q i ^ 2

/-- `|q|²`. -/
noncomputable def nsq (q : Fin (m + 1) → ℂ) : ℝ := ∑ i, ‖q i‖ ^ 2

/-- The point `(1 + q·q, 1 - q·q, 2q)` of the null cone. -/
def conePt (q : Fin (m + 1) → ℂ) : Idx m → ℂ :=
  fun o => o.elim (1 + qq q) (Fin.cons (1 - qq q) fun i => 2 * q i)

@[simp] theorem conePt_none (q : Fin (m + 1) → ℂ) : conePt q none = 1 + qq q := rfl
@[simp] theorem conePt_zero (q : Fin (m + 1) → ℂ) : conePt q (some 0) = 1 - qq q := rfl
@[simp] theorem conePt_succ (q : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : conePt q (some i.succ) = 2 * q i := rfl

/-- The open Lie ball. -/
def Ball (q : Fin (m + 1) → ℂ) : Prop := nsq q < 1 ∧ 2 * nsq q < 1 + ‖qq q‖ ^ 2

/-- The closed Lie ball. -/
def CBall (q : Fin (m + 1) → ℂ) : Prop := nsq q ≤ 1 ∧ 2 * nsq q ≤ 1 + ‖qq q‖ ^ 2

theorem Ball.cball {q : Fin (m + 1) → ℂ} (h : Ball q) : CBall q := ⟨h.1.le, h.2.le⟩

theorem continuous_qq : Continuous (qq : (Fin (m + 1) → ℂ) → ℂ) := by unfold qq; fun_prop
theorem continuous_nsq : Continuous (nsq : (Fin (m + 1) → ℂ) → ℝ) := by unfold nsq; fun_prop

theorem continuous_conePt : Continuous (conePt : (Fin (m + 1) → ℂ) → Idx m → ℂ) := by
  refine continuous_pi fun o => ?_
  rcases o with _ | j
  · exact continuous_const.add continuous_qq
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_const.sub continuous_qq
    · exact continuous_const.mul (continuous_apply i)

theorem nsq_nonneg (q : Fin (m + 1) → ℂ) : 0 ≤ nsq q := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_qq_le (q : Fin (m + 1) → ℂ) : ‖qq q‖ ≤ nsq q := by
  unfold qq nsq
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_pow])

theorem isCompact_cball : IsCompact {q : Fin (m + 1) → ℂ | CBall q} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_nsq continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_nsq) (continuous_const.add (continuous_qq.norm.pow 2)))
  · refine (Metric.isBounded_closedBall (x := (0 : Fin (m + 1) → ℂ)) (r := 1)).subset fun q hq => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : ‖q i‖ ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => ‖q i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans hq.1
    nlinarith [norm_nonneg (q i)]

theorem isOpen_ball : IsOpen {q : Fin (m + 1) → ℂ | Ball q} :=
  (isOpen_lt continuous_nsq continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_nsq) (continuous_const.add (continuous_qq.norm.pow 2)))

/-! ## The area of the real and imaginary parts -/

/-- The coordinates `x_i v_j - x_j v_i + u_i y_j - u_j y_i` for `q = x + iy`, `w = u + iv`. -/
noncomputable def area (q w : Fin (m + 1) → ℂ) : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) :=
  WithLp.toLp 2 fun p => (q p.1).re * (w p.2).im - (q p.2).re * (w p.1).im
    + ((w p.1).re * (q p.2).im - (w p.2).re * (q p.1).im)

theorem sum_wedge_sq {n : ℕ} (x y : Fin n → ℝ) :
    ∑ p : Fin n × Fin n, (x p.1 * y p.2 - x p.2 * y p.1) ^ 2 = 2 * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2 - (∑ i, x i * y i) ^ 2) := by
  have h1 : ∀ f g : Fin n → ℝ, ∑ p : Fin n × Fin n, f p.1 * g p.2 = (∑ i, f i) * ∑ i, g i := by
    intro f g; rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have : ∀ p : Fin n × Fin n, (x p.1 * y p.2 - x p.2 * y p.1) ^ 2
      = x p.1 ^ 2 * y p.2 ^ 2 + y p.1 ^ 2 * x p.2 ^ 2 - 2 * ((x p.1 * y p.1) * (x p.2 * y p.2)) := fun p => by ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1 (fun i => x i ^ 2) fun i => y i ^ 2, h1 (fun i => y i ^ 2) fun i => x i ^ 2,
    h1 (fun i => x i * y i) fun i => x i * y i]
  ring

theorem nsq_eq (q : Fin (m + 1) → ℂ) : nsq q = ∑ i, (q i).re ^ 2 + ∑ i, (q i).im ^ 2 := by
  rw [nsq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_area_self (q : Fin (m + 1) → ℂ) : ‖area q q‖ ^ 2 = 2 * (nsq q ^ 2 - ‖qq q‖ ^ 2) := by
  have h1 : ‖area q q‖ ^ 2 = 4 * ∑ p : Fin (m + 1) × Fin (m + 1), ((q p.1).re * (q p.2).im - (q p.2).re * (q p.1).im) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [area, Real.norm_eq_abs, sq_abs]; ring
  rw [h1, sum_wedge_sq (fun i => (q i).re) fun i => (q i).im, nsq_eq]
  have h2 : ‖qq q‖ ^ 2 = (∑ i, (q i).re ^ 2 - ∑ i, (q i).im ^ 2) ^ 2 + (2 * ∑ i, (q i).re * (q i).im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (qq q).re = ∑ i, (q i).re ^ 2 - ∑ i, (q i).im ^ 2 := by
      rw [qq, Complex.re_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, Complex.mul_re]; ring
    have him : (qq q).im = 2 * ∑ i, (q i).re * (q i).im := by
      rw [qq, Complex.im_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [sq, Complex.mul_im]; ring
    rw [hre, him]; ring
  rw [h2]; ring

/-- `|q|`, the Euclidean norm. -/
noncomputable def eunorm (q : Fin (m + 1) → ℂ) : ℝ := ‖(WithLp.toLp 2 q : EuclideanSpace ℂ (Fin (m + 1)))‖

theorem eunorm_sq (q : Fin (m + 1) → ℂ) : eunorm q ^ 2 = nsq q := by
  rw [eunorm, EuclideanSpace.norm_sq_eq]; rfl

theorem eunorm_nonneg (q : Fin (m + 1) → ℂ) : 0 ≤ eunorm q := norm_nonneg _

theorem norm_wedge_le (x y : Fin (m + 1) → ℝ) :
    ‖(WithLp.toLp 2 fun p : Fin (m + 1) × Fin (m + 1) => x p.1 * y p.2 - x p.2 * y p.1 :
      EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)))‖ ^ 2 ≤ 2 * ((∑ i, x i ^ 2) * ∑ i, y i ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_wedge_sq]
  nlinarith [sq_nonneg (∑ i, x i * y i)]

/-- The mixed area is at most `√2 · 2|q||w|`, in the form used below. -/
theorem norm_area_le (q w : Fin (m + 1) → ℂ) : ‖area q w‖ ≤ √2 * (2 * (eunorm q * eunorm w)) := by
  have hsplit : area q w = WithLp.toLp 2 (fun p : Fin (m + 1) × Fin (m + 1) => (q p.1).re * (w p.2).im - (q p.2).re * (w p.1).im)
      + WithLp.toLp 2 (fun p : Fin (m + 1) × Fin (m + 1) => (w p.1).re * (q p.2).im - (w p.2).re * (q p.1).im) := by
    ext p; simp [area]
  have hb : ∀ x y : Fin (m + 1) → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∑ i, x i ^ 2 ≤ a ^ 2 → ∑ i, y i ^ 2 ≤ b ^ 2 →
      ‖(WithLp.toLp 2 fun p : Fin (m + 1) × Fin (m + 1) => x p.1 * y p.2 - x p.2 * y p.1 :
        EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)))‖ ≤ √2 * (a * b) := by
    intro x y a b ha hb hx hy
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (norm_wedge_le x y).trans ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow]
    have : (∑ i, x i ^ 2) * ∑ i, y i ^ 2 ≤ a ^ 2 * b ^ 2 :=
      mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith
  have hr : ∀ q : Fin (m + 1) → ℂ, ∑ i, (q i).re ^ 2 ≤ eunorm q ^ 2 ∧ ∑ i, (q i).im ^ 2 ≤ eunorm q ^ 2 := by
    intro q
    rw [eunorm_sq, nsq_eq]
    exact ⟨by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i).im],
      by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i).re]⟩
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := hb (fun i => (q i).re) (fun i => (w i).im) _ _ (eunorm_nonneg q) (eunorm_nonneg w) (hr q).1 (hr w).2
  have h2 := hb (fun i => (w i).re) (fun i => (q i).im) _ _ (eunorm_nonneg w) (eunorm_nonneg q) (hr w).1 (hr q).2
  nlinarith [h1, h2]

theorem cball_iff (q : Fin (m + 1) → ℂ) : CBall q ↔ √2 * nsq q + ‖area q q‖ ≤ √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha := norm_area_self q
  have h0 := norm_nonneg (area q q)
  constructor
  · rintro ⟨h1, h3⟩
    have : ‖area q q‖ ≤ √2 * (1 - nsq q) := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg h2.le (by linarith)) |>.2
      rw [ha, mul_pow, hs]; nlinarith
    linarith
  · intro h
    have h1 : nsq q ≤ 1 := by nlinarith
    refine ⟨h1, ?_⟩
    have h4 : ‖area q q‖ ^ 2 ≤ (√2 * (1 - nsq q)) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
    rw [ha, mul_pow, hs] at h4; nlinarith

theorem ball_of_lt {q : Fin (m + 1) → ℂ} (h : √2 * nsq q + ‖area q q‖ < √2) : Ball q := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha := norm_area_self q
  have h0 := norm_nonneg (area q q)
  have h1 : nsq q < 1 := by nlinarith
  refine ⟨h1, ?_⟩
  have h4 : ‖area q q‖ ^ 2 < (√2 * (1 - nsq q)) ^ 2 := pow_lt_pow_left₀ (by linarith) h0 two_ne_zero
  rw [ha, mul_pow, hs] at h4; nlinarith

/-- **Moving from the closed ball towards a small vector enters the open ball.** -/
theorem ball_mix {q w : Fin (m + 1) → ℂ} (hq : CBall q) (hw : eunorm w < 1 / 3) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Ball (((1 - ε : ℝ) : ℂ) • q + ((ε : ℝ) : ℂ) • w) := by
  apply ball_of_lt
  set r : ℝ := 1 - ε with hr
  have hr0 : 0 ≤ r := by linarith
  have hsq : (0 : ℝ) < √2 := by positivity
  have hQ := (cball_iff q).1 hq
  have hq1 : eunorm q ≤ 1 := by
    have : eunorm q ^ 2 ≤ 1 := by rw [eunorm_sq]; exact hq.1
    nlinarith [eunorm_nonneg q]
  have hq0 := eunorm_nonneg q
  have hw0 := eunorm_nonneg w
  have hn : eunorm ((r : ℂ) • q + (ε : ℂ) • w) ≤ r * eunorm q + ε * eunorm w := by
    have e : (WithLp.toLp 2 ((r : ℂ) • q + (ε : ℂ) • w) : EuclideanSpace ℂ (Fin (m + 1)))
        = (r : ℂ) • WithLp.toLp 2 q + (ε : ℂ) • WithLp.toLp 2 w := by ext i; simp
    unfold eunorm
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0, Real.norm_of_nonneg h0.le]
  have harea : area ((r : ℂ) • q + (ε : ℂ) • w) ((r : ℂ) • q + (ε : ℂ) • w)
      = r ^ 2 • area q q + (2 * r * ε) • area q w + ε ^ 2 • area w w := by
    ext p
    simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, PiLp.add_apply, PiLp.smul_apply]
    ring
  have ha : ‖area ((r : ℂ) • q + (ε : ℂ) • w) ((r : ℂ) • q + (ε : ℂ) • w)‖
      ≤ r ^ 2 * ‖area q q‖ + 2 * r * ε * (√2 * (2 * (eunorm q * eunorm w))) + ε ^ 2 * (√2 * (2 * (eunorm w * eunorm w))) := by
    rw [harea]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have := norm_area_le q w
    have := norm_area_le w w
    gcongr
  have hns : nsq ((r : ℂ) • q + (ε : ℂ) • w) ≤ (r * eunorm q + ε * eunorm w) ^ 2 := by
    rw [← eunorm_sq]; exact pow_le_pow_left₀ (eunorm_nonneg _) hn 2
  have hqq : nsq q = eunorm q ^ 2 := (eunorm_sq q).symm
  rw [hqq] at hQ
  set a := eunorm q
  set b := eunorm w
  have key : √2 * nsq ((r : ℂ) • q + (ε : ℂ) • w)
      + ‖area ((r : ℂ) • q + (ε : ℂ) • w) ((r : ℂ) • q + (ε : ℂ) • w)‖ ≤ √2 * (r + 3 * ε * b) ^ 2 := by
    have e1 : √2 * (r * a + ε * b) ^ 2 + (r ^ 2 * ‖area q q‖ + 2 * r * ε * (√2 * (2 * (a * b))) + ε ^ 2 * (√2 * (2 * (b * b))))
        = r ^ 2 * (√2 * a ^ 2 + ‖area q q‖) + √2 * (6 * (r * ε * (a * b)) + 3 * (ε ^ 2 * b ^ 2)) := by ring
    have e2 : a * b ≤ b := by nlinarith
    have e3 : r * ε * (a * b) ≤ r * ε * b := by gcongr
    have e4 : r ^ 2 * (√2 * a ^ 2 + ‖area q q‖) ≤ r ^ 2 * √2 := by gcongr
    have e5 : √2 * nsq ((r : ℂ) • q + (ε : ℂ) • w) ≤ √2 * (r * a + ε * b) ^ 2 := by gcongr
    have e6 : √2 * (6 * (r * ε * (a * b)) + 3 * (ε ^ 2 * b ^ 2)) ≤ √2 * (6 * (r * ε * b) + 9 * (ε ^ 2 * b ^ 2)) := by
      have : 0 ≤ ε ^ 2 * b ^ 2 := by positivity
      gcongr; norm_num
    calc _ ≤ √2 * (r * a + ε * b) ^ 2
          + (r ^ 2 * ‖area q q‖ + 2 * r * ε * (√2 * (2 * (a * b))) + ε ^ 2 * (√2 * (2 * (b * b)))) := add_le_add e5 ha
      _ ≤ r ^ 2 * √2 + √2 * (6 * (r * ε * b) + 9 * (ε ^ 2 * b ^ 2)) := by rw [e1]; exact add_le_add e4 e6
      _ = _ := by ring
  refine key.trans_lt ?_
  have h3 : r + 3 * ε * b < 1 := by nlinarith
  have h4 : (r + 3 * ε * b) ^ 2 < 1 := by
    have : 0 ≤ r + 3 * ε * b := by positivity
    nlinarith
  nlinarith

/-! ## Null vectors with a positive Hermitian form -/

/-- A null vector `Y` with `|Y₀|² + |Y₁|² > |Y_⊥|²` and `Re (Y₁ conj Y₀) > 0` is `a • conePt q` with `q` in the ball. -/
theorem exists_ball_of_cone {Y : Idx m → ℂ}
    (hnull : Y none ^ 2 = Y (some 0) ^ 2 + ∑ i : Fin (m + 1), Y (some i.succ) ^ 2)
    (hH : ∑ i : Fin (m + 1), ‖Y (some i.succ)‖ ^ 2 < ‖Y none‖ ^ 2 + ‖Y (some 0)‖ ^ 2)
    (hre : 0 < (Y (some 0) * starRingEnd ℂ (Y none)).re) :
    (Y none + Y (some 0)) / 2 ≠ 0 ∧ Ball (fun i => Y (some i.succ) / (Y none + Y (some 0))) ∧
      Y = ((Y none + Y (some 0)) / 2) • conePt fun i => Y (some i.succ) / (Y none + Y (some 0)) := by
  set A := Y none + Y (some 0) with hA
  set B := Y none - Y (some 0) with hB
  have hsum : ∑ i : Fin (m + 1), Y (some i.succ) ^ 2 = A * B := by rw [hA, hB]; linear_combination -hnull
  have hAB : ‖B‖ ^ 2 < ‖A‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [hA, hB, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at hre ⊢
    nlinarith
  have hpar : ‖Y none‖ ^ 2 + ‖Y (some 0)‖ ^ 2 = (‖A‖ ^ 2 + ‖B‖ ^ 2) / 2 := by
    have := parallelogram_law_with_norm ℝ (Y none) (Y (some 0)); rw [hA, hB]; nlinarith
  have hA0 : A ≠ 0 := by rintro h; rw [h, norm_zero] at hAB; nlinarith [sq_nonneg ‖B‖]
  have hApos : 0 < ‖A‖ ^ 2 := by positivity
  have hqq : qq (fun i => Y (some i.succ) / A) = B / A := by
    simp only [qq, div_pow, ← Finset.sum_div, hsum]; field_simp
  have hns : nsq (fun i => Y (some i.succ) / A) = (∑ i : Fin (m + 1), ‖Y (some i.succ)‖ ^ 2) / ‖A‖ ^ 2 := by
    simp only [nsq, norm_div, div_pow, Finset.sum_div]
  have hball : 2 * nsq (fun i => Y (some i.succ) / A) < 1 + ‖qq fun i => Y (some i.succ) / A‖ ^ 2 := by
    rw [hns, hqq, norm_div, div_pow, ← sub_pos]
    have : 1 + ‖B‖ ^ 2 / ‖A‖ ^ 2 - 2 * ((∑ i : Fin (m + 1), ‖Y (some i.succ)‖ ^ 2) / ‖A‖ ^ 2)
        = (‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * ∑ i : Fin (m + 1), ‖Y (some i.succ)‖ ^ 2) / ‖A‖ ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) hApos
  refine ⟨div_ne_zero hA0 two_ne_zero, ⟨?_, hball⟩, ?_⟩
  · have h1 : ‖qq fun i => Y (some i.succ) / A‖ ^ 2 < 1 := by
      rw [hqq, norm_div, div_pow, div_lt_one hApos]; exact hAB
    linarith
  · funext o
    rcases o with _ | j
    · simp only [Pi.smul_apply, conePt_none, hqq, smul_eq_mul]; field_simp; rw [hA, hB]; ring
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Pi.smul_apply, conePt_zero, hqq, smul_eq_mul]; field_simp; rw [hA, hB]; ring
      · simp only [Pi.smul_apply, conePt_succ, smul_eq_mul]; field_simp

/-! ## The weights do not vanish on the ball -/

/-- On the ball `Y₀ ≠ 0`, and `s = Y/Y₀` has `s·s = 1`, `Re s₁ > 0` and `(Re s₁)² > |Im s_⊥|²`. -/
theorem ball_sphere {q : Fin (m + 1) → ℂ} (hq : Ball q) :
    1 + qq q ≠ 0 ∧ ((1 - qq q) / (1 + qq q)) ^ 2 + ∑ i, (2 * q i / (1 + qq q)) ^ 2 = 1 ∧
      0 < ((1 - qq q) / (1 + qq q)).re ∧
      ∑ i, (2 * q i / (1 + qq q)).im ^ 2 < ((1 - qq q) / (1 + qq q)).re ^ 2 := by
  have hQ : ‖qq q‖ < 1 := (norm_qq_le q).trans_lt hq.1
  have h0 : 1 + qq q ≠ 0 := by
    intro h
    have : qq q = -1 := by linear_combination h
    rw [this] at hQ; simp at hQ
  have hsum : ∑ i, (2 * q i / (1 + qq q)) ^ 2 = 4 * qq q / (1 + qq q) ^ 2 := by
    simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, qq]; norm_num
  have hone : ((1 - qq q) / (1 + qq q)) ^ 2 + ∑ i, (2 * q i / (1 + qq q)) ^ 2 = 1 := by
    rw [hsum]; field_simp; ring
  have hN : 0 < ‖1 + qq q‖ ^ 2 := by positivity
  have hQ2 : ‖qq q‖ ^ 2 < 1 := by nlinarith [norm_nonneg (qq q)]
  have hre : 0 < ((1 - qq q) / (1 + qq q)).re := by
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 h0)
    rw [Complex.sq_norm, Complex.normSq_apply] at hQ2
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  refine ⟨h0, hone, hre, ?_⟩
  set s1 := (1 - qq q) / (1 + qq q) with hs1
  set s : Fin (m + 1) → ℂ := fun i => 2 * q i / (1 + qq q) with hs
  have h1 := congrArg Complex.re hone
  rw [Complex.add_re, Complex.re_sum, Complex.one_re] at h1
  have e1 : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by rw [sq, Complex.mul_re]; ring
  simp only [e1, Finset.sum_sub_distrib] at h1
  have h2 : ∑ i, ‖s i‖ ^ 2 < 1 + ‖s1‖ ^ 2 := by
    have a1 : ∑ i, ‖s i‖ ^ 2 = 4 * nsq q / ‖1 + qq q‖ ^ 2 := by
      simp only [hs, norm_div, norm_mul, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum, nsq]; norm_num
    have a2 : 1 + ‖s1‖ ^ 2 = 2 * (1 + ‖qq q‖ ^ 2) / ‖1 + qq q‖ ^ 2 := by
      have := parallelogram_law_with_norm ℝ (1 : ℂ) (qq q)
      rw [hs1, norm_div, div_pow]; field_simp; rw [norm_one] at this; nlinarith
    rw [a1, a2]
    exact div_lt_div_of_pos_right (by linarith [hq.2]) hN
  have e2 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e2, Finset.sum_add_distrib] at h2
  change ∑ i, (s i).im ^ 2 < s1.re ^ 2
  linarith

/-- `Y₀ + ζ Y₁ ≠ 0` on the ball for `Re ζ ≥ 0`. -/
theorem cone_field_ne_zero {q : Fin (m + 1) → ℂ} (hq : Ball q) {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    conePt q none + ζ * conePt q (some 0) ≠ 0 := by
  obtain ⟨h0, -, h1, -⟩ := ball_sphere hq
  rw [conePt_none, conePt_zero]
  intro h
  set s := (1 - qq q) / (1 + qq q) with hs
  have h2 : 1 + ζ * s = 0 := by rw [hs]; field_simp; linear_combination h
  by_cases hz : ζ = 0
  · rw [hz] at h2; simp at h2
  · have h3 : s = -ζ⁻¹ := by field_simp; linear_combination h2
    rw [h3, Complex.neg_re, Complex.inv_re] at h1
    have : 0 ≤ ζ.re / Complex.normSq ζ := div_nonneg hζ (Complex.normSq_nonneg _)
    linarith

/-- For `h` in the tube `Re h₁ > |Im h_⊥|`, `h·h` is not in `(-∞, 0]`. -/
theorem tube_sq {n : ℕ} {h1 : ℂ} {h : Fin n → ℂ} (hpos : 0 < h1.re) (hlt : ∑ i, (h i).im ^ 2 < h1.re ^ 2)
    (him : (h1 ^ 2 + ∑ i, h i ^ 2).im = 0) : 0 < (h1 ^ 2 + ∑ i, h i ^ 2).re := by
  have e1 : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by rw [sq, Complex.mul_re]; ring
  have e2 : ∀ z : ℂ, (z ^ 2).im = 2 * (z.re * z.im) := fun z => by rw [sq, Complex.mul_im]; ring
  rw [Complex.add_im, Complex.im_sum] at him
  rw [Complex.add_re, Complex.re_sum]
  simp only [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum] at him ⊢
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (h i).re) fun i => (h i).im
  set u := ∑ i, (h i).re ^ 2
  set v := ∑ i, (h i).im ^ 2
  set w := ∑ i, (h i).re * (h i).im
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : h1.re * h1.im = -w := by linarith
  have h4 : h1.re ^ 2 * h1.im ^ 2 ≤ h1.re ^ 2 * u := by
    calc h1.re ^ 2 * h1.im ^ 2 = w ^ 2 := by rw [← mul_pow, h3]; ring
      _ ≤ u * v := hc
      _ ≤ u * h1.re ^ 2 := by gcongr
      _ = _ := by ring
  have h5 : h1.im ^ 2 ≤ u := le_of_mul_le_mul_left h4 (by positivity)
  linarith

/-- `Y₀Y₀' + ε Y·Y' ≠ 0` on the ball for `0 ≤ ε ≤ 1`. -/
theorem cone_pair_ne_zero {q q' : Fin (m + 1) → ℂ} (hq : Ball q) (hq' : Ball q') {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    conePt q none * conePt q' none + ε * ∑ j, conePt q (some j) * conePt q' (some j) ≠ 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := ball_sphere hq
  obtain ⟨b0, b1, b2, b3⟩ := ball_sphere hq'
  rw [Fin.sum_univ_succ]
  simp only [conePt_none, conePt_zero, conePt_succ]
  set s1 := (1 - qq q) / (1 + qq q) with hs1
  set t1 := (1 - qq q') / (1 + qq q') with ht1
  set s : Fin (m + 1) → ℂ := fun i => 2 * q i / (1 + qq q) with hs
  set t : Fin (m + 1) → ℂ := fun i => 2 * q' i / (1 + qq q') with ht
  intro h
  have h2 : 1 + (ε : ℂ) * (s1 * t1 + ∑ i, s i * t i) = 0 := by
    have : s1 * t1 + ∑ i, s i * t i = ((1 - qq q) * (1 - qq q') + ∑ i, 2 * q i * (2 * q' i)) / ((1 + qq q) * (1 + qq q')) := by
      rw [add_div, Finset.sum_div]
      congr 1
      · rw [hs1, ht1]; field_simp
      · exact Finset.sum_congr rfl fun i _ => by simp only [hs, ht]; field_simp
    rw [this, ← mul_div_assoc, one_add_div (mul_ne_zero a0 b0), h, zero_div]
  have hε : 0 < ε := lt_of_le_of_ne h0 (by rintro rfl; simp at h2)
  have h3 : s1 * t1 + ∑ i, s i * t i = ((-ε⁻¹ : ℝ) : ℂ) := by
    have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast; field_simp; linear_combination h2
  have h4 : (s1 + t1) ^ 2 + ∑ i, (s i + t i) ^ 2 = ((2 - 2 * ε⁻¹ : ℝ) : ℂ) := by
    have : ∑ i, (s i + t i) ^ 2 = ∑ i, s i ^ 2 + ∑ i, t i ^ 2 + 2 * ∑ i, s i * t i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; push_cast; push_cast at h3; linear_combination a1 + b1 + 2 * h3
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (s i).im) fun i => (t i).im
  have h5 : ∑ i, (s i + t i).im ^ 2 < (s1 + t1).re ^ 2 := by
    have e : ∑ i, (s i + t i).im ^ 2 = ∑ i, (s i).im ^ 2 + ∑ i, (t i).im ^ 2 + 2 * ∑ i, (s i).im * (t i).im := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.add_im]; ring
    have h6 : ∑ i, (s i).im * (t i).im ≤ s1.re * t1.re := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow]
      exact hc.trans (mul_le_mul a3.le b3.le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [e, Complex.add_re]
    change ∑ i, (s i).im ^ 2 < s1.re ^ 2 at a3
    change ∑ i, (t i).im ^ 2 < t1.re ^ 2 at b3
    nlinarith
  have h6 := tube_sq (h1 := s1 + t1) (h := fun i => s i + t i) (by rw [Complex.add_re]; linarith) h5
    (by rw [h4]; exact Complex.ofReal_im _)
  rw [h4, Complex.ofReal_re] at h6
  have : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 h1
  linarith

end RH.RotorLeeYang
