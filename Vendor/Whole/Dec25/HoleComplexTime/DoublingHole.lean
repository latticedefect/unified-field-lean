import Vendor.Whole.Dec25.HoleComplexTime.TwoHorizons
import Vendor.Whole.Dec25.HalphenFlow.EveryUniverse
import Vendor.Whole.Dec25.HalphenFlow.UniverseCurve
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean

/-!
# Doubling the complex time of a hole turns its mass and its spin into its two horizons

Tom, 2026-12-25: "Keep chasing".

Mass `M`, spin `a` and the gap `D = √(M² − a²)` between a horizon and the mass satisfy `a² + D² = M²`. Jacobi's identity for the theta functions has the same form, `θ₂⁴ + θ₄⁴ = θ₃⁴`. So a point `τ` of the
upper half-plane gives a hole with `M = θ₃(τ)²`, `a = θ₂(τ)²`, `D = θ₄(τ)²`, complex for complex `τ`.

* `theta3_sq`, `theta4_sq`, `theta2_sq`: `θ₃² = θ₃'² + θ₂'²`, `θ₄² = θ₃'² − θ₂'²`, `θ₂² = 2θ₂'θ₃'`, with the prime for the value at `2τ`. Proved from the series: the pairs of whole numbers are the pairs
  `(a + b, a − b)` and `(a + b + 1, a − b)` (`parity`).
* **`doubling`**: so the horizons `M ± D` of the hole at `τ` are twice the mass and twice the spin of the hole at `2τ`. `complex_horizons`: these are the two roots of `r² − 2Mr + a²`, at every complex `τ`.
  `axis_kerr`: on the imaginary axis they are the tree's `rp` and `rm`.
* **`hole_time`**: every spinning hole `0 < a < M` has exactly one such time `iy`, up to a scale of its size. **`time_doubles`**: the hole with the mass `r₊` and the spin `r₋` has the time `2y`.
  **`time_flip`**: the hole of the same mass with the spin `√(M² − a²)` has the time `1/y`. `time_one_iff`: the time is `1` exactly when `M² = 2a²`, where heat and spin have the same rate
  (`equal_rates_iff`). `corner_two`: at the time `2` the shape is `(√2 − 1)⁴` and `j = 287496 = 66³`.
* **`steps_end`**: the step from the mass and the spin to half of the two horizons, repeated, takes the spin to `0` and the mass to the arithmetic–geometric mean of `M` and `√(M² − a²)`.
  **`gauss_agm`**: for the hole at `iy` that mean is `1`; `scale_is_agm`: so the scale of a hole is its mean.
* **The hole of a universe.** The faces `p > q > r` of a closed universe give the hole `M = √(p − r)`, `a = √(p − q)`, with `D = √(q − r)` (`universe_gap`). **`universe_hole_flow`**: along the Ricci flow
  mass, spin and gap fall at the rates of twice the middle, the smallest and the largest face, and the ratio obeys an equation of its own, `(a/M)' = 2(M² − a²)(a/M)`: it rises.
  **`universe_hole_time`**: for the modular universes the time of the hole is the height of the universe on the axis.

**Triviality check.** The three identities are Jacobi's, the mean is Gauss's, the step is Landen's transformation: all known. That the numbers of Landen's step are the mass, the spin and the horizons of
Kerr's hole is `r± = M ± √(M² − a²)`, `r₊ r₋ = a²`; what is added is that this makes one complex time for every hole, in which doubling and the flip are operations on holes. `universe_hole_flow` is
`legs_flow` in square roots. The map from universes to holes is a definition. It replaces the earlier match by `τ = iΩ/κ` (`hole_of_universe`), which kept no motion; this one carries the flow.

What is not here: a reason in physics for this time; that a hole whose mass and spin move in this way solves Einstein's equations; the time off the axis for a real hole. `shape` is `RH.HalphenFlow.lam`
(`shape_eq_lam`), where the flip was already proved (`lam_inv`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleComplexTime

open RH.KerrComplexTime RH.HalphenFlow SPPort Filter
open scoped Real Topology

/-! ## 1. The doubling of the theta functions -/

/-- The point `2τ`. -/
def dbl (τ : UpperHalfPlane) : UpperHalfPlane := ⟨2 * (τ : ℂ), by
  have h := τ.im_pos
  have e : (2 * (τ : ℂ)).im = 2 * τ.im := by simp
  rw [e]
  linarith⟩

theorem coe_dbl (τ : UpperHalfPlane) : ((dbl τ : UpperHalfPlane) : ℂ) = 2 * (τ : ℂ) := rfl

def parityFun : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => (p.1 + p.2 + 1, p.1 - p.2))

theorem parityFun_bijective : Function.Bijective parityFun := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp only [parityFun, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · have h1 : a = c := by omega
      have h2 : b = d := by omega
      rw [h1, h2]
    · omega
    · omega
    · have h1 : a = c := by omega
      have h2 : b = d := by omega
      rw [h1, h2]
  · rintro ⟨m, n⟩
    rcases Int.even_or_odd (m + n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨Sum.inl (k, m - k), ?_⟩
      simp only [parityFun, Sum.elim_inl, Prod.mk.injEq]
      omega
    · refine ⟨Sum.inr (k, m - 1 - k), ?_⟩
      simp only [parityFun, Sum.elim_inr, Prod.mk.injEq]
      omega

/-- The pairs of whole numbers, with even and with odd sum. -/
def parity : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ := Equiv.ofBijective parityFun parityFun_bijective

theorem tsum_parity {g : ℤ × ℤ → ℂ} (hg : Summable g) :
    ∑' p, g p = ∑' p : ℤ × ℤ, g (p.1 + p.2, p.1 - p.2) + ∑' p : ℤ × ℤ, g (p.1 + p.2 + 1, p.1 - p.2) := by
  have hs : Summable (g ∘ parity) := parity.summable_iff.2 hg
  rw [← parity.tsum_eq g]
  exact Summable.tsum_sum (f := g ∘ parity) (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)

theorem norm_summable₂ (τ : UpperHalfPlane) : Summable fun n : ℤ => ‖Θ₂_term n τ‖ := (summable_Θ₂_term τ).norm

theorem norm_summable₃ (τ : UpperHalfPlane) : Summable fun n : ℤ => ‖Θ₃_term n τ‖ := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n 0 τ) := (summable_jacobiTheta₂_term_iff 0 (τ : ℂ)).2 τ.im_pos
  simpa only [Θ₃_term_as_jacobiTheta₂_term] using h.norm

theorem norm_summable₄ (τ : UpperHalfPlane) : Summable fun n : ℤ => ‖Θ₄_term n τ‖ := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n (1 / 2 : ℂ) τ) := (summable_jacobiTheta₂_term_iff (1 / 2) (τ : ℂ)).2 τ.im_pos
  simpa only [Θ₄_term_as_jacobiTheta₂_term] using h.norm

theorem mul_series {f g : ℤ → ℂ} (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    (∑' n, f n) * ∑' n, g n = ∑' p : ℤ × ℤ, f p.1 * g p.2 := tsum_mul_tsum_of_summable_norm hf hg

/-- `θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²`. -/
theorem theta3_sq (τ : UpperHalfPlane) : Θ₃ τ ^ 2 = Θ₃ (dbl τ) ^ 2 + Θ₂ (dbl τ) ^ 2 := by
  have h1 : Θ₃ τ * Θ₃ τ = _ := mul_series (norm_summable₃ τ) (norm_summable₃ τ)
  have h2 : Θ₃ (dbl τ) * Θ₃ (dbl τ) = _ := mul_series (norm_summable₃ (dbl τ)) (norm_summable₃ (dbl τ))
  have h3 : Θ₂ (dbl τ) * Θ₂ (dbl τ) = _ := mul_series (norm_summable₂ (dbl τ)) (norm_summable₂ (dbl τ))
  rw [sq, sq, sq, h1, h2, h3, tsum_parity (summable_mul_of_summable_norm (norm_summable₃ τ) (norm_summable₃ τ))]
  congr 1 <;> refine tsum_congr fun p => ?_
  · simp only [Θ₃_term, coe_dbl]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Θ₃_term, Θ₂_term, coe_dbl]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem sign_even (a b : ℤ) : (-1 : ℂ) ^ (a + b) * (-1) ^ (a - b) = 1 := by
  rw [← zpow_add₀ (by norm_num)]
  have : a + b + (a - b) = 2 * a := by ring
  rw [this, zpow_mul]
  norm_num

theorem sign_odd (a b : ℤ) : (-1 : ℂ) ^ (a + b + 1) * (-1) ^ (a - b) = -1 := by
  rw [zpow_add_one₀ (by norm_num)]
  linear_combination -sign_even a b

/-- `θ₄(τ)² = θ₃(2τ)² − θ₂(2τ)²`. -/
theorem theta4_sq (τ : UpperHalfPlane) : Θ₄ τ ^ 2 = Θ₃ (dbl τ) ^ 2 - Θ₂ (dbl τ) ^ 2 := by
  have h1 : Θ₄ τ * Θ₄ τ = _ := mul_series (norm_summable₄ τ) (norm_summable₄ τ)
  have h2 : Θ₃ (dbl τ) * Θ₃ (dbl τ) = _ := mul_series (norm_summable₃ (dbl τ)) (norm_summable₃ (dbl τ))
  have h3 : Θ₂ (dbl τ) * Θ₂ (dbl τ) = _ := mul_series (norm_summable₂ (dbl τ)) (norm_summable₂ (dbl τ))
  rw [sq, sq, sq, h1, h2, h3, tsum_parity (summable_mul_of_summable_norm (norm_summable₄ τ) (norm_summable₄ τ)), sub_eq_add_neg, ← tsum_neg]
  congr 1 <;> refine tsum_congr fun p => ?_
  · simp only [Θ₄_term, Θ₃_term, coe_dbl]
    rw [mul_mul_mul_comm, sign_even, one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Θ₄_term, Θ₂_term, coe_dbl]
    rw [mul_mul_mul_comm, sign_odd, neg_one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- `θ₂(τ)² = 2 θ₂(2τ) θ₃(2τ)`. -/
theorem theta2_sq (τ : UpperHalfPlane) : Θ₂ τ ^ 2 = 2 * Θ₂ (dbl τ) * Θ₃ (dbl τ) := by
  have h1 : Θ₂ τ * Θ₂ τ = _ := mul_series (norm_summable₂ τ) (norm_summable₂ τ)
  have h2 : Θ₂ (dbl τ) * Θ₃ (dbl τ) = _ := mul_series (norm_summable₂ (dbl τ)) (norm_summable₃ (dbl τ))
  have hsh : Summable fun n : ℤ => ‖Θ₃_term (n + 1) (dbl τ)‖ := (Equiv.addRight (1 : ℤ)).summable_iff.2 (norm_summable₃ (dbl τ))
  have hs : ∑' n : ℤ, Θ₃_term (n + 1) (dbl τ) = Θ₃ (dbl τ) := (Equiv.addRight (1 : ℤ)).tsum_eq fun n => Θ₃_term n (dbl τ)
  have h3 : Θ₃ (dbl τ) * Θ₂ (dbl τ) = ∑' p : ℤ × ℤ, Θ₃_term (p.1 + 1) (dbl τ) * Θ₂_term p.2 (dbl τ) := by
    rw [← hs]
    exact mul_series hsh (norm_summable₂ (dbl τ))
  have e : 2 * Θ₂ (dbl τ) * Θ₃ (dbl τ) = Θ₂ (dbl τ) * Θ₃ (dbl τ) + Θ₃ (dbl τ) * Θ₂ (dbl τ) := by ring
  rw [e, sq, h1, h2, h3, tsum_parity (summable_mul_of_summable_norm (norm_summable₂ τ) (norm_summable₂ τ))]
  congr 1 <;> refine tsum_congr fun p => ?_
  · simp only [Θ₃_term, Θ₂_term, coe_dbl]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Θ₃_term, Θ₂_term, coe_dbl]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-! ## 2. The hole at a complex time -/

/-- The mass of the hole at `τ`. -/
def massT (τ : UpperHalfPlane) : ℂ := Θ₃ τ ^ 2
/-- The spin of the hole at `τ`. -/
def spinT (τ : UpperHalfPlane) : ℂ := Θ₂ τ ^ 2
/-- Half the distance between the horizons of the hole at `τ`. -/
def gapT (τ : UpperHalfPlane) : ℂ := Θ₄ τ ^ 2

/-- Jacobi's identity: `a² + D² = M²`. -/
theorem hole_triple (τ : UpperHalfPlane) : spinT τ ^ 2 + gapT τ ^ 2 = massT τ ^ 2 := by
  have h := congrFun jacobi_identity τ
  simp only [Pi.add_apply, H₂, H₃, H₄] at h
  unfold spinT gapT massT
  linear_combination h

/-- **The horizons `M ± D` of the hole at `τ` are twice the mass and twice the spin of the hole at `2τ`**; the new gap is the geometric mean of the old mass and gap. -/
theorem doubling (τ : UpperHalfPlane) : massT τ + gapT τ = 2 * massT (dbl τ) ∧ massT τ - gapT τ = 2 * spinT (dbl τ) ∧ gapT (dbl τ) ^ 2 = massT τ * gapT τ := by
  have h3 := theta3_sq τ
  have h4 := theta4_sq τ
  have ht := hole_triple (dbl τ)
  unfold massT gapT spinT at *
  refine ⟨by linear_combination h3 + h4, by linear_combination h3 - h4, ?_⟩
  rw [h3, h4]
  linear_combination ht

/-- They are the two roots of `r² − 2Mr + a²`, at every complex time. -/
theorem complex_horizons (τ : UpperHalfPlane) (r : ℂ) : r ^ 2 - 2 * massT τ * r + spinT τ ^ 2 = (r - 2 * massT (dbl τ)) * (r - 2 * spinT (dbl τ)) := by
  obtain ⟨h1, h2, -⟩ := doubling τ
  have ht := hole_triple τ
  rw [← h1, ← h2]
  linear_combination ht

/-! ## 3. On the imaginary axis -/

theorem theta3_real : ResToImagAxis.Real Θ₃ := by
  intro t ht
  simp only [Function.resToImagAxis, ResToImagAxis, ht, ↓reduceDIte]
  have e : Θ₃ (⟨Complex.I * t, by simp [ht]⟩ : UpperHalfPlane) = ((∑' n : ℤ, Real.exp (-(π * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Θ₃_term, Complex.ofReal_exp]
    congr 1
    show (π : ℂ) * Complex.I * (n : ℂ) ^ 2 * (Complex.I * t) = _
    push_cast
    linear_combination ((π : ℂ) * (n : ℂ) ^ 2 * t) * Complex.I_sq
  rw [e, Complex.ofReal_im]

/-- Mass, spin and gap of the hole at `iy`. -/
def mY (y : ℝ) : ℝ := ax Θ₃ y ^ 2
def aY (y : ℝ) : ℝ := ax Θ₂ y ^ 2
def dY (y : ℝ) : ℝ := ax Θ₄ y ^ 2

theorem dbl_iy {y : ℝ} (hy : 0 < y) : dbl (iy y hy) = iy (2 * y) (by positivity) := by
  apply UpperHalfPlane.ext
  show 2 * (Complex.I * (y : ℂ)) = Complex.I * ((2 * y : ℝ) : ℂ)
  push_cast
  ring

theorem coe_axis {y : ℝ} (hy : 0 < y) : massT (iy y hy) = (mY y : ℂ) ∧ spinT (iy y hy) = (aY y : ℂ) ∧ gapT (iy y hy) = (dY y : ℂ) := by
  unfold massT spinT gapT mY aY dY
  rw [real_eq theta3_real hy, real_eq Θ₂_imag_axis_real hy, real_eq Θ₄_imag_axis_real hy]
  push_cast
  exact ⟨rfl, rfl, rfl⟩

theorem sq_axis {y : ℝ} (hy : 0 < y) : aY y ^ 2 = ax H₂ y ∧ dY y ^ 2 = ax H₄ y ∧ mY y ^ 2 = ax H₃ y := by
  obtain ⟨c3, c2, c4⟩ := coe_axis hy
  have e2 : H₂ (iy y hy) = ((aY y ^ 2 : ℝ) : ℂ) := by push_cast; rw [← c2]; unfold spinT H₂; ring
  have e4 : H₄ (iy y hy) = ((dY y ^ 2 : ℝ) : ℂ) := by push_cast; rw [← c4]; unfold gapT H₄; ring
  have e3 : H₃ (iy y hy) = ((mY y ^ 2 : ℝ) : ℂ) := by push_cast; rw [← c3]; unfold massT H₃; ring
  rw [ax_eq H₂ hy, ax_eq H₄ hy, ax_eq H₃ hy, e2, e4, e3, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  exact ⟨rfl, rfl, rfl⟩

theorem pos_axis {y : ℝ} (hy : 0 < y) : 0 < aY y ∧ 0 < dY y ∧ 0 < mY y := by
  obtain ⟨e2, e4, e3⟩ := sq_axis hy
  obtain ⟨p2, p4⟩ := ax_pos hy
  have p3 : 0 < ax H₃ y := by rw [theta_sum hy]; positivity
  refine ⟨lt_of_le_of_ne (sq_nonneg _) fun h => ?_, lt_of_le_of_ne (sq_nonneg _) fun h => ?_, lt_of_le_of_ne (sq_nonneg _) fun h => ?_⟩
  · rw [← h] at e2; norm_num at e2; linarith
  · rw [← h] at e4; norm_num at e4; linarith
  · rw [← h] at e3; norm_num at e3; linarith

theorem triple_axis {y : ℝ} (hy : 0 < y) : aY y ^ 2 + dY y ^ 2 = mY y ^ 2 := by
  obtain ⟨e2, e4, e3⟩ := sq_axis hy
  rw [e2, e4, e3, theta_sum hy]

theorem lt_axis {y : ℝ} (hy : 0 < y) : aY y < mY y := by
  obtain ⟨p2, p4, p3⟩ := pos_axis hy
  exact lt_of_pow_lt_pow_left₀ 2 p3.le (by have := triple_axis hy; have := pow_pos p4 2; linarith)

/-- **On the axis the hole is Kerr's, and its horizons are twice the mass and twice the spin at `2iy`.** -/
theorem axis_kerr {y : ℝ} (hy : 0 < y) :
    RH.KerrComplexTime.D (mY y) (aY y) = dY y ∧ rp (mY y) (aY y) = 2 * mY (2 * y) ∧ rm (mY y) (aY y) = 2 * aY (2 * y) := by
  obtain ⟨p2, p4, p3⟩ := pos_axis hy
  have hD : RH.KerrComplexTime.D (mY y) (aY y) = dY y := by
    unfold RH.KerrComplexTime.D
    rw [← triple_axis hy, add_sub_cancel_left, Real.sqrt_sq p4.le]
  have hy2 : 0 < 2 * y := by positivity
  obtain ⟨c3, c2, c4⟩ := coe_axis hy
  obtain ⟨c3', c2', c4'⟩ := coe_axis hy2
  obtain ⟨h1, h2, -⟩ := doubling (iy y hy)
  rw [dbl_iy hy, c3, c4, c3'] at h1
  rw [dbl_iy hy, c3, c4, c2'] at h2
  refine ⟨hD, ?_, ?_⟩
  · unfold rp
    rw [hD]
    exact_mod_cast h1
  · unfold rm
    rw [hD]
    exact_mod_cast h2

/-! ## 4. Every spinning hole has one time -/

variable {M a : ℝ}

theorem shape_eq_lam {y : ℝ} (hy : 0 < y) : shape y = lam y := by
  unfold shape lam
  rw [theta_sum hy]

theorem shape_axis {y : ℝ} (hy : 0 < y) : shape y = (aY y / mY y) ^ 2 := by
  obtain ⟨e2, -, e3⟩ := sq_axis hy
  rw [shape, div_pow, e2, e3]

/-- The hole `M, a` has the time `iy`: it is the hole at `iy`, up to a scale. -/
def HasTime (M a y : ℝ) : Prop := 0 < y ∧ ∃ c : ℝ, 0 < c ∧ M = c * mY y ∧ a = c * aY y

theorem hasTime_iff (h : a < M) (ha : 0 < a) {y : ℝ} (hy : 0 < y) : HasTime M a y ↔ (a / M) ^ 2 = shape y := by
  have hM : 0 < M := ha.trans h
  obtain ⟨p2, p4, p3⟩ := pos_axis hy
  rw [shape_axis hy]
  constructor
  · rintro ⟨-, c, hc, rfl, rfl⟩
    rw [mul_div_mul_left _ _ hc.ne']
  · intro e
    have e1 : a / M = aY y / mY y := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 e
    refine ⟨hy, M / mY y, by positivity, by field_simp, ?_⟩
    rw [div_eq_div_iff hM.ne' p3.ne'] at e1
    field_simp
    linarith

/-- **Every spinning hole has exactly one time.** -/
theorem hole_time (h : a < M) (ha : 0 < a) : ∃! y : ℝ, HasTime M a y := by
  have hM : 0 < M := ha.trans h
  have h1 : a / M < 1 := (div_lt_one hM).2 h
  have h0 : 0 < a / M := by positivity
  obtain ⟨y, hy, e⟩ := shape_onto (s := (a / M) ^ 2) (by positivity) (pow_lt_one₀ h0.le h1 two_ne_zero)
  have e' : (a / M) ^ 2 = shape y := by rw [shape_eq_lam hy, e]
  refine ⟨y, (hasTime_iff h ha hy).2 e', fun y' h' => ?_⟩
  have k := (hasTime_iff h ha h'.1).1 h'
  exact shape_strictAnti.injOn h'.1 hy (by rw [← k, ← e'])

theorem scale_horizons {c : ℝ} (hc : 0 < c) (M a : ℝ) :
    RH.KerrComplexTime.D (c * M) (c * a) = c * RH.KerrComplexTime.D M a ∧ rp (c * M) (c * a) = c * rp M a ∧ rm (c * M) (c * a) = c * rm M a := by
  have e : RH.KerrComplexTime.D (c * M) (c * a) = c * RH.KerrComplexTime.D M a := by
    unfold RH.KerrComplexTime.D
    have : (c * M) ^ 2 - (c * a) ^ 2 = c ^ 2 * (M ^ 2 - a ^ 2) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  refine ⟨e, ?_, ?_⟩
  · unfold rp; rw [e]; ring
  · unfold rm; rw [e]; ring

/-- **The hole with the mass `r₊` and the spin `r₋` has twice the time.** -/
theorem time_doubles {y : ℝ} (h : HasTime M a y) : HasTime (rp M a) (rm M a) (2 * y) := by
  obtain ⟨hy, c, hc, rfl, rfl⟩ := h
  obtain ⟨-, h1, h2⟩ := axis_kerr hy
  obtain ⟨-, s1, s2⟩ := scale_horizons hc (mY y) (aY y)
  refine ⟨by positivity, 2 * c, by positivity, ?_, ?_⟩
  · rw [s1, h1]; ring
  · rw [s2, h2]; ring

/-- **The hole of the same mass with the spin `√(M² − a²)` has the time `1/y`.** -/
theorem time_flip (h : a < M) (ha : 0 < a) {y : ℝ} (ht : HasTime M a y) : HasTime M (RH.KerrComplexTime.D M a) (1 / y) := by
  have hM : 0 < M := ha.trans h
  have hy := ht.1
  have hD := D_pos h ha.le
  rw [hasTime_iff (D_lt h ha) hD (one_div_pos.2 hy), shape_flip hy, ← (hasTime_iff h ha hy).1 ht, div_pow, D_sq h.le ha.le, div_pow]
  field_simp

/-- **The time is `1` exactly when `M² = 2a²`.** -/
theorem time_one_iff (h : a < M) (ha : 0 < a) : HasTime M a 1 ↔ M ^ 2 = 2 * a ^ 2 := by
  have hM : 0 < M := ha.trans h
  rw [hasTime_iff h ha one_pos, (shape_eq_half_iff one_pos).2 rfl, div_pow, div_eq_div_iff (by positivity) two_ne_zero]
  constructor <;> intro k <;> linarith

/-- **At the time `2` the shape is `(√2 − 1)⁴`, and `j = 66³`.** -/
theorem corner_two : shape 2 = (√2 - 1) ^ 4 ∧ RH.CMCorners.jLegendre (shape 2) = 287496 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : (1 : ℝ) < √2 := h1
  have ht : HasTime (√2) 1 1 := (time_one_iff hlt one_pos).2 (by rw [h2]; norm_num)
  have hd := time_doubles ht
  have hr : rm (√2) 1 < rp (√2) 1 := rp_gt_rm hlt one_pos
  have hD : RH.KerrComplexTime.D (√2) 1 = 1 := by unfold RH.KerrComplexTime.D; rw [h2]; norm_num
  have e := (hasTime_iff hr (rm_pos hlt one_pos) (by norm_num : (0 : ℝ) < 2 * 1)).1 hd
  rw [mul_one] at e
  have er : rm (√2) 1 / rp (√2) 1 = (√2 - 1) ^ 2 := by
    unfold rm rp
    rw [hD, div_eq_iff (by positivity)]
    linear_combination (-(√2 - 1)) * h2
  have e1 : shape 2 = (√2 - 1) ^ 4 := by rw [← e, er]; ring
  refine ⟨e1, ?_⟩
  have e2 : (√2 - 1) ^ 4 = 17 - 12 * √2 := by linear_combination (√2 ^ 2 - 4 * √2 + 8) * h2
  have hs : √2 < 17 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hx : 0 < 17 - 12 * √2 := by linarith
  have k1 : (17 - 12 * √2) ^ 2 - (17 - 12 * √2) + 1 = 33 * (17 - 12 * √2) := by linear_combination 144 * h2
  have k2 : (17 - 12 * √2 - 1) ^ 2 = 32 * (17 - 12 * √2) := by linear_combination 144 * h2
  rw [e1, e2, RH.CMCorners.jLegendre, k1, k2, div_eq_iff (by positivity)]
  ring

/-! ## 5. The step repeated -/

/-- From the mass and the spin to half of the two horizons. -/
def step (h : ℝ × ℝ) : ℝ × ℝ := (rp h.1 h.2 / 2, rm h.1 h.2 / 2)

theorem step_hole (h : a < M) (ha : 0 < a) : 0 < (step (M, a)).2 ∧ (step (M, a)).2 < (step (M, a)).1 ∧ (step (M, a)).1 = (RH.KerrComplexTime.D M a + M) / 2 ∧
    RH.KerrComplexTime.D (step (M, a)).1 (step (M, a)).2 = √(RH.KerrComplexTime.D M a * M) := by
  have hr := rm_pos h ha
  have hp := rp_gt_rm h ha
  refine ⟨by simp only [step]; positivity, by simp only [step]; linarith, by simp only [step, rp]; ring, ?_⟩
  simp only [step]
  rw [RH.KerrComplexTime.D]
  congr 1
  unfold rp rm
  ring

/-- The steps are the sequence of arithmetic and geometric means of the gap and the mass. -/
theorem steps_agm (n : ℕ) : ∀ {M a : ℝ}, a < M → 0 < a → 0 < (step^[n + 1] (M, a)).2 ∧ (step^[n + 1] (M, a)).2 < (step^[n + 1] (M, a)).1 ∧
    ((NNReal.agmSequences (RH.KerrComplexTime.D M a).toNNReal M.toNNReal n).1 : ℝ) = RH.KerrComplexTime.D (step^[n + 1] (M, a)).1 (step^[n + 1] (M, a)).2 ∧
      ((NNReal.agmSequences (RH.KerrComplexTime.D M a).toNNReal M.toNNReal n).2 : ℝ) = (step^[n + 1] (M, a)).1 := by
  have base : ∀ {M a : ℝ}, a < M → 0 < a → NNReal.sqrt ((RH.KerrComplexTime.D M a).toNNReal * M.toNNReal) =
      (RH.KerrComplexTime.D (step (M, a)).1 (step (M, a)).2).toNNReal ∧ ((RH.KerrComplexTime.D M a).toNNReal + M.toNNReal) / 2 = (step (M, a)).1.toNNReal := by
    intro M a h ha
    have hD := (D_pos h ha.le).le
    have hM := (ha.trans h).le
    obtain ⟨-, -, e1, e2⟩ := step_hole h ha
    rw [e2, e1]
    constructor
    · rw [← Real.toNNReal_mul hD, Real.sqrt, Real.toNNReal_coe]
    · rw [← Real.toNNReal_add hD hM, Real.toNNReal_div (by positivity)]
      norm_num
  induction n with
  | zero =>
    intro M a h ha
    obtain ⟨p1, p2, -, -⟩ := step_hole h ha
    obtain ⟨b1, b2⟩ := base h ha
    simp only [zero_add, Function.iterate_one, NNReal.agmSequences_zero]
    rw [b1, b2, Real.coe_toNNReal _ (show 0 ≤ RH.KerrComplexTime.D (step (M, a)).1 (step (M, a)).2 from Real.sqrt_nonneg _), Real.coe_toNNReal _ (p1.trans p2).le]
    exact ⟨p1, p2, rfl, rfl⟩
  | succ n ih =>
    intro M a h ha
    obtain ⟨p1, p2, -, -⟩ := step_hole h ha
    obtain ⟨b1, b2⟩ := base h ha
    rw [NNReal.agmSequences_succ, b1, b2, Function.iterate_succ_apply]
    exact ih p2 p1

/-- **Repeated, the step takes the spin to `0` and the mass to the arithmetic–geometric mean of `√(M² − a²)` and `M`.** -/
theorem steps_end (h : a < M) (ha : 0 < a) :
    Tendsto (fun n => (step^[n] (M, a)).1) atTop (𝓝 (NNReal.agm (RH.KerrComplexTime.D M a).toNNReal M.toNNReal : ℝ)) ∧
      Tendsto (fun n => (step^[n] (M, a)).2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (step^[n + 1] (M, a)).1) atTop (𝓝 (NNReal.agm (RH.KerrComplexTime.D M a).toNNReal M.toNNReal : ℝ)) := by
    have := (NNReal.continuous_coe.tendsto _).comp (NNReal.tendsto_agmSequences_snd_agm (x := (RH.KerrComplexTime.D M a).toNNReal) (y := M.toNNReal))
    exact this.congr fun n => (steps_agm n h ha).2.2.2
  have h2 : Tendsto (fun n => (step^[n + 1 + 1] (M, a)).2) atTop (𝓝 0) := by
    have e : ∀ n, (step^[n + 1 + 1] (M, a)).2 = (step^[n + 1] (M, a)).1 - (step^[n + 1 + 1] (M, a)).1 := by
      intro n
      rw [Function.iterate_succ_apply' step (n + 1)]
      simp only [step]
      unfold rp rm
      ring
    have := h1.sub ((tendsto_add_atTop_iff_nat 1).2 h1)
    rw [sub_self] at this
    exact this.congr fun n => (e n).symm
  exact ⟨(tendsto_add_atTop_iff_nat 1).1 h1, (tendsto_add_atTop_iff_nat 1).1 ((tendsto_add_atTop_iff_nat 1).1 h2)⟩

theorem steps_time {y : ℝ} (hy : 0 < y) {c : ℝ} (hc : 0 < c) (n : ℕ) : step^[n] (c * mY y, c * aY y) = (c * mY (2 ^ n * y), c * aY (2 ^ n * y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy' : 0 < 2 ^ n * y := by positivity
    obtain ⟨-, h1, h2⟩ := axis_kerr hy'
    obtain ⟨-, s1, s2⟩ := scale_horizons hc (mY (2 ^ n * y)) (aY (2 ^ n * y))
    have e : 2 ^ (n + 1) * y = 2 * (2 ^ n * y) := by ring
    rw [Function.iterate_succ_apply', ih, step]
    simp only
    rw [s1, s2, h1, h2, e]
    exact Prod.ext (by ring) (by ring)

theorem mass_tendsto : Tendsto mY atTop (𝓝 1) := by
  have h2 : Tendsto (ax H₂) atTop (𝓝 (0 : ℂ).re) := (Complex.continuous_re.tendsto _).comp tendsto_H₂_resToImagAxis_atTop
  have h4 : Tendsto (ax H₄) atTop (𝓝 (1 : ℂ).re) := (Complex.continuous_re.tendsto _).comp tendsto_H₄_resToImagAxis_atTop
  have h := (h2.add h4).sqrt
  rw [Complex.zero_re, Complex.one_re, zero_add, Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  obtain ⟨-, -, e3⟩ := sq_axis hy
  rw [← theta_sum hy, ← e3, Real.sqrt_sq (pos_axis hy).2.2.le]

/-- **The scale of a hole is the mean of its gap and its mass.** -/
theorem scale_is_agm {y c : ℝ} (hy : 0 < y) (hc : 0 < c) (hM : M = c * mY y) (ha' : a = c * aY y) :
    (NNReal.agm (RH.KerrComplexTime.D M a).toNNReal M.toNNReal : ℝ) = c := by
  obtain ⟨p2, -, p3⟩ := pos_axis hy
  have h : a < M := by rw [hM, ha']; exact mul_lt_mul_of_pos_left (lt_axis hy) hc
  have ha : 0 < a := by rw [ha']; positivity
  have h1 := (steps_end h ha).1
  have h2 : Tendsto (fun n : ℕ => (step^[n] (M, a)).1) atTop (𝓝 c) := by
    have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * y) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hy
    have := (mass_tendsto.comp hp).const_mul c
    rw [mul_one] at this
    refine this.congr fun n => ?_
    rw [hM, ha', steps_time hy hc n]
    rfl
  exact tendsto_nhds_unique h1 h2

/-- **Gauss**: the mean of `θ₄²` and `θ₃²` is `1`. -/
theorem gauss_agm {y : ℝ} (hy : 0 < y) : (NNReal.agm (dY y).toNNReal (mY y).toNNReal : ℝ) = 1 := by
  have h := scale_is_agm (M := mY y) (a := aY y) hy one_pos (one_mul _).symm (one_mul _).symm
  rwa [(axis_kerr hy).1] at h

/-! ## 6. The hole of a universe -/

/-- The faces `p > q > r` of a closed universe give the hole `M = √(p − r)`, `a = √(p − q)`, whose gap is `√(q − r)`. -/
theorem universe_gap {p q r : ℝ} (hpq : q < p) (hqr : r < q) : 0 < √(p - q) ∧ √(p - q) < √(p - r) ∧ RH.KerrComplexTime.D (√(p - r)) (√(p - q)) = √(q - r) := by
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith), ?_⟩
  unfold RH.KerrComplexTime.D
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  congr 1
  ring

theorem sqrt_leg {f : ℝ → ℝ} {k t : ℝ} (hf : 0 < f t) (h : HasDerivAt f (-4 * k * f t) t) : HasDerivAt (fun s => √(f s)) (-2 * k * √(f t)) t := by
  have hs : 0 < √(f t) := Real.sqrt_pos.2 hf
  refine (h.sqrt hf.ne').congr_deriv ?_
  rw [div_eq_iff (by positivity)]
  linear_combination (4 * k) * Real.sq_sqrt hf.le

/-- **The Ricci flow of a closed universe moves its hole**: mass, spin and gap fall at the rates of twice the middle, the smallest and the largest face, and `(a/M)' = 2(M² − a²)(a/M)`. -/
theorem universe_hole_flow {p q r : ℝ → ℝ} {t : ℝ} (h : Halphen p q r t) (hpq : q t < p t) (hqr : r t < q t) :
    HasDerivAt (fun s => √(p s - r s)) (-2 * q t * √(p t - r t)) t ∧ HasDerivAt (fun s => √(p s - q s)) (-2 * r t * √(p t - q t)) t ∧
      HasDerivAt (fun s => √(q s - r s)) (-2 * p t * √(q t - r t)) t ∧
        HasDerivAt (fun s => √(p s - q s) / √(p s - r s)) (2 * (√(p t - r t) ^ 2 - √(p t - q t) ^ 2) * (√(p t - q t) / √(p t - r t))) t := by
  obtain ⟨h1, h2, h3⟩ := legs_flow h
  have hM : 0 < p t - r t := by linarith
  have d3 := sqrt_leg (f := fun s => p s - r s) hM h3
  have d2 := sqrt_leg (f := fun s => p s - q s) (sub_pos.2 hpq) h2
  have d1 := sqrt_leg (f := fun s => q s - r s) (sub_pos.2 hqr) h1
  refine ⟨d3, d2, d1, ?_⟩
  have hs : 0 < √(p t - r t) := Real.sqrt_pos.2 hM
  refine (d2.div d3 hs.ne').congr_deriv ?_
  rw [Real.sq_sqrt hM.le, Real.sq_sqrt (sub_pos.2 hpq).le]
  field_simp
  linear_combination (√(p t - q t) * (q t - r t)) * Real.sq_sqrt hM.le

/-- **The time of the hole of a modular universe is the height of the universe on the axis.** -/
theorem universe_hole_time {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) :
    HasTime (√(uniFace th0 u₀ m T - uniFace th2 u₀ m T)) (√(uniFace th0 u₀ m T - uniFace th1 u₀ m T)) (height u₀ m T) := by
  have hpi := Real.pi_pos
  have hy : 0 < height u₀ m T := div_pos (neg_pos.2 (time_neg hu hm hT)) (by positivity)
  obtain ⟨-, -, h1, h2⟩ := uni_uneven hu hm hT
  obtain ⟨g1, g2, -⟩ := universe_gap h2 h1
  rw [hasTime_iff g2 g1 hy, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  exact uni_shape hu hm hT

end RH.HoleComplexTime

#print axioms RH.HoleComplexTime.theta3_sq
#print axioms RH.HoleComplexTime.theta4_sq
#print axioms RH.HoleComplexTime.theta2_sq
#print axioms RH.HoleComplexTime.hole_triple
#print axioms RH.HoleComplexTime.doubling
#print axioms RH.HoleComplexTime.complex_horizons
#print axioms RH.HoleComplexTime.axis_kerr
#print axioms RH.HoleComplexTime.hole_time
#print axioms RH.HoleComplexTime.time_doubles
#print axioms RH.HoleComplexTime.time_flip
#print axioms RH.HoleComplexTime.time_one_iff
#print axioms RH.HoleComplexTime.corner_two
#print axioms RH.HoleComplexTime.steps_end
#print axioms RH.HoleComplexTime.gauss_agm
#print axioms RH.HoleComplexTime.scale_is_agm
#print axioms RH.HoleComplexTime.universe_gap
#print axioms RH.HoleComplexTime.universe_hole_flow
#print axioms RH.HoleComplexTime.universe_hole_time
