import Vendor.Whole.Dec28.HopfLink.Homotopy

/-!
# A band along a closed curve, close to the curve

Tom, 2026-12-29: "Prove twist plus writhe".

* `Ribbon γ v`: a closed curve `γ` of class `C³` that does not meet itself and never stops, with a unit vector `v` at each point, square to the curve. The band has the two edges `γ` and `γ + ε v`.
* `elem`: Gauss's element of the two edges at the points `u + x` and `u`. `core`: the part of it that stays when `ε → 0`, `(ε² B − ε x A)/(s² x² + ε²)^{3/2}`, with the speed `s`, `B = det (γ', v, v')` and `A = det (γ', v, γ'')`.
* **`Ribbon.close`**: the difference `elem − core` is bounded, for all small `ε` at once and all the way to `x = 0`. The numerators differ by the third order in `(x, ε)`, the squares of the distances too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-! ## 1. Numbers -/

/-- Two quotients with a cube below, whose parts are close, are close. -/
theorem quot_close {N N₀ a b ρ m C₁ C₂ C₃ : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (h₂ : 0 ≤ C₂) (hN : |N - N₀| ≤ C₁ * ρ ^ 3) (hN₀ : |N₀| ≤ C₂ * ρ ^ 2) (ha : m * ρ ≤ a) (hb : m * ρ ≤ b) (hab : |a ^ 2 - b ^ 2| ≤ C₃ * ρ ^ 3) :
    |N / a ^ 3 - N₀ / b ^ 3| ≤ C₁ / m ^ 3 + 2 * C₂ * C₃ / m ^ 5 := by
  have hmρ : 0 < m * ρ := mul_pos hm hρ
  have a0 : 0 < a := hmρ.trans_le ha
  have b0 : 0 < b := hmρ.trans_le hb
  have e : N / a ^ 3 - N₀ / b ^ 3 = (N - N₀) / a ^ 3 + N₀ * ((b ^ 2 - a ^ 2) * ((a ^ 2 + a * b + b ^ 2) / (a + b)) / (a ^ 3 * b ^ 3)) := by field_simp; ring
  have h₁ : 0 ≤ C₁ := by
    have := (abs_nonneg _).trans hN
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h₃ : 0 ≤ C₃ := by
    have := (abs_nonneg _).trans hab
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have p₁ : |(N - N₀) / a ^ 3| ≤ C₁ / m ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos a0 3), div_le_div_iff₀ (by positivity) (by positivity)]
    calc |N - N₀| * m ^ 3 ≤ C₁ * ρ ^ 3 * m ^ 3 := by gcongr
      _ = C₁ * (m * ρ) ^ 3 := by ring
      _ ≤ C₁ * a ^ 3 := by gcongr
  have k : (a ^ 2 + a * b + b ^ 2) / (a + b) ≤ a + b := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos a0 b0]
  have k0 : 0 ≤ (a ^ 2 + a * b + b ^ 2) / (a + b) := by positivity
  have p₂ : |N₀ * ((b ^ 2 - a ^ 2) * ((a ^ 2 + a * b + b ^ 2) / (a + b)) / (a ^ 3 * b ^ 3))| ≤ 2 * C₂ * C₃ / m ^ 5 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg k0, abs_of_pos (by positivity : 0 < a ^ 3 * b ^ 3), abs_sub_comm]
    have q : (a + b) / (a ^ 3 * b ^ 3) ≤ 2 / (m * ρ) ^ 5 := by
      have q₁ : (a + b) / (a ^ 3 * b ^ 3) = 1 / (a ^ 2 * b ^ 3) + 1 / (a ^ 3 * b ^ 2) := by field_simp
      have q₂ : 1 / (a ^ 2 * b ^ 3) ≤ 1 / (m * ρ) ^ 5 := by
        rw [show (m * ρ) ^ 5 = (m * ρ) ^ 2 * (m * ρ) ^ 3 by ring]; gcongr
      have q₃ : 1 / (a ^ 3 * b ^ 2) ≤ 1 / (m * ρ) ^ 5 := by
        rw [show (m * ρ) ^ 5 = (m * ρ) ^ 3 * (m * ρ) ^ 2 by ring]; gcongr
      rw [q₁, show (2 : ℝ) / (m * ρ) ^ 5 = 1 / (m * ρ) ^ 5 + 1 / (m * ρ) ^ 5 by ring]
      exact add_le_add q₂ q₃
    calc |N₀| * (|a ^ 2 - b ^ 2| * ((a ^ 2 + a * b + b ^ 2) / (a + b)) / (a ^ 3 * b ^ 3)) ≤ C₂ * ρ ^ 2 * (C₃ * ρ ^ 3 * (a + b) / (a ^ 3 * b ^ 3)) := by gcongr
      _ = C₂ * C₃ * ρ ^ 5 * ((a + b) / (a ^ 3 * b ^ 3)) := by ring
      _ ≤ C₂ * C₃ * ρ ^ 5 * (2 / (m * ρ) ^ 5) := by gcongr
      _ = 2 * C₂ * C₃ / m ^ 5 := by field_simp
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add p₁ p₂)

theorem dot3_le (a b : V3) : |dot3 a b| ≤ 3 * (‖a‖ * ‖b‖) := by
  have h : ∀ i, |a i * b i| ≤ ‖a‖ * ‖b‖ := fun i => by rw [abs_mul]; exact mul_le_mul (coord_le a i) (coord_le b i) (abs_nonneg _) (norm_nonneg _)
  rw [dot3]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [abs_le] at *
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem nsq_le (a : V3) : nsq a ≤ 3 * ‖a‖ ^ 2 := by
  have := (abs_le.1 (dot3_le a a)).2
  rw [show dot3 a a = nsq a by simp only [dot3, nsq]; ring] at this
  linarith

/-- The first order at a point, with a bound for the second. -/
theorem taylor₁ {f : ℝ → V3} (hf : ContDiff ℝ 2 f) {K : ℝ} (hK : ∀ t, ‖deriv (deriv f) t‖ ≤ K) (u x : ℝ) : ‖f (u + x) - f u - x • deriv f u‖ ≤ K * x ^ 2 ∧ ‖deriv f (u + x) - deriv f u‖ ≤ K * |x| := by
  have d1 : ContDiff ℝ 1 (deriv f) := by
    have := hf; rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this; exact this.2.2
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have b : ∀ y, ‖deriv f (u + y) - deriv f u‖ ≤ K * |y| := fun y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (fun t _ => d1.differentiable one_ne_zero t) (fun t _ => hK t) convex_univ (mem_univ u) (mem_univ (u + y))
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at this
  refine ⟨?_, b x⟩
  have g : ∀ y, HasDerivAt (fun y => f (u + y) - y • deriv f u) (deriv f (u + y) - deriv f u) y := fun y => by
    have h1 := HasDerivAt.comp_const_add u y ((hf.differentiable (by norm_num) (u + y)).hasDerivAt)
    have h2 := (hasDerivAt_id y).smul_const (deriv f u)
    rw [one_smul] at h2
    exact h1.sub h2
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => f (u + y) - y • deriv f u) (f' := fun y => deriv f (u + y) - deriv f u) (s := Metric.closedBall 0 |x|) (C := K * |x|)
    (fun y _ => (g y).hasDerivWithinAt) (fun y hy => (b y).trans (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy; gcongr)) (convex_closedBall _ _) (x := 0) (y := x) (by simp) (by simp)
  rw [zero_smul, add_zero, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at k
  rw [show f (u + x) - f u - x • deriv f u = f (u + x) - x • deriv f u - f u by abel, sq]
  exact k

/-- A closed curve is bounded. -/
theorem bounded {f : ℝ → V3} (hf : Continuous f) (c : ∀ t, f (t + 2 * Real.pi) = f t) : ∃ M, 0 ≤ M ∧ ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hf.continuousOn
  have h : ∀ t, ‖f t‖ ≤ M := fun t => by obtain ⟨s, hs, e⟩ := back c t; rw [e]; exact hM s hs
  exact ⟨M, (norm_nonneg _).trans (h 0), h⟩

/-! ## 2. The band -/

/-- A closed curve that does not meet itself, with a unit vector square to it. -/
structure Ribbon (γ v : ℝ → V3) : Prop where
  smooth : ContDiff ℝ 3 γ
  edge : ContDiff ℝ 1 v
  closed₁ : ∀ t, γ (t + 2 * Real.pi) = γ t
  closed₂ : ∀ t, v (t + 2 * Real.pi) = v t
  moving : ∀ t, deriv γ t ≠ 0
  simple : ∀ t u, γ t = γ u → ∃ n : ℤ, t = u + n * (2 * Real.pi)
  unit : ∀ t, nsq (v t) = 1
  normal : ∀ t, dot3 (deriv γ t) (v t) = 0

/-- The other edge of the band. -/
def band (γ v : ℝ → V3) (ε u : ℝ) : V3 := γ u + ε • v u

/-- Gauss's element of the two edges. -/
def elem (γ v : ℝ → V3) (ε u x : ℝ) : ℝ := W (γ (u + x) - band γ v ε u) (deriv γ (u + x)) (deriv γ u + ε • deriv v u)

/-- `det (γ', v, v')`: how fast the band turns about the curve. -/
def turnB (γ v : ℝ → V3) (u : ℝ) : ℝ := det3 (deriv γ u) (v u) (deriv v u)
/-- `det (γ', v, γ'')`. -/
def turnA (γ v : ℝ → V3) (u : ℝ) : ℝ := det3 (deriv γ u) (v u) (deriv (deriv γ) u)

/-- The part that stays close to the curve. -/
def core (γ v : ℝ → V3) (ε u x : ℝ) : ℝ := (ε ^ 2 * turnB γ v u - ε * x * turnA γ v u) / √(nsq (deriv γ u) * x ^ 2 + ε ^ 2) ^ 3

/-- The numerator of the element, sorted by order. -/
theorem numerator (P p Q g d q q₁ v w : V3) (x ε : ℝ) (hP : P = x • g + p) (hQ : Q = g + q₁) (hq : q₁ = x • d + q) :
    det3 (P - ε • v) Q (g + ε • w) - (ε ^ 2 * det3 g v w - ε * x * det3 g v d) = det3 p q₁ g + ε * (x * det3 g q₁ w + det3 p g w + det3 p q₁ w) - ε * det3 v q g - ε ^ 2 * det3 v q₁ w := by
  subst hP hQ hq
  simp only [det3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem distance_sq (g p v : V3) (x ε : ℝ) (hv : nsq v = 1) (hn : dot3 g v = 0) : nsq (x • g + p - ε • v) - (nsq g * x ^ 2 + ε ^ 2) = nsq p + 2 * x * dot3 g p - 2 * ε * dot3 p v := by
  simp only [nsq, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination ε ^ 2 * hv - 2 * ε * x * hn

namespace Ribbon

variable {γ v : ℝ → V3} (R : Ribbon γ v)
include R

theorem d1_smooth : ContDiff ℝ 2 (deriv γ) := by
  have := R.smooth; rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv] at this; exact this.2.2
theorem d2_smooth : ContDiff ℝ 1 (deriv (deriv γ)) := by
  have := R.d1_smooth; rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at this; exact this.2.2
theorem d3_cont : Continuous (deriv (deriv (deriv γ))) := R.d2_smooth.continuous_deriv le_rfl
theorem dv_cont : Continuous (deriv v) := R.edge.continuous_deriv le_rfl

/-- One constant for everything. -/
theorem constant : ∃ K, 1 ≤ K ∧ (∀ t, ‖deriv γ t‖ ≤ K) ∧ (∀ t, ‖deriv (deriv γ) t‖ ≤ K) ∧ (∀ t, ‖v t‖ ≤ K) ∧ (∀ t, ‖deriv v t‖ ≤ K) ∧
    (∀ u x, ‖γ (u + x) - γ u - x • deriv γ u‖ ≤ K * x ^ 2) ∧ (∀ u x, ‖deriv γ (u + x) - deriv γ u‖ ≤ K * |x|) ∧ ∀ u x, ‖deriv γ (u + x) - deriv γ u - x • deriv (deriv γ) u‖ ≤ K * x ^ 2 := by
  have c1 := deriv_periodic R.closed₁
  have c2 := deriv_periodic c1
  obtain ⟨M₁, m₁, h₁⟩ := bounded R.d1_smooth.continuous c1
  obtain ⟨M₂, m₂, h₂⟩ := bounded R.d2_smooth.continuous c2
  obtain ⟨M₃, m₃, h₃⟩ := bounded R.d3_cont (deriv_periodic c2)
  obtain ⟨M₄, m₄, h₄⟩ := bounded R.edge.continuous R.closed₂
  obtain ⟨M₅, m₅, h₅⟩ := bounded R.dv_cont (deriv_periodic R.closed₂)
  refine ⟨1 + M₁ + M₂ + M₃ + M₄ + M₅, by linarith, fun t => (h₁ t).trans (by linarith), fun t => (h₂ t).trans (by linarith), fun t => (h₄ t).trans (by linarith), fun t => (h₅ t).trans (by linarith),
    fun u x => ((taylor₁ (R.smooth.of_le (by norm_num)) h₂ u x).1).trans (by gcongr; linarith), fun u x => ((taylor₁ (R.smooth.of_le (by norm_num)) h₂ u x).2).trans (by gcongr; linarith), fun u x => ((taylor₁ R.d1_smooth h₃ u x).1).trans (by gcongr; linarith)⟩

/-- The curve does not come back near itself: its chords are not much shorter than its arcs. -/
theorem chord : ∃ c > 0, ∀ u x, |x| ≤ Real.pi → c * x ^ 2 ≤ nsq (γ (u + x) - γ u) := by
  obtain ⟨K, K1, -, -, -, -, t1, -, -⟩ := R.constant
  have sc : Continuous fun u => ‖deriv γ u‖ := R.d1_smooth.continuous.norm
  obtain ⟨s, hs, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_forall_le' sc.continuousOn (a := 0) fun u _ => norm_pos_iff.2 (R.moving u)
  have hs' : ∀ u, s ≤ ‖deriv γ u‖ := fun u => by obtain ⟨w, hw, e⟩ := back (deriv_periodic R.closed₁) u; rw [e]; exact hm w hw
  let η : ℝ := s / (2 * K)
  have hη : 0 < η := by positivity
  have nn : ∀ w : V3, ‖w‖ ^ 2 ≤ nsq w := fun w => by rw [← len_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_len w) 2
  -- away from the point
  have fc : Continuous fun p : ℝ × ℝ => nsq (γ (p.1 + p.2) - γ p.1) := by
    have : Continuous nsq := by unfold nsq; fun_prop
    exact this.comp ((R.smooth.continuous.comp (continuous_fst.add continuous_snd)).sub (R.smooth.continuous.comp continuous_fst))
  have hC : IsCompact ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-Real.pi) Real.pi) ∩ {p : ℝ × ℝ | η ≤ |p.2|}) := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_snd.abs)
  obtain ⟨m, hm0, hmin⟩ := hC.exists_forall_le' fc.continuousOn (a := 0) fun p hp => by
    refine nsq_pos (sub_ne_zero.2 fun e => ?_)
    obtain ⟨n, hn⟩ := R.simple _ _ e
    have h2 : p.2 = n * (2 * Real.pi) := by linarith
    have b := abs_le.2 hp.1.2
    have h3 : η ≤ |p.2| := hp.2
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at b h3
    have k : |(n : ℝ)| < 1 := by nlinarith [abs_nonneg (n : ℝ), Real.pi_pos]
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast k)
    rw [this] at h3; simp at h3; linarith
  refine ⟨min (s ^ 2 / 4) (m / Real.pi ^ 2), lt_min (by positivity) (by have := Real.pi_pos; positivity), fun u x hx => ?_⟩
  by_cases h : |x| < η
  · -- close to the point the curve is straight
    have a := t1 u x
    have b := norm_sub_norm_le (x • deriv γ u) (-(γ (u + x) - γ u - x • deriv γ u))
    rw [norm_neg, sub_neg_eq_add, add_sub_cancel, norm_smul, Real.norm_eq_abs] at b
    have c : |x| * (s / 2) ≤ ‖γ (u + x) - γ u‖ := by
      have k1 : |x| * s ≤ |x| * ‖deriv γ u‖ := by gcongr; exact hs' u
      have k2 : K * x ^ 2 ≤ |x| * (s / 2) := by
        rw [← sq_abs]
        have : K * |x| ≤ s / 2 := by have := h.le; rw [le_div_iff₀ (by positivity)] at this; linarith
        nlinarith [abs_nonneg x]
      linarith
    calc min (s ^ 2 / 4) (m / Real.pi ^ 2) * x ^ 2 ≤ s ^ 2 / 4 * x ^ 2 := by gcongr; exact min_le_left _ _
      _ = (|x| * (s / 2)) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ ‖γ (u + x) - γ u‖ ^ 2 := by gcongr
      _ ≤ _ := nn _
  · obtain ⟨w, hw, e⟩ := back (γ := fun u => γ (u + x) - γ u) (fun u => by rw [show u + 2 * Real.pi + x = u + x + 2 * Real.pi by ring, R.closed₁, R.closed₁]) u
    have k := hmin (w, x) ⟨⟨hw, abs_le.1 hx⟩, not_lt.1 h⟩
    rw [e]
    refine le_trans ?_ k
    calc min (s ^ 2 / 4) (m / Real.pi ^ 2) * x ^ 2 ≤ m / Real.pi ^ 2 * Real.pi ^ 2 := by
          have : x ^ 2 ≤ Real.pi ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
          gcongr; exact min_le_right _ _
      _ = m := by have := Real.pi_pos; field_simp

/-- **The element of a thin band is its core up to a bounded part**, and the edges stay apart. -/
theorem close : ∃ ε₀ > 0, ∃ m > 0, ∃ C, ∀ ε u x, 0 < ε → ε ≤ ε₀ → |x| ≤ Real.pi → m * (x ^ 2 + ε ^ 2) ≤ nsq (γ (u + x) - band γ v ε u) ∧ |elem γ v ε u x - core γ v ε u x| ≤ C := by
  obtain ⟨K, K1, g1, g2, v1, v2, t1, t2, t3⟩ := R.constant
  obtain ⟨c, hc, hch⟩ := R.chord
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have K0 : 0 < K := by linarith
  let m : ℝ := min (c / 2) 1
  have hm : 0 < m := lt_min (by positivity) one_pos
  let ε₀ : ℝ := min 1 (c / (12 * K ^ 2))
  have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
  -- the constants of the three estimates
  let C₁ : ℝ := 100 * K ^ 3
  let C₂ : ℝ := 12 * K ^ 3
  let C₃ : ℝ := 36 * K ^ 2
  refine ⟨ε₀, hε₀, m, hm, C₁ / √m ^ 3 + 2 * C₂ * C₃ / √m ^ 5, fun ε u x hε hεε hx => ?_⟩
  have e1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have e2 : ε * (12 * K ^ 2) ≤ c := by have := hεε.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  set g := deriv γ u with hg
  set d := deriv (deriv γ) u with hd
  set p := γ (u + x) - γ u - x • g with hp
  set q₁ := deriv γ (u + x) - g with hq₁
  set q := deriv γ (u + x) - g - x • d with hq
  have np : ‖p‖ ≤ K * x ^ 2 := t1 u x
  have nq₁ : ‖q₁‖ ≤ K * |x| := t2 u x
  have nq : ‖q‖ ≤ K * x ^ 2 := t3 u x
  have x4 : |x| ≤ 4 := hx.trans hπ4
  have x0 := abs_nonneg x
  -- the distance from the meeting of the two edges
  set ρ := √(x ^ 2 + ε ^ 2) with hρd
  have ρ2 : ρ ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have xρ : |x| ≤ ρ := Real.abs_le_sqrt (by linarith [sq_nonneg ε])
  have ερ : ε ≤ ρ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
  have x2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have er : γ (u + x) - band γ v ε u = x • g + p - ε • v u := by rw [band, hp]; abel
  have epv : |dot3 p (v u)| ≤ 3 * K ^ 2 * x ^ 2 := (dot3_le _ _).trans (by
    calc 3 * (‖p‖ * ‖v u‖) ≤ 3 * (K * x ^ 2 * K) := by gcongr; exact v1 u
      _ = 3 * K ^ 2 * x ^ 2 := by ring)
  -- the edges stay apart
  have low : m * (x ^ 2 + ε ^ 2) ≤ nsq (γ (u + x) - band γ v ε u) := by
    have k := hch u x hx
    have e : nsq (γ (u + x) - band γ v ε u) = nsq (γ (u + x) - γ u) + ε ^ 2 - 2 * ε * dot3 p (v u) := by
      have n := R.normal u
      have w := R.unit u
      rw [er, show γ (u + x) - γ u = x • g + p by rw [hp]; abel]
      simp only [nsq, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hg] at *
      linear_combination ε ^ 2 * w - 2 * ε * x * n
    have a := (abs_le.1 epv).2
    have b : 2 * ε * dot3 p (v u) ≤ c / 2 * x ^ 2 := by
      calc 2 * ε * dot3 p (v u) ≤ 2 * ε * (3 * K ^ 2 * x ^ 2) := by gcongr
        _ = ε * (12 * K ^ 2) / 2 * x ^ 2 := by ring
        _ ≤ c / 2 * x ^ 2 := by gcongr
    have m1 : m ≤ c / 2 := min_le_left _ _
    have m2 : m ≤ 1 := min_le_right _ _
    rw [e]
    nlinarith [sq_nonneg x, sq_nonneg ε]
  refine ⟨low, ?_⟩
  have sm : 0 < √m := Real.sqrt_pos.2 hm
  -- the two distances
  have ha : √m * ρ ≤ √(nsq (γ (u + x) - band γ v ε u)) := by rw [hρd, ← Real.sqrt_mul hm.le]; exact Real.sqrt_le_sqrt low
  have hb : √m * ρ ≤ √(nsq g * x ^ 2 + ε ^ 2) := by
    rw [hρd, ← Real.sqrt_mul hm.le]
    refine Real.sqrt_le_sqrt ?_
    -- the speed is at least the chord constant
    have sp : c ≤ nsq g := by
      have hd : Tendsto (fun h : ℝ => nsq (h⁻¹ • (γ (u + h) - γ u))) (𝓝[≠] 0) (𝓝 (nsq g)) := by
        have cn : Continuous nsq := by unfold nsq; fun_prop
        exact (cn.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 ((R.smooth.differentiable (by norm_num) u).hasDerivAt))
      refine ge_of_tendsto hd ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hπ)] with h h0 hb
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hb
      have h0' : h ≠ 0 := h0
      have k := hch u h hb.le
      rw [show nsq (h⁻¹ • (γ (u + h) - γ u)) = (h⁻¹) ^ 2 * nsq (γ (u + h) - γ u) by simp only [nsq, Pi.smul_apply, smul_eq_mul]; ring]
      calc c = (h⁻¹) ^ 2 * (c * h ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have m1 : m ≤ c / 2 := min_le_left _ _
    have m2 : m ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg x, sq_nonneg ε]
  have hab : |√(nsq (γ (u + x) - band γ v ε u)) ^ 2 - √(nsq g * x ^ 2 + ε ^ 2) ^ 2| ≤ C₃ * ρ ^ 3 := by
    rw [Real.sq_sqrt (nsq_nonneg _), Real.sq_sqrt (by have := nsq_nonneg g; positivity), er, distance_sq g p (v u) x ε (R.unit u) (R.normal u)]
    have a1 : |nsq p| ≤ 12 * K ^ 2 * ρ ^ 3 := by
      rw [abs_of_nonneg (nsq_nonneg _)]
      calc nsq p ≤ 3 * ‖p‖ ^ 2 := nsq_le p
        _ ≤ 3 * (K * x ^ 2) ^ 2 := by gcongr
        _ = 3 * K ^ 2 * (|x| ^ 3 * |x|) := by rw [x2]; ring
        _ ≤ 3 * K ^ 2 * (ρ ^ 3 * 4) := by gcongr
        _ = 12 * K ^ 2 * ρ ^ 3 := by ring
    have a2 : |2 * x * dot3 g p| ≤ 6 * K ^ 2 * ρ ^ 3 := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |x| * |dot3 g p| ≤ 2 * |x| * (3 * (K * (K * x ^ 2))) := by gcongr; exact (dot3_le _ _).trans (by gcongr; exact g1 u)
        _ = 6 * K ^ 2 * |x| ^ 3 := by rw [x2]; ring
        _ ≤ 6 * K ^ 2 * ρ ^ 3 := by gcongr
    have a3 : |2 * ε * dot3 p (v u)| ≤ 6 * K ^ 2 * ρ ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
      calc 2 * ε * |dot3 p (v u)| ≤ 2 * ε * (3 * K ^ 2 * x ^ 2) := by gcongr
        _ = 6 * K ^ 2 * (ε * |x| ^ 2) := by rw [x2]; ring
        _ ≤ 6 * K ^ 2 * (ρ * ρ ^ 2) := by gcongr
        _ = 6 * K ^ 2 * ρ ^ 3 := by ring
    calc _ ≤ |nsq p| + |2 * x * dot3 g p| + |2 * ε * dot3 p (v u)| := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 24 * K ^ 2 * ρ ^ 3 := by linarith
      _ ≤ C₃ * ρ ^ 3 := by simp only [C₃]; gcongr; norm_num
  -- the numerators
  have hN₀ : |ε ^ 2 * turnB γ v u - ε * x * turnA γ v u| ≤ C₂ * ρ ^ 2 := by
    have b1 : |turnB γ v u| ≤ 6 * K ^ 3 := (det3_le _ _ _).trans (by
      calc 6 * (‖deriv γ u‖ * ‖v u‖ * ‖deriv v u‖) ≤ 6 * (K * K * K) := by gcongr; exacts [g1 u, v1 u, v2 u]
        _ = 6 * K ^ 3 := by ring)
    have b2 : |turnA γ v u| ≤ 6 * K ^ 3 := (det3_le _ _ _).trans (by
      calc 6 * (‖deriv γ u‖ * ‖v u‖ * ‖deriv (deriv γ) u‖) ≤ 6 * (K * K * K) := by gcongr; exacts [g1 u, v1 u, g2 u]
        _ = 6 * K ^ 3 := by ring)
    calc _ ≤ |ε ^ 2 * turnB γ v u| + |ε * x * turnA γ v u| := abs_sub _ _
      _ = ε ^ 2 * |turnB γ v u| + ε * |x| * |turnA γ v u| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos (by positivity : 0 < ε ^ 2)]
      _ ≤ ρ ^ 2 * (6 * K ^ 3) + ρ * ρ * (6 * K ^ 3) := by gcongr
      _ = C₂ * ρ ^ 2 := by simp only [C₂]; ring
  have hN : |det3 (γ (u + x) - band γ v ε u) (deriv γ (u + x)) (g + ε • deriv v u) - (ε ^ 2 * turnB γ v u - ε * x * turnA γ v u)| ≤ C₁ * ρ ^ 3 := by
    have E := numerator (γ (u + x) - γ u) p (deriv γ (u + x)) g d q q₁ (v u) (deriv v u) x ε (by rw [hp]; abel) (by rw [hq₁]; abel) (by rw [hq₁, hq]; abel)
    rw [show γ (u + x) - band γ v ε u = γ (u + x) - γ u - ε • v u by rw [band]; abel, turnB, turnA, ← hg, ← hd, E]
    have G := g1 u
    have V := v1 u
    have V' := v2 u
    rw [← hg] at G
    have f1 : |det3 p q₁ g| ≤ 6 * K ^ 3 * ρ ^ 3 := (det3_le _ _ _).trans (by
      calc 6 * (‖p‖ * ‖q₁‖ * ‖g‖) ≤ 6 * (K * x ^ 2 * (K * |x|) * K) := by gcongr
        _ = 6 * K ^ 3 * |x| ^ 3 := by rw [x2]; ring
        _ ≤ _ := by gcongr)
    have f2 : |ε * (x * det3 g q₁ (deriv v u) + det3 p g (deriv v u) + det3 p q₁ (deriv v u))| ≤ 36 * K ^ 3 * ρ ^ 3 := by
      have h1 : |x * det3 g q₁ (deriv v u)| ≤ 6 * K ^ 3 * |x| ^ 2 := by
        rw [abs_mul]
        calc |x| * |det3 g q₁ (deriv v u)| ≤ |x| * (6 * (K * (K * |x|) * K)) := by gcongr; exact (det3_le _ _ _).trans (by gcongr)
          _ = _ := by ring
      have h2 : |det3 p g (deriv v u)| ≤ 6 * K ^ 3 * |x| ^ 2 := (det3_le _ _ _).trans (by
        calc 6 * (‖p‖ * ‖g‖ * ‖deriv v u‖) ≤ 6 * (K * x ^ 2 * K * K) := by gcongr
          _ = _ := by rw [x2]; ring)
      have h3 : |det3 p q₁ (deriv v u)| ≤ 24 * K ^ 3 * |x| ^ 2 := (det3_le _ _ _).trans (by
        calc 6 * (‖p‖ * ‖q₁‖ * ‖deriv v u‖) ≤ 6 * (K * x ^ 2 * (K * |x|) * K) := by gcongr
          _ ≤ 6 * (K * x ^ 2 * (K * 4) * K) := by gcongr
          _ = _ := by rw [x2]; ring)
      rw [abs_mul, abs_of_pos hε]
      calc ε * |x * det3 g q₁ (deriv v u) + det3 p g (deriv v u) + det3 p q₁ (deriv v u)| ≤ ε * (36 * K ^ 3 * |x| ^ 2) := by
            gcongr
            exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith)
        _ ≤ ρ * (36 * K ^ 3 * ρ ^ 2) := by gcongr
        _ = _ := by ring
    have f3 : |ε * det3 (v u) q g| ≤ 6 * K ^ 3 * ρ ^ 3 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |det3 (v u) q g| ≤ ε * (6 * (K * (K * x ^ 2) * K)) := by gcongr; exact (det3_le _ _ _).trans (by gcongr)
        _ = 6 * K ^ 3 * (ε * |x| ^ 2) := by rw [x2]; ring
        _ ≤ 6 * K ^ 3 * (ρ * ρ ^ 2) := by gcongr
        _ = _ := by ring
    have f4 : |ε ^ 2 * det3 (v u) q₁ (deriv v u)| ≤ 6 * K ^ 3 * ρ ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2)]
      calc ε ^ 2 * |det3 (v u) q₁ (deriv v u)| ≤ ε ^ 2 * (6 * (K * (K * |x|) * K)) := by gcongr; exact (det3_le _ _ _).trans (by gcongr)
        _ = 6 * K ^ 3 * (ε ^ 2 * |x|) := by ring
        _ ≤ 6 * K ^ 3 * (ρ ^ 2 * ρ) := by gcongr
        _ = _ := by ring
    have f0 : 0 ≤ K ^ 3 * ρ ^ 3 := by positivity
    calc _ ≤ |det3 p q₁ g| + |ε * (x * det3 g q₁ (deriv v u) + det3 p g (deriv v u) + det3 p q₁ (deriv v u))| + |ε * det3 (v u) q g| + |ε ^ 2 * det3 (v u) q₁ (deriv v u)| :=
          (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ C₁ * ρ ^ 3 := by simp only [C₁]; linarith
  exact quot_close hρ sm (by positivity) hN hN₀ ha hb hab

end Ribbon

end RH.HopfLink
