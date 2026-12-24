import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Walls
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The mixmaster flow toward the singularity: velocities and volume

`Flow b v t₀`: `b` solves the mixmaster system on `t < t₀`, `v = b'`, and the volume `e^(∑ b)` grows, `expan = ∑ v > 0`; the
singularity is at `t → −∞`. With `S = ∑ b`, `P = ∑ v`, `V = wallPot b`:

* `pot_ge`, `pot_le`: `−(3/2) e^(4S/3) ≤ V ≤ (2/3) P²`.
* `hasDerivAt_expan`: `P' = V`. `lu_mono`: `lu = log (e^(4S/3)/P²)` is increasing.
* `velocity_bound`: before a time `T` the velocities are at most a constant times `P(T)`.
* `sumB_tendsto`: `S → −∞` as `t → −∞`.

On the proof path: these are the bounds under which the rescaled solutions converge to billiard paths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.GravityLaw.Kasner (differentiableAt_deriv)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. Flows -/

/-- A function with nonnegative derivative on `t < t₀` is increasing there. -/
theorem mono_of_deriv {f f' : ℝ → ℝ} {s t t₀ : ℝ} (hf : ∀ r < t₀, HasDerivAt f (f' r) r)
    (hst : s ≤ t) (ht : t < t₀) (h0 : ∀ r ∈ Ioo s t, 0 ≤ f' r) : f s ≤ f t := by
  have h1 : MonotoneOn f (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun r hr => (hf r (hr.2.trans_lt ht)).continuousAt.continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr
      exact (hf r (hr.2.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      rw [(hf r (hr.2.trans ht)).deriv]; exact h0 r hr
  exact h1 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

/-- `∑ b`, the logarithm of the volume. -/
def sumB (b : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := b 0 t + b 1 t + b 2 t

/-- `∑ b'`, the expansion. -/
def expan (v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := v 0 t + v 1 t + v 2 t

/-- The potential along the path. -/
def pot (b : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := wallPot fun k => b k t

/-- `log (e^(4S/3)/P²)`. -/
def lu (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := 4 / 3 * sumB b t - 2 * log (expan v t)

/-- A solution of the mixmaster system on `t < t₀` with velocities `v`, whose volume grows with `t`. -/
structure Flow (b v : Fin 3 → ℝ → ℝ) (t₀ : ℝ) : Prop where
  d1 : ∀ t < t₀, ∀ i, HasDerivAt (b i) (v i t) t
  d2 : ∀ t < t₀, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t
  con : ∀ t < t₀, dewitt (fun i => v i t) + pot b t = 0
  pos : ∀ t < t₀, 0 < expan v t

/-- A mixmaster solution of class `C²` with growing volume is a flow. -/
theorem IsMixmaster.flow {b : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
    (h : IsMixmaster b (Iio t₀)) (hpos : ∀ t < t₀, 0 < ∑ i, deriv (b i) t) : Flow b (fun i => deriv (b i)) t₀ where
  d1 t ht i := (((hb i).contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  d2 t ht i := by
    rw [← (h t ht).2 i]
    exact (differentiableAt_deriv ((hb i).contDiffAt (isOpen_Iio.mem_nhds ht))).hasDerivAt
  con t ht := (h t ht).1
  pos t ht := by simpa [expan, Fin.sum_univ_three] using hpos t ht

/-- Relabelling the axes keeps flows. -/
theorem Flow.relabel {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) (σ : Equiv.Perm (Fin 3)) :
    Flow (fun i => b (σ i)) (fun i => v (σ i)) t₀ where
  d1 t ht i := h.d1 t ht (σ i)
  d2 t ht i := by
    rw [wallForce_relabel σ fun k => b k t]
    exact h.d2 t ht (σ i)
  con t ht := by
    rw [dewitt_relabel σ fun i => v i t, pot, wallPot_relabel σ fun k => b k t]; exact h.con t ht
  pos t ht := by
    have := Equiv.sum_comp σ fun i => v i t
    simp only [Fin.sum_univ_three] at this
    rw [expan, this]; exact h.pos t ht

theorem sumB_relabel (b : Fin 3 → ℝ → ℝ) (σ : Equiv.Perm (Fin 3)) (t : ℝ) : sumB (fun i => b (σ i)) t = sumB b t := by
  have := Equiv.sum_comp σ fun i => b i t
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
  exact this

theorem lu_relabel (b v : Fin 3 → ℝ → ℝ) (σ : Equiv.Perm (Fin 3)) (t : ℝ) :
    lu (fun i => b (σ i)) (fun i => v (σ i)) t = lu b v t := by
  have := sumB_relabel v σ t
  rw [lu, lu, sumB_relabel]
  unfold expan
  unfold sumB at this
  rw [this]

/-! ## 2. Bounds of the potential -/

theorem schur {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2)) * (x + y + z) ≤ 9 * (x * y * z) := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;> rcases le_total x z with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg hx.le (sq_nonneg (y - z)),
      mul_nonneg hy.le (sq_nonneg (x - z)), mul_nonneg hz.le (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)),
      mul_nonneg hx.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3)),
      mul_nonneg hy.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)),
      mul_nonneg hz.le (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)),
      mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (x - y)), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (y - z)),
      mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (x - z))]

theorem quad_ge {x y z g : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hg : 0 < g) (h : g ^ 3 = x * y * z) :
    -(3 / 2) * g ^ 2 ≤ 1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x) := by
  have h1 := schur hx hy hz
  have h2 : 3 * g ≤ x + y + z := by
    have h3 : (3 * g) ^ 3 ≤ (x + y + z) ^ 3 := by
      rw [mul_pow, h]
      nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (x - z)),
        mul_nonneg hz.le (sq_nonneg (x - y)), mul_nonneg (add_pos (add_pos hx hy) hz).le (sq_nonneg (x - y)),
        mul_nonneg (add_pos (add_pos hx hy) hz).le (sq_nonneg (y - z)),
        mul_nonneg (add_pos (add_pos hx hy) hz).le (sq_nonneg (x - z))]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  rw [← h] at h1
  set X := 2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2) with hX
  have h4 : X ≤ 3 * g ^ 2 := by
    rcases le_or_gt X 0 with h5 | h5
    · exact h5.trans (by positivity)
    · have h6 : X * (3 * g) ≤ 9 * g ^ 3 := (mul_le_mul_of_nonneg_left h2 h5.le).trans h1
      have h7 : (3 * g) * X ≤ (3 * g) * (3 * g ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h7 (by positivity)
  linarith

/-- **`V ≥ −(3/2) e^(4S/3)`.** -/
theorem pot_ge (b : Fin 3 → ℝ → ℝ) (t : ℝ) : -(3 / 2) * exp (4 / 3 * sumB b t) ≤ pot b t := by
  have h : exp (2 / 3 * sumB b t) ^ 3 = exp (2 * b 0 t) * exp (2 * b 1 t) * exp (2 * b 2 t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, sumB]; congr 1; push_cast; ring
  have h1 := quad_ge (Real.exp_pos (2 * b 0 t)) (Real.exp_pos (2 * b 1 t)) (Real.exp_pos (2 * b 2 t))
    (Real.exp_pos _) h
  have h2 : exp (2 / 3 * sumB b t) ^ 2 = exp (4 / 3 * sumB b t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h1
  rw [pot, wallPot_eq]
  exact h1

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

/-- The constraint: `v₀² + v₁² + v₂² = P² − V`. -/
theorem Flow.sum_sq {t : ℝ} (ht : t < t₀) : v 0 t ^ 2 + v 1 t ^ 2 + v 2 t ^ 2 = expan v t ^ 2 - pot b t := by
  have h1 := h.con t ht
  simp only [dewitt, Fin.sum_univ_three] at h1
  rw [expan]
  linarith

/-- **`V ≤ (2/3) P²`.** -/
theorem Flow.pot_le {t : ℝ} (ht : t < t₀) : pot b t ≤ 2 / 3 * expan v t ^ 2 := by
  have h1 := h.sum_sq ht
  have h2 : expan v t ^ 2 ≤ 3 * (v 0 t ^ 2 + v 1 t ^ 2 + v 2 t ^ 2) := by
    rw [expan]
    nlinarith [sq_nonneg (v 0 t - v 1 t), sq_nonneg (v 1 t - v 2 t), sq_nonneg (v 0 t - v 2 t)]
  linarith

theorem Flow.hasDerivAt_sumB {t : ℝ} (ht : t < t₀) : HasDerivAt (sumB b) (expan v t) t :=
  ((h.d1 t ht 0).add (h.d1 t ht 1)).add (h.d1 t ht 2)

/-- **`P' = V`.** -/
theorem Flow.hasDerivAt_expan {t : ℝ} (ht : t < t₀) : HasDerivAt (expan v) (pot b t) t := by
  have h1 : HasDerivAt (expan v) _ t := ((h.d2 t ht 0).add (h.d2 t ht 1)).add (h.d2 t ht 2)
  refine h1.congr_deriv ?_
  rw [pot, wallPot_eq, wallForce_zero, wallForce_one, wallForce_two]
  ring

theorem Flow.hasDerivAt_lu {t : ℝ} (ht : t < t₀) :
    HasDerivAt (lu b v) (4 / 3 * expan v t - 2 * (pot b t / expan v t)) t :=
  ((h.hasDerivAt_sumB ht).const_mul _).sub (((h.hasDerivAt_expan ht).log (h.pos t ht).ne').const_mul _)

theorem Flow.sumB_mono {s t : ℝ} (hst : s ≤ t) (ht : t < t₀) : sumB b s ≤ sumB b t :=
  mono_of_deriv (fun _ hr => h.hasDerivAt_sumB hr) hst ht fun r hr => (h.pos r (hr.2.trans ht)).le

theorem Flow.lu_mono {s t : ℝ} (hst : s ≤ t) (ht : t < t₀) : lu b v s ≤ lu b v t := by
  refine mono_of_deriv (fun _ hr => h.hasDerivAt_lu hr) hst ht fun r hr => ?_
  have hr' := hr.2.trans ht
  have hP := h.pos r hr'
  have h1 := h.pot_le hr'
  have h2 : pot b r / expan v r ≤ 2 / 3 * expan v r := by rw [div_le_iff₀ hP]; linarith
  linarith

/-- `e^(4S/3) = e^(lu) P²`. -/
theorem Flow.exp_lu {t : ℝ} (ht : t < t₀) : exp (4 / 3 * sumB b t) = exp (lu b v t) * expan v t ^ 2 := by
  have hP := h.pos t ht
  have h1 : expan v t ^ 2 = exp (2 * log (expan v t)) := by
    rw [two_mul, Real.exp_add, Real.exp_log hP, sq]
  rw [h1, ← Real.exp_add, lu]; congr 1; ring

/-- **`P² + (9/4) e^(4S/3)` is increasing.** -/
theorem Flow.energy_mono {s t : ℝ} (hst : s ≤ t) (ht : t < t₀) :
    expan v s ^ 2 + 9 / 4 * exp (4 / 3 * sumB b s) ≤ expan v t ^ 2 + 9 / 4 * exp (4 / 3 * sumB b t) := by
  refine mono_of_deriv (f := fun r => expan v r ^ 2 + 9 / 4 * exp (4 / 3 * sumB b r))
    (f' := fun r => expan v r * (2 * pot b r + 3 * exp (4 / 3 * sumB b r))) (fun r hr => ?_) hst ht fun r hr => ?_
  · have h1 := ((h.hasDerivAt_expan hr).fun_pow 2).fun_add
      ((((h.hasDerivAt_sumB hr).const_mul (4 / 3)).exp).const_mul (9 / 4))
    exact h1.congr_deriv (by push_cast; ring)
  · have h1 := pot_ge b r
    exact mul_nonneg (h.pos r (hr.2.trans ht)).le (by linarith)

/-- **The velocities before `T` are at most a constant times `P(T)`.** -/
theorem Flow.velocity_bound {s T : ℝ} (hs : s ≤ T) (hT : T < t₀) :
    v 0 s ^ 2 + v 1 s ^ 2 + v 2 s ^ 2 ≤ (1 + 9 / 4 * exp (lu b v T)) * expan v T ^ 2 := by
  have h1 := h.sum_sq (hs.trans_lt hT)
  have h2 := h.energy_mono hs hT
  have h3 := pot_ge b s
  rw [h.exp_lu hT] at h2
  have h4 := (Real.exp_pos (4 / 3 * sumB b s)).le
  nlinarith

/-- **The volume tends to `0`**: `S → −∞` as `t → −∞`. -/
theorem Flow.sumB_tendsto : Tendsto (sumB b) atBot atBot := by
  rw [tendsto_atBot]
  by_contra hc
  push Not at hc
  obtain ⟨M, hM⟩ := hc
  -- then `S > M` at all earlier times
  set t₁ := t₀ - 1 with ht₁
  have ht₁' : t₁ < t₀ := by linarith
  have hlow : ∀ t < t₀, M < sumB b t := by
    intro t ht
    by_contra h1
    push Not at h1
    exact hM (eventually_atBot.2 ⟨t, fun s hs => not_lt.2 ((h.sumB_mono hs ht).trans h1)⟩)
  -- so `P` is bounded below
  set c := exp ((4 / 3 * M - lu b v t₁) / 2) with hc
  have hcpos : 0 < c := Real.exp_pos _
  have hP : ∀ t ≤ t₁, c ≤ expan v t := by
    intro t ht
    have ht' := ht.trans_lt ht₁'
    have h1 := h.lu_mono ht ht₁'
    have h2 := hlow t ht'
    rw [← Real.exp_log (h.pos t ht'), hc]
    apply Real.exp_le_exp.2
    have : lu b v t = 4 / 3 * sumB b t - 2 * log (expan v t) := rfl
    linarith
  set t := t₁ - (sumB b t₁ - M) / c with ht
  have hd : 0 < sumB b t₁ - M := sub_pos.2 (hlow t₁ ht₁')
  have htt : t ≤ t₁ := by
    have : 0 < (sumB b t₁ - M) / c := div_pos hd hcpos
    linarith
  have h3 : sumB b t - c * t ≤ sumB b t₁ - c * t₁ := by
    refine mono_of_deriv (f := fun r => sumB b r - c * r) (f' := fun r => expan v r - c) (fun r hr => ?_) htt ht₁'
      fun r hr => sub_nonneg.2 (hP r hr.2.le)
    have h4 := (h.hasDerivAt_sumB hr).fun_sub ((hasDerivAt_id' r).const_mul c)
    simpa using h4
  have h5 : c * (t₁ - t) = sumB b t₁ - M := by rw [ht]; field_simp; ring
  have h6 := hlow t (htt.trans_lt ht₁')
  nlinarith

end

end RH.GravityLaw.BianchiNine
