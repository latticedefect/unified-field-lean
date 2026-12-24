import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Flow

/-!
# The mixmaster flow toward the singularity: the scale factors

For a `Flow b v t₀`, `S = ∑ b`, `P = ∑ b'`, `eᵢ = e^(2 bᵢ)`, `nᵢ = eᵢ/P`:

* `Flow.lu_decay`: `log (e^(4S/3)/P²) ≤ C + c S` with `c > 0`: the product `n₀ n₁ n₂` tends to `0` at least as fast as a power of the
  volume. The proof is the function `−∑ vᵢ eᵢ/(P ∑ e)`, whose derivative in the time `S` is `≥ 5/9 − B Σ²`, `Σ²` the shear.
* `Flow.scale_bound`: for every `ε > 0`, `log nᵢ ≤ C + ε |S|`: no scale factor grows at a positive rate toward the singularity.

On the proof path: these put every limit of rescaled solutions inside the three walls `βᵢ ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. The product of the scale factors -/

theorem decay_ineq_aux {z q w r κ : ℝ} (hz0 : 0 ≤ z) (hw0 : 0 ≤ w) (hwq : w + q ^ 2 ≤ z) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hzκ : z ≤ 2 / 3 + κ) :
    5 / 9 ≤ 8 / 9 + (5 + κ) * z - 4 / 3 * z + 2 / 3 * q - z * q + r - 2 * w := by
  have hq2 : q ^ 2 ≤ z := by linarith
  have hwz : w ≤ z := by linarith [sq_nonneg q]
  have h3 : -(1 / 3) - z / 3 ≤ 2 / 3 * q := by linarith [sq_nonneg (q + 1), (by ring : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1)]
  have h4 : z * q ≤ z * ((1 + z) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (q - 1), (by ring : (q - 1) ^ 2 = q ^ 2 - 2 * q + 1)]) hz0
  have h5 : z * ((1 + z) / 2) ≤ z * ((5 / 3 + κ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hz0
  have h6 : 0 ≤ κ * z := mul_nonneg hκ hz0
  have h7 : z * ((5 / 3 + κ) / 2) = 5 / 6 * z + κ * z / 2 := by ring
  linarith

/-- The inequality behind the decay of the product, in normalised variables: `sᵢ = vᵢ/P`, `aᵢ = eᵢ/∑ e`, `V = V/P²`. -/
theorem decay_ineq {s0 s1 s2 a0 a1 a2 V r κ : ℝ} (hs : s0 + s1 + s2 = 1) (ha : a0 + a1 + a2 = 1) (h0 : 0 ≤ a0)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (hc : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1 - V) (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hV : -κ ≤ V) :
    5 / 9 ≤ (5 + κ) / 2 * (4 / 3 - 2 * V) + (V + r - 2 * (s0 ^ 2 * a0 + s1 ^ 2 * a1 + s2 ^ 2 * a2) +
      V * (s0 * a0 + s1 * a1 + s2 * a2) + 2 * (s0 * a0 + s1 * a1 + s2 * a2) ^ 2) := by
  set m := s0 * a0 + s1 * a1 + s2 * a2 with hm
  set z := 2 / 3 - V with hz
  set w := s0 ^ 2 * a0 + s1 ^ 2 * a1 + s2 ^ 2 * a2 - m ^ 2 with hw
  have hzz : (s0 - 1 / 3) ^ 2 + (s1 - 1 / 3) ^ 2 + (s2 - 1 / 3) ^ 2 = z := by
    rw [hz]; linear_combination hc - 2 / 3 * hs
  have hz0 : 0 ≤ z := by rw [← hzz]; positivity
  have ha0 : a0 ≤ 1 := by linarith
  have ha1 : a1 ≤ 1 := by linarith
  have ha2 : a2 ≤ 1 := by linarith
  -- the weighted variance and the square of the mean, against `z`
  have hvar : w + (m - 1 / 3) ^ 2 = a0 * (s0 - 1 / 3) ^ 2 + a1 * (s1 - 1 / 3) ^ 2 + a2 * (s2 - 1 / 3) ^ 2 := by
    rw [hw, hm]; linear_combination (-1 / 9 : ℝ) * ha
  have hle : a0 * (s0 - 1 / 3) ^ 2 + a1 * (s1 - 1 / 3) ^ 2 + a2 * (s2 - 1 / 3) ^ 2 ≤ z := by
    rw [← hzz]
    nlinarith [mul_nonneg (sub_nonneg.2 ha0) (sq_nonneg (s0 - 1 / 3)),
      mul_nonneg (sub_nonneg.2 ha1) (sq_nonneg (s1 - 1 / 3)), mul_nonneg (sub_nonneg.2 ha2) (sq_nonneg (s2 - 1 / 3))]
  have hw0 : 0 ≤ w := by
    have e : w = a0 * a1 * (s0 - s1) ^ 2 + a1 * a2 * (s1 - s2) ^ 2 + a2 * a0 * (s2 - s0) ^ 2 := by
      rw [hw, hm]
      linear_combination (-(s0 ^ 2 * a0 + s1 ^ 2 * a1 + s2 ^ 2 * a2)) * ha
    rw [e]; positivity
  set q := m - 1 / 3 with hq
  have e : (5 + κ) / 2 * (4 / 3 - 2 * V) + (V + r - 2 * (s0 ^ 2 * a0 + s1 ^ 2 * a1 + s2 ^ 2 * a2) +
      V * m + 2 * m ^ 2) = 8 / 9 + (5 + κ) * z - 4 / 3 * z + 2 / 3 * q - z * q + r - 2 * w := by
    rw [hw, hq, hz]; ring
  rw [e]
  exact decay_ineq_aux hz0 hw0 (by linarith) hr hκ (by rw [hz]; linarith)

/-- `∑ vᵢ eᵢ/(P ∑ e)`. -/
def tilt (b v : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  (v 0 t * exp (2 * b 0 t) + v 1 t * exp (2 * b 1 t) + v 2 t * exp (2 * b 2 t)) /
    (expan v t * (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.hasDerivAt_e {t : ℝ} (ht : t < t₀) (i : Fin 3) :
    HasDerivAt (fun t => exp (2 * b i t)) (2 * v i t * exp (2 * b i t)) t := by
  have h1 := ((h.d1 t ht i).const_mul 2).exp
  exact h1.congr_deriv (by ring)

/-- `V/P² ≥ −(3/2) e^(lu t₁)` before `t₁`. -/
theorem Flow.pot_div_ge {t t₁ : ℝ} (ht : t ≤ t₁) (ht₁ : t₁ < t₀) :
    -(3 / 2 * exp (lu b v t₁)) ≤ pot b t / expan v t ^ 2 := by
  have hP := h.pos t (ht.trans_lt ht₁)
  rw [le_div_iff₀ (by positivity)]
  have h1 := pot_ge b t
  rw [h.exp_lu (ht.trans_lt ht₁)] at h1
  have h2 : exp (lu b v t) * expan v t ^ 2 ≤ exp (lu b v t₁) * expan v t ^ 2 :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h.lu_mono ht ht₁)) (by positivity)
  linarith

/-- `∑ (vᵢ/P)² = 1 − V/P²`. -/
theorem Flow.sum_sq_div {t : ℝ} (ht : t < t₀) :
    (v 0 t / expan v t) ^ 2 + (v 1 t / expan v t) ^ 2 + (v 2 t / expan v t) ^ 2 = 1 - pot b t / expan v t ^ 2 := by
  have hP := (h.pos t ht).ne'
  have h1 := h.sum_sq ht
  field_simp
  linarith

theorem Flow.tilt_bound {t t₁ : ℝ} (ht : t ≤ t₁) (ht₁ : t₁ < t₀) : |tilt b v t| ≤ 2 + 3 / 2 * exp (lu b v t₁) := by
  have ht' := ht.trans_lt ht₁
  have hP := h.pos t ht'
  have h1 := h.sum_sq_div ht'
  have h2 := h.pot_div_ge ht ht₁
  have e0 := Real.exp_pos (2 * b 0 t)
  have e1 := Real.exp_pos (2 * b 1 t)
  have e2 := Real.exp_pos (2 * b 2 t)
  set κ := 3 / 2 * exp (lu b v t₁)
  have hκ : 0 ≤ κ := by positivity
  have hv : ∀ i, |v i t / expan v t| ≤ 2 + κ := fun i => by
    have h3 : (v i t / expan v t) ^ 2 ≤ 1 + κ := by
      fin_cases i
      · show (v 0 t / expan v t) ^ 2 ≤ _
        nlinarith [sq_nonneg (v 1 t / expan v t), sq_nonneg (v 2 t / expan v t)]
      · show (v 1 t / expan v t) ^ 2 ≤ _
        nlinarith [sq_nonneg (v 0 t / expan v t), sq_nonneg (v 2 t / expan v t)]
      · show (v 2 t / expan v t) ^ 2 ≤ _
        nlinarith [sq_nonneg (v 0 t / expan v t), sq_nonneg (v 1 t / expan v t)]
    exact abs_le_of_sq_le_sq (h3.trans (by nlinarith)) (by linarith)
  have e : tilt b v t = (v 0 t / expan v t * exp (2 * b 0 t) + v 1 t / expan v t * exp (2 * b 1 t) +
      v 2 t / expan v t * exp (2 * b 2 t)) / (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)) := by
    rw [tilt]; field_simp
  have hE : 0 < exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t) := by positivity
  rw [e, abs_le]
  have a0 := abs_le.1 (hv 0)
  have a1 := abs_le.1 (hv 1)
  have a2 := abs_le.1 (hv 2)
  constructor
  · rw [le_div_iff₀ hE]
    nlinarith [mul_le_mul_of_nonneg_right a0.1 e0.le, mul_le_mul_of_nonneg_right a1.1 e1.le,
      mul_le_mul_of_nonneg_right a2.1 e2.le]
  · rw [div_le_iff₀ hE]
    nlinarith [mul_le_mul_of_nonneg_right a0.2 e0.le, mul_le_mul_of_nonneg_right a1.2 e1.le,
      mul_le_mul_of_nonneg_right a2.2 e2.le]

/-- **The Lyapunov function**: `(B/2) lu − tilt` grows at least at the rate `(5/9) P`, `B = 5 + κ`. -/
theorem Flow.decay_deriv {t t₁ : ℝ} (ht : t ≤ t₁) (ht₁ : t₁ < t₀) :
    ∃ d, HasDerivAt (fun r => (5 + 3 / 2 * exp (lu b v t₁)) / 2 * lu b v r - tilt b v r - 5 / 9 * sumB b r) d t ∧
      0 ≤ d := by
  have ht' := ht.trans_lt ht₁
  have hP := h.pos t ht'
  have h1 := h.sum_sq_div ht'
  have h2 := h.pot_div_ge ht ht₁
  have hκ : 0 ≤ 3 / 2 * exp (lu b v t₁) := by positivity
  have hE0 := h.hasDerivAt_e ht' 0
  have hE1 := h.hasDerivAt_e ht' 1
  have hE2 := h.hasDerivAt_e ht' 2
  have f0 := h.d2 t ht' 0
  have f1 := h.d2 t ht' 1
  have f2 := h.d2 t ht' 2
  have e0 := Real.exp_pos (2 * b 0 t)
  have e1 := Real.exp_pos (2 * b 1 t)
  have e2 := Real.exp_pos (2 * b 2 t)
  have hE : 0 < exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t) := by positivity
  have hT : HasDerivAt (tilt b v) _ t := (((f0.fun_mul hE0).fun_add (f1.fun_mul hE1)).fun_add (f2.fun_mul hE2)).fun_div
    ((h.hasDerivAt_expan ht').fun_mul ((hE0.fun_add hE1).fun_add hE2)) (mul_pos hP hE).ne'
  refine ⟨_, (((h.hasDerivAt_lu ht').const_mul _).sub hT).sub ((h.hasDerivAt_sumB ht').const_mul _), ?_⟩
  have hsum : v 0 t / expan v t + v 1 t / expan v t + v 2 t / expan v t = 1 := by
    rw [← add_div, ← add_div]; exact div_self hP.ne'
  have hVeq : pot b t = _ := wallPot_eq fun k => b k t
  have key := decay_ineq (r := 6 * (exp (2 * b 0 t) * exp (2 * b 1 t) * exp (2 * b 2 t)) /
      ((exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)) * expan v t ^ 2)) hsum
    (a0 := exp (2 * b 0 t) / (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))
    (a1 := exp (2 * b 1 t) / (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))
    (a2 := exp (2 * b 2 t) / (exp (2 * b 0 t) + exp (2 * b 1 t) + exp (2 * b 2 t)))
    (by rw [← add_div, ← add_div]; exact div_self hE.ne') (by positivity) (by positivity) (by positivity) h1
    (by positivity) hκ h2
  have key2 := mul_le_mul_of_nonneg_left key hP.le
  rw [← sub_nonneg] at key2
  refine key2.trans_eq ?_
  rw [wallForce_zero, wallForce_one, wallForce_two]
  generalize 3 / 2 * exp (lu b v t₁) = κ
  rw [hVeq]
  generalize exp (2 * b 0 t) = x at *
  generalize exp (2 * b 1 t) = y at *
  generalize exp (2 * b 2 t) = z at *
  have hP' := hP.ne'
  have hE' := hE.ne'
  generalize expan v t = P at *
  field_simp
  ring

/-- **The product of the normalised scale factors decays**: `lu ≤ C + c S` with `c > 0` before `t₁`. -/
theorem Flow.lu_decay {t₁ : ℝ} (ht₁ : t₁ < t₀) : ∃ c > 0, ∃ C, ∀ t ≤ t₁, lu b v t ≤ C + c * sumB b t := by
  set κ := 3 / 2 * exp (lu b v t₁) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set f := fun r => (5 + κ) / 2 * lu b v r - tilt b v r - 5 / 9 * sumB b r with hf
  have hmono : ∀ t ≤ t₁, f t ≤ f t₁ := by
    intro t ht
    have hd : ∀ r ≤ t₁, ∃ d, HasDerivAt f d r ∧ 0 ≤ d := fun r hr => h.decay_deriv hr ht₁
    have h1 : MonotoneOn f (Icc t t₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t t₁) (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_
      · obtain ⟨d, h2, -⟩ := hd r hr.2; exact h2.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hr
        obtain ⟨d, h2, -⟩ := hd r hr.2.le; exact h2.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        obtain ⟨d, h2, h3⟩ := hd r hr.2.le; rw [h2.deriv]; exact h3
    exact h1 (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  refine ⟨10 / 9 / (5 + κ), by positivity, (f t₁ + (2 + κ)) * (2 / (5 + κ)), fun t ht => ?_⟩
  have h1 := hmono t ht
  have h2 := (abs_le.1 (h.tilt_bound ht ht₁)).2
  have h3 : (5 + κ) / 2 * lu b v t ≤ f t₁ + (2 + κ) + 5 / 9 * sumB b t := by
    have : f t = (5 + κ) / 2 * lu b v t - tilt b v t - 5 / 9 * sumB b t := rfl
    linarith
  have h5 : (0 : ℝ) < 5 + κ := by linarith
  have h4 : lu b v t = (5 + κ) / 2 * lu b v t * (2 / (5 + κ)) := by field_simp
  rw [h4]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp
  ring

end

/-! ## 2. A barrier -/

/-- If `Y + ε S` increases while `q > m`, `S` increases, and `|q − Y| ≤ C₀`, then toward the past `q` is at most
`max m (q t₁) + 2 C₀ + ε (S t₁ − S t)`. -/
theorem barrier {q Y S Y' S' : ℝ → ℝ} {t₁ m C₀ ε : ℝ} (hq : ∀ r ≤ t₁, ContinuousAt q r)
    (hY : ∀ r ≤ t₁, HasDerivAt Y (Y' r) r) (hS : ∀ r ≤ t₁, HasDerivAt S (S' r) r) (hS0 : ∀ r ≤ t₁, 0 ≤ S' r)
    (hε : 0 ≤ ε) (hC : ∀ r ≤ t₁, |q r - Y r| ≤ C₀) (hr : ∀ r ≤ t₁, m < q r → 0 ≤ Y' r + ε * S' r) {t : ℝ} (ht : t ≤ t₁) :
    q t ≤ max m (q t₁) + 2 * C₀ + ε * (S t₁ - S t) := by
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (hC t₁ le_rfl)
  have hSm : ∀ s ≤ t₁, S s ≤ S t₁ := fun s hs => by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t₁) (fun r hr => (hS r hr.2).continuousAt.continuousWithinAt)
      (fun r hr => (hS r (interior_subset hr).2).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_) (left_mem_Icc.2 hs) (right_mem_Icc.2 hs) hs
    rw [(hS r (interior_subset hr).2).deriv]; exact hS0 r (interior_subset hr).2
  -- the comparison between `t` and a later time up to which `q > m`
  have key : ∀ s, t ≤ s → s ≤ t₁ → (∀ r ∈ Ioo t s, m < q r) → Y t + ε * S t ≤ Y s + ε * S s := by
    intro s hts hs hm
    have hd : ∀ r ≤ t₁, HasDerivAt (fun r => Y r + ε * S r) (Y' r + ε * S' r) r := fun r hr =>
      (hY r hr).add ((hS r hr).const_mul ε)
    refine monotoneOn_of_deriv_nonneg (f := fun r => Y r + ε * S r) (convex_Icc t s)
      (fun r hr => (hd r (hr.2.trans hs)).continuousAt.continuousWithinAt)
      (fun r hr => (hd r ((interior_subset hr).2.trans hs)).differentiableAt.differentiableWithinAt)
      (fun r hr' => ?_) (left_mem_Icc.2 hts) (right_mem_Icc.2 hts) hts
    have h1 : r ∈ Ioo t s := by rwa [interior_Icc] at hr'
    rw [(hd r (h1.2.le.trans hs)).deriv]
    exact hr r (h1.2.le.trans hs) (hm r h1)
  have hεS : 0 ≤ ε * (S t₁ - S t) := mul_nonneg hε (sub_nonneg.2 (hSm t ht))
  have hfin : ∀ s, t ≤ s → s ≤ t₁ → (∀ r ∈ Ioo t s, m < q r) → q s ≤ max m (q t₁) →
      q t ≤ max m (q t₁) + 2 * C₀ + ε * (S t₁ - S t) := by
    intro s hts hs hm hqs
    have h1 := key s hts hs hm
    have h2 := abs_le.1 (hC t ht)
    have h3 := abs_le.1 (hC s hs)
    have h4 : ε * S s ≤ ε * S t₁ := mul_le_mul_of_nonneg_left (hSm s hs) hε
    linarith
  by_cases hA : ∃ s ∈ Icc t t₁, q s ≤ m
  · set A := Icc t t₁ ∩ q ⁻¹' Iic m with hAdef
    have hAc : IsClosed A := by
      have h1 : ContinuousOn q (Icc t t₁) := fun r hr => (hq r hr.2).continuousWithinAt
      exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hAne : A.Nonempty := by obtain ⟨s, h1, h2⟩ := hA; exact ⟨s, h1, h2⟩
    have hbdd : BddBelow A := ⟨t, fun s hs => hs.1.1⟩
    have hmem := hAc.csInf_mem hAne hbdd
    refine hfin (sInf A) hmem.1.1 hmem.1.2 (fun r hr => ?_) (le_trans hmem.2 (le_max_left _ _))
    by_contra hc
    exact absurd (csInf_le hbdd ⟨⟨hr.1.le, hr.2.le.trans hmem.1.2⟩, not_lt.1 hc⟩) (not_le.2 hr.2)
  · push Not at hA
    exact hfin t₁ ht le_rfl (fun r hr => hA r ⟨hr.1.le, hr.2.le⟩) (le_max_right _ _)

/-! ## 3. Two scale factors together -/

/-- The derivative of `log(n₀ n₁)`, corrected by the oscillation of `n₀ − n₁`, in normalised variables. -/
theorem pair_ineq {s0 s1 s2 x y z V : ℝ} (hs : s0 + s1 + s2 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1 - V)
    (hV : V = 1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x)) :
    -(1 / 2 * z ^ 2 + 1 / 2 * (|(x - y) / (x + y)| * |s0 - s1| * |V|)) ≤
      2 * (s0 + s1) - 2 * V - 1 / 2 * (4 * x * y / (x + y) ^ 2 * (s0 - s1) ^ 2 +
        (x - y) / (x + y) * ((y - x) * (x + y - z)) - (x - y) / (x + y) * (s0 - s1) * V) := by
  have hE : 0 < x + y := add_pos hx hy
  set D := (x - y) / (x + y) with hD
  have hD1 : 4 * x * y / (x + y) ^ 2 = 1 - D ^ 2 := by rw [hD]; field_simp; ring
  have hD2 : D * (x + y) = x - y := by rw [hD]; field_simp
  have hDle : |D| ≤ 1 := by
    rw [hD, abs_div, abs_of_pos hE, div_le_one hE, abs_le]; constructor <;> linarith
  have h1 : -(|D| * |s0 - s1| * |V|) ≤ D * (s0 - s1) * V := by
    rw [← abs_mul, ← abs_mul]; exact neg_abs_le _
  have h2 : D * ((x - y) * z) ≤ (x + y) * z := by
    have h3 : |D * (x - y)| ≤ x + y := by
      rw [abs_mul]
      have h4 : |x - y| ≤ x + y := abs_le.2 ⟨by linarith, by linarith⟩
      calc |D| * |x - y| ≤ 1 * (x + y) := mul_le_mul hDle h4 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc D * ((x - y) * z) = D * (x - y) * z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) hz.le
  rw [hD1]
  have h5 : s2 = 1 - s0 - s1 := by linarith
  have e : 2 * (s0 + s1) - 2 * V - 1 / 2 * ((1 - D ^ 2) * (s0 - s1) ^ 2 + D * ((y - x) * (x + y - z)) -
      D * (s0 - s1) * V) = 3 / 2 * (s0 + s1) ^ 2 + 1 / 2 * D ^ 2 * (s0 - s1) ^ 2 - 1 / 2 * z ^ 2 + (x + y) * z -
        1 / 2 * (D * ((x - y) * z)) + 1 / 2 * (D * (s0 - s1) * V) := by
    have h6 : D * ((y - x) * (x + y - z)) = -(x - y) ^ 2 + D * ((x - y) * z) := by
      linear_combination (-(x - y)) * hD2
    rw [h6]
    rw [h5] at hc
    linear_combination (-1 : ℝ) * hc - hV
  rw [e]
  have h7 : 0 < (x + y) * z := mul_pos hE hz
  have h8 : 0 ≤ 3 / 2 * (s0 + s1) ^ 2 + 1 / 2 * D ^ 2 * (s0 - s1) ^ 2 := by positivity
  linarith

/-- For `n₀ n₁` large the correction is small. -/
theorem pair_small {K W ε : ℝ} (hK : 1 ≤ K) (hW : 0 ≤ W) (hε : 0 < ε) : ∃ M, 1 ≤ M ∧ ∀ s0 s1 s2 x y z V : ℝ,
    0 < x → 0 < y → 0 < z → s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1 - V →
    V = 1 / 2 * (x ^ 2 + y ^ 2 + z ^ 2) - (x * y + y * z + z * x) → V ≤ 1 → 1 - V ≤ K → |V| ≤ K → x * y * z ≤ W →
    M ≤ x * y → 1 / 2 * z ^ 2 + 1 / 2 * (|(x - y) / (x + y)| * |s0 - s1| * |V|) ≤ ε := by
  have hK0 : 0 < K := by linarith
  set c := ε / (2 * K ^ 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + (1 + W) / c ^ 2 + W ^ 2 / ε, ?_, ?_⟩
  · have : 0 ≤ (1 + W) / c ^ 2 + W ^ 2 / ε := by positivity
    linarith
  intro s0 s1 s2 x y z V hx hy hz hs hV hV1 hVK hVa hxyz hM
  have hE : 0 < x + y := add_pos hx hy
  have hxy : 0 < x * y := mul_pos hx hy
  have p1 : 0 ≤ (1 + W) / c ^ 2 := by positivity
  have p2 : 0 ≤ W ^ 2 / ε := by positivity
  have hM1 : 1 ≤ x * y := by linarith
  have hM2 : 1 + W ≤ c ^ 2 * (x * y) := by
    have : (1 + W) / c ^ 2 ≤ x * y := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hM3 : W ^ 2 ≤ ε * (x * y) := by
    have : W ^ 2 / ε ≤ x * y := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hz1 : z ^ 2 ≤ ε := by
    have h1 : (x * y * z) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hxyz 2
    have h2 : (x * y) * z ^ 2 ≤ (x * y) * z ^ 2 * (x * y) := le_mul_of_one_le_right (by positivity) hM1
    have h3 : (x * y) * z ^ 2 ≤ (x * y) * ε := by linarith [(by ring : (x * y) * z ^ 2 * (x * y) = (x * y * z) ^ 2)]
    exact le_of_mul_le_mul_left h3 hxy
  have hE2 : 4 * (x * y) ≤ (x + y) ^ 2 := by linarith [sq_nonneg (x - y)]
  have hE1 : 2 ≤ x + y := by
    refine le_of_sq_le_sq ?_ hE.le
    linarith
  have hD : |(x - y) / (x + y)| ≤ c := by
    refine abs_le_of_sq_le_sq ?_ hc0.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h1 : (x - y) ^ 2 ≤ 2 + 2 * (z * (x + y)) := by
      rw [hV] at hV1
      linarith [sq_nonneg z]
    have h2 : x * y * z * (x + y) ≤ W * (x + y) := mul_le_mul_of_nonneg_right hxyz hE.le
    have h3 : 0 ≤ W * (x + y) * (x + y - 2) := mul_nonneg (mul_nonneg hW hE.le) (by linarith)
    have h4 : (x - y) ^ 2 * (x * y) ≤ (2 + 2 * (z * (x + y))) * (x * y) := mul_le_mul_of_nonneg_right h1 hxy.le
    have h5 : (1 + W) * (x + y) ^ 2 ≤ c ^ 2 * (x * y) * (x + y) ^ 2 := mul_le_mul_of_nonneg_right hM2 (by positivity)
    have h6 : (x * y) * (x - y) ^ 2 ≤ (x * y) * (c ^ 2 * (x + y) ^ 2) := by linarith [sq_nonneg (x + y)]
    exact le_of_mul_le_mul_left h6 hxy
  have hδ : |s0 - s1| ≤ 2 * K := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (s0 + s1), sq_nonneg s2]
  have h9 : |(x - y) / (x + y)| * |s0 - s1| * |V| ≤ c * (2 * K) * K :=
    mul_le_mul (mul_le_mul hD hδ (abs_nonneg _) hc0.le) hVa (abs_nonneg _) (by positivity)
  have h10 : c * (2 * K) * K = ε := by rw [hc]; field_simp
  linarith

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

/-- **Two scale factors together**: `log (n₀ n₁) ≤ C + ε |S|` before `t₁`, for every `ε > 0`. -/
theorem Flow.pair_bound {t₁ : ℝ} (ht₁ : t₁ < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ t ≤ t₁, 2 * (b 0 t + b 1 t) - 2 * log (expan v t) ≤ C + ε * |sumB b t| := by
  set κ := 3 / 2 * exp (lu b v t₁) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set W := exp (3 / 2 * lu b v t₁) with hW
  obtain ⟨M, hM1, hM⟩ := pair_small (K := 1 + κ) (W := W) (by linarith) (Real.exp_pos _).le hε
  set q := fun t => 2 * (b 0 t + b 1 t) - 2 * log (expan v t) with hq
  set D := fun t => (exp (2 * b 0 t) - exp (2 * b 1 t)) / (exp (2 * b 0 t) + exp (2 * b 1 t)) with hD
  set Y := fun t => q t - 1 / 2 * (D t * ((v 0 t - v 1 t) / expan v t)) with hY
  have hlt : ∀ t ≤ t₁, t < t₀ := fun t ht => ht.trans_lt ht₁
  have hqd : ∀ t ≤ t₁, HasDerivAt q (2 * (v 0 t + v 1 t) - 2 * (pot b t / expan v t)) t := fun t ht =>
    (((h.d1 t (hlt t ht) 0).fun_add (h.d1 t (hlt t ht) 1)).const_mul 2).fun_sub
      (((h.hasDerivAt_expan (hlt t ht)).log (h.pos t (hlt t ht)).ne').const_mul 2)
  have hVle : ∀ t ≤ t₁, pot b t / expan v t ^ 2 ≤ 1 := fun t ht => by
    have hP := h.pos t (hlt t ht)
    rw [div_le_one (by positivity)]
    have := h.pot_le (hlt t ht)
    nlinarith [sq_nonneg (expan v t)]
  have hVge : ∀ t ≤ t₁, -κ ≤ pot b t / expan v t ^ 2 := fun t ht => h.pot_div_ge ht ht₁
  -- the derivative of `Y` in normalised variables
  have hYd : ∀ t ≤ t₁, ∃ d, HasDerivAt Y d t ∧ (log M < q t → 0 ≤ d + ε * expan v t) := by
    intro t ht
    have ht' := hlt t ht
    have hP := h.pos t ht'
    have e0 := Real.exp_pos (2 * b 0 t)
    have e1 := Real.exp_pos (2 * b 1 t)
    have e2 := Real.exp_pos (2 * b 2 t)
    have hE0 := h.hasDerivAt_e ht' 0
    have hE1 := h.hasDerivAt_e ht' 1
    refine ⟨_, (hqd t ht).fun_sub ((((hE0.fun_sub hE1).fun_div (hE0.fun_add hE1) (add_pos e0 e1).ne').fun_mul
      (((h.d2 t ht' 0).fun_sub (h.d2 t ht' 1)).fun_div (h.hasDerivAt_expan ht') hP.ne')).const_mul (1 / 2)), ?_⟩
    intro hqt
    have hVeq : pot b t = _ := wallPot_eq fun k => b k t
    have hsum : v 0 t / expan v t + v 1 t / expan v t + v 2 t / expan v t = 1 := by
      rw [← add_div, ← add_div]; exact div_self hP.ne'
    have hVn : pot b t / expan v t ^ 2 = 1 / 2 * ((exp (2 * b 0 t) / expan v t) ^ 2 +
        (exp (2 * b 1 t) / expan v t) ^ 2 + (exp (2 * b 2 t) / expan v t) ^ 2) -
        (exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) +
          exp (2 * b 1 t) / expan v t * (exp (2 * b 2 t) / expan v t) +
          exp (2 * b 2 t) / expan v t * (exp (2 * b 0 t) / expan v t)) := by
      rw [hVeq]; field_simp
    have h1 := pair_ineq hsum (div_pos e0 hP) (div_pos e1 hP) (div_pos e2 hP) (h.sum_sq_div ht') hVn
    have hprod : exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) * (exp (2 * b 2 t) / expan v t) ≤ W := by
      have h2 : exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) * (exp (2 * b 2 t) / expan v t) =
          exp (3 / 2 * lu b v t) := by
        conv_lhs => rw [← Real.exp_log hP]
        rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, lu, sumB]
        congr 1; ring
      rw [h2]
      exact Real.exp_le_exp.2 (by have := h.lu_mono ht ht₁; linarith)
    have hMle : M ≤ exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) := by
      have h2 : exp (2 * b 0 t) / expan v t * (exp (2 * b 1 t) / expan v t) = exp (q t) := by
        conv_lhs => rw [← Real.exp_log hP]
        rw [← Real.exp_sub, ← Real.exp_sub, ← Real.exp_add, hq]
        congr 1; ring
      rw [h2, ← Real.exp_log (by linarith : (0 : ℝ) < M)]
      exact Real.exp_le_exp.2 hqt.le
    have hge := hVge t ht
    have hle := hVle t ht
    have h3 := hM _ _ _ _ _ _ _ (div_pos e0 hP) (div_pos e1 hP) (div_pos e2 hP) (h.sum_sq_div ht') hVn hle
      (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) hprod hMle
    have h4 := mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg.1 ((neg_le_neg h3).trans h1)) hP.le
    rw [mul_zero] at h4
    refine h4.trans_eq ?_
    rw [wallForce_zero, wallForce_one]
    have hE' := (add_pos e0 e1).ne'
    generalize exp (2 * b 0 t) = x at *
    generalize exp (2 * b 1 t) = y at *
    generalize exp (2 * b 2 t) = z at *
    have hP' := hP.ne'
    generalize pot b t = V at *
    generalize expan v t = P at *
    field_simp
    ring
  choose! Y' hY1 hY2 using hYd
  have hC : ∀ r ≤ t₁, |q r - Y r| ≤ 1 + κ := by
    intro r hr
    have hr' := hlt r hr
    have hP := h.pos r hr'
    have e0 := Real.exp_pos (2 * b 0 r)
    have e1 := Real.exp_pos (2 * b 1 r)
    have e : q r - Y r = 1 / 2 * (D r * ((v 0 r - v 1 r) / expan v r)) := by rw [hY]; ring
    have hDle : |D r| ≤ 1 := by
      rw [hD]
      beta_reduce
      rw [abs_div, abs_of_pos (add_pos e0 e1), div_le_one (add_pos e0 e1), abs_le]
      constructor <;> linarith
    have hδ : |(v 0 r - v 1 r) / expan v r| ≤ 2 * (1 + κ) := by
      refine abs_le_of_sq_le_sq ?_ (by linarith)
      have h1 := h.sum_sq_div hr'
      have h2 := hVge r hr
      rw [sub_div]
      nlinarith [sq_nonneg (v 0 r / expan v r + v 1 r / expan v r), sq_nonneg (v 2 r / expan v r)]
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := mul_le_mul hDle hδ (abs_nonneg _) zero_le_one
    linarith
  refine ⟨max (log M) (q t₁) + 2 * (1 + κ) + ε * |sumB b t₁|, fun t ht => ?_⟩
  have h1 := barrier (fun r hr => (hqd r hr).continuousAt) hY1 (fun r hr => h.hasDerivAt_sumB (hlt r hr))
    (fun r hr => (h.pos r (hlt r hr)).le) hε.le hC hY2 ht
  have h2 : ε * (sumB b t₁ - sumB b t) ≤ ε * |sumB b t₁| + ε * |sumB b t| := by
    have a1 := le_abs_self (sumB b t₁)
    have a2 := neg_abs_le (sumB b t)
    nlinarith
  show q t ≤ _
  linarith

/-- **No scale factor grows at a positive rate toward the singularity**: for every `ε > 0`,
`log (e^(2 bᵢ)/P) ≤ C + ε |S|` before `t₁`. -/
theorem Flow.scale_bound {t₁ : ℝ} (ht₁ : t₁ < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ t ≤ t₁, ∀ i, 2 * b i t - log (expan v t) ≤ C + ε * |sumB b t| := by
  obtain ⟨C1, h1⟩ := h.pair_bound ht₁ hε
  obtain ⟨C2, h2⟩ := (h.relabel (finRotate 3)).pair_bound ht₁ hε
  obtain ⟨C3, h3⟩ := (h.relabel (finRotate 3 * finRotate 3)).pair_bound ht₁ hε
  set C := max 0 (max C1 (max C2 C3)) with hC
  have hC0 : 0 ≤ C := le_max_left _ _
  have c1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c2 : C2 ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have c3 : C3 ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨log 8 + C, fun t ht i => ?_⟩
  have ht' := ht.trans_lt ht₁
  have hP := h.pos t ht'
  set A := C + ε * |sumB b t| with hA
  have hA0 : 0 ≤ A := by positivity
  have hP2 : exp (2 * log (expan v t)) = expan v t ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hP, sq]
  have pair : ∀ i j, 2 * (b i t + b j t) - 2 * log (expan v t) ≤ A →
      exp (2 * b i t) * exp (2 * b j t) ≤ exp A * expan v t ^ 2 := by
    intro i j hij
    rw [← hP2, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have q1 := pair 0 1 (by have := h1 t ht; linarith)
  have hex : ∀ σ : Equiv.Perm (Fin 3), expan (fun i => v (σ i)) t = expan v t := fun σ : Equiv.Perm (Fin 3) => sumB_relabel v σ t
  have q2 := pair 1 2 (by
    have := h2 t ht
    rw [sumB_relabel, hex] at this
    have e : (2 : ℝ) * (b 1 t + b 2 t) - 2 * log (expan v t) ≤ C2 + ε * |sumB b t| := this
    linarith)
  have q3 := pair 2 0 (by
    have := h3 t ht
    rw [sumB_relabel, hex] at this
    have e : (2 : ℝ) * (b 2 t + b 0 t) - 2 * log (expan v t) ≤ C3 + ε * |sumB b t| := this
    linarith)
  have hV := h.pot_le ht'
  rw [pot, wallPot_eq] at hV
  have hA1 : 1 ≤ exp A := Real.one_le_exp hA0
  have hsq : exp (2 * b i t) ^ 2 ≤ 8 * (exp A * expan v t ^ 2) := by
    have h5 : expan v t ^ 2 ≤ exp A * expan v t ^ 2 := le_mul_of_one_le_left (by positivity) hA1
    fin_cases i
    · show exp (2 * b 0 t) ^ 2 ≤ _
      nlinarith [sq_nonneg (exp (2 * b 1 t)), sq_nonneg (exp (2 * b 2 t))]
    · show exp (2 * b 1 t) ^ 2 ≤ _
      nlinarith [sq_nonneg (exp (2 * b 0 t)), sq_nonneg (exp (2 * b 2 t))]
    · show exp (2 * b 2 t) ^ 2 ≤ _
      nlinarith [sq_nonneg (exp (2 * b 0 t)), sq_nonneg (exp (2 * b 1 t))]
  have h6 : exp (2 * (2 * b i t)) ≤ exp (log 8 + A + 2 * log (expan v t)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hP2, two_mul (2 * b i t), Real.exp_add]
    linarith
  have h7 := Real.exp_le_exp.1 h6
  have h8 : 0 ≤ log 8 := Real.log_nonneg (by norm_num)
  rw [show log 8 + C + ε * |sumB b t| = log 8 + A by rw [hA]; ring]
  linarith

end

end RH.GravityLaw.BianchiNine
