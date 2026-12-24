import Vendor.Whole.Dec24.GravityLaw.BianchiNine

/-!
# Recollapse: a vacuum Bianchi IX universe cannot expand without end

`recollapse : BianchiNine.Recollapse`: a vacuum Bianchi IX metric on `t < t₀` has a time at which its volume grows with `t`.

Read backwards, `s = −t`, the other case is a solution `Back b v a` of the mixmaster system on all of `s > a` whose expansion
`P = ∑ v` is never negative. With `xᵢ = e^(2 bᵢ)`, `S = ∑ b`:

* `Back.expan_pos`: `P > 0`, for `P e^(−S)` decreases, and `P = 0` from some time on would make all forces vanish.
* `Back.ratio_small`: `P e^(−2S/3)` decreases to `0`: a positive lower bound would make `e^(−2S/3)` negative in a finite time.
* `Back.no_switch`: when `P e^(−2S/3)` is small the smallest `xᵢ` stays the smallest. If `x₁ = x₂ = m ≤ x₀` then `P ≤ m/20000`; the
  scale factors then hardly move during a time `1/m`, while `b₀'' ≤ −m²/4`.
* `Back.not_min`: `x₂` cannot be the smallest at all late times. With `c = b₀ + b₁`, `p = c'`, `r = e^(S + b₂)`: `p' ≤ −r`, `r ≥ C p² e^(c/2)` by
  the constraint, so `p ≤ C' exp(−2C e^(c/2))`; and `r ≥ C'' e^(−c)`, so `p² ≥ 2 C'' e^(−c)`. As `c → ∞` the two contradict each other.

On the proof path: with it the approach to the billiard holds for every vacuum Bianchi IX metric on `t < t₀`, with no hypothesis on its
expansion.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt)
open RH.GravityLaw.Kasner (differentiableAt_deriv)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. Monotonicity on a half-line -/

theorem mono_right {f f' : ℝ → ℝ} {a s t : ℝ} (hf : ∀ r, a < r → HasDerivAt f (f' r) r) (hs : a < s) (hst : s ≤ t)
    (h0 : ∀ r, s ≤ r → r ≤ t → 0 ≤ f' r) : f s ≤ f t := by
  have h1 : MonotoneOn f (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun r hr => (hf r (hs.trans_le hr.1)).continuousAt.continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr
      exact (hf r (hs.trans hr.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      rw [(hf r (hs.trans hr.1)).deriv]; exact h0 r hr.1.le hr.2.le
  exact h1 (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

theorem anti_right {f f' : ℝ → ℝ} {a s t : ℝ} (hf : ∀ r, a < r → HasDerivAt f (f' r) r) (hs : a < s) (hst : s ≤ t)
    (h0 : ∀ r, s ≤ r → r ≤ t → f' r ≤ 0) : f t ≤ f s := by
  have := mono_right (f := fun r => -f r) (f' := fun r => -f' r) (fun r hr => (hf r hr).neg) hs hst
    fun r h1 h2 => neg_nonneg.2 (h0 r h1 h2)
  linarith

/-- A function whose derivative is at most `−K` falls at least at that rate. -/
theorem fall_right {f f' : ℝ → ℝ} {a s t K : ℝ} (hf : ∀ r, a < r → HasDerivAt f (f' r) r) (hs : a < s) (hst : s ≤ t)
    (h0 : ∀ r, s ≤ r → r ≤ t → f' r ≤ -K) : f t ≤ f s - K * (t - s) := by
  have := anti_right (f := fun r => f r + K * r) (f' := fun r => f' r + K)
    (fun r hr => ((hf r hr).add ((hasDerivAt_id r).const_mul K)).congr_deriv (by simp)) hs hst
    fun r h1 h2 => by have := h0 r h1 h2; beta_reduce; linarith
  beta_reduce at this
  linarith

/-! ## 2. The flow read backwards -/

/-- A solution of the mixmaster system on `s > a` with velocities `v`, whose volume never shrinks. -/
structure Back (b v : Fin 3 → ℝ → ℝ) (a : ℝ) : Prop where
  d1 : ∀ s, a < s → ∀ i, HasDerivAt (b i) (v i s) s
  d2 : ∀ s, a < s → ∀ i, HasDerivAt (v i) (wallForce (fun k => b k s) i) s
  con : ∀ s, a < s → dewitt (fun i => v i s) + pot b s = 0
  nn : ∀ s, a < s → 0 ≤ expan v s

/-- The scale factors squared. -/
def sq (b : Fin 3 → ℝ → ℝ) (i : Fin 3) (s : ℝ) : ℝ := exp (2 * b i s)

theorem sq_pos (b : Fin 3 → ℝ → ℝ) (i : Fin 3) (s : ℝ) : 0 < sq b i s := Real.exp_pos _

theorem pot_sq (b : Fin 3 → ℝ → ℝ) (s : ℝ) : pot b s =
    1 / 2 * (sq b 0 s ^ 2 + sq b 1 s ^ 2 + sq b 2 s ^ 2) - (sq b 0 s * sq b 1 s + sq b 1 s * sq b 2 s + sq b 2 s * sq b 0 s) :=
  wallPot_eq _

/-- The cube root of the product of the squares, `e^(2S/3)`. -/
theorem exp_vol (b : Fin 3 → ℝ → ℝ) (s : ℝ) : exp (2 / 3 * sumB b s) ^ 3 = sq b 0 s * sq b 1 s * sq b 2 s := by
  rw [← Real.exp_nat_mul, sq, sq, sq, ← Real.exp_add, ← Real.exp_add, sumB]; congr 1; push_cast; ring

variable {b v : Fin 3 → ℝ → ℝ} {a : ℝ}

theorem Back.relabel (h : Back b v a) (σ : Equiv.Perm (Fin 3)) : Back (fun i => b (σ i)) (fun i => v (σ i)) a where
  d1 t ht i := h.d1 t ht (σ i)
  d2 t ht i := by
    rw [wallForce_relabel σ fun k => b k t]
    exact h.d2 t ht (σ i)
  con t ht := by
    rw [dewitt_relabel σ fun i => v i t, pot, wallPot_relabel σ fun k => b k t]; exact h.con t ht
  nn t ht := by
    have := sumB_relabel v σ t
    unfold sumB at this
    rw [expan, this]; exact h.nn t ht

theorem Back.mono (h : Back b v a) {a' : ℝ} (ha : a ≤ a') : Back b v a' :=
  ⟨fun s hs => h.d1 s (ha.trans_lt hs), fun s hs => h.d2 s (ha.trans_lt hs), fun s hs => h.con s (ha.trans_lt hs),
    fun s hs => h.nn s (ha.trans_lt hs)⟩

section

variable (h : Back b v a)
include h

theorem Back.sum_sq {s : ℝ} (hs : a < s) : v 0 s ^ 2 + v 1 s ^ 2 + v 2 s ^ 2 = expan v s ^ 2 - pot b s := by
  have h1 := h.con s hs
  simp only [dewitt, Fin.sum_univ_three] at h1
  rw [expan]
  linarith

theorem Back.pot_le {s : ℝ} (hs : a < s) : pot b s ≤ 2 / 3 * expan v s ^ 2 := by
  have h1 := h.sum_sq hs
  have h2 : expan v s ^ 2 ≤ 3 * (v 0 s ^ 2 + v 1 s ^ 2 + v 2 s ^ 2) := by
    rw [expan]
    nlinarith [sq_nonneg (v 0 s - v 1 s), sq_nonneg (v 1 s - v 2 s), sq_nonneg (v 0 s - v 2 s)]
  linarith

theorem Back.d_sumB {s : ℝ} (hs : a < s) : HasDerivAt (sumB b) (expan v s) s :=
  ((h.d1 s hs 0).add (h.d1 s hs 1)).add (h.d1 s hs 2)

theorem Back.d_expan {s : ℝ} (hs : a < s) : HasDerivAt (expan v) (pot b s) s := by
  have h1 : HasDerivAt (expan v) _ s := ((h.d2 s hs 0).add (h.d2 s hs 1)).add (h.d2 s hs 2)
  refine h1.congr_deriv ?_
  rw [pot, wallPot_eq, wallForce_zero, wallForce_one, wallForce_two]
  ring

/-- `(P e^(−S))' = −e^(−S) ∑ v²`. -/
theorem Back.d_hub {s : ℝ} (hs : a < s) : HasDerivAt (fun s => expan v s * exp (-sumB b s))
    (-(v 0 s ^ 2 + v 1 s ^ 2 + v 2 s ^ 2) * exp (-sumB b s)) s := by
  refine ((h.d_expan hs).mul (h.d_sumB hs).neg.exp).congr_deriv ?_
  rw [h.sum_sq hs]
  simp only [Pi.neg_apply]
  ring

/-- `(P e^(−2S/3))' = e^(−2S/3) (V − (2/3) P²)`. -/
theorem Back.d_ratio {s : ℝ} (hs : a < s) : HasDerivAt (fun s => expan v s * exp (-(2 / 3 * sumB b s)))
    ((pot b s - 2 / 3 * expan v s ^ 2) * exp (-(2 / 3 * sumB b s))) s := by
  refine ((h.d_expan hs).mul ((h.d_sumB hs).const_mul (2 / 3)).neg.exp).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-! ## 3. The expansion is positive, and small against the volume -/

theorem Back.expan_pos {s : ℝ} (hs : a < s) : 0 < expan v s := by
  rcases (h.nn s hs).lt_or_eq with h0 | h0
  · exact h0
  exfalso
  have hP : ∀ t, s ≤ t → expan v t = 0 := fun t ht => by
    have h1 := anti_right (fun r hr => h.d_hub hr) hs ht fun r _ _ =>
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (v 0 r), sq_nonneg (v 1 r), sq_nonneg (v 2 r)]) (Real.exp_pos _).le
    simp only [← h0, zero_mul] at h1
    have h2 := h.nn t (hs.trans_le ht)
    have h3 := Real.exp_pos (-sumB b t)
    by_contra hne
    exact absurd (mul_pos (h2.lt_of_ne (Ne.symm hne)) h3) (not_lt.2 h1)
  have hs1 : a < s + 1 := by linarith
  have near : ∀ᶠ t in 𝓝 (s + 1), s < t := eventually_gt_nhds (by linarith)
  have hpot : ∀ t, s < t → pot b t = 0 := fun t ht => by
    have e : expan v =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds ht] with r hr using hP r hr.le
    exact (h.d_expan (hs.trans ht)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e)
  have hv : ∀ t, s < t → ∀ i, v i t = 0 := fun t ht i => by
    have h1 := h.sum_sq (hs.trans ht)
    rw [hP t ht.le, hpot t ht] at h1
    have h2 : v i t ^ 2 = 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (v 0 t), sq_nonneg (v 1 t), sq_nonneg (v 2 t)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hF : ∀ i, wallForce (fun k => b k (s + 1)) i = 0 := fun i => by
    have e : v i =ᶠ[𝓝 (s + 1)] fun _ => 0 := by filter_upwards [near] with t ht using hv t ht i
    exact (h.d2 (s + 1) hs1 i).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq e)
  have f0 := hF 0
  have f1 := hF 1
  have f2 := hF 2
  rw [wallForce_zero] at f0
  rw [wallForce_one] at f1
  rw [wallForce_two] at f2
  have x0 := Real.exp_pos (2 * b 0 (s + 1))
  have x1 := Real.exp_pos (2 * b 1 (s + 1))
  have x2 := Real.exp_pos (2 * b 2 (s + 1))
  set X := exp (2 * b 0 (s + 1))
  set Y := exp (2 * b 1 (s + 1))
  set Z := exp (2 * b 2 (s + 1))
  have k2 : X + Y - Z = 0 := (mul_eq_zero.1 (show Z * (X + Y - Z) = 0 by linear_combination -f0 - f1)).resolve_left x2.ne'
  have k1 : X + Z - Y = 0 := (mul_eq_zero.1 (show Y * (X + Z - Y) = 0 by linear_combination -f0 - f2)).resolve_left x1.ne'
  linarith

/-- **The expansion becomes as small as one likes against the volume, and stays so.** -/
theorem Back.ratio_small {κ : ℝ} (hκ : 0 < κ) : ∃ s₁, a < s₁ ∧ ∀ s, s₁ ≤ s → expan v s < κ * exp (2 / 3 * sumB b s) := by
  have hd : ∀ s t, a < s → s ≤ t → expan v t * exp (-(2 / 3 * sumB b t)) ≤ expan v s * exp (-(2 / 3 * sumB b s)) :=
    fun s t hs hst => anti_right (fun r hr => h.d_ratio hr) hs hst fun r hr _ =>
      mul_nonpos_of_nonpos_of_nonneg (by linarith [h.pot_le (hs.trans_le hr)]) (Real.exp_pos _).le
  have key : ∃ s₁, a < s₁ ∧ expan v s₁ * exp (-(2 / 3 * sumB b s₁)) < κ := by
    by_contra hcon
    push Not at hcon
    have hs : a < a + 1 := by linarith
    set E := exp (-(2 / 3 * sumB b (a + 1))) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hst : a + 1 ≤ a + 1 + 3 * E / κ := by
      have : 0 ≤ 3 * E / κ := by positivity
      linarith
    have h1 := fall_right (f := fun s => exp (-(2 / 3 * sumB b s))) (K := 2 / 3 * κ)
      (fun r hr => ((h.d_sumB hr).const_mul (2 / 3)).neg.exp) hs hst fun r hr _ => by
        have := hcon r (hs.trans_le hr)
        simp only [Pi.neg_apply]
        nlinarith
    have h2 := Real.exp_pos (-(2 / 3 * sumB b (a + 1 + 3 * E / κ)))
    have h3 : 2 / 3 * κ * (a + 1 + 3 * E / κ - (a + 1)) = 2 * E := by field_simp; ring
    beta_reduce at h1
    rw [h3] at h1
    linarith
  obtain ⟨s₁, h1, h2⟩ := key
  refine ⟨s₁, h1, fun s hs => ?_⟩
  have h3 := (hd s₁ s h1 hs).trans_lt h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at h3
  exact h3

/-! ## 4. The smallest scale factor stays the smallest -/

/-- **No start with `x₁ = x₂ = m ≤ x₀` and an expansion at most `m/20000`.** -/
theorem Back.window {s : ℝ} (hs : a < s) (h12 : b 1 s = b 2 s) (h01 : b 1 s ≤ b 0 s)
    (hP : expan v s ≤ sq b 1 s / 20000) : False := by
  set m := sq b 1 s with hm
  have hm0 : 0 < m := sq_pos b 1 s
  set T := s + 1 / m with hT
  have hT0 : 0 < 1 / m := by positivity
  have ha : ∀ r, s ≤ r → a < r := fun r hr => hs.trans_le hr
  set E := exp (-sumB b s) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hub : ∀ r t, s ≤ r → r ≤ t → expan v t * exp (-sumB b t) ≤ expan v r * exp (-sumB b r) := fun r t hr hrt =>
    anti_right (fun r hr => h.d_hub hr) (ha r hr) hrt fun q _ _ =>
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (v 0 q), sq_nonneg (v 1 q), sq_nonneg (v 2 q)]) (Real.exp_pos _).le
  -- the volume hardly changes
  have hvol : ∀ r, s ≤ r → r ≤ T → E / 2 ≤ exp (-sumB b r) := fun r hr hrT => by
    have h1 := mono_right (f := fun q => exp (-sumB b q) + expan v s * E * q)
      (f' := fun q => exp (-sumB b q) * -expan v q + expan v s * E)
      (fun q hq => ((h.d_sumB hq).neg.exp.add ((hasDerivAt_id q).const_mul (expan v s * E))).congr_deriv (by simp)) hs hr
      fun q hq _ => by have := hub s q le_rfl hq; beta_reduce; nlinarith
    beta_reduce at h1
    have h2 : expan v s * E * (r - s) ≤ E / 2 := by
      have h3 : expan v s * (r - s) ≤ m / 20000 * (1 / m) :=
        mul_le_mul hP (by linarith) (by linarith) (by positivity)
      have h4 : m / 20000 * (1 / m) = 1 / 20000 := by field_simp
      nlinarith
    nlinarith
  -- the scale factors hardly move
  have hmove : ∀ (i : Fin 3) (ε : ℝ), ε ^ 2 = 1 → ∀ r, s ≤ r → r ≤ T → ε * (b i r - b i s) ≤ 1 / 100 := fun i ε hε r hr hrT => by
    have h1 := anti_right (f := fun q => 2 * (m / 100) * (ε * b i q) - (m / 100) ^ 2 * q + 2 / E * (expan v q * exp (-sumB b q)))
      (f' := fun q => 2 * (m / 100) * (ε * v i q) - (m / 100) ^ 2 +
        2 / E * (-(v 0 q ^ 2 + v 1 q ^ 2 + v 2 q ^ 2) * exp (-sumB b q)))
      (fun q hq => ((((h.d1 q hq i).const_mul ε).const_mul _).sub ((hasDerivAt_id q).const_mul _)).add
        ((h.d_hub hq).const_mul _) |>.congr_deriv (by simp)) hs hr fun q hq hqr => by
          have k1 := hvol q hq (hqr.trans hrT)
          have k2 : v i q ^ 2 ≤ v 0 q ^ 2 + v 1 q ^ 2 + v 2 q ^ 2 := by
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
              nlinarith [sq_nonneg (v 0 q), sq_nonneg (v 1 q), sq_nonneg (v 2 q)]
          have k3 : 1 ≤ 2 / E * exp (-sumB b q) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hE0]; linarith
          have k4 : 0 ≤ v 0 q ^ 2 + v 1 q ^ 2 + v 2 q ^ 2 := by positivity
          have k5 := mul_le_mul_of_nonneg_left k3 k4
          have k6 : (ε * v i q) ^ 2 = v i q ^ 2 := by rw [mul_pow, hε, one_mul]
          beta_reduce
          nlinarith [sq_nonneg (m / 100 - ε * v i q)]
    beta_reduce at h1
    have h2 : 0 ≤ 2 / E * (expan v r * exp (-sumB b r)) :=
      mul_nonneg (by positivity) (mul_nonneg (h.nn r (ha r hr)) (Real.exp_pos _).le)
    have h3 : 2 / E * (expan v s * exp (-sumB b s)) = 2 * expan v s := by rw [← hE]; field_simp
    rw [h3] at h1
    have h4 : (m / 100) ^ 2 * (r - s) ≤ m / 10000 := by
      have : (m / 100) ^ 2 * (r - s) ≤ (m / 100) ^ 2 * (1 / m) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e : (m / 100) ^ 2 * (1 / m) = m / 10000 := by field_simp; norm_num
      linarith
    have h5 : 2 * (m / 100) * (ε * (b i r - b i s)) ≤ 2 * (m / 100) * (1 / 100) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hup : ∀ i r, s ≤ r → r ≤ T → |b i r - b i s| ≤ 1 / 100 := fun i r hr hrT =>
    abs_le.2 ⟨by have := hmove i (-1) (by norm_num) r hr hrT; linarith, by have := hmove i 1 (by norm_num) r hr hrT; linarith⟩
  -- the force on `b 0`
  have hexp : ∀ x : ℝ, |x| ≤ 1 / 50 → 9 / 10 ≤ exp x ∧ exp x ≤ 11 / 10 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
    have h3 := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at h3
    have h4 : (49 / 50 : ℝ) ≤ (exp x)⁻¹ := by linarith
    have h5 := (le_inv_comm₀ (by norm_num) (Real.exp_pos x)).1 h4
    exact h5.trans (by norm_num)
  have hsq : ∀ i r, s ≤ r → r ≤ T → 9 / 10 * sq b i s ≤ sq b i r ∧ sq b i r ≤ 11 / 10 * sq b i s := fun i r hr hrT => by
    have e : sq b i r = exp (2 * (b i r - b i s)) * sq b i s := by rw [sq, sq, ← Real.exp_add]; congr 1; ring
    have h1 := hexp (2 * (b i r - b i s)) (by
      have := hup i r hr hrT
      rw [abs_mul, abs_two]; linarith)
    have h2 := sq_pos b i s
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right h1.1 h2.le, mul_le_mul_of_nonneg_right h1.2 h2.le⟩
  have hm2 : sq b 2 s = m := by rw [hm, sq, sq, h12]
  have hm1 : m ≤ sq b 0 s := Real.exp_le_exp.2 (by linarith)
  have hforce : ∀ r, s ≤ r → r ≤ T → wallForce (fun k => b k r) 0 ≤ -(m ^ 2 / 4) := fun r hr hrT => by
    have k0 := hsq 0 r hr hrT
    have k1 := hsq 1 r hr hrT
    have k2 := hsq 2 r hr hrT
    rw [hm2] at k2
    rw [← hm] at k1
    rw [wallForce_zero]
    show 1 / 2 * ((sq b 1 r - sq b 2 r) ^ 2 - sq b 0 r ^ 2) ≤ _
    have k3 : (sq b 1 r - sq b 2 r) ^ 2 ≤ (m / 5) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) 2
    have k4 : (9 / 10 * m) ^ 2 ≤ sq b 0 r ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  -- so `b 0` bends more than it can
  set u := s + 1 / (2 * m) with hu
  have hw : 0 < 1 / (2 * m) := by positivity
  have hsu : s ≤ u := by linarith
  have huT : T = u + 1 / (2 * m) := by rw [hT, hu]; field_simp; ring
  have huT' : u ≤ T := by linarith
  have hv1 : ∀ r, u ≤ r → r ≤ T → v 0 r ≤ v 0 u - m ^ 2 / 4 * (r - u) := fun r hr hrT =>
    fall_right (fun q hq => h.d2 q hq 0) (ha u hsu) hr fun q h1 h2 => hforce q (hsu.trans h1) (h2.trans hrT)
  have hv2 : ∀ r, s ≤ r → r ≤ u → v 0 u ≤ v 0 r - m ^ 2 / 4 * (u - r) := fun r hr hru =>
    fall_right (fun q hq => h.d2 q hq 0) (ha r hr) hru fun q h1 h2 => hforce q (hr.trans h1) (h2.trans huT')
  have b1 := anti_right (f := fun q => b 0 q - v 0 u * q + m ^ 2 / 8 * (q - u) ^ 2)
    (f' := fun q => v 0 q - v 0 u + m ^ 2 / 4 * (q - u))
    (fun q hq => (((h.d1 q hq 0).sub ((hasDerivAt_id q).const_mul _)).add
      ((((hasDerivAt_id q).sub_const u).pow 2).const_mul _)).congr_deriv (by simp; ring)) (ha u hsu) huT'
    fun q h1 h2 => by have := hv1 q h1 h2; beta_reduce; linarith
  have b2 := mono_right (f := fun q => b 0 q - v 0 u * q + m ^ 2 / 8 * (q - u) ^ 2)
    (f' := fun q => v 0 q - v 0 u + m ^ 2 / 4 * (q - u))
    (fun q hq => (((h.d1 q hq 0).sub ((hasDerivAt_id q).const_mul _)).add
      ((((hasDerivAt_id q).sub_const u).pow 2).const_mul _)).congr_deriv (by simp; ring)) hs hsu
    fun q h1 h2 => by have := hv2 q h1 h2; beta_reduce; linarith
  beta_reduce at b1 b2
  have e1 : T - u = 1 / (2 * m) := by rw [huT]; ring
  have e2 : s - u = -(1 / (2 * m)) := by rw [hu]; ring
  rw [e1, sub_self] at b1
  rw [e2, sub_self] at b2
  have e3 : m ^ 2 / 8 * (1 / (2 * m)) ^ 2 = 1 / 32 := by field_simp; norm_num
  have e4 : m ^ 2 / 8 * (-(1 / (2 * m))) ^ 2 = 1 / 32 := by rw [neg_sq, e3]
  rw [e3] at b1
  rw [e4] at b2
  have e5 : v 0 u * T - v 0 u * u = v 0 u * u - v 0 u * s := by rw [huT, hu]; ring
  have k1 := abs_le.1 (hup 0 u hsu huT')
  have k2 := abs_le.1 (hup 0 T (hsu.trans huT') le_rfl)
  linarith [k1.1, k1.2, k2.1, k2.2]

/-- When the expansion is small against the volume the two smallest scale factors are not equal. -/
theorem Back.no_tie {s : ℝ} (hs : a < s) (hP : expan v s < 1 / 40000 * exp (2 / 3 * sumB b s)) (h12 : b 1 s = b 2 s)
    (h01 : b 1 s ≤ b 0 s) : False := by
  refine h.window hs h12 h01 ?_
  by_contra hcon
  push Not at hcon
  have hp := h.pot_le hs
  rw [pot_sq] at hp
  have hg := exp_vol b s
  have e : sq b 2 s = sq b 1 s := by rw [sq, sq, h12]
  rw [e] at hp hg
  have hm := sq_pos b 1 s
  have hx := sq_pos b 0 s
  set m := sq b 1 s
  set x := sq b 0 s
  set P := expan v s
  set g := exp (2 / 3 * sumB b s)
  have hP0 : 0 < P := h.expan_pos hs
  have h1 : x ≤ 4 * m + 2 * P := by
    by_contra h2
    push Not at h2
    nlinarith [mul_pos hP0 hP0, mul_pos hx hP0]
  have h2 : x ≤ 80002 * P := by linarith
  have h3 : m ^ 2 ≤ (20000 * P) ^ 2 := pow_le_pow_left₀ hm.le (by linarith) 2
  have h4 : g ^ 3 ≤ 80002 * P * (20000 * P) ^ 2 := by
    rw [hg, mul_assoc, ← pow_two]
    exact mul_le_mul h2 h3 (by positivity) (by positivity)
  have h5 : (40000 * P) ^ 3 < g ^ 3 := pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  nlinarith [pow_pos hP0 3]

/-! ## 5. One axis cannot stay the smallest -/

/-- **The axis `2` cannot be the smallest at all times.** -/
theorem Back.not_min (hmin : ∀ s, a < s → b 2 s ≤ b 0 s ∧ b 2 s ≤ b 1 s) : False := by
  set c : ℝ → ℝ := fun s => b 0 s + b 1 s with hc
  set p : ℝ → ℝ := fun s => v 0 s + v 1 s with hp
  set r : ℝ → ℝ := fun s => exp (sumB b s + b 2 s) with hr
  set q : ℝ → ℝ := fun s => wallForce (fun k => b k s) 0 + wallForce (fun k => b k s) 1 with hq
  have dc : ∀ s, a < s → HasDerivAt c (p s) s := fun s hs => (h.d1 s hs 0).add (h.d1 s hs 1)
  have dp : ∀ s, a < s → HasDerivAt p (q s) s := fun s hs => (h.d2 s hs 0).add (h.d2 s hs 1)
  have hP : ∀ s, expan v s = p s + v 2 s := fun s => rfl
  have qe : ∀ s, q s = -(sq b 2 s * (sq b 0 s + sq b 1 s - sq b 2 s)) := fun s => by
    simp only [hq, wallForce_zero, wallForce_one, sq]; ring
  have sqle : ∀ s, a < s → sq b 2 s ≤ sq b 0 s ∧ sq b 2 s ≤ sq b 1 s := fun s hs =>
    ⟨Real.exp_le_exp.2 (by linarith [(hmin s hs).1]), Real.exp_le_exp.2 (by linarith [(hmin s hs).2])⟩
  have q1 : ∀ s, a < s → q s ≤ -(1 / 2 * (sq b 2 s * (sq b 0 s + sq b 1 s))) := fun s hs => by
    obtain ⟨h1, h2⟩ := sqle s hs
    rw [qe]
    nlinarith [sq_pos b 2 s]
  have q2 : ∀ s, a < s → q s ≤ -r s := fun s hs => by
    have h1 : 2 * exp (b 0 s + b 1 s) ≤ sq b 0 s + sq b 1 s := by
      have e0 : sq b 0 s = exp (b 0 s) ^ 2 := by rw [sq, ← Real.exp_nat_mul]; norm_num
      have e1 : sq b 1 s = exp (b 1 s) ^ 2 := by rw [sq, ← Real.exp_nat_mul]; norm_num
      rw [e0, e1, Real.exp_add]
      nlinarith [sq_nonneg (exp (b 0 s) - exp (b 1 s))]
    have h2 : r s = sq b 2 s * exp (b 0 s + b 1 s) := by
      simp only [hr, sq, sumB]; rw [← Real.exp_add]; congr 1; ring
    have h3 := q1 s hs
    rw [h2]
    nlinarith [sq_pos b 2 s]
  have r0 : ∀ s, 0 < r s := fun s => Real.exp_pos _
  -- the time from which the bounds are taken
  set s₀ := a + 1 with hs₀
  have ha : ∀ s, s₀ ≤ s → a < s := fun s hs => by linarith
  have hS : ∀ s, s₀ ≤ s → sumB b s₀ ≤ sumB b s := fun s hs =>
    mono_right (fun x hx => h.d_sumB hx) (ha s₀ le_rfl) hs fun x hx _ => h.nn x (ha x hx)
  have cS : ∀ s, s₀ ≤ s → 2 / 3 * sumB b s₀ ≤ c s := fun s hs => by
    have h1 := hS s hs
    obtain ⟨h2, h3⟩ := hmin s (ha s hs)
    have h4 : sumB b s = c s + b 2 s := rfl
    simp only [hc] at h4 ⊢
    linarith
  have pdec : ∀ s t, s₀ ≤ s → s ≤ t → p t ≤ p s := fun s t hs hst =>
    anti_right dp (ha s hs) hst fun x hx _ => (q2 x (ha x (hs.trans hx))).trans (neg_nonpos.2 (r0 x).le)
  -- `p` is positive
  have pneg : ∀ s, s₀ ≤ s → 0 ≤ p s := fun s hs => by
    by_contra hcon
    push Not at hcon
    set K := -p s with hK
    have hK0 : 0 < K := by linarith
    set D := c s - 2 / 3 * sumB b s₀ + 1 with hD
    have hD0 : 0 < D := by linarith [cS s hs]
    have hst : s ≤ s + D / K := le_add_of_nonneg_right (by positivity)
    have h1 := fall_right (K := K) dc (ha s hs) hst fun x hx _ => by linarith [pdec s x hs hx]
    have h2 := cS _ (hs.trans hst)
    have h3 : K * (s + D / K - s) = D := by field_simp; ring
    rw [h3] at h1
    linarith
  have ppos : ∀ s, s₀ ≤ s → 0 < p s := fun s hs => by
    rcases (pneg s hs).lt_or_eq with h0 | h0
    · exact h0
    exfalso
    have h1 := pneg (s + 1) (by linarith)
    have hv : ∀ x, s ≤ x → p x = 0 := fun x hx => le_antisymm (h0 ▸ pdec s x hs hx) (pneg x (hs.trans hx))
    have e : p =ᶠ[𝓝 (s + 1)] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds (show s < s + 1 by linarith)] with x hx using hv x hx.le
    have h2 := (dp (s + 1) (ha _ (by linarith))).unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq e)
    have h3 := q2 (s + 1) (ha _ (by linarith))
    linarith [r0 (s + 1)]
  have cmono : ∀ s t, s₀ ≤ s → s ≤ t → c s ≤ c t := fun s t hs hst =>
    mono_right dc (ha s hs) hst fun x hx _ => (ppos x (hs.trans hx)).le
  -- `r ≥ e^(K₃ − c)`
  set K₃ := sumB b s₀ + b 2 s₀ + c s₀ with hK₃
  have r3 : ∀ s, s₀ ≤ s → exp (K₃ - c s) ≤ r s := fun s hs => by
    refine Real.exp_le_exp.2 ?_
    have h1 := mono_right (f := fun x => sumB b x + b 2 x + c x) (f' := fun x => expan v x + v 2 x + p x)
      (fun x hx => ((h.d_sumB hx).add (h.d1 x hx 2)).add (dc x hx)) (ha s₀ le_rfl) hs
      fun x hx _ => by have := h.nn x (ha x hx); rw [hP] at this ⊢; beta_reduce; linarith
    beta_reduce at h1
    linarith
  -- `c` is unbounded
  have cinf : ∀ M, ∃ s₁, s₀ ≤ s₁ ∧ ∀ s, s₁ ≤ s → M ≤ c s := fun M => by
    have key : ∃ s₁, s₀ ≤ s₁ ∧ M ≤ c s₁ := by
      by_contra hcon
      push Not at hcon
      set K := exp (K₃ - M) with hK
      have hK0 : 0 < K := Real.exp_pos _
      have hst : s₀ ≤ s₀ + (p s₀ + 1) / K := le_add_of_nonneg_right (by have := ppos s₀ le_rfl; positivity)
      have h1 := fall_right (K := K) dp (ha s₀ le_rfl) hst fun x hx _ => by
        have k1 := q2 x (ha x hx)
        have k2 := r3 x hx
        have k3 : K ≤ exp (K₃ - c x) := Real.exp_le_exp.2 (by linarith [hcon x hx])
        linarith
      have h2 := ppos _ hst
      have h3 : K * (s₀ + (p s₀ + 1) / K - s₀) = p s₀ + 1 := by field_simp; ring
      rw [h3] at h1
      linarith
    obtain ⟨s₁, h1, h2⟩ := key
    exact ⟨s₁, h1, fun s hs => h2.trans (cmono s₁ s h1 hs)⟩
  -- the lower bound of `p`
  have low : ∀ s, s₀ ≤ s → exp (K₃ - c s) ≤ 1 / 2 * p s ^ 2 := fun s hs => by
    by_contra hcon
    push Not at hcon
    set δ := exp (K₃ - c s) - 1 / 2 * p s ^ 2 with hδ
    have hδ0 : 0 < δ := by linarith
    obtain ⟨s₁, h1, h2⟩ := cinf (K₃ - log (δ / 2))
    set t := max s s₁
    have h3 := anti_right (f := fun x => 1 / 2 * p x ^ 2 - exp (K₃ - c x)) (f' := fun x => p x * q x + exp (K₃ - c x) * p x)
      (fun x hx => ((((dp x hx).pow 2).const_mul (1 / 2)).sub ((dc x hx).const_sub K₃).exp).congr_deriv (by simp; ring))
      (ha s hs) (le_max_left s s₁) fun x hx _ => by
        have k1 := q2 x (ha x (hs.trans hx))
        have k2 := r3 x (hs.trans hx)
        have k3 := ppos x (hs.trans hx)
        beta_reduce
        nlinarith
    beta_reduce at h3
    have h4 : exp (K₃ - c t) ≤ δ / 2 := by
      rw [← Real.exp_log (half_pos hδ0)]
      exact Real.exp_le_exp.2 (by linarith [h2 t (le_max_right _ _)])
    nlinarith [sq_nonneg (p t)]
  -- the upper bound of `p`
  set K₁ := sumB b s₀ + b 2 s₀ - 2 * log (p s₀) - 1 / 2 * c s₀ with hK₁
  have r1 : ∀ s, s₀ ≤ s → exp K₁ * (p s ^ 2 * exp (1 / 2 * c s)) ≤ r s := fun s hs => by
    have key : MonotoneOn (fun x => sumB b x + b 2 x - 2 * log (p x) - 1 / 2 * c x) (Ici s₀) := by
      have hd : ∀ x, s₀ ≤ x → HasDerivAt (fun x => sumB b x + b 2 x - 2 * log (p x) - 1 / 2 * c x)
          (expan v x + v 2 x - 2 * (q x / p x) - 1 / 2 * p x) x := fun x hx =>
        (((h.d_sumB (ha x hx)).add (h.d1 x (ha x hx) 2)).sub (((dp x (ha x hx)).log (ppos x hx).ne').const_mul 2)).sub
          ((dc x (ha x hx)).const_mul (1 / 2))
      refine monotoneOn_of_deriv_nonneg (convex_Ici s₀) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx : s₀ ≤ x := interior_subset hx
      rw [(hd x hx).deriv, hP]
      have k0 := ppos x hx
      have k1 := h.sum_sq (ha x hx)
      rw [pot_sq, hP] at k1
      have k2 := q1 x (ha x hx)
      have k3 : 0 ≤ p x * (p x + v 2 x + v 2 x - 2 * (q x / p x) - 1 / 2 * p x) := by
        have e : p x * (p x + v 2 x + v 2 x - 2 * (q x / p x) - 1 / 2 * p x) =
            1 / 2 * p x ^ 2 + 2 * p x * v 2 x - 2 * q x := by field_simp; ring
        rw [e]
        simp only [hp] at k1 ⊢
        nlinarith [sq_nonneg (v 0 x - v 1 x), sq_nonneg (sq b 0 x - sq b 1 x), sq_nonneg (sq b 2 x)]
      exact (mul_nonneg_iff_of_pos_left k0).1 k3
    have h2 := key (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    beta_reduce at h2
    have h3 : p s ^ 2 = exp (2 * log (p s)) := by
      rw [two_mul, Real.exp_add, Real.exp_log (ppos s hs)]; ring
    rw [h3, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  set C := exp K₁ with hC
  have hC0 : 0 < C := Real.exp_pos _
  have high : ∀ s, s₀ ≤ s → log (p s) + 2 * C * exp (1 / 2 * c s) ≤ log (p s₀) + 2 * C * exp (1 / 2 * c s₀) := fun s hs => by
    have hd : ∀ x, s₀ ≤ x → HasDerivAt (fun x => log (p x) + 2 * C * exp (1 / 2 * c x))
        (q x / p x + 2 * C * (exp (1 / 2 * c x) * (1 / 2 * p x))) x := fun x hx =>
      ((dp x (ha x hx)).log (ppos x hx).ne').add ((((dc x (ha x hx)).const_mul (1 / 2)).exp).const_mul (2 * C))
    have key : AntitoneOn (fun x => log (p x) + 2 * C * exp (1 / 2 * c x)) (Ici s₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici s₀) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx : s₀ ≤ x := interior_subset hx
      rw [(hd x hx).deriv]
      have k0 := ppos x hx
      have k1 : q x / p x ≤ -(C * (p x * exp (1 / 2 * c x))) := by
        rw [div_le_iff₀ k0]
        have := (q2 x (ha x hx)).trans (neg_le_neg (r1 x hx))
        linarith
      linarith
    exact key (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
  -- the two bounds contradict each other
  set K := 2 * (log (p s₀) + 2 * C * exp (1 / 2 * c s₀)) - K₃ with hKK
  obtain ⟨s, hs, hM⟩ := cinf (max (max 1 K) (4 / C + 1))
  have hM := hM s le_rfl
  have m1 : 1 ≤ c s := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have m2 : K ≤ c s := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have m3 : 4 / C + 1 ≤ c s := (le_max_right _ _).trans hM
  have h1 := low s hs
  have h2 := high s hs
  have h3 : K₃ - c s ≤ 2 * log (p s) := by
    have k0 := ppos s hs
    have k1 : exp (K₃ - c s) ≤ exp (2 * log (p s)) := by
      rw [two_mul, Real.exp_add, Real.exp_log k0]; nlinarith
    exact Real.exp_le_exp.1 k1
  have h4 : (1 / 2 * c s) ^ 2 / 2 ≤ exp (1 / 2 * c s) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / 2 * c s by linarith)
    linarith
  have h5 : 4 * C * exp (1 / 2 * c s) ≤ 2 * c s := by linarith
  have h6 : C * c s ^ 2 ≤ 4 * c s := by nlinarith
  have h7 : C * c s ≤ 4 := by
    have : c s * (C * c s) ≤ c s * 4 := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h8 : 4 + C ≤ C * c s := by
    have := mul_le_mul_of_nonneg_left m3 hC0.le
    have e : C * (4 / C + 1) = 4 + C := by field_simp
    linarith
  linarith

/-- **There is no solution that expands without end.** -/
theorem Back.false : False := by
  obtain ⟨s₁, hs₁, hsm⟩ := h.ratio_small (show (0 : ℝ) < 1 / 40000 by norm_num)
  have hc : ∀ i, ContinuousOn (b i) (Ici s₁) := fun i s hs =>
    (h.d1 s (hs₁.trans_le hs) i).continuousAt.continuousWithinAt
  -- no tie of the two smallest
  have tie : ∀ (σ : Equiv.Perm (Fin 3)) s, s₁ ≤ s → b (σ 1) s = b (σ 2) s → b (σ 1) s ≤ b (σ 0) s → False := fun σ s hs h1 h2 => by
    refine (h.relabel σ).no_tie (hs₁.trans_le hs) ?_ h1 h2
    have e1 := sumB_relabel b σ s
    have e2 := sumB_relabel v σ s
    unfold sumB at e2
    have := hsm s hs
    rw [e1, expan, e2]
    exact this
  -- the smallest at the time `s₁` stays the smallest
  have stay : ∀ σ : Equiv.Perm (Fin 3), b (σ 2) s₁ ≤ b (σ 0) s₁ → b (σ 2) s₁ ≤ b (σ 1) s₁ → False := fun σ h1 h2 => by
    refine ((h.mono hs₁.le).relabel σ).not_min fun s hs => ?_
    by_contra hcon
    have hlt : min (b (σ 0) s) (b (σ 1) s) - b (σ 2) s ≤ 0 := by
      rw [not_and_or, not_le, not_le] at hcon
      rcases hcon with k | k
      · linarith [min_le_left (b (σ 0) s) (b (σ 1) s)]
      · linarith [min_le_right (b (σ 0) s) (b (σ 1) s)]
    have hf : ContinuousOn (fun s => min (b (σ 0) s) (b (σ 1) s) - b (σ 2) s) (Icc s₁ s) :=
      (((hc (σ 0)).inf (hc (σ 1))).sub (hc (σ 2))).mono Icc_subset_Ici_self
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hs.le hf ⟨hlt, by beta_reduce; linarith [le_min h1 h2]⟩
    beta_reduce at he
    rcases le_total (b (σ 0) t) (b (σ 1) t) with k | k
    · rw [min_eq_left k] at he
      refine tie (σ * Equiv.swap 0 1) t ht.1 ?_ ?_ <;>
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]
      · linarith
      · exact k
    · rw [min_eq_right k] at he
      exact tie σ t ht.1 (by linarith) k
  -- choose the smallest
  have e02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have e12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  rcases le_total (b 0 s₁) (b 1 s₁) with k | k <;> rcases le_total (b 1 s₁) (b 2 s₁) with k' | k'
  · exact stay (Equiv.swap 0 2) (by simpa using k.trans k') (by simpa [e02] using k)
  · rcases le_total (b 0 s₁) (b 2 s₁) with k'' | k''
    · exact stay (Equiv.swap 0 2) (by simpa using k'') (by simpa [e02] using k)
    · exact stay 1 (by simpa using k'') (by simpa using k')
  · exact stay (Equiv.swap 1 2) (by simpa [e12] using k) (by simpa using k')
  · exact stay 1 (by simpa using k'.trans k) (by simpa using k')

end

/-- **Recollapse.** A vacuum Bianchi IX metric on `t < t₀` has a time at which its volume grows with `t`: read toward `t → −∞`, it does not
expand without end. -/
theorem recollapse : Recollapse := fun b t₀ hb hV => by
  by_contra hcon
  push Not at hcon
  have hM := (bianchiNine_gauge_isVacuum_iff isOpen_Iio hb).1 hV
  have hC : ∀ t < t₀, ∀ i, ContDiffAt ℝ 2 (b i) t := fun t ht i => (hb i).contDiffAt (isOpen_Iio.mem_nhds ht)
  have hn : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -s) (-1) s := fun s => (hasDerivAt_id s).neg
  refine Back.false (b := fun i s => b i (-s)) (v := fun i s => -deriv (b i) (-s)) (a := -t₀) ⟨fun s hs i => ?_, fun s hs i => ?_,
    fun s hs => ?_, fun s hs => ?_⟩
  · have hs' : -s < t₀ := by linarith
    exact (((hC _ hs' i).differentiableAt (by norm_num)).hasDerivAt.comp s (hn s)).congr_deriv (by ring)
  · have hs' : -s < t₀ := by linarith
    have h1 := (differentiableAt_deriv (hC _ hs' i)).hasDerivAt
    rw [(hM _ hs').2 i] at h1
    exact (h1.comp s (hn s)).neg.congr_deriv (by ring)
  · have hs' : -s < t₀ := by linarith
    have h1 := (hM _ hs').1
    have e : dewitt (fun i => -deriv (b i) (-s)) = dewitt fun i => deriv (b i) (-s) := by
      simp only [dewitt, Finset.sum_neg_distrib, neg_sq]
    rw [e]
    exact h1
  · have hs' : -s < t₀ := by linarith
    have h1 := hcon _ hs'
    rw [Fin.sum_univ_three] at h1
    show 0 ≤ -deriv (b 0) (-s) + -deriv (b 1) (-s) + -deriv (b 2) (-s)
    linarith

/-- **Every vacuum Bianchi IX metric on `t < t₀` approaches the billiard.** Its volume tends to `0` as `t → −∞`, it grows at some time `t₁`,
and every sequence of rescalings toward the singularity has a subsequence with a limit in the sense of `BlowLimit`, to which `approach`
applies. -/
theorem every_vacuum_approaches {b : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
    (hV : IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀))) : Tendsto (fun t => ∑ i, b i t) atBot atBot ∧
      ∃ t₁ < t₀, 0 < ∑ i, deriv (b i) t₁ ∧ ∀ ℓ : ℕ → ℝ, Tendsto ℓ atTop atTop →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X, BlowLimit b t₁ (ℓ ∘ φ) X := by
  obtain ⟨t₁, ht₁, h1⟩ := recollapse b t₀ hb hV
  exact ⟨singular_of_recollapse recollapse hb hV, t₁, ht₁, h1, (approach hb hV ht₁ h1).2.2.1⟩

end RH.GravityLaw.Root
