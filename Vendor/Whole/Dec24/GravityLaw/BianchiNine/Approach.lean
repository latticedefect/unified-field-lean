import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Decay
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Billiard
import Mathlib.Topology.Sequences

/-!
# The approach to the singularity

* `expanding_before`: a mixmaster solution whose volume grows at one time has a growing volume at all earlier times.
* `rescale b v T`: the solution seen from the time `T` toward the singularity, `β = −b + ½ log P(T)` in units of `len b v T = ∑ β(T)`
  and time in units of `len/P(T)`.
* `flow_rescaled`: these are `Rescaled` solutions as `T → −∞`; `rescale_lower`: they are above `−ε` for every `ε > 0` in the limit.
* `exists_limit`: Lipschitz functions with a common constant have a locally uniformly convergent subsequence.
* `flow_approach`: along every sequence of times tending to the singularity, a subsequence of the rescaled solutions converges, uniformly on
  bounded intervals, to a billiard.

On the proof path: these are the compactness and the time of the equations behind the limits in volume time (`Flow.coneBilliard`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-! ## 1. The volume grows from the singularity -/

/-- The forces do not all vanish where the potential does. -/
theorem force_ne_zero {b : Fin 3 → ℝ} (hV : wallPot b = 0) :
    0 < wallForce b 0 ^ 2 + wallForce b 1 ^ 2 + wallForce b 2 ^ 2 := by
  by_contra hc
  push Not at hc
  have z : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0 := fun x y z h => by
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  obtain ⟨h0, h1, h2⟩ := z _ _ _ hc
  have key : ∀ i, wallForce b i = 0 → 2 * exp (2 * b i) = ∑ j, exp (2 * b j) := fun i hi => by
    rw [wallForce_symm, hV] at hi
    have h3 : exp (2 * b i) * (∑ j, exp (2 * b j) - 2 * exp (2 * b i)) = 0 := by linear_combination hi
    have := (mul_eq_zero.1 h3).resolve_left (Real.exp_ne_zero _)
    linarith
  have k0 := key 0 h0
  have k1 := key 1 h1
  have k2 := key 2 h2
  rw [Fin.sum_univ_three] at k0 k1 k2
  linarith [Real.exp_pos (2 * b 0), Real.exp_pos (2 * b 1), Real.exp_pos (2 * b 2)]

/-- **A volume that grows at one time grew at all earlier times.** -/
theorem expanding_before {b v : Fin 3 → ℝ → ℝ} {a t₀ t₁ : ℝ} (ht₁ : t₁ < t₀)
    (d2 : ∀ t ∈ Ioo a t₀, ∀ i, HasDerivAt (v i) (wallForce (fun k => b k t) i) t)
    (con : ∀ t ∈ Ioo a t₀, dewitt (fun i => v i t) + pot b t = 0) (h1 : 0 < expan v t₁) :
    ∀ t, a < t → t ≤ t₁ → 0 < expan v t := by
  have dE : ∀ t ∈ Ioo a t₀, HasDerivAt (expan v) (pot b t) t := fun t ht => by
    have h1 : HasDerivAt (expan v) _ t := ((d2 t ht 0).add (d2 t ht 1)).add (d2 t ht 2)
    refine h1.congr_deriv ?_
    rw [pot, wallPot_eq, wallForce_zero, wallForce_one, wallForce_two]
    ring
  have hsq : ∀ t ∈ Ioo a t₀, pot b t = expan v t ^ 2 - (v 0 t ^ 2 + v 1 t ^ 2 + v 2 t ^ 2) := fun t ht => by
    have := con t ht
    simp only [dewitt, Fin.sum_univ_three] at this
    rw [expan]; linarith
  intro t hat ht
  by_contra hc
  push Not at hc
  -- the last time at which the volume does not grow
  set A := Icc t t₁ ∩ expan v ⁻¹' Iic 0 with hA
  have hcont : ContinuousOn (expan v) (Icc t t₁) := fun r hr =>
    (dE r ⟨hat.trans_le hr.1, hr.2.trans_lt ht₁⟩).continuousAt.continuousWithinAt
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨t, left_mem_Icc.2 ht, hc⟩
  have hbdd : BddAbove A := ⟨t₁, fun s hs => hs.1.2⟩
  set s := sSup A with hs
  have hsA : s ∈ A := hAc.csSup_mem hAne hbdd
  have hs1 : s < t₁ := lt_of_le_of_ne hsA.1.2 fun e => absurd h1 (not_lt.2 (e ▸ hsA.2))
  have hs0 : s ∈ Ioo a t₀ := ⟨hat.trans_le hsA.1.1, hs1.trans ht₁⟩
  have hafter : ∀ r, s < r → r ≤ t₁ → 0 < expan v r := fun r hr hr1 => by
    by_contra h2
    exact absurd (le_csSup hbdd ⟨⟨hsA.1.1.trans hr.le, hr1⟩, not_lt.1 h2⟩) (not_le.2 hr)
  have hPs : expan v s = 0 := by
    refine le_antisymm hsA.2 ?_
    have h2 : Tendsto (expan v) (𝓝[>] s) (𝓝 (expan v s)) := (dE s hs0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT hs1] with r hr
    exact (hafter r hr.1 hr.2.le).le
  -- the slopes on the right of `s`
  have slope : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' s → f s = 0 →
      Tendsto (fun r => f r / (r - s)) (𝓝[>] s) (𝓝 f') := fun {f f'} hf hf0 => by
    have h2 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono s (fun r (hr : s < r) => ne_of_gt hr) : 𝓝[>] s ≤ 𝓝[≠] s)
    refine h2.congr fun r => ?_
    rw [slope_def_field, hf0, sub_zero]
  have hVs0 : 0 ≤ pot b s := by
    refine ge_of_tendsto (slope (dE s hs0) hPs) ?_
    filter_upwards [Ioo_mem_nhdsGT hs1] with r hr
    exact div_nonneg (hafter r hr.1 hr.2.le).le (sub_nonneg.2 hr.1.le)
  have hVs := hsq s hs0
  rw [hPs] at hVs
  have hv : v 0 s = 0 ∧ v 1 s = 0 ∧ v 2 s = 0 := by
    have p0 := sq_nonneg (v 0 s)
    have p1 := sq_nonneg (v 1 s)
    have p2 := sq_nonneg (v 2 s)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
      pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
  have hV0 : pot b s = 0 := by rw [hVs, hv.1, hv.2.1, hv.2.2]; ring
  -- the potential is negative just after `s`
  have hlim : Tendsto (fun r => pot b r / (r - s) ^ 2) (𝓝[>] s) (𝓝 (pot b s ^ 2 - (wallForce (fun k => b k s) 0 ^ 2 +
      wallForce (fun k => b k s) 1 ^ 2 + wallForce (fun k => b k s) 2 ^ 2))) := by
    have h2 := ((slope (dE s hs0) hPs).pow 2).sub ((((slope (d2 s hs0 0) hv.1).pow 2).add
      ((slope (d2 s hs0 1) hv.2.1).pow 2)).add ((slope (d2 s hs0 2) hv.2.2).pow 2))
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs1] with r hr
    rw [hsq r ⟨hs0.1.trans hr.1, hr.2.trans ht₁⟩]
    have : r - s ≠ 0 := (sub_pos.2 hr.1).ne'
    field_simp
  have hneg : pot b s ^ 2 - (wallForce (fun k => b k s) 0 ^ 2 + wallForce (fun k => b k s) 1 ^ 2 +
      wallForce (fun k => b k s) 2 ^ 2) < 0 := by
    rw [hV0]; have := force_ne_zero (b := fun k => b k s) hV0; linarith
  obtain ⟨r₀, hr₀, hr₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hlim.eventually_lt_const hneg).and (Ioo_mem_nhdsGT hs1))
  have hr₀s : s < r₀ := hr₀
  set r := (s + r₀) / 2 with hr
  have hrI : r ∈ Ioo s r₀ := ⟨by linarith, by linarith⟩
  have hr1 : r < t₁ := (hr₀' hrI).2.2
  have h3 := mvt_le (f := expan v) (f' := pot b) (α := s) (β := r) (C := 0)
    (fun x hx => dE x ⟨hs0.1.trans_le hx.1, hx.2.trans_lt (hr1.trans ht₁)⟩) (fun x hx => by
      rcases hx.1.eq_or_lt with e | e
      · rw [← e, hV0]
      · have h4 : pot b x / (x - s) ^ 2 < 0 := (hr₀' ⟨e, hx.2.trans_lt hrI.2⟩).1
        have h5 : 0 < (x - s) ^ 2 := pow_pos (sub_pos.2 e) 2
        rw [div_lt_iff₀ h5, zero_mul] at h4
        exact h4.le) (left_mem_Icc.2 hrI.1.le) (right_mem_Icc.2 hrI.1.le) hrI.1.le
  have h4 := hafter r hrI.1 hr1.le
  rw [hPs] at h3
  linarith

/-- A `C²` mixmaster solution whose volume grows at one time `t₁` is a flow before `t₁`. -/
theorem IsMixmaster.flow_of_expanding {b : Fin 3 → ℝ → ℝ} {t₀ t₁ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀))
    (h : IsMixmaster b (Iio t₀)) (ht₁ : t₁ < t₀) (h1 : 0 < ∑ i, deriv (b i) t₁) :
    Flow b (fun i => deriv (b i)) t₁ := by
  have hb' : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₁) := fun i => (hb i).mono (Iio_subset_Iio ht₁.le)
  refine IsMixmaster.flow hb' (fun t ht => h t (ht.trans ht₁)) fun t ht => ?_
  have h2 := expanding_before (b := b) (v := fun i => deriv (b i)) (a := t - 1) ht₁ (fun t ht i => by
      rw [← (h t ht.2).2 i]
      exact (RH.GravityLaw.Kasner.differentiableAt_deriv ((hb i).contDiffAt (isOpen_Iio.mem_nhds ht.2))).hasDerivAt)
    (fun t ht => (h t ht.2).1) (by simpa [expan, Fin.sum_univ_three] using h1) t (by linarith) (le_of_lt ht)
  simpa [expan, Fin.sum_univ_three] using h2

/-! ## 2. The rescaled solutions -/

/-- The unit of length at the time `T`: `−S + (3/2) log P`, the sum of `−bᵢ + ½ log P`. -/
def len (b v : Fin 3 → ℝ → ℝ) (T : ℝ) : ℝ := -(3 / 4) * lu b v T

/-- The solution seen from `T` toward the singularity: `(−bᵢ(T − (len/P) τ) + ½ log P)/len`, `P = P(T)`. -/
def rescale (b v : Fin 3 → ℝ → ℝ) (T : ℝ) (i : Fin 3) (τ : ℝ) : ℝ :=
  (-b i (T - len b v T / expan v T * τ) + 1 / 2 * log (expan v T)) / len b v T

/-- Its velocity `bᵢ'(T − (len/P) τ)/P`. -/
def rescaleV (b v : Fin 3 → ℝ → ℝ) (T : ℝ) (i : Fin 3) (τ : ℝ) : ℝ :=
  v i (T - len b v T / expan v T * τ) / expan v T

theorem exp_shift {a k : ℝ} (hk : 0 < k) : exp (2 * (a - 1 / 2 * log k)) = exp (2 * a) / k := by
  rw [show 2 * (a - 1 / 2 * log k) = 2 * a - log k by ring, Real.exp_sub, Real.exp_log hk]

theorem wallPot_shift {k : ℝ} (hk : 0 < k) (b : Fin 3 → ℝ) :
    wallPot (fun i => b i - 1 / 2 * log k) = wallPot b / k ^ 2 := by
  rw [wallPot_eq, wallPot_eq]
  simp only [exp_shift hk]
  field_simp

theorem wallForce_shift {k : ℝ} (hk : 0 < k) (b : Fin 3 → ℝ) (i : Fin 3) :
    wallForce (fun i => b i - 1 / 2 * log k) i = wallForce b i / k ^ 2 := by
  rw [wallForce_symm, wallForce_symm, wallPot_shift hk]
  simp only [exp_shift hk, ← Finset.sum_div]
  field_simp

/-- **Flows seen from times `T n`, with units of length tending to infinity, are rescaled mixmaster solutions.** -/
theorem rescaled_seq {b v : ℕ → Fin 3 → ℝ → ℝ} {t₀ T : ℕ → ℝ} {M : ℝ} (h : ∀ n, Flow (b n) (v n) (t₀ n))
    (hTt : ∀ n, T n < t₀ n) (hTL : ∀ n, 0 < len (b n) (v n) (T n))
    (hLtop : Tendsto (fun n => len (b n) (v n) (T n)) atTop atTop) (hM : ∀ n, lu (b n) (v n) (T n) ≤ M) :
    Rescaled (fun n => rescale (b n) (v n) (T n)) (fun n => rescaleV (b n) (v n) (T n))
      (fun n => len (b n) (v n) (T n)) (1 + 9 / 4 * exp M) := by
  have hP : ∀ n, 0 < expan (v n) (T n) := fun n => (h n).pos _ (hTt n)
  have hq : ∀ n, 0 < len (b n) (v n) (T n) / expan (v n) (T n) := fun n => div_pos (hTL n) (hP n)
  have hle : ∀ n τ, 0 ≤ τ → T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ ≤ T n := fun n τ hτ => by
    linarith [mul_nonneg (hq n).le hτ]
  have hlt : ∀ n τ, 0 ≤ τ → T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ < t₀ n := fun n τ hτ => (hle n τ hτ).trans_lt (hTt n)
  have hd : ∀ n τ, HasDerivAt (fun τ => T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ) (-(len (b n) (v n) (T n) / expan (v n) (T n))) τ :=
    fun n τ => by simpa using ((hasDerivAt_id' τ).const_mul (len (b n) (v n) (T n) / expan (v n) (T n))).const_sub (T n)
  have hback : ∀ n τ, (fun k => -(len (b n) (v n) (T n) * rescale (b n) (v n) (T n) k τ)) =
      fun k => b n k (T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ) - 1 / 2 * log (expan (v n) (T n)) := fun n τ => by
    funext k
    have := (hTL n).ne'
    rw [rescale]; field_simp; ring
  refine ⟨fun n τ hτ i => ?_, fun n τ hτ i => ?_, fun n τ hτ => ?_, fun n τ hτ i => ?_, hTL, hLtop,
    fun n τ hτ => ?_, fun n τ hτ => ?_⟩
  · have h1 := (((((h n).d1 _ (hlt n τ hτ) i).comp τ (hd n τ)).neg).add_const (1 / 2 * log (expan (v n) (T n)))).div_const
      (len (b n) (v n) (T n))
    refine h1.congr_deriv ?_
    have := (hTL n).ne'
    have := (hP n).ne'
    rw [rescaleV]; field_simp
  · have h1 := (((h n).d2 _ (hlt n τ hτ) i).comp τ (hd n τ)).div_const (expan (v n) (T n))
    refine h1.congr_deriv ?_
    rw [hback, wallForce_shift (hP n)]
    have := (hP n).ne'
    field_simp
  · rw [hback, wallPot_shift (hP n)]
    have h1 := (h n).con _ (hlt n τ hτ)
    rw [dewitt_eq] at h1 ⊢
    simp only [rescaleV]
    have := (hP n).ne'
    rw [pot] at h1
    generalize T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ = s at h1 ⊢
    generalize wallPot (fun k => b n k s) = V at h1 ⊢
    field_simp
    linear_combination h1
  · have h1 := (h n).velocity_bound (hle n τ hτ) (hTt n)
    set K := 1 + 9 / 4 * exp (M) with hK
    have hKK : 1 + 9 / 4 * exp (lu (b n) (v n) (T n)) ≤ K := by
      have := Real.exp_le_exp.2 (hM n)
      linarith
    have hK1 : 1 ≤ K := by have := Real.exp_pos (M); linarith
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hKK (sq_nonneg (expan (v n) (T n))))
    have h3 : (v n i (T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ)) ^ 2 ≤ K * expan (v n) (T n) ^ 2 := by
      set s := T n - len (b n) (v n) (T n) / expan (v n) (T n) * τ
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [sq_nonneg (v n 0 s), sq_nonneg (v n 1 s), sq_nonneg (v n 2 s)]
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    rw [rescaleV, div_pow, div_le_iff₀ (pow_pos (hP n) 2)]
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  · have h1 := (h n).sumB_mono (hle n τ hτ) (hTt n)
    simp only [rescale]
    rw [← add_div, ← add_div, le_div_iff₀ (hTL n)]
    have e : len (b n) (v n) (T n) = -sumB (b n) (T n) + 3 / 2 * log (expan (v n) (T n)) := by rw [len, lu]; ring
    rw [one_mul, e]
    rw [e] at h1
    unfold sumB at h1 ⊢
    linarith
  · have h1 := (h n).pos _ (hlt n τ hτ)
    simp only [rescaleV]
    rw [← add_div, ← add_div]
    exact div_pos h1 (hP n)

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.len_tendsto : Tendsto (len b v) atBot atTop := by
  obtain ⟨c, hc, C, hC⟩ := h.lu_decay (sub_one_lt t₀)
  have h1 : Tendsto (fun t => -(3 / 4) * (C + c * sumB b t)) atBot atTop :=
    (tendsto_atBot_add_const_left _ C (h.sumB_tendsto.const_mul_atBot hc)).const_mul_atBot_of_neg (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_le_atBot (t₀ - 1)] with t ht
  have := hC t ht
  rw [len]; linarith

/-- **The solutions seen from `T n → −∞` are rescaled mixmaster solutions.** -/
theorem Flow.rescaled {t₁ : ℝ} (ht₁ : t₁ < t₀) {T : ℕ → ℝ} (hT : Tendsto T atTop atBot) (hT1 : ∀ n, T n ≤ t₁)
    (hTL : ∀ n, 0 < len b v (T n)) : Rescaled (fun n => rescale b v (T n)) (fun n => rescaleV b v (T n))
      (fun n => len b v (T n)) (1 + 9 / 4 * exp (lu b v t₁)) :=
  rescaled_seq (fun _ => h) (fun n => (hT1 n).trans_lt ht₁) hTL (h.len_tendsto.comp hT) fun n => h.lu_mono (hT1 n) ht₁

/-- The sum of the rescaled scale factors and of the velocities is `1` at `τ = 0`. -/
theorem Flow.rescale_zero {T : ℝ} (hT : T < t₀) (hL : 0 < len b v T) :
    rescale b v T 0 0 + rescale b v T 1 0 + rescale b v T 2 0 = 1 ∧
      rescaleV b v T 0 0 + rescaleV b v T 1 0 + rescaleV b v T 2 0 = 1 := by
  have hP := (h.pos T hT).ne'
  have e : len b v T = -sumB b T + 3 / 2 * log (expan v T) := by rw [len, lu]; ring
  constructor
  · simp only [rescale, mul_zero, sub_zero]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hL.ne', e, sumB]; ring
  · simp only [rescaleV, mul_zero, sub_zero]
    rw [← add_div, ← add_div]
    exact div_self hP

/-- **The rescaled scale factors are above `−ε` in the limit.** -/
theorem Flow.rescale_lower {t₁ : ℝ} (ht₁ : t₁ < t₀) : ∃ a : ℝ, 0 ≤ a ∧ ∀ ε > 0, ∃ C, ∀ T ≤ t₁, 0 < len b v T →
    ∀ τ, 0 ≤ τ → ∀ i, -(C / len b v T + ε * (a + a * τ)) ≤ rescale b v T i τ := by
  obtain ⟨c, hc, C1, hC1⟩ := h.lu_decay ht₁
  set K := 1 + 9 / 4 * exp (lu b v t₁) with hK
  have hK1 : 1 ≤ K := by have := Real.exp_pos (lu b v t₁); linarith
  have ha1 : 0 ≤ 4 / (3 * c) := by positivity
  refine ⟨4 / (3 * c) + K, by linarith, fun ε hε => ?_⟩
  obtain ⟨C2, hC2⟩ := h.scale_bound ht₁ (ε := 2 * ε) (by linarith)
  refine ⟨1 / 2 * log K + 1 / 2 * C2 + ε * (|sumB b t₁| + 4 / (3 * c) * (3 / 4 * |C1|)), fun T hT hL τ hτ i => ?_⟩
  have hTt := hT.trans_lt ht₁
  have hP := h.pos T hTt
  set L := len b v T with hLdef
  set k := expan v T with hk
  set t := T - L / k * τ with ht
  have hq : 0 < L / k := div_pos hL hP
  have htT : t ≤ T := by linarith [mul_nonneg hq.le hτ]
  have htt := htT.trans_lt hTt
  have hPt := h.pos t htt
  have hKT : 1 + 9 / 4 * exp (lu b v T) ≤ K := by
    have := Real.exp_le_exp.2 (h.lu_mono hT ht₁); linarith
  -- the expansion before `T`
  have hPle : ∀ s ≤ T, expan v s ≤ K * k := fun s hs => by
    have h1 := h.energy_mono hs hTt
    rw [h.exp_lu hTt] at h1
    have h2 := (Real.exp_pos (4 / 3 * sumB b s)).le
    have h3 : expan v s ^ 2 ≤ (1 + 9 / 4 * exp (lu b v T)) * k ^ 2 := by linarith
    have h4 := h3.trans (mul_le_mul_of_nonneg_right hKT (sq_nonneg k))
    refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg k)
  have h1 : log (expan v t) ≤ log K + log k := by
    rw [← Real.log_mul (by linarith) hP.ne']
    exact Real.log_le_log hPt (hPle t htT)
  -- the volume at `t`
  have h2 : sumB b T - sumB b t ≤ K * L * τ := by
    have h3 := mvt_le (f := sumB b) (f' := expan v) (α := t) (β := T) (C := K * k)
      (fun x hx => h.hasDerivAt_sumB (hx.2.trans_lt hTt)) (fun x hx => hPle x hx.2) (left_mem_Icc.2 htT)
      (right_mem_Icc.2 htT) htT
    refine h3.trans_eq ?_
    rw [ht]; field_simp; ring
  have h3 : |sumB b t| ≤ |sumB b t₁| + 4 / (3 * c) * (L + 3 / 4 * |C1|) + K * L * τ := by
    have h4 := hC1 T hT
    have h5 : -(c * sumB b T) ≤ 4 / 3 * (L + 3 / 4 * |C1|) := by
      have : L = -(3 / 4) * lu b v T := rfl
      have := le_abs_self C1
      linarith
    have h6 : -sumB b T ≤ 4 / (3 * c) * (L + 3 / 4 * |C1|) := by
      have e : 4 / (3 * c) * (L + 3 / 4 * |C1|) = 4 / 3 * (L + 3 / 4 * |C1|) / c := by field_simp
      rw [e, le_div_iff₀ hc]; linarith
    have h7 := h.sumB_mono (htT.trans hT) ht₁
    have p1 : 0 ≤ 4 / (3 * c) * (L + 3 / 4 * |C1|) := by positivity
    have p2 : 0 ≤ K * L * τ := by positivity
    rw [abs_le]
    constructor
    · linarith [abs_nonneg (sumB b t₁)]
    · linarith [le_abs_self (sumB b t₁)]
  have h4 := hC2 t (htT.trans hT) i
  have h5 := mul_le_mul_of_nonneg_left h3 hε.le
  rw [rescale, le_div_iff₀ hL]
  have p3 : 0 ≤ ε * K * L := by positivity
  have p4 : 0 ≤ ε * (4 / (3 * c)) * L * τ := by positivity
  have e : -((1 / 2 * log K + 1 / 2 * C2 + ε * (|sumB b t₁| + 4 / (3 * c) * (3 / 4 * |C1|))) / L +
      ε * (4 / (3 * c) + K + (4 / (3 * c) + K) * τ)) * L =
      -(1 / 2 * log K + 1 / 2 * C2 + ε * (|sumB b t₁| + 4 / (3 * c) * (3 / 4 * |C1|)) + ε * (4 / (3 * c)) * L +
        ε * K * L + ε * (4 / (3 * c)) * L * τ + ε * K * L * τ) := by
    field_simp
    ring
  rw [e]
  linarith

end

/-! ## 3. Compactness -/

/-- **Functions on `[0, ∞)` with a common Lipschitz constant, bounded at `0`, have a subsequence converging uniformly on bounded
intervals.** -/
theorem exists_limit {u : ℕ → Fin 3 → ℝ → ℝ} {K R : ℝ} (hK : 0 ≤ K)
    (hu : ∀ n i s t, 0 ≤ s → 0 ≤ t → |u n i t - u n i s| ≤ K * |t - s|) (hR : ∀ n i, |u n i 0| ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : Fin 3 → ℝ → ℝ, (∀ i τ, 0 ≤ τ → Tendsto (fun n => u (φ n) i τ) atTop (𝓝 (B i τ))) ∧
      ∀ i A, TendstoUniformlyOn (fun n τ => u (φ n) i τ) (B i) atTop (Icc 0 A) := by
  -- a subsequence converging at the rational times
  set S : Set (Fin 3 × ℚ → ℝ) := Set.pi univ fun p => Icc (-(R + K * |(p.2 : ℝ)|)) (R + K * |(p.2 : ℝ)|) with hS
  have hSc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, (fun p : Fin 3 × ℚ => u n p.1 |(p.2 : ℝ)|) ∈ S := fun n p _ => by
    have h1 := hu n p.1 0 |(p.2 : ℝ)| le_rfl (abs_nonneg _)
    rw [sub_zero, abs_abs] at h1
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (hR n p.1)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := hSc.tendsto_subseq hmem
  have hq : ∀ i (q : ℚ), Tendsto (fun n => u (φ n) i |(q : ℝ)|) atTop (𝓝 (a (i, q))) := fun i q =>
    (tendsto_pi_nhds.1 ha) (i, q)
  -- it converges everywhere
  have hcv : ∀ i τ, 0 ≤ τ → ∃ l, Tendsto (fun n => u (φ n) i τ) atTop (𝓝 l) := by
    intro i τ hτ
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ < τ + ε / (3 * (K + 1)) by linarith [show 0 < ε / (3 * (K + 1)) by positivity])
    have hq0 : (0 : ℝ) ≤ q := hτ.trans hq1.le
    have hKq : K * |τ - q| ≤ ε / 3 := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      have h1 : (K + 1) * (ε / (3 * (K + 1))) = ε / 3 := by field_simp
      have h2 : (K + 1) * (q - τ) ≤ (K + 1) * (ε / (3 * (K + 1))) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 (hq i q).cauchySeq (ε / 3) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    have h1 := hM m hm n hn
    rw [abs_of_nonneg hq0, Real.dist_eq] at h1
    have h2 := (hu (φ m) i q τ hq0 hτ).trans hKq
    have h3 := (hu (φ n) i q τ hq0 hτ).trans hKq
    rw [Real.dist_eq]
    have a1 := abs_lt.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  choose! B hB using hcv
  refine ⟨φ, hφ, B, hB, fun i A => ?_⟩
  have hBl : ∀ s t, 0 ≤ s → 0 ≤ t → |B i t - B i s| ≤ K * |t - s| := fun s t hs ht =>
    le_of_tendsto ((hB i t ht).sub (hB i s hs)).abs (Eventually.of_forall fun n => hu _ i s t hs ht)
  -- a finite net
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hη : 0 < ε / (3 * (K + 1)) := by positivity
  obtain ⟨F, hFs, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).elim_nhds_subcover (fun x => Metric.ball x (ε / (3 * (K + 1))))
    fun x _ => Metric.ball_mem_nhds x hη
  have h1 : ∀ᶠ n in atTop, ∀ x ∈ F, |u (φ n) i x - B i x| < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have := (Metric.tendsto_nhds.1 (hB i x (hFs x hx).1)) (ε / 3) (by positivity)
    simpa only [Real.dist_eq] using this
  filter_upwards [h1] with n hn τ hτ
  obtain ⟨x, hx, hxτ⟩ := mem_iUnion₂.1 (hF hτ)
  have hx0 := (hFs x hx).1
  have hKx : K * |τ - x| ≤ ε / 3 := by
    rw [Metric.mem_ball, Real.dist_eq] at hxτ
    have h1 : (K + 1) * (ε / (3 * (K + 1))) = ε / 3 := by field_simp
    have h2 : (K + 1) * |τ - x| ≤ (K + 1) * (ε / (3 * (K + 1))) := mul_le_mul_of_nonneg_left hxτ.le (by linarith)
    linarith [abs_nonneg (τ - x)]
  have a1 := abs_lt.1 (hn x hx)
  have a2 := abs_le.1 ((hu (φ n) i x τ hx0 hτ.1).trans hKx)
  have a3 := abs_le.1 ((hBl x τ hx0 hτ.1).trans hKx)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ## 4. The approach -/

/-- **The approach to the singularity, for flows.** Along every sequence `T n → −∞` the unit of length tends to infinity, and a subsequence
of the solutions seen from `T n` converges, uniformly on bounded intervals, to a billiard `B` with `∑ B(0) = 1`; if `B(0)` is inside the
cone of the DeWitt form, `B` stays inside and does not stop. -/
theorem flow_approach {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) {T : ℕ → ℝ} (hT : Tendsto T atTop atBot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : Fin 3 → ℝ → ℝ,
      (∀ i A, TendstoUniformlyOn (fun n τ => rescale b v (T (φ n)) i τ) (B i) atTop (Icc 0 A)) ∧
      IsBilliard B ∧ B 0 0 + B 1 0 + B 2 0 = 1 ∧
      (∀ s t, 0 ≤ s → s ≤ t → dewitt (fun i => B i t) ≤ dewitt fun i => B i s) ∧
      (dewitt (fun i => B i 0) < 0 → ∀ A, ∃ c > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ A →
        c * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s)) := by
  set t₁ := t₀ - 1 with ht₁
  have ht₁' : t₁ < t₀ := by linarith
  obtain ⟨a, ha, hlow⟩ := h.rescale_lower ht₁'
  obtain ⟨C1, hC1⟩ := hlow 1 one_pos
  -- far enough toward the singularity
  have hev : ∀ᶠ n in atTop, T n ≤ t₁ ∧ 0 < len b v (T n) ∧ |C1| < len b v (T n) :=
    (hT.eventually_le_atBot t₁).and (((h.len_tendsto.comp hT).eventually_gt_atTop 0).and
      ((h.len_tendsto.comp hT).eventually_gt_atTop |C1|))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set T' := fun n => T (n + N) with hT'
  have hT't : Tendsto T' atTop atBot := hT.comp (tendsto_add_atTop_nat N)
  have hT1 : ∀ n, T' n ≤ t₁ := fun n => (hN _ (Nat.le_add_left N n)).1
  have hTL : ∀ n, 0 < len b v (T' n) := fun n => (hN _ (Nat.le_add_left N n)).2.1
  have hTC : ∀ n, |C1| < len b v (T' n) := fun n => (hN _ (Nat.le_add_left N n)).2.2
  have hR := h.rescaled ht₁' hT't hT1 hTL
  have h0 : ∀ n, _ := fun n => h.rescale_zero ((hT1 n).trans_lt ht₁') (hTL n)
  -- the starting points are bounded
  have hbd : ∀ n i, |rescale b v (T' n) i 0| ≤ 1 + 2 * (1 + a) := by
    intro n i
    have hge : ∀ i, -(1 + a) ≤ rescale b v (T' n) i 0 := fun i => by
      have h1 := hC1 (T' n) (hT1 n) (hTL n) 0 le_rfl i
      have h2 : C1 / len b v (T' n) ≤ 1 := (div_le_one (hTL n)).2 ((le_abs_self C1).trans (hTC n).le)
      linarith
    have h1 := (h0 n).1
    have g0 := hge 0
    have g1 := hge 1
    have g2 := hge 2
    rw [abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith
  obtain ⟨φ, hφ, B, hB, hBu⟩ := exists_limit hR.K_nonneg (fun n i s t hs ht => hR.lip n i hs ht) hbd
  have hT'φ : Tendsto (fun n => T' (φ n)) atTop atBot := hT't.comp hφ.tendsto_atTop
  have hRφ := h.rescaled ht₁' hT'φ (fun n => hT1 _) (fun n => hTL _)
  -- the limit is in the cone
  have hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ := by
    intro τ hτ i
    have h1 : ∀ ε > 0, -(ε * (a + a * τ)) ≤ B i τ := by
      intro ε hε
      obtain ⟨C, hC⟩ := hlow ε hε
      have h2 : Tendsto (fun n => -(C / len b v (T' (φ n)) + ε * (a + a * τ))) atTop (𝓝 (-(0 + ε * (a + a * τ)))) :=
        (((h.len_tendsto.comp hT'φ).const_div_atTop C).add_const _).neg
      rw [zero_add] at h2
      exact le_of_tendsto_of_tendsto' h2 (hB i τ hτ) fun n => hC _ (hT1 _) (hTL _) τ hτ i
    have h2 : Tendsto (fun ε => -(ε * (a + a * τ))) (𝓝[>] 0) (𝓝 (-(0 * (a + a * τ)))) :=
      ((by fun_prop : Continuous fun ε : ℝ => -(ε * (a + a * τ))).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, neg_zero] at h2
    exact le_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun ε hε => h1 ε hε)
  refine ⟨fun n => φ n + N, fun m n hmn => Nat.add_lt_add_right (hφ hmn) N, B, hBu, hRφ.isBilliard hB hBn, ?_,
    fun s t hs hst => hRφ.inside hB hBn hs hst, fun hin A => ?_⟩
  · have h1 := ((hB 0 0 le_rfl).add (hB 1 0 le_rfl)).add (hB 2 0 le_rfl)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ((h0 (φ n)).1).symm)
  · exact hRφ.speed hB hBn hin one_pos (Eventually.of_forall fun n => ((h0 (φ n)).2).ge) A

end RH.GravityLaw.BianchiNine
