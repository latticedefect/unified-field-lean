import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Slow
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Cusp

/-!
# The solution in volume time

The volume `e^(∑ b)` decreases to `0` toward the singularity, so `s = −∑ b` is a time there.

* `volTime b t₀ s`: the time before `t₀` at which `∑ b = −s`. `blow b t₀ ℓ i l = −bᵢ(volTime (ℓ l))/ℓ`: the scale factors in units of
  length `ℓ`, as functions of the volume time `l`; their sum is `l`.
* `Flow.exists_blow_limit`: for `ℓ n → ∞` a subsequence converges, uniformly on every `[a, A]`, `0 < a`.
* `Flow.restart`: the limit from the time `l₁` on is a limit of `Rescaled` solutions, with the time changed.
* `Rescaled.speed_start`: away from two walls the rescaled solutions do not stop for a definite time.

On the proof path: in this time the limits of `−b` never stop, and their law at the walls holds at every volume.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set
open scoped BigOperators Topology

/-- The time before `t₀` at which `∑ b = −s`. -/
def volTime (b : Fin 3 → ℝ → ℝ) (t₀ s : ℝ) : ℝ := Function.invFunOn (sumB b) (Iio t₀) (-s)

/-- The scale factors `−bᵢ` in units of length `ℓ`, at the volume time `l`. -/
def blow (b : Fin 3 → ℝ → ℝ) (t₀ ℓ : ℝ) (i : Fin 3) (l : ℝ) : ℝ := -b i (volTime b t₀ (ℓ * l)) / ℓ

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀)

include h

theorem Flow.strictMono : StrictMonoOn (sumB b) (Iio t₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio t₀) (fun t ht => (h.hasDerivAt_sumB ht).continuousAt.continuousWithinAt)
    fun t ht => ?_
  have ht' : t ∈ Iio t₀ := interior_subset ht
  rw [(h.hasDerivAt_sumB ht').deriv]; exact h.pos t ht'

theorem Flow.volTime_eq {t : ℝ} (ht : t < t₀) : volTime b t₀ (-sumB b t) = t := by
  rw [volTime, neg_neg]
  exact h.strictMono.injOn.leftInvOn_invFunOn ht

theorem Flow.volTime_spec {s t₁ : ℝ} (ht₁ : t₁ < t₀) (hs : -sumB b t₁ ≤ s) :
    volTime b t₀ s ≤ t₁ ∧ sumB b (volTime b t₀ s) = -s := by
  obtain ⟨r, h1, h2⟩ := ((h.sumB_tendsto.eventually_lt_atBot (-s)).and (eventually_le_atBot t₁)).exists
  have hc : ContinuousOn (sumB b) (Icc r t₁) := fun x hx =>
    (h.hasDerivAt_sumB (hx.2.trans_lt ht₁)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h2 hc ⟨h1.le, by linarith⟩
  have e : volTime b t₀ s = t := by
    have := h.volTime_eq (ht.2.trans_lt ht₁)
    rwa [hte, neg_neg] at this
  rw [e]
  exact ⟨ht.2, hte⟩

theorem Flow.volTime_tendsto : Tendsto (volTime b t₀) atTop atBot := by
  rw [tendsto_atBot]
  intro M
  have hm : min M (t₀ - 1) < t₀ := (min_le_right _ _).trans_lt (by linarith)
  filter_upwards [eventually_ge_atTop (-sumB b (min M (t₀ - 1)))] with s hs
  exact (h.volTime_spec hm hs).1.trans (min_le_left _ _)

/-- In volume time the scale factors are Lipschitz. -/
theorem Flow.lip_volTime {s s' : ℝ} (hs : -sumB b (t₀ - 1) ≤ s) (hs' : -sumB b (t₀ - 1) ≤ s') (i : Fin 3) :
    |b i (volTime b t₀ s') - b i (volTime b t₀ s)| ≤ velK b v (t₀ - 1) * |s' - s| := by
  have hlt := sub_one_lt t₀
  obtain ⟨a1, a2⟩ := h.volTime_spec hlt hs
  obtain ⟨c1, c2⟩ := h.volTime_spec hlt hs'
  rcases le_total (volTime b t₀ s) (volTime b t₀ s') with h1 | h1
  · have h2 := h.lip_vol h1 c1 hlt i
    have h3 := h.sumB_mono h1 (c1.trans_lt hlt)
    rw [a2, c2] at h2 h3
    rw [abs_sub_comm s' s, abs_of_nonneg (by linarith : 0 ≤ s - s')]
    exact h2.trans_eq (by ring)
  · have h2 := h.lip_vol h1 a1 hlt i
    have h3 := h.sumB_mono h1 (a1.trans_lt hlt)
    rw [a2, c2] at h2 h3
    rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ s' - s)]
    exact h2.trans_eq (by ring)

theorem Flow.lip_blow {ℓ l l' : ℝ} (hℓ : 0 < ℓ) (hl : -sumB b (t₀ - 1) ≤ ℓ * l) (hl' : -sumB b (t₀ - 1) ≤ ℓ * l')
    (i : Fin 3) : |blow b t₀ ℓ i l' - blow b t₀ ℓ i l| ≤ velK b v (t₀ - 1) * |l' - l| := by
  have h1 := h.lip_volTime hl hl' i
  rw [blow, blow, ← sub_div, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, ← mul_sub, abs_mul, abs_of_pos hℓ] at *
  rw [show -b i (volTime b t₀ (ℓ * l')) - -b i (volTime b t₀ (ℓ * l)) =
    -(b i (volTime b t₀ (ℓ * l')) - b i (volTime b t₀ (ℓ * l))) by ring, abs_neg]
  exact h1.trans_eq (by ring)

/-- `bₖ' ≤ (1 + ε) P` near the singularity. -/
theorem Flow.slope_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atBot, T < t₀ ∧ ∀ s t, s ≤ t → t ≤ T → ∀ k,
    b k t - b k s ≤ (1 + ε) * (sumB b t - sumB b s) := by
  filter_upwards [eventually_lt_atBot t₀, h.len_tendsto.eventually_gt_atTop (-(3 / 4) * log (ε / 2))] with T hT hL
  refine ⟨hT, fun s t hst htT k => ?_⟩
  have hlu : exp (lu b v T) ≤ ε / 2 := by
    rw [← Real.exp_log (half_pos hε)]
    refine Real.exp_le_exp.2 ?_
    rw [len] at hL; linarith
  have h1 := mono_of_deriv (f := fun r => (1 + ε) * sumB b r - b k r) (f' := fun r => (1 + ε) * expan v r - v k r)
    (fun r hr => ((h.hasDerivAt_sumB hr).const_mul _).fun_sub (h.d1 r hr k)) hst (htT.trans_lt hT) fun r hr => by
      have hrT := hr.2.le.trans htT
      have hr0 := hrT.trans_lt hT
      have hP := h.pos r hr0
      have a1 := h.sum_sq hr0
      have a2 := pot_ge b r
      rw [h.exp_lu hr0] at a2
      have a3 := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (h.lu_mono hrT hT)).trans hlu) (sq_nonneg (expan v r))
      have a6 := mul_nonneg hε.le (sq_nonneg (expan v r))
      have a4 : v k r ^ 2 ≤ ((1 + ε) * expan v r) ^ 2 := by
        have a5 : v k r ^ 2 ≤ (1 + ε) * expan v r ^ 2 := by
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            linarith [sq_nonneg (v 0 r), sq_nonneg (v 1 r), sq_nonneg (v 2 r)]
        refine a5.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact sub_nonneg.2 (le_of_sq_le_sq a4 (by positivity))
  beta_reduce at h1
  linarith

/-- **Limits exist**: for `ℓ n → ∞` a subsequence of the scale factors in units `ℓ n` converges, uniformly on every `[a, A]` with
`0 < a`. -/
theorem Flow.exists_blow_limit {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : Fin 3 → ℝ → ℝ, ∀ i a A, 0 < a →
      TendstoUniformlyOn (fun n l => blow b t₀ (ℓ (φ n)) i l) (X i) atTop (Icc a A) := by
  set s₁ := -sumB b (t₀ - 1) with hs₁
  set K := velK b v (t₀ - 1) with hK
  have hK1 : 1 ≤ K := one_le_velK b v (t₀ - 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hℓ.eventually_ge_atTop 1)
  -- the volume time stopped at `s₁`
  set u : ℕ → Fin 3 → ℝ → ℝ := fun n i l => -b i (volTime b t₀ (max (ℓ (n + N) * l) s₁)) / ℓ (n + N) with hu
  have hpos : ∀ n, 1 ≤ ℓ (n + N) := fun n => hN _ (Nat.le_add_left N n)
  have hlip : ∀ n i s t, 0 ≤ s → 0 ≤ t → |u n i t - u n i s| ≤ K * |t - s| := by
    intro n i s t _ _
    have hp : 0 < ℓ (n + N) := by linarith [hpos n]
    have h1 := h.lip_volTime (le_max_right (ℓ (n + N) * s) s₁) (le_max_right (ℓ (n + N) * t) s₁) i
    simp only [hu]
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    rw [show ∀ x y : ℝ, -x - -y = -(x - y) from fun x y => by ring, abs_neg]
    refine h1.trans ?_
    have h2 : |max (ℓ (n + N) * t) s₁ - max (ℓ (n + N) * s) s₁| ≤ |ℓ (n + N) * t - ℓ (n + N) * s| :=
      (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    refine (mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ K)).trans_eq ?_
    rw [← mul_sub, abs_mul, abs_of_pos hp]; ring
  set R := |b 0 (volTime b t₀ (max 0 s₁))| + |b 1 (volTime b t₀ (max 0 s₁))| + |b 2 (volTime b t₀ (max 0 s₁))| with hR
  have hbd : ∀ n i, |u n i 0| ≤ R := by
    intro n i
    have hp := hpos n
    simp only [hu, mul_zero]
    rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < ℓ (n + N))]
    refine (div_le_self (abs_nonneg _) hp).trans ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hR] <;>
      linarith [abs_nonneg (b 0 (volTime b t₀ (max 0 s₁))), abs_nonneg (b 1 (volTime b t₀ (max 0 s₁))),
        abs_nonneg (b 2 (volTime b t₀ (max 0 s₁)))]
  obtain ⟨φ, hφ, X, -, hX⟩ := exists_limit (by linarith : 0 ≤ K) hlip hbd
  refine ⟨fun n => φ n + N, fun m n hmn => Nat.add_lt_add_right (hφ hmn) N, X, fun i a A ha => ?_⟩
  refine ((hX i A).mono (Icc_subset_Icc_left ha.le)).congr ?_
  have hℓφ : Tendsto (fun n => ℓ (φ n + N)) atTop atTop :=
    hℓ.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  filter_upwards [hℓφ.eventually_ge_atTop (s₁ / a)] with n hn l hl
  have hp : 0 < ℓ (φ n + N) := by linarith [hpos (φ n)]
  have h1 : s₁ ≤ ℓ (φ n + N) * l := by
    rw [div_le_iff₀ ha] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hl.1 hp.le)
  simp only [hu, blow]
  rw [max_eq_left h1]

variable {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) {X : Fin 3 → ℝ → ℝ}
  (hX : ∀ i, ∀ l, 0 < l → Tendsto (fun n => blow b t₀ (ℓ n) i l) atTop (𝓝 (X i l)))

include hℓ in
/-- Large multiples of `l > 0` are volume times before `t₁`. -/
theorem Flow.eventually_vol {l t₁ : ℝ} (hl : 0 < l) : ∀ᶠ n in atTop, 0 < ℓ n ∧ -sumB b t₁ ≤ ℓ n * l := by
  filter_upwards [hℓ.eventually_gt_atTop 0, hℓ.eventually_ge_atTop (-sumB b t₁ / l)] with n h1 h2
  exact ⟨h1, by rwa [div_le_iff₀ hl] at h2⟩

include hℓ hX

/-- The sum of the limits is the volume time. -/
theorem Flow.limit_volume {l : ℝ} (hl : 0 < l) : X 0 l + X 1 l + X 2 l = l := by
  refine tendsto_nhds_unique (((hX 0 l hl).add (hX 1 l hl)).add (hX 2 l hl)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.eventually_vol hℓ (t₁ := t₀ - 1) hl] with n hn
  have h1 := (h.volTime_spec (sub_one_lt t₀) hn.2).2
  simp only [blow]
  rw [← add_div, ← add_div, eq_div_iff hn.1.ne']
  unfold sumB at h1
  linarith

theorem Flow.limit_nonneg {l : ℝ} (hl : 0 < l) (i : Fin 3) : 0 ≤ X i l := by
  have key : ∀ ε > 0, -(ε * l) ≤ X i l := fun ε hε => by
    refine ge_of_tendsto (hX i l hl) ?_
    have h1 : Tendsto (fun n => volTime b t₀ (ℓ n * l)) atTop atBot := h.volTime_tendsto.comp (hℓ.atTop_mul_const hl)
    filter_upwards [h.eventually_vol hℓ (t₁ := t₀ - 1) hl, h1.eventually (h.scale_le hε)] with n hn h2
    have h3 := h2 i
    rw [(h.volTime_spec (sub_one_lt t₀) hn.2).2] at h3
    rw [blow, le_div_iff₀ hn.1]
    linarith
  by_contra hc
  push Not at hc
  have := key (-X i l / (2 * l)) (div_pos (by linarith) (by linarith))
  have e : -X i l / (2 * l) * l = -X i l / 2 := by field_simp
  rw [e] at this
  linarith

theorem Flow.limit_lipschitz {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (i : Fin 3) :
    |X i l' - X i l| ≤ velK b v (t₀ - 1) * |l' - l| := by
  refine le_of_tendsto ((hX i l' hl').sub (hX i l hl)).abs ?_
  filter_upwards [h.eventually_vol hℓ (t₁ := t₀ - 1) hl, h.eventually_vol hℓ (t₁ := t₀ - 1) hl'] with n h1 h2
  exact h.lip_blow h1.1 h1.2 h2.2 i

/-- **Each scale factor grows at most as fast as the volume time.** -/
theorem Flow.limit_slope {l l' : ℝ} (hl : 0 < l) (hll : l ≤ l') (k : Fin 3) : X k l' - X k l ≤ l' - l := by
  have hl' := hl.trans_le hll
  have key : ∀ ε > 0, X k l' - X k l ≤ (1 + ε) * (l' - l) := fun ε hε => by
    refine le_of_tendsto ((hX k l' hl').sub (hX k l hl)) ?_
    obtain ⟨T, hT, hT2⟩ := (h.slope_le hε).exists
    filter_upwards [h.eventually_vol hℓ (t₁ := T) hl, h.eventually_vol hℓ (t₁ := T) hl'] with n h1 h2
    obtain ⟨a1, a2⟩ := h.volTime_spec hT h1.2
    obtain ⟨c1, c2⟩ := h.volTime_spec hT h2.2
    have h3 : volTime b t₀ (ℓ n * l') ≤ volTime b t₀ (ℓ n * l) := by
      rw [← h.strictMono.le_iff_le (c1.trans_lt hT) (a1.trans_lt hT), a2, c2]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hll h1.1.le)
    have h4 := hT2 _ _ h3 a1 k
    rw [a2, c2] at h4
    rw [blow, blow, ← sub_div, div_le_iff₀ h1.1]
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := key (η / (l' - l + 1)) (div_pos hη (by linarith))
  have h2 : η / (l' - l + 1) * (l' - l) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The limit from the time `l₁` on**, in the time of the equations: it is `l₁ B`, `B` a limit of rescaled mixmaster solutions that
start with `∑ B = 1` and velocity `∑ w = 1`. -/
theorem Flow.restart {l₁ : ℝ} (hl₁ : 0 < l₁) : ∃ (u w : ℕ → Fin 3 → ℝ → ℝ) (L : ℕ → ℝ) (B : Fin 3 → ℝ → ℝ),
    Rescaled u w L (velK b v (t₀ - 1)) ∧ (∀ i τ, 0 ≤ τ → Tendsto (fun n => u n i τ) atTop (𝓝 (B i τ))) ∧
      (∀ n, w n 0 0 + w n 1 0 + w n 2 0 = 1) ∧ B 0 0 + B 1 0 + B 2 0 = 1 ∧
      ∀ τ, 0 ≤ τ → 1 ≤ B 0 τ + B 1 τ + B 2 τ ∧ ∀ i, X i (l₁ * (B 0 τ + B 1 τ + B 2 τ)) = l₁ * B i τ := by
  have hlt := sub_one_lt t₀
  have hTt : Tendsto (fun n => volTime b t₀ (ℓ n * l₁)) atTop atBot := h.volTime_tendsto.comp (hℓ.atTop_mul_const hl₁)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.eventually_vol hℓ (t₁ := t₀ - 1) hl₁).and
    ((h.len_tendsto.comp hTt).eventually_gt_atTop 0))
  set ℓ' := fun n => ℓ (n + N) with hℓ'
  set T := fun n => volTime b t₀ (ℓ' n * l₁) with hT
  have hℓ't : Tendsto ℓ' atTop atTop := hℓ.comp (tendsto_add_atTop_nat N)
  have hTt' : Tendsto T atTop atBot := hTt.comp (tendsto_add_atTop_nat N)
  have hpos : ∀ n, 0 < ℓ' n := fun n => (hN _ (Nat.le_add_left N n)).1.1
  have hspec : ∀ n, T n ≤ t₀ - 1 ∧ sumB b (T n) = -(ℓ' n * l₁) := fun n =>
    h.volTime_spec hlt (hN _ (Nat.le_add_left N n)).1.2
  have hLpos : ∀ n, 0 < len b v (T n) := fun n => (hN _ (Nat.le_add_left N n)).2
  have hR := h.rescaled hlt hTt' (fun n => (hspec n).1) hLpos
  -- the shift disappears
  have hlog : Tendsto (fun n => log (expan v (T n)) / ℓ' n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hTt'.eventually (h.log_expan_small (ε := ε / (2 * l₁)) (by positivity))] with n hn
    rw [(hspec n).2, neg_neg] at hn
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hpos n), div_lt_iff₀ (hpos n)]
    have e : ε / (2 * l₁) * (ℓ' n * l₁) = ε * ℓ' n / 2 := by field_simp
    rw [e] at hn
    linarith [mul_pos hε (hpos n)]
  have hLe : ∀ n, len b v (T n) = ℓ' n * l₁ + 3 / 2 * log (expan v (T n)) := fun n => by
    rw [len, lu, (hspec n).2]; ring
  have hLℓ : Tendsto (fun n => len b v (T n) / ℓ' n) atTop (𝓝 l₁) := by
    have h1 := (tendsto_const_nhds (x := l₁)).add (hlog.const_mul (3 / 2))
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    rw [hLe]
    have := (hpos n).ne'
    field_simp
  -- the starting points converge
  have hstart : ∀ i, Tendsto (fun n => rescale b v (T n) i 0) atTop (𝓝 ((X i l₁ + 1 / 2 * 0) / l₁)) := fun i => by
    have h1 := (((hX i l₁ hl₁).comp (tendsto_add_atTop_nat N)).add (hlog.const_mul (1 / 2))).div hLℓ hl₁.ne'
    refine h1.congr fun n => ?_
    have a1 := (hpos n).ne'
    have a2 := (hLpos n).ne'
    simp only [Function.comp, blow, rescale, mul_zero, sub_zero]
    show (-b i (T n) / ℓ' n + 1 / 2 * (log (expan v (T n)) / ℓ' n)) / (len b v (T n) / ℓ' n) = _
    field_simp
  have hbd : ∃ R, ∀ n i, |rescale b v (T n) i 0| ≤ R := by
    have h1 := fun i => (hstart i).abs.bddAbove_range
    choose R hR' using h1
    refine ⟨max (R 0) (max (R 1) (R 2)), fun n i => (hR' i ⟨n, rfl⟩).trans ?_⟩
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨R, hR'⟩ := hbd
  obtain ⟨φ, hφ, B, hB, -⟩ := exists_limit hR.K_nonneg (fun n i s t hs ht => hR.lip n i hs ht) hR'
  have hφt := hφ.tendsto_atTop
  have hRφ := h.rescaled hlt (hTt'.comp hφt) (fun n => (hspec (φ n)).1) fun n => hLpos (φ n)
  have h0 := fun n => h.rescale_zero ((hspec n).1.trans_lt hlt) (hLpos n)
  have hB1 : ∀ τ, 0 ≤ τ → 1 ≤ B 0 τ + B 1 τ + B 2 τ := fun τ hτ =>
    ge_of_tendsto' (((hB 0 τ hτ).add (hB 1 τ hτ)).add (hB 2 τ hτ)) fun n => hRφ.vol n τ hτ
  refine ⟨_, _, _, B, hRφ, hB, fun n => (h0 (φ n)).2, ?_, fun τ hτ => ⟨hB1 τ hτ, fun i => ?_⟩⟩
  · exact tendsto_nhds_unique (((hB 0 0 le_rfl).add (hB 1 0 le_rfl)).add (hB 2 0 le_rfl))
      (tendsto_const_nhds.congr fun n => ((h0 (φ n)).1).symm)
  -- the point of time `τ`, in volume time
  set σ := B 0 τ + B 1 τ + B 2 τ with hσ
  have hσ0 : 0 < l₁ * σ := mul_pos hl₁ (by linarith [hB1 τ hτ])
  set t := fun n => T (φ n) - len b v (T (φ n)) / expan v (T (φ n)) * τ with ht
  have htT : ∀ n, t n ≤ T (φ n) := fun n => by
    have := mul_nonneg (div_pos (hLpos (φ n)) (h.pos _ ((hspec (φ n)).1.trans_lt hlt))).le hτ
    simp only [ht]; linarith
  have hbt : ∀ n i, -b i (t n) / ℓ' (φ n) = len b v (T (φ n)) / ℓ' (φ n) * rescale b v (T (φ n)) i τ -
      1 / 2 * (log (expan v (T (φ n))) / ℓ' (φ n)) := fun n i => by
    have a1 := (hpos (φ n)).ne'
    have a2 := (hLpos (φ n)).ne'
    simp only [ht]
    rw [rescale]; field_simp; ring
  have hlim : ∀ i, Tendsto (fun n => -b i (t n) / ℓ' (φ n)) atTop (𝓝 (l₁ * B i τ)) := fun i => by
    have h1 := ((hLℓ.comp hφt).mul (hB i τ hτ)).sub ((hlog.comp hφt).const_mul (1 / 2))
    rw [mul_zero, sub_zero] at h1
    exact h1.congr fun n => (hbt n i).symm
  set lam := fun n => -sumB b (t n) / ℓ' (φ n) with hlam
  have hlamt : Tendsto lam atTop (𝓝 (l₁ * σ)) := by
    have h1 := ((hlim 0).add (hlim 1)).add (hlim 2)
    rw [← mul_add, ← mul_add] at h1
    refine h1.congr fun n => ?_
    simp only [hlam, sumB]; ring
  have hℓlam : ∀ n, ℓ' (φ n) * lam n = -sumB b (t n) := fun n => mul_div_cancel₀ _ (hpos (φ n)).ne'
  have hvt : ∀ n, blow b t₀ (ℓ' (φ n)) i (lam n) = -b i (t n) / ℓ' (φ n) := fun n => by
    rw [blow, hℓlam, h.volTime_eq ((htT n).trans_lt ((hspec (φ n)).1.trans_lt hlt))]
  have h3 : Tendsto (fun n => blow b t₀ (ℓ' (φ n)) i (l₁ * σ)) atTop (𝓝 (X i (l₁ * σ))) :=
    (hX i _ hσ0).comp ((tendsto_add_atTop_nat N).comp hφt)
  have h4 : Tendsto (fun n => blow b t₀ (ℓ' (φ n)) i (l₁ * σ) - blow b t₀ (ℓ' (φ n)) i (lam n)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n => velK b v (t₀ - 1) * |l₁ * σ - lam n|) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := l₁ * σ)).sub hlamt).abs.const_mul (velK b v (t₀ - 1))
      simpa using this
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [h.eventually_vol ((hℓ't.comp hφt)) (t₁ := t₀ - 1) hσ0] with n hn
    refine h.lip_blow (hpos (φ n)) ?_ hn.2 i
    rw [hℓlam]
    exact neg_le_neg (h.sumB_mono ((htT n).trans (hspec (φ n)).1) hlt)
  have h6 : Tendsto (fun n => blow b t₀ (ℓ' (φ n)) i (l₁ * σ)) atTop (𝓝 (l₁ * B i τ)) := by
    have := h4.add ((hlim i).congr fun n => (hvt n).symm)
    rw [zero_add] at this
    exact this.congr fun n => by ring
  exact tendsto_nhds_unique h3 h6

end

/-- **Away from two walls the solutions do not stop**: if two scale factors are at least `2 m` at the start and the velocity starts with
`∑ w = 1`, then `∑ B` grows at least at the rate `1/4` for the time `m/(2 (K + 1))`. -/
theorem Rescaled.speed_start {u w : ℕ → Fin 3 → ℝ → ℝ} {L : ℕ → ℝ} {K : ℝ} (h : Rescaled u w L K) {B : Fin 3 → ℝ → ℝ}
    (hB : ∀ i, ∀ τ, 0 ≤ τ → Tendsto (fun n => u n i τ) atTop (𝓝 (B i τ))) (h0 : ∀ n, w n 0 0 + w n 1 0 + w n 2 0 = 1)
    {m : ℝ} (hm : 0 < m) {i j : Fin 3} (hij : i ≠ j) (hi : 2 * m ≤ B i 0) (hj : 2 * m ≤ B j 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ m / (2 * (K + 1))) :
    1 / 4 * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) := by
  have hK := h.K_nonneg
  have hperm : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 1 = i ∧ σ 2 = j := by decide
  obtain ⟨σ, s1, s2⟩ := hperm i j hij
  have hε0 : 0 < m / (2 * (K + 1)) := by positivity
  have hKε : K * (m / (2 * (K + 1)) - 0) ≤ m / 2 := by
    have h1 : (K + 1) * (m / (2 * (K + 1))) = m / 2 := by field_simp
    rw [sub_zero]; linarith
  have hsum : ∀ n τ, w n (σ 0) τ + w n (σ 1) τ + w n (σ 2) τ = w n 0 τ + w n 1 τ + w n 2 τ := fun n τ => by
    have := Equiv.sum_comp σ fun i => w n i τ
    simpa only [Fin.sum_univ_three] using this
  have hmem : (0 : ℝ) ∈ Icc 0 (m / (2 * (K + 1))) := left_mem_Icc.2 hε0.le
  have h3 := (h.relabel σ).speed_step (B := fun k => B (σ k)) (fun k => hB _) le_rfl hε0 hm one_pos
    (h.eventually_ge hB le_rfl hmem hKε hm (by rw [s1]; exact hi))
    (h.eventually_ge hB le_rfl hmem hKε hm (by rw [s2]; exact hj))
    (Eventually.of_forall fun n => by rw [hsum, h0])
  have ht0 := hs.trans hst
  refine ge_of_tendsto ((((hB 0 t ht0).add (hB 1 t ht0)).add (hB 2 t ht0)).sub
    (((hB 0 s hs).add (hB 1 s hs)).add (hB 2 s hs))) ?_
  filter_upwards [h3] with n hn
  exact mvt_ge (f := fun τ => u n 0 τ + u n 1 τ + u n 2 τ) (f' := fun τ => w n 0 τ + w n 1 τ + w n 2 τ)
    (fun τ hτ => ((h.d1 n τ (hs.trans hτ.1) 0).fun_add (h.d1 n τ (hs.trans hτ.1) 1)).fun_add (h.d1 n τ (hs.trans hτ.1) 2))
    (fun τ hτ => by rw [← hsum]; exact hn τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

end RH.GravityLaw.BianchiNine
