import Vendor.Whole.Dec25.WeakCoupling.RateSlope

/-!
# `MoveBoundAbove` is a bound of the rate along the whole path

`pathRate ω m u = -log (bestRatio (bondT ω m u))` is the rate at the point `u` of the path of couplings on the side `2m`.

* `pathRate_zero`, `pathRate_one`: it runs from the coarse rate `volRate (mkStep ω) m` to `2 · volRate ω (2m)`.
* `PathRateAt ω η N`: at every side `m ≥ N` and **every** `u ∈ [0, 1]` the rate is at least `(1 - η u)` times the rate at `0`.
* **`pathRateAt_of_moveBoundAt`**, **`moveBoundAt_of_pathRateAt`**: `MoveBoundAt` with the loss `η` gives it, and it gives `MoveBoundAt` with every
  loss `η' > η`.
* **`moveBoundAbove_iff_pathRate`**: along the blocking flow the two are equivalent, with nothing left over at the boundary: `MoveBoundAbove β₀` is
  the linear lower bound of the rate at every point of every path. `moveRateAt_iff_end`: `MoveRateAt` is the same bound at `u = 1` only.
* **`exists_pathRate_deriv`**: `pathRate` has one-sided derivatives, the extreme values over the level of `moveE v / κ - moveE Ω / lam`.
* **`pathRate_slopes_at_one`**, `pathRate_le_near_one`: at the uniform end the left one is `≥ 0` and the right one `≤ 0`: to first order the rate does
  not rise on leaving the uniform theory in either direction.

**Not proved**: `PathRateAbove`, `MoveBoundAbove`, `MoveRateAbove`. The equivalence says that `MoveBoundAbove` asks more than `MoveRateAbove`: the bound at
every `u` and not only at `u = 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open Filter Topology Set RH.TransferOperator RH.HurwitzGauge RH.MagneticPath RH.FixedBox RH.CentreFlux

local instance factTwoP : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

variable (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)]

theorem bondT_some (u : ℝ) : ∃ r₀, 0 ≤ r₀ ∧ r₀ < 1 ∧ HasRatio (bondT ω m u) r₀ := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)))
    (bondK ω m u).continuous.continuousOn
  exact exists_hasRatio_symm (sliceHaar 2 (2 * m)) (bondK_symm ω m u) (bondK_pos ω m u p) fun q => hp (Set.mem_univ q)

theorem bondT_symm (u : ℝ) : ((bondT ω m u : L2 (sliceHaar 2 (2 * m)) →L[ℝ] _) : L2 (sliceHaar 2 (2 * m)) →ₗ[ℝ] _).IsSymmetric :=
  kerOp_symm _ (bondK_symm ω m u)

/-- **The rate at the point `u` of the path.** -/
def pathRate (u : ℝ) : ℝ := -Real.log (bestRatio (bondT ω m u))

/-- **At the start it is the coarse rate.** -/
theorem best_zero : bestRatio (bondT ω m 0) = bestRatio (transferW (mkStep ω) m) := by
  have h1 := bondT_some ω m 0
  have h2 := transferW_some (mkStep ω) m
  have s1 := bondT_symm ω m 0
  have s2 := RH.FixedBox.transferW_symm (mkStep ω) m
  refine le_antisymm ((hasRatio_iff s1 h1 (bestRatio_nonneg _)).1 ?_) ((hasRatio_iff s2 h2 (bestRatio_nonneg _)).1 ?_)
  · rw [bondT_zero]; exact (moved_hasRatio_iff ω m (bestRatio_nonneg _) (bestRatio_lt_one h2)).2 (bestRatio_attained s2 h2)
  · refine (moved_hasRatio_iff ω m (bestRatio_nonneg _) (bestRatio_lt_one h1)).1 ?_
    rw [← bondT_zero]; exact bestRatio_attained s1 h1

theorem pathRate_zero : pathRate ω m 0 = volRate (mkStep ω) m := by rw [pathRate, best_zero, volRate_eq]

/-- **At the end it is the rate of two steps of the uniform theory.** -/
theorem best_one : bestRatio (bondT ω m 1) = bestRatio (transferW ω (2 * m)) ^ 2 := by
  have h1 := bondT_some ω m 1
  have h2 := transferW_some ω (2 * m)
  have s1 := bondT_symm ω m 1
  have s2 := RH.FixedBox.transferW_symm ω (2 * m)
  have n1 := bestRatio_nonneg (bondT ω m 1)
  have n2 := bestRatio_nonneg (transferW ω (2 * m))
  have e : ∀ f, bondT ω m 1 f = transferW ω (2 * m) (transferW ω (2 * m) f) := fun f => by rw [bondT_one]; rfl
  refine le_antisymm ((hasRatio_iff s1 h1 (sq_nonneg _)).1 ?_) ?_
  · obtain ⟨l, Ω, hl, hΩ1, hΩ, hf⟩ := bestRatio_attained s2 h2
    refine ⟨l * l, Ω, mul_pos hl hl, hΩ1, by rw [e, hΩ, map_smul, hΩ, smul_smul], fun f h0 => ?_⟩
    have h3 : inner ℝ Ω (transferW ω (2 * m) f) = 0 := by
      have h4 : inner ℝ (transferW ω (2 * m) Ω) f = inner ℝ Ω (transferW ω (2 * m) f) := s2 Ω f
      rw [← h4, hΩ, real_inner_smul_left, h0, mul_zero]
    rw [e]
    refine (hf _ h3).trans ?_
    calc bestRatio (transferW ω (2 * m)) * l * ‖transferW ω (2 * m) f‖
        ≤ bestRatio (transferW ω (2 * m)) * l * (bestRatio (transferW ω (2 * m)) * l * ‖f‖) :=
          mul_le_mul_of_nonneg_left (hf f h0) (mul_nonneg n2 hl.le)
      _ = _ := by ring
  · obtain ⟨r₀, -, hr₀, hR⟩ := h2
    have h3 : HasRatio ((transferW ω (2 * m)).comp (transferW ω (2 * m))) (bestRatio (bondT ω m 1)) := by
      rw [← bondT_one]; exact bestRatio_attained s1 h1
    have h4 := (hasRatio_iff s2 (transferW_some ω (2 * m)) (Real.sqrt_nonneg _)).1 (hasRatio_sqrt (kerOp_compact _ _) s2 ⟨r₀, hr₀, hR⟩ n1 h3)
    calc bestRatio (transferW ω (2 * m)) ^ 2 ≤ Real.sqrt (bestRatio (bondT ω m 1)) ^ 2 := pow_le_pow_left₀ n2 h4 2
      _ = _ := Real.sq_sqrt n1

theorem pathRate_one : pathRate ω m 1 = 2 * volRate ω (2 * m) := by rw [pathRate, best_one, volRate_eq, Real.log_pow]; push_cast; ring

theorem hasRatio_path_iff {u : ℝ} (h0 : 0 < bestRatio (bondT ω m u)) (δ : ℝ) :
    HasRatio (bondT ω m u) (Real.exp (-δ)) ↔ δ ≤ pathRate ω m u := by
  rw [hasRatio_iff (bondT_symm ω m u) (bondT_some ω m u) (Real.exp_pos _).le, pathRate, ← Real.log_le_log_iff h0 (Real.exp_pos _), Real.log_exp]
  constructor <;> intro h <;> linarith

theorem best_zero_pos {ω : PlaqWeight 2} (hω : HasSpin (mkStep ω)) (hm : 2 ≤ m) : 0 < bestRatio (bondT ω m 0) := by
  rw [best_zero]; exact bestRatio_pos hω hm

theorem pathRate_zero_pos {ω : PlaqWeight 2} (hω : HasSpin (mkStep ω)) (hm : 2 ≤ m) : 0 < pathRate ω m 0 := by
  rw [pathRate_zero]; exact volRate_pos hω hm

/-! ## The two sides -/

/-- **The linear lower bound of the rate along the whole path** (a hypothesis): at each side `2m`, `m ≥ N`, and each `u ∈ [0, 1]`, the rate at `u` is at
least `(1 - η u)` times the rate at `0`. -/
def PathRateAt (ω : PlaqWeight 2) (η : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, HasRatio (bondT ω m u) (Real.exp (-((1 - η * u) * pathRate ω m 0)))

theorem PathRateAt.mono {ω : PlaqWeight 2} {η : ℝ} {N N' : ℕ} (h : PathRateAt ω η N) (hN : N ≤ N') : PathRateAt ω η N' :=
  fun m _ _ hm => h m (hN.trans hm)

theorem MoveBoundAt.mono {ω : PlaqWeight 2} {η : ℝ} {N N' : ℕ} (h : MoveBoundAt ω η N) (hN : N ≤ N') : MoveBoundAt ω η N' :=
  fun m _ _ hm => h m (hN.trans hm)

/-- **From the inequality along the path to the rate along the path.** -/
theorem pathRateAt_of_moveBoundAt {ω : PlaqWeight 2} (hω : HasSpin (mkStep ω)) {η : ℝ} {N : ℕ} (hN : 2 ≤ N) (h0 : 0 ≤ η) (h1 : η < 1)
    (h : MoveBoundAt ω η N) : PathRateAt ω η N := fun m _ _ hm u hu => by
  have hp := pathRate_zero_pos m hω (hN.trans hm)
  have hr : HasRatio (movedT ω m) (Real.exp (-pathRate ω m 0)) := by
    rw [← bondT_zero]; exact (hasRatio_path_iff ω m (best_zero_pos m hω (hN.trans hm)) _).2 le_rfl
  have h2 := pathRatio_of_moveBoundAt ω m h0 h1 h hm hp hr hu
  have e : Real.exp (-pathRate ω m 0) * Real.exp (η * pathRate ω m 0 * u) = Real.exp (-((1 - η * u) * pathRate ω m 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  rwa [e] at h2

/-- The slope of a state in terms of the energy moved. -/
theorem slopeV_bondD (u lam κ : ℝ) (Ω v : L2 (sliceHaar 2 (2 * m))) :
    slopeV (bondD ω m u) lam κ Ω v = moveE ω m u Ω / lam - moveE ω m u v / κ := by
  unfold slopeV; rw [inner_bondD, inner_bondD]; ring

/-- **From the rate along the path to the inequality along the path**, with any larger loss. For `u > 0` there is no state at the level; at `u = 0` a
state at the level that pays too little would make the rate fall below the line just after the start. -/
theorem moveBoundAt_of_pathRateAt {ω : PlaqWeight 2} (hω : HasSpin (mkStep ω)) {η η' : ℝ} {N : ℕ} (hN : 2 ≤ N) (h1 : η < η') (h2 : η' < 1)
    (h : PathRateAt ω η N) : MoveBoundAt ω η' N := fun m _ _ hm δ hδ hr u hu => by
  set p := pathRate ω m 0 with hp
  have hp0 : 0 < p := pathRate_zero_pos m hω (hN.trans hm)
  have hb0 := best_zero_pos m hω (hN.trans hm)
  have hδp : δ ≤ p := (hasRatio_path_iff ω m hb0 δ).1 (by rw [bondT_zero]; exact hr)
  have hηu : η' * u < 1 := by
    rcases le_or_gt η' 0 with h | h
    · nlinarith [hu.1, mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 hu.1)]
    · nlinarith [hu.2]
  have hηu' : η * u ≤ η' * u := mul_le_mul_of_nonneg_right h1.le hu.1
  have er : Real.exp (-δ) * Real.exp (η' * δ * u) = Real.exp (-((1 - η' * u) * δ)) := by rw [← Real.exp_add]; congr 1; ring
  by_cases hstrict : (1 - η' * u) * δ < (1 - η * u) * p
  · rw [er]
    refine moveBound_of_ratio ω m (q := Real.exp (-((1 - η * u) * p))) ?_ (h m hm u ⟨hu.1, hu.2.le⟩) (Real.exp_lt_exp.2 (neg_lt_neg hstrict)) _
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (by linarith) hp0))
  · -- only the start of the path at the best rate is left
    push Not at hstrict
    have hu0 : u = 0 := by
      by_contra hne
      have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
      have h3 : η * u < η' * u := mul_lt_mul_of_pos_right h1 hupos
      have h4 : (1 - η' * u) * δ ≤ (1 - η' * u) * p := mul_le_mul_of_nonneg_left hδp (by linarith)
      have h5 : (1 - η' * u) * p < (1 - η * u) * p := mul_lt_mul_of_pos_right (by linarith) hp0
      linarith
    subst hu0
    have hδ' : δ = p := le_antisymm hδp (by simpa using hstrict)
    subst hδ'
    intro lam Ω v hl htop hΩ1 hΩ hv1 ho hv
    rw [er, mul_zero, sub_zero, one_mul] at hv ⊢
    set κ := Real.exp (-p) * lam with hκ
    have hκ0 : 0 < κ := mul_pos (Real.exp_pos _) hl
    have hbs := bondT_some ω m 0
    have hf := ratio_top (bondT_symm ω m 0) (bestRatio_lt_one hbs) (bestRatio_attained (bondT_symm ω m 0) hbs) htop hΩ1 hΩ hl
    set σ := slopeV (bondD ω m 0) lam κ Ω v with hσ
    rw [← slopeV_bondD]
    by_contra hcon
    push Not at hcon
    set ε := (η' - η) * p / 2 with hε
    have hε0 : 0 < ε := by have := mul_pos (sub_pos.2 h1) hp0; positivity
    have h3 := ratio_ge_slope (T := fun t => bondT ω m t) (hasDerivAt_bondT ω m 0) (bondT_symm ω m 0) hl (bestRatio_lt_one hbs) hΩ1 hΩ hf hv1 hv ho hκ0
      (b := fun t => bestRatio (bondT ω m t)) (fun t => bestRatio_attained (bondT_symm ω m t) (bondT_some ω m t)) hε0
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨t, h5, h6⟩ := ((h3.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and h4).exists
    have h7 := (hasRatio_iff (bondT_symm ω m t) (bondT_some ω m t) (Real.exp_pos _).le).1 (h m hm t ⟨h6.1.le, h6.2.le⟩)
    have h8 := h5.trans h7
    rw [sub_zero, abs_of_pos h6.1, show κ / lam = Real.exp (-p) by rw [hκ]; field_simp, ← Real.exp_add, Real.exp_le_exp] at h8
    have h9 : t * σ ≤ t * (η * p + ε) := by
      have : -((1 - η * t) * p) = -p + t * (η * p) := by ring
      rw [← hp, this] at h8
      nlinarith
    have h10 := le_of_mul_le_mul_left h9 h6.1
    have h11 : η * p + ε < η' * p := by rw [hε]; nlinarith [mul_pos (sub_pos.2 h1) hp0]
    linarith

/-- `MoveRateAt` is the bound at the end of the path only. -/
theorem moveRateAt_iff_end {ω : PlaqWeight 2} (hω : HasSpin ω) (hω' : HasSpin (mkStep ω)) {f : ℝ} (hf : 0 ≤ f) {N : ℕ} (hN : 2 ≤ N) :
    MoveRateAt ω f N ↔ ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → f * pathRate ω m 0 ≤ pathRate ω m 1 := by
  rw [moveRateAt_iff, doublesEven_iff_rate hω hω' hf hN]
  constructor
  · intro h m _ _ hm; rw [pathRate_zero, pathRate_one]; exact h m hm
  · intro h m hm
    have : NeZero m := ⟨by omega⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    have h1 := h m hm
    rwa [pathRate_zero, pathRate_one] at h1

/-- **The linear lower bound of the rate along every path of the blocking flow** (a hypothesis, not proved). -/
def PathRateAbove (β₀ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, 0 ≤ η j) ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ →
      ∃ N : ℕ, PathRateAt (mkIter i (wilson 2 hβ)) (η (blockSteps hβ - 1 - i)) N

theorem prod_half (k : ℕ) : 1 / 2 + (1 / 2 : ℝ) ^ (k + 1) ≤ ∏ j ∈ Finset.range k, (1 - (1 / 2 : ℝ) ^ (j + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    set x := (1 / 2 : ℝ) ^ (k + 1) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hx, pow_succ]; exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have e : (1 / 2 : ℝ) ^ (k + 2) = x / 2 := by rw [hx, pow_succ _ (k + 1)]; ring
    rw [e]
    calc 1 / 2 + x / 2 ≤ (1 / 2 + x) * (1 - x / 2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

/-- A step before the entry has a positive coupling, so its weights have a spin. -/
theorem spin_step {β : ℝ} (hβ : 0 ≤ β) {i : ℕ} (hi : i < blockSteps hβ) : HasSpin (mkStep (mkIter i (wilson 2 hβ))) := by
  have hβ0 : 0 < β := by
    by_contra hcon
    rw [blockSteps_eq_zero hβ (by linarith)] at hi
    exact Nat.not_lt_zero _ hi
  rw [← mkIter_succ]; exact spin_iter hβ0 (i + 1)

/-- **`MoveBoundAbove` is the linear lower bound of the rate along the whole path, at every step of the flow.** -/
theorem moveBoundAbove_iff_pathRate (β₀ : ℝ) : MoveBoundAbove β₀ ↔ PathRateAbove β₀ := by
  constructor
  · rintro ⟨η, κ, hκ, h0, h1, hprod, h⟩
    refine ⟨η, κ, hκ, h0, h1, hprod, fun β hβ hβ₀ i hi => ?_⟩
    obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
    exact ⟨N + 2, pathRateAt_of_moveBoundAt (spin_step hβ hi) (by omega) (h0 _) (h1 _) (hN.mono (by omega))⟩
  · rintro ⟨η, κ, hκ, h0, h1, hprod, h⟩
    have hx : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ (j + 2) := fun j => by positivity
    have hx1 : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 2) < 1 := fun j => pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hgt : ∀ j, η j < 1 - (1 - η j) * (1 - (1 / 2 : ℝ) ^ (j + 2)) := fun j => by
      have := mul_pos (sub_pos.2 (h1 j)) (hx j); nlinarith
    have hlt : ∀ j, 1 - (1 - η j) * (1 - (1 / 2 : ℝ) ^ (j + 2)) < 1 := fun j => by
      have := mul_pos (sub_pos.2 (h1 j)) (sub_pos.2 (hx1 j)); linarith
    refine ⟨fun j => 1 - (1 - η j) * (1 - (1 / 2 : ℝ) ^ (j + 2)), κ / 2, by positivity, fun j => (h0 j).trans (hgt j).le, hlt, fun k => ?_,
      fun β hβ hβ₀ i hi => ?_⟩
    · simp only [sub_sub_cancel]
      rw [Finset.prod_mul_distrib]
      have h2 : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - (1 / 2 : ℝ) ^ (j + 2)) :=
        le_trans (by have : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
                     linarith) (prod_half k)
      calc κ / 2 = κ * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul (hprod k) h2 (by norm_num) (hκ.le.trans (hprod k))
    · obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
      exact ⟨N + 2, moveBoundAt_of_pathRateAt (spin_step hβ hi) (by omega) (hgt _) (hlt _) (hN.mono (by omega))⟩

/-! ## The derivative of the rate -/

/-- **The one-sided derivatives of the rate** at a point where the best ratio is positive: with `Ω` the vacuum at `lam` and `κ` the second eigenvalue,
the right one is the smallest value over the level of `moveE v / κ - moveE Ω / lam`, the left one the largest. -/
theorem exists_pathRate_deriv {u : ℝ} (h0 : 0 < bestRatio (bondT ω m u)) :
    ∃ (lam : ℝ) (Ω v w : L2 (sliceHaar 2 (2 * m))), 0 < lam ∧ (∀ g, ‖bondT ω m u g‖ ≤ lam * ‖g‖) ∧ ‖Ω‖ = 1 ∧ bondT ω m u Ω = lam • Ω ∧
      (‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ bondT ω m u v = (bestRatio (bondT ω m u) * lam) • v) ∧
      (‖w‖ = 1 ∧ inner ℝ Ω w = 0 ∧ bondT ω m u w = (bestRatio (bondT ω m u) * lam) • w) ∧
      (∀ k, ‖k‖ = 1 → inner ℝ Ω k = 0 → bondT ω m u k = (bestRatio (bondT ω m u) * lam) • k →
        moveE ω m u v ≤ moveE ω m u k ∧ moveE ω m u k ≤ moveE ω m u w) ∧
      HasDerivWithinAt (pathRate ω m) (moveE ω m u v / (bestRatio (bondT ω m u) * lam) - moveE ω m u Ω / lam) (Ioi u) u ∧
      HasDerivWithinAt (pathRate ω m) (moveE ω m u w / (bestRatio (bondT ω m u) * lam) - moveE ω m u Ω / lam) (Iio u) u := by
  have hs := bondT_symm ω m
  have hap := bondT_some ω m
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := bestRatio_attained (hs u) (hap u)
  set q := bestRatio (bondT ω m u) with hq
  have hκ : 0 < q * lam := mul_pos h0 hl
  have hne := exists_at_best (kerOp_compact _ _) (hs u) (bondT_nonneg ω m u) (hap u) h0 hl hΩ1 hΩ hf
  obtain ⟨v, ⟨hv1, hvo, hv⟩, hvmax⟩ := exists_max_slope (S := bondT ω m u) (D := bondD ω m u) (kerOp_compact _ _) hκ lam hne
  obtain ⟨w, ⟨hw1, hwo, hw⟩, hwmin⟩ := exists_max_slope (S := bondT ω m u) (D := -bondD ω m u) (kerOp_compact _ _) hκ lam hne
  simp only [slopeV_neg, neg_le_neg_iff] at hwmin
  have hR := hasDerivWithinAt_log_best_right (T := fun t => bondT ω m t) (hasDerivAt_bondT ω m u) (fun t => kerOp_compact _ _) hs (bondT_nonneg ω m) hap
    h0 hl hΩ1 hΩ hf hv1 hvo hv hvmax
  have hL := hasDerivWithinAt_log_best_left (T := fun t => bondT ω m t) (hasDerivAt_bondT ω m u) (fun t => kerOp_compact _ _) hs (bondT_nonneg ω m) hap
    h0 hl hΩ1 hΩ hf hw1 hwo hw hwmin
  refine ⟨lam, Ω, v, w, hl, norm_le_of_ratio (hs u) hl (bestRatio_lt_one (hap u)).le hΩ1 hΩ hf, hΩ1, hΩ, ⟨hv1, hvo, hv⟩, ⟨hw1, hwo, hw⟩, fun k a b c => ?_, ?_, ?_⟩
  · have h1 := hvmax k a b c
    have h2 := hwmin k a b c
    simp only [slopeV_bondD] at h1 h2
    exact ⟨(div_le_div_iff_of_pos_right hκ).1 (by linarith), (div_le_div_iff_of_pos_right hκ).1 (by linarith)⟩
  · refine hR.neg.congr_deriv ?_
    rw [slopeV_bondD]; ring
  · refine hL.neg.congr_deriv ?_
    rw [slopeV_bondD]; ring

/-- **At the uniform end the rate has a left derivative `≥ 0` and a right derivative `≤ 0`.** The energies of the eight translates of a state on the
level add up to zero, so the smallest on the level is `≤ 0` and the largest `≥ 0`; the vacuum pays nothing. -/
theorem pathRate_slopes_at_one (hω : HasSpin ω) (hpos : ∀ f, 0 ≤ inner ℝ f (transferW ω (2 * m) f)) :
    ∃ sL sR : ℝ, 0 ≤ sL ∧ sR ≤ 0 ∧ HasDerivWithinAt (pathRate ω m) sL (Iio 1) 1 ∧ HasDerivWithinAt (pathRate ω m) sR (Ioi 1) 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h0 : 0 < bestRatio (bondT ω m 1) := by rw [best_one]; exact pow_pos (bestRatio_pos hω (by omega)) 2
  obtain ⟨lam, Ω, v, w, hl, htop, hΩ1, hΩ, ⟨hv1, hvo, hv⟩, -, hext, hR, hL⟩ := exists_pathRate_deriv ω m h0
  set q := bestRatio (bondT ω m 1) with hq
  have hq1 : q < 1 := bestRatio_lt_one (bondT_some ω m 1)
  have hκ : 0 < q * lam := mul_pos h0 hl
  rw [moveE_one_vacuum ω m hl htop hΩ1 hΩ, zero_div, sub_zero] at hR hL
  have e : ∀ g, bondT ω m 1 g = transferW ω (2 * m) (transferW ω (2 * m) g) := fun g => by rw [bondT_one]; rfl
  have hsum := sum_moveE_one ω m (level_of_sq hpos hκ (by rw [← e, hv]))
  -- the translates stay on the level
  have hlev : ∀ a : SliceSite (2 * m), ‖trO a v‖ = 1 ∧ inner ℝ Ω (trO a v) = 0 ∧ bondT ω m 1 (trO a v) = (q * lam) • trO a v := fun a => by
    have h1 : bondT ω m 1 (trO a v) = (q * lam) • trO a v := by rw [e, ← trO_transferW, ← trO_transferW, ← e, hv, map_smul]
    refine ⟨?_, ?_, h1⟩
    · have := inner_compOp (trE a) (mp_trE a) v v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv1] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this
    · have h2 : inner ℝ (bondT ω m 1 Ω) (trO a v) = inner ℝ Ω (bondT ω m 1 (trO a v)) := bondT_symm ω m 1 Ω (trO a v)
      rw [hΩ, h1, real_inner_smul_left, inner_smul_right] at h2
      have h3 : lam * (1 - q) * inner ℝ Ω (trO a v) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left (mul_pos hl (by linarith)).ne'
  have hlo : moveE ω m 1 v ≤ 0 := by
    by_contra hcon; push Not at hcon
    have : 0 < ∑ δ : Fin 3 → Bool, moveE ω m 1 (trO (cor m δ) v) :=
      Finset.sum_pos (fun δ _ => hcon.trans_le (hext _ (hlev _).1 (hlev _).2.1 (hlev _).2.2).1) Finset.univ_nonempty
    exact absurd (by convert hsum) this.ne'
  have hhi : 0 ≤ moveE ω m 1 w := by
    by_contra hcon; push Not at hcon
    have : ∑ δ : Fin 3 → Bool, moveE ω m 1 (trO (cor m δ) v) < 0 :=
      Finset.sum_neg (fun δ _ => (hext _ (hlev _).1 (hlev _).2.1 (hlev _).2.2).2.trans_lt hcon) Finset.univ_nonempty
    exact absurd (by convert hsum) this.ne
  exact ⟨_, _, div_nonneg hhi hκ.le, div_nonpos_of_nonpos_of_nonneg hlo hκ.le, hL, hR⟩

/-- **Near the uniform end the rate is at most the uniform rate, up to a term of higher order.** -/
theorem pathRate_le_near_one (hω : HasSpin ω) (hpos : ∀ f, 0 ≤ inner ℝ f (transferW ω (2 * m) f)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : ℝ), pathRate ω m u ≤ 2 * volRate ω (2 * m) + ε * |u - 1| := by
  obtain ⟨sL, sR, h1, h2, hL, hR⟩ := pathRate_slopes_at_one ω m hω hpos
  have key : ∀ᶠ u in 𝓝[≠] (1 : ℝ), pathRate ω m u ≤ pathRate ω m 1 + ε * |u - 1| := by
    rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
    rw [hasDerivWithinAt_iff_isLittleO] at hL hR
    constructor
    · filter_upwards [hL.def hε, self_mem_nhdsWithin] with u h3 h4
      have h5 : u - 1 < 0 := sub_neg.2 h4
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h3
      have := (abs_le.1 h3).2
      nlinarith [mul_nonneg h1 (neg_nonneg.2 h5.le)]
    · filter_upwards [hR.def hε, self_mem_nhdsWithin] with u h3 h4
      have h5 : 0 < u - 1 := sub_pos.2 h4
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h3
      have := (abs_le.1 h3).2
      nlinarith [mul_nonneg (neg_nonneg.2 h2) h5.le]
  rw [← pathRate_one]
  filter_upwards [eventually_nhdsWithin_iff.1 key] with u h3
  by_cases h : u = 1
  · rw [h]; simp
  · exact h3 h

/-- The same at every step of the blocking flow from Wilson's weight. -/
theorem pathRate_flow_near_one {β : ℝ} (hβ : 0 < β) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : ℝ), pathRate (mkIter i (wilson 2 hβ.le)) m u ≤ 2 * volRate (mkIter i (wilson 2 hβ.le)) (2 * m) + ε * |u - 1| :=
  pathRate_le_near_one _ m (spin_iter hβ i) (mkIter_nonneg hβ.le i (2 * m)) hε

end RH.WeakCoupling

#print axioms RH.WeakCoupling.pathRate_one
#print axioms RH.WeakCoupling.pathRateAt_of_moveBoundAt
#print axioms RH.WeakCoupling.moveBoundAt_of_pathRateAt
#print axioms RH.WeakCoupling.moveRateAt_iff_end
#print axioms RH.WeakCoupling.moveBoundAbove_iff_pathRate
#print axioms RH.WeakCoupling.exists_pathRate_deriv
#print axioms RH.WeakCoupling.pathRate_slopes_at_one
#print axioms RH.WeakCoupling.pathRate_flow_near_one
