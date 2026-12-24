import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Limit

/-!
# The limits are billiards

* `Rescaled.isBilliard`: a pointwise limit in the cone `Bᵢ ≥ 0` of rescaled mixmaster solutions is a billiard.
* `Rescaled.pair_mono`, `Rescaled.inside`: the sums `Bᵢ + Bⱼ` increase, so `dewitt B` decreases: a path that starts inside the cone stays
  inside.
* `Rescaled.speed`: a path that starts inside the cone moves with `∑ B` growing at a positive rate on every bounded interval.

On the proof path: the approach of vacuum Bianchi IX to the singularity is obtained from these three.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open RH.WallLattice (reflect3)
open Real (exp)
open Filter Set
open scoped BigOperators Topology

/-- The reflection in the `i`-th wall is the reflection in the first, relabelled. -/
theorem reflect_relabel (i : Fin 3) (v : Fin 3 → ℝ) (j : Fin 3) :
    reflect3 (curvWall i) (fun k => v (Equiv.swap 0 i k)) j = reflect3 (curvWall 0) v (Equiv.swap 0 i j) := by
  simp only [reflect_curvWall, Equiv.swap_apply_right]
  have : Equiv.swap 0 i j = 0 ↔ j = i := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp only [this]

section

variable {u w : ℕ → Fin 3 → ℝ → ℝ} {L : ℕ → ℝ} {K : ℝ} (h : Rescaled u w L K)
  {B : Fin 3 → ℝ → ℝ} (hB : ∀ i, ∀ τ, 0 ≤ τ → Tendsto (fun n => u n i τ) atTop (𝓝 (B i τ)))

include h hB

/-- A window around `τ₀` on which the scale factors that are positive at `τ₀` stay away from their walls. -/
theorem Rescaled.window {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, 0 ≤ τ₀ - ε ∧ ∀ i, 2 * m ≤ B i τ₀ →
      ∀ᶠ n in atTop, ∀ τ ∈ Icc (τ₀ - ε) (τ₀ + ε), m ≤ u n i τ := by
  have hK := h.K_nonneg
  refine ⟨min (τ₀ / 2) (m / (4 * (K + 1))), lt_min (by linarith) (by positivity), ?_, fun i hi => ?_⟩
  · linarith [min_le_left (τ₀ / 2) (m / (4 * (K + 1)))]
  · have h1 := min_le_right (τ₀ / 2) (m / (4 * (K + 1)))
    have h0 := min_le_left (τ₀ / 2) (m / (4 * (K + 1)))
    have h2 : 0 < min (τ₀ / 2) (m / (4 * (K + 1))) := lt_min (by linarith) (by positivity)
    refine h.eventually_ge hB (by linarith) ⟨by linarith, by linarith⟩ ?_ hm hi
    have h3 : (K + 1) * (m / (4 * (K + 1))) = m / 4 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ K + 1)
    linarith

theorem Rescaled.free {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hpos : ∀ i, 0 < B i τ₀) : ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧
    ∀ τ ∈ Icc (τ₀ - ε) (τ₀ + ε), ∀ i, B i τ = B i τ₀ + v i * (τ - τ₀) := by
  set m := min (B 0 τ₀) (min (B 1 τ₀) (B 2 τ₀)) / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min (hpos 0) (lt_min (hpos 1) (hpos 2)))
  have m0 : 2 * m ≤ B 0 τ₀ := by rw [hm]; linarith [min_le_left (B 0 τ₀) (min (B 1 τ₀) (B 2 τ₀))]
  have m1 : 2 * m ≤ B 1 τ₀ := by
    rw [hm]; linarith [min_le_right (B 0 τ₀) (min (B 1 τ₀) (B 2 τ₀)), min_le_left (B 1 τ₀) (B 2 τ₀)]
  have m2 : 2 * m ≤ B 2 τ₀ := by
    rw [hm]; linarith [min_le_right (B 0 τ₀) (min (B 1 τ₀) (B 2 τ₀)), min_le_right (B 1 τ₀) (B 2 τ₀)]
  obtain ⟨ε, hε, hα, hw⟩ := h.window hB hτ₀ hm0
  have hαβ : τ₀ - ε < τ₀ + ε := by linarith
  obtain ⟨P, Q, hPQ, hP, hQ, δ, hδ, hest⟩ := h.one_wall hB hα hαβ hm0 (hw 1 m1) (hw 2 m2)
  have hin : ∀ τ ∈ Icc (τ₀ - ε) (τ₀ + ε), 0 ≤ τ := fun τ hτ => hα.trans hτ.1
  obtain ⟨c, hc, δc, hδc, hc2⟩ := affine_limit (f := fun n => u n 0) (g := fun n => w n 0) (F := B 0) hαβ
    (fun n τ hτ => h.d1 n τ (hin τ hτ) 0) (fun n τ hτ => h.d2 n τ (hin τ hτ) 0) hδ
    (by filter_upwards [hest, hw 0 m0] with n a1 a2 τ hτ; exact ((a1 τ hτ).2.2.2.2.2 (a2 τ hτ)).1)
    fun τ hτ => hB 0 τ (hin τ hτ)
  have hαm : τ₀ - ε ∈ Icc (τ₀ - ε) (τ₀ + ε) := left_mem_Icc.2 hαβ.le
  have hτm : τ₀ ∈ Icc (τ₀ - ε) (τ₀ + ε) := ⟨by linarith, by linarith⟩
  -- the velocity is null
  have hnull : c ^ 2 = P * Q := by
    have l1 : Tendsto (fun n => w n 0 (τ₀ - ε)) atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hc2.mono fun n hn => hn _ hαm) hδc
    have l2 : Tendsto (fun n => (w n 0 (τ₀ - ε) + w n 1 (τ₀ - ε)) * (w n 0 (τ₀ - ε) + w n 2 (τ₀ - ε))) atTop
        (𝓝 (P * Q)) := by
      rw [← Real.sq_sqrt hPQ, tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hest.mono fun n hn => (hn _ hαm).2.2.1) hδ
    have l3 : Tendsto (fun n => (w n 0 (τ₀ - ε) + w n 1 (τ₀ - ε)) * (w n 0 (τ₀ - ε) + w n 2 (τ₀ - ε)) -
        w n 0 (τ₀ - ε) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hδ
      filter_upwards [hest, hw 0 m0] with n a1 a2
      exact ((a1 _ hαm).2.2.2.2.2 (a2 _ hαm)).2
    have := tendsto_nhds_unique (l2.sub (l1.pow 2)) l3
    linarith
  refine ⟨ε, hε, ![c, P - c, Q - c], ?_, fun τ hτ i => ?_⟩
  · rw [dewitt_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * hnull
  · have a1 := hc τ hτ
    have a2 := hc τ₀ hτm
    have a3 := hP τ hτ
    have a4 := hP τ₀ hτm
    have a5 := hQ τ hτ
    have a6 := hQ τ₀ hτm
    fin_cases i
    · show B 0 τ = B 0 τ₀ + c * (τ - τ₀); linear_combination a1 - a2
    · show B 1 τ = B 1 τ₀ + (P - c) * (τ - τ₀); linear_combination a3 - a4 - a1 + a2
    · show B 2 τ = B 2 τ₀ + (Q - c) * (τ - τ₀); linear_combination a5 - a6 - a1 + a2

theorem Rescaled.bounce_zero (hBn : ∀ τ, 0 ≤ τ → 0 ≤ B 0 τ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (h0 : B 0 τ₀ = 0)
    (h1 : 0 < B 1 τ₀) (h2 : 0 < B 2 τ₀) : ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ v 0 ≤ 0 ∧
    (∀ τ ∈ Icc (τ₀ - ε) τ₀, ∀ j, B j τ = B j τ₀ + v j * (τ - τ₀)) ∧
      ∀ τ ∈ Icc τ₀ (τ₀ + ε), ∀ j, B j τ = B j τ₀ + reflect3 (curvWall 0) v j * (τ - τ₀) := by
  set m := min (B 1 τ₀) (B 2 τ₀) / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min h1 h2)
  have m1 : 2 * m ≤ B 1 τ₀ := by rw [hm]; linarith [min_le_left (B 1 τ₀) (B 2 τ₀)]
  have m2 : 2 * m ≤ B 2 τ₀ := by rw [hm]; linarith [min_le_right (B 1 τ₀) (B 2 τ₀)]
  obtain ⟨ε, hε, hα, hw⟩ := h.window hB hτ₀ hm0
  have hαβ : τ₀ - ε < τ₀ + ε := by linarith
  obtain ⟨P, Q, hPQ, hP, hQ, δ, hδ, hest⟩ := h.one_wall hB hα hαβ hm0 (hw 1 m1) (hw 2 m2)
  have hin : ∀ τ ∈ Icc (τ₀ - ε) (τ₀ + ε), 0 ≤ τ := fun τ hτ => hα.trans hτ.1
  have hτm : τ₀ ∈ Icc (τ₀ - ε) (τ₀ + ε) := ⟨by linarith, by linarith⟩
  have sr : Icc τ₀ (τ₀ + ε) ⊆ Icc (τ₀ - ε) (τ₀ + ε) := Icc_subset_Icc (by linarith) le_rfl
  have sl : Icc (τ₀ - ε) τ₀ ⊆ Icc (τ₀ - ε) (τ₀ + ε) := Icc_subset_Icc le_rfl (by linarith)
  have hsq := Real.sq_sqrt hPQ
  set a := √(P * Q) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have right : ∀ τ ∈ Icc τ₀ (τ₀ + ε), B 0 τ = a * (τ - τ₀) := fun τ hτ =>
    wall_right (f := fun n => u n 0) (g := fun n => w n 0) (F := B 0)
      (h := fun n τ => (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ)) (by linarith)
      (fun n τ hτ => h.d1 n τ (hin τ (sr hτ)) 0) (fun n τ hτ => h.d2 n τ (hin τ (sr hτ)) 0) ha0 h.Ltop hδ
      (hest.mono fun n hn τ hτ => (hn τ (sr hτ)).2.2.2.2.1) (hest.mono fun n hn τ hτ => (hn τ (sr hτ)).2.2.1)
      (hest.mono fun n hn τ hτ => (hn τ (sr hτ)).2.2.2.1) (fun τ hτ => hB 0 τ (hin τ (sr hτ))) h0
      (fun τ hτ => hBn τ (hin τ (sr hτ))) hτ
  have left : ∀ τ ∈ Icc (τ₀ - ε) τ₀, B 0 τ = a * (τ₀ - τ) := fun τ hτ =>
    wall_left (f := fun n => u n 0) (g := fun n => w n 0) (F := B 0)
      (h := fun n τ => (w n 0 τ + w n 1 τ) * (w n 0 τ + w n 2 τ)) (by linarith)
      (fun n τ hτ => h.d1 n τ (hin τ (sl hτ)) 0) (fun n τ hτ => h.d2 n τ (hin τ (sl hτ)) 0) ha0 h.Ltop hδ
      (hest.mono fun n hn τ hτ => (hn τ (sl hτ)).2.2.2.2.1) (hest.mono fun n hn τ hτ => (hn τ (sl hτ)).2.2.1)
      (hest.mono fun n hn τ hτ => (hn τ (sl hτ)).2.2.2.1) (fun τ hτ => hB 0 τ (hin τ (sl hτ))) h0
      (fun τ hτ => hBn τ (hin τ (sl hτ))) hτ
  refine ⟨ε, hε, ![-a, P + a, Q + a], ?_, ?_, fun τ hτ j => ?_, fun τ hτ j => ?_⟩
  · rw [dewitt_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * hsq
  · simpa using ha0
  · have a1 := left τ hτ
    have a3 := hP τ (sl hτ)
    have a4 := hP τ₀ hτm
    have a5 := hQ τ (sl hτ)
    have a6 := hQ τ₀ hτm
    fin_cases j
    · show B 0 τ = B 0 τ₀ + -a * (τ - τ₀); linear_combination a1 - h0
    · show B 1 τ = B 1 τ₀ + (P + a) * (τ - τ₀); linear_combination a3 - a4 - a1 + h0
    · show B 2 τ = B 2 τ₀ + (Q + a) * (τ - τ₀); linear_combination a5 - a6 - a1 + h0
  · have a1 := right τ hτ
    have a3 := hP τ (sr hτ)
    have a4 := hP τ₀ hτm
    have a5 := hQ τ (sr hτ)
    have a6 := hQ τ₀ hτm
    rw [reflect_curvWall]
    fin_cases j
    · show B 0 τ = B 0 τ₀ + -(-a) * (τ - τ₀); linear_combination a1 - h0
    · show B 1 τ = B 1 τ₀ + ((P + a) + 2 * -a) * (τ - τ₀); linear_combination a3 - a4 - a1 + h0
    · show B 2 τ = B 2 τ₀ + ((Q + a) + 2 * -a) * (τ - τ₀); linear_combination a5 - a6 - a1 + h0

/-- **A limit of rescaled vacuum Bianchi IX solutions in the cone is a billiard**, with the reflection law of the curvature
walls. -/
theorem Rescaled.isBilliard (hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ) : IsBilliard B where
  nonneg := hBn
  lipschitz := ⟨K, fun _ hs _ ht i => h.lipB hB hs ht i⟩
  free _ hτ₀ hpos := h.free hB hτ₀ hpos
  bounce τ₀ hτ₀ i hi hj := by
    set σ := Equiv.swap 0 i with hσ
    have s0 : σ 0 = i := Equiv.swap_apply_left 0 i
    have hinv : ∀ k, σ (σ k) = k := fun k => Equiv.swap_apply_self 0 i k
    have hne : ∀ k, k ≠ 0 → σ k ≠ i := fun k hk e => hk (σ.injective (e.trans s0.symm))
    obtain ⟨ε, hε, v, hv, hv0, hl, hr⟩ := (h.relabel σ).bounce_zero (B := fun k => B (σ k)) (fun k => hB (σ k))
      (fun τ hτ => hBn τ hτ _) hτ₀ (by rw [s0]; exact hi) (hj _ (hne 1 (by decide))) (hj _ (hne 2 (by decide)))
    refine ⟨ε, hε, fun k => v (σ k), (dewitt_relabel σ v).trans hv, ?_, fun τ hτ j => ?_, fun τ hτ j => ?_⟩
    · have : σ i = 0 := Equiv.swap_apply_right 0 i
      simpa only [this] using hv0
    · have := hl τ hτ (σ j)
      simpa only [hinv] using this
    · have := hr τ hτ (σ j)
      rw [reflect_relabel]
      simpa only [hinv] using this

/-! ## Inside the cone -/

theorem Rescaled.pair_mono_zero {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : B 0 s + B 1 s ≤ B 0 t + B 1 t := by
  have key : ∀ n, ∀ τ ∈ Icc s t, -exp (-(2 / 3 * L n)) ≤ w n 0 τ + w n 1 τ := by
    intro n τ hτ
    have hτ0 := hs.trans hτ.1
    have h1 := h.con n τ hτ0
    rw [dewitt_eq] at h1
    have h2 := pot_ge (fun i _ => -(L n * u n i τ)) 0
    have h3 : exp (4 / 3 * sumB (fun i _ => -(L n * u n i τ)) 0) ≤ exp (-(2 / 3 * L n)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left (h.vol n τ hτ0) (h.Lpos n).le
      unfold sumB
      push_cast
      linarith
    unfold pot at h2
    have h4 := h.grow n τ hτ0
    set p := w n 0 τ + w n 1 τ with hp
    set e := exp (-(2 / 3 * L n)) with he
    have he0 : 0 < e := Real.exp_pos _
    by_contra hc
    push Not at hc
    have hp0 : p < 0 := by linarith
    have h5 : (p + w n 2 τ) * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h4.le hp0.le
    have h6 : (p + w n 2 τ) * p = 3 / 4 * p ^ 2 + 1 / 4 * (w n 0 τ - w n 1 τ) ^ 2 +
        1 / 2 * wallPot (fun k => -(L n * u n k τ)) := by
      rw [hp]; linear_combination (-1 / 2 : ℝ) * h1
    have h7 : p ^ 2 ≤ e ^ 2 := by linarith [sq_nonneg (w n 0 τ - w n 1 τ)]
    have h8 := abs_le_of_sq_le_sq h7 he0.le
    linarith [(abs_le.1 h8).1]
  have h1 : ∀ n, -exp (-(2 / 3 * L n)) * (t - s) ≤ (u n 0 t + u n 1 t) - (u n 0 s + u n 1 s) := fun n =>
    mvt_ge (f := fun τ => u n 0 τ + u n 1 τ) (f' := fun τ => w n 0 τ + w n 1 τ)
      (fun τ hτ => (h.d1 n τ (hs.trans hτ.1) 0).fun_add (h.d1 n τ (hs.trans hτ.1) 1)) (key n)
      (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have h2 : Tendsto (fun n => -exp (-(2 / 3 * L n)) * (t - s)) atTop (𝓝 0) := by
    have := ((tendsto_exp_neg_mul (by norm_num : (0 : ℝ) < 2 / 3)).comp h.Ltop).neg.mul_const (t - s)
    simpa using this
  have ht := hs.trans hst
  have h3 := le_of_tendsto_of_tendsto' h2 (((hB 0 t ht).add (hB 1 t ht)).sub ((hB 0 s hs).add (hB 1 s hs))) h1
  linarith

/-- **The sums `Bᵢ + Bⱼ` increase.** -/
theorem Rescaled.pair_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    B 0 s + B 1 s ≤ B 0 t + B 1 t ∧ B 1 s + B 2 s ≤ B 1 t + B 2 t ∧ B 2 s + B 0 s ≤ B 2 t + B 0 t :=
  ⟨h.pair_mono_zero hB hs hst,
    (h.relabel (finRotate 3)).pair_mono_zero (B := fun k => B (finRotate 3 k)) (fun _ => hB _) hs hst,
    (h.relabel (finRotate 3 * finRotate 3)).pair_mono_zero (B := fun k => B ((finRotate 3 * finRotate 3) k))
      (fun _ => hB _) hs hst⟩

/-- **The path moves deeper into the cone of the DeWitt form.** -/
theorem Rescaled.inside (hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dewitt (fun i => B i t) ≤ dewitt (fun i => B i s) := by
  obtain ⟨h1, h2, h3⟩ := h.pair_mono hB hs hst
  have p := hBn s hs
  have q := hBn t (hs.trans hst)
  rw [dewitt_eq, dewitt_eq]
  linarith [mul_nonneg (add_nonneg (p 2) (q 2)) (sub_nonneg.2 h1), mul_nonneg (add_nonneg (p 0) (q 0)) (sub_nonneg.2 h2),
    mul_nonneg (add_nonneg (p 1) (q 1)) (sub_nonneg.2 h3)]

/-! ## The billiard does not stop -/

theorem Rescaled.speed_step {α β m c : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hm : 0 < m) (hc : 0 < c)
    (h1 : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, m ≤ u n 1 τ) (h2 : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, m ≤ u n 2 τ)
    (h0 : ∀ᶠ n in atTop, c ≤ w n 0 α + w n 1 α + w n 2 α) :
    ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, c / 4 ≤ w n 0 τ + w n 1 τ + w n 2 τ := by
  obtain ⟨P, Q, hPQ, -, -, δ, hδ, hest⟩ := h.one_wall hB hα hαβ hm h1 h2
  have hsq := Real.sq_sqrt hPQ
  set a := √(P * Q) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hap : a ≤ |P + Q| / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, sq_abs, hsq]
    linarith [sq_nonneg (P - Q)]
  set e := c / 100 with he
  have he0 : 0 < e := by positivity
  have hbound : ∀ᶠ n in atTop, ∀ τ ∈ Icc α β, |w n 0 τ + w n 1 τ - P| ≤ e ∧ |w n 0 τ + w n 2 τ - Q| ≤ e ∧
      |w n 0 τ| ≤ a + e := by
    filter_upwards [hest, hδ.eventually_lt_const he0, hδ.eventually_lt_const (show 0 < e ^ 2 / 2 by positivity)]
      with n a1 a2 a3 τ hτ
    obtain ⟨b1, b2, b3, b4, -⟩ := a1 τ hτ
    refine ⟨b1.trans a2.le, b2.trans a2.le, abs_le_of_sq_le_sq ?_ (by linarith)⟩
    have := (abs_le.1 b3).2
    linarith [mul_nonneg ha0 he0.le, (by ring : (a + e) ^ 2 = a ^ 2 + 2 * (a * e) + e ^ 2)]
  have hPQ' : 2 / 3 * (c - 3 * e) ≤ P + Q ∧ a ≤ (P + Q) / 2 := by
    obtain ⟨n, a1, a2⟩ := (hbound.and h0).exists
    obtain ⟨b1, b2, b3⟩ := a1 α (left_mem_Icc.2 hαβ.le)
    have c1 := abs_le.1 b1
    have c2 := abs_le.1 b2
    have c3 := abs_le.1 b3
    rcases abs_cases (P + Q) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d1] at hap <;> constructor <;> linarith
  filter_upwards [hbound] with n a1 τ hτ
  obtain ⟨b1, b2, b3⟩ := a1 τ hτ
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 b3
  linarith [hPQ'.1, hPQ'.2]

/-- Inside the cone two of the three walls are at a definite distance. -/
theorem Rescaled.two_away (hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ) (hin : dewitt (fun i => B i 0) < 0) (A : ℝ) :
    ∃ m > 0, ∀ τ ∈ Icc 0 A, ∃ σ : Equiv.Perm (Fin 3), 2 * m ≤ B (σ 1) τ ∧ 2 * m ≤ B (σ 2) τ := by
  have hK := h.K_nonneg
  set κ := -(1 / 2) * dewitt (fun i => B i 0) with hκ
  have hκ0 : 0 < κ := by linarith
  set R := B 0 0 + B 1 0 + B 2 0 + K * |A| + 1 with hR
  have b0 := hBn 0 le_rfl
  have hR0 : 0 < R := by have := mul_nonneg hK (abs_nonneg A); linarith [b0 0, b0 1, b0 2]
  refine ⟨κ / (12 * R), by positivity, fun τ hτ => ?_⟩
  set M := 2 * (κ / (12 * R)) with hM
  have hMR : M * R = κ / 6 := by rw [hM]; field_simp; norm_num
  have hM0 : 0 < M := by positivity
  have hle : ∀ i, B i τ ≤ R := fun i => by
    have h1 := (abs_le.1 (h.lipB hB le_rfl hτ.1 i)).2
    rw [sub_zero, abs_of_nonneg hτ.1] at h1
    have h2 : K * τ ≤ K * |A| := mul_le_mul_of_nonneg_left (hτ.2.trans (le_abs_self A)) hK
    have h3 : B i 0 ≤ B 0 0 + B 1 0 + B 2 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [b0 0, b0 1, b0 2]
    linarith
  have hq : κ ≤ B 0 τ * B 1 τ + B 1 τ * B 2 τ + B 2 τ * B 0 τ := by
    have := h.inside hB hBn le_rfl hτ.1
    rw [dewitt_eq (fun i => B i τ)] at this
    linarith
  have p := hBn τ hτ.1
  -- two small ones would make the form small
  have two : ∀ i j k, B 0 τ * B 1 τ + B 1 τ * B 2 τ + B 2 τ * B 0 τ = B i τ * B j τ + B j τ * B k τ + B k τ * B i τ →
      B i τ < M → B j τ < M → False := by
    intro i j k e hi hj
    have e1 : B i τ * B j τ ≤ M * R := mul_le_mul hi.le (hle j) (p j) hM0.le
    have e2 : B j τ * B k τ ≤ M * R := mul_le_mul hj.le (hle k) (p k) hM0.le
    have e3 : B k τ * B i τ ≤ M * R := by rw [mul_comm]; exact mul_le_mul hi.le (hle k) (p k) hM0.le
    linarith
  rcases lt_or_ge (B 0 τ) M with c0 | c0
  · refine ⟨1, ?_, ?_⟩
    · by_contra hc
      exact two 0 1 2 (by ring) c0 (not_le.1 hc)
    · by_contra hc
      exact two 0 2 1 (by ring) c0 (not_le.1 hc)
  · rcases lt_or_ge (B 1 τ) M with c1 | c1
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · rw [Equiv.swap_apply_right]; exact c0
      · by_contra hc
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at hc
        exact two 1 2 0 (by ring) c1 (not_le.1 hc)
    · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
      · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact c1
      · rw [Equiv.swap_apply_right]; exact c0

/-- **The billiard does not stop**: if the path starts inside the cone and the solutions start with velocities `∑ w ≥ c₀ > 0`, then on
every bounded interval `∑ B` grows at least at a positive rate. -/
theorem Rescaled.speed (hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ) (hin : dewitt (fun i => B i 0) < 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h0 : ∀ᶠ n in atTop, c₀ ≤ w n 0 0 + w n 1 0 + w n 2 0) (A : ℝ) :
    ∃ c > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ A → c * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) := by
  have hK := h.K_nonneg
  obtain ⟨m, hm, hσ⟩ := h.two_away hB hBn hin A
  set ε := m / (2 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : K * ε ≤ m / 2 := by
    have : (K + 1) * ε = m / 2 := by rw [hε]; field_simp
    linarith
  -- a lower bound on `[0, k ε]`
  have step : ∀ k : ℕ, (k : ℝ) * ε ≤ A + ε → ∃ c > 0, ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 (k * ε),
      c ≤ w n 0 τ + w n 1 τ + w n 2 τ := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨c₀, hc₀, h0.mono fun n hn τ hτ => ?_⟩
      have : τ = 0 := le_antisymm (by simpa using hτ.2) hτ.1
      rw [this]; exact hn
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      obtain ⟨c, hc, hck⟩ := ih (by linarith)
      have hk0 : 0 ≤ (k : ℝ) * ε := by positivity
      have hlt : (k : ℝ) * ε < (k + 1) * ε := by linarith
      obtain ⟨σ, s1, s2⟩ := hσ (k * ε) ⟨hk0, by linarith⟩
      have hmem : (k : ℝ) * ε ∈ Icc ((k : ℝ) * ε) ((k + 1) * ε) := left_mem_Icc.2 hlt.le
      have hKε' : K * ((k + 1) * ε - k * ε) ≤ m / 2 := by
        rw [show ((k : ℝ) + 1) * ε - k * ε = ε by ring]; exact hKε
      have hsum : ∀ n τ, w n (σ 0) τ + w n (σ 1) τ + w n (σ 2) τ = w n 0 τ + w n 1 τ + w n 2 τ := fun n τ => by
        have := Equiv.sum_comp σ fun i => w n i τ
        simpa only [Fin.sum_univ_three] using this
      have h3 := (h.relabel σ).speed_step (B := fun k => B (σ k)) (fun k => hB _) hk0 hlt hm hc
        (h.eventually_ge hB hk0 hmem hKε' hm s1) (h.eventually_ge hB hk0 hmem hKε' hm s2)
        (hck.mono fun n hn => by rw [hsum]; exact hn _ ⟨hk0, le_rfl⟩)
      refine ⟨c / 4, by positivity, ?_⟩
      filter_upwards [hck, h3] with n a1 a2 τ hτ
      rcases le_total τ (k * ε) with hle | hle
      · linarith [a1 τ ⟨hτ.1, hle⟩]
      · have := a2 τ ⟨hle, hτ.2⟩
        rwa [hsum] at this
  rcases le_or_gt 0 A with hA | hA
  swap
  · exact ⟨1, one_pos, fun s t hs hst ht => absurd (hs.trans (hst.trans ht)) (not_le.2 hA)⟩
  obtain ⟨c, hc, hcn⟩ := step ⌈A / ε⌉₊ (by
    have := (Nat.ceil_lt_add_one (div_nonneg hA hε0.le)).le
    calc (⌈A / ε⌉₊ : ℝ) * ε ≤ (A / ε + 1) * ε := mul_le_mul_of_nonneg_right this hε0.le
      _ = A + ε := by field_simp)
  have hAle : A ≤ ⌈A / ε⌉₊ * ε := by rw [← div_le_iff₀ hε0]; exact Nat.le_ceil _
  refine ⟨c, hc, fun s t hs hst ht => ?_⟩
  have ht0 := hs.trans hst
  refine ge_of_tendsto ((((hB 0 t ht0).add (hB 1 t ht0)).add (hB 2 t ht0)).sub
    (((hB 0 s hs).add (hB 1 s hs)).add (hB 2 s hs))) ?_
  filter_upwards [hcn] with n hn
  exact mvt_ge (f := fun τ => u n 0 τ + u n 1 τ + u n 2 τ) (f' := fun τ => w n 0 τ + w n 1 τ + w n 2 τ)
    (fun τ hτ => ((h.d1 n τ (hs.trans hτ.1) 0).fun_add (h.d1 n τ (hs.trans hτ.1) 1)).fun_add (h.d1 n τ (hs.trans hτ.1) 2))
    (fun τ hτ => hn τ ⟨hs.trans hτ.1, hτ.2.trans (ht.trans hAle)⟩) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst

end

end RH.GravityLaw.BianchiNine
