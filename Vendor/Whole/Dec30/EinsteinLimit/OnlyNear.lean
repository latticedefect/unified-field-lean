import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The states sit on the path uniformly

Unit states of the lattices on `N ħ + 1` tables with bounded mean coupling, `(N ħ + 1) ⟨∑ d(z_i, z_{i+1})²⟩ ≤ E`, in which the exponentials of the smeared fields tend to their values on a closed path `w` in the open table.
Then the probability that some point of the lattice is at the distance `ρ` or more from the path tends to `0`.

* `obsO v`: the distance to the orbit of the point number `v` of a dense sequence, at most `1`. `obsO_separating`: these separate the points of the table.
* `obs_sees`: on a compact part of the table finitely many of them see the position, uniformly.
* `dev_tendsto`: if `⟨e^{i s Φ}⟩ → e^{i s c}` for all real `s`, and `Φ` is bounded, then the probability of `|Φ − c| ≥ δ` tends to `0`.
* `dist_sq_le_coupling`: `d(z_i, z_j)² ≤ (j − i) ∑ d(z_k, z_{k+1})²`. So on the set where `(n + 1) ∑ d² ≤ M` the points form an equicontinuous function on the circle.
* `far_detect`: on that set a point far from the path makes one of finitely many smeared fields differ from its value on the path by a fixed amount, for all large `n`.
* **`concentrate`**: the statement above.

Used by name: `orbObs` (`Root/Lattice.lean`), `eq_one_of_mem_tile` (`Dec21/BilliardBound/ReflectionGroup.lean`), `bump`, `bump_nonneg`, `bump_pos_iff` (`ManyPoints/FreeFourier.lean`), `circDist` (`Clauses.lean`), `phaseOp_ae`, `norm_phaseOp_le`, `abs_smear_le`
(`Lattice.lean`), `test_bound` (`RootIILimit/TimesPhase.lean`), `memLp_couple` (`Coupling.lean`), `meanV` (`FlipHeat.lean`), `norm_sq_int` (`ConeBond.lean`), `indV_ae` (`GroundState.lean`), `ae_mem_tile` (`Product.lean`), `tendsto_riemann` (`Diagonal.lean`),
`site_mem` (`Limit.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate Real

variable {N : ℕ}

/-! ## 1. The observables -/

/-- The observables: the distance to the orbit of a point, at most `1`. -/
def obsO (v : ℕ) : Obs := orbObs (TopologicalSpace.denseSeq ℍ v)

theorem obsO_lip (v : ℕ) (z w : ℍ) : |(obsO v).1 z - (obsO v).1 w| ≤ dist z w := by
  rw [obsO, orbObs_apply, orbObs_apply]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by rw [sub_self, abs_zero]; exact dist_nonneg))
  have h1 := Metric.infDist_le_infDist_add_dist (s := range fun g : W => g • TopologicalSpace.denseSeq ℍ v) (x := z) (y := w)
  have h2 := Metric.infDist_le_infDist_add_dist (s := range fun g : W => g • TopologicalSpace.denseSeq ℍ v) (x := w) (y := z)
  rw [dist_comm w z] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **Finitely many observables see the position near a compact part of the table.** -/
theorem obs_sees {K : Set ℍ} (hK : IsCompact K) (hin : K ⊆ tile) {ρ : ℝ} (hρ : 0 < ρ) : ∃ (S : Finset ℕ) (δ : ℝ), 0 < δ ∧ ∀ z ∈ tile, ∀ u ∈ K, (∀ v ∈ S, |(obsO v).1 z - (obsO v).1 u| < δ) → ‖(z : ℂ) - u‖ < ρ := by
  obtain ⟨r, hr, h1⟩ := hK.exists_cthickening_subset_open isOpen_tile hin
  have h2 := hK.uniformContinuousAt_of_continuousAt (fun z : ℍ => (z : ℂ)) (fun z _ => continuous_coe.continuousAt) (Metric.dist_mem_uniformity hρ)
  obtain ⟨r', hr', h3⟩ := Metric.mem_uniformity_dist.1 h2
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ 3 * e ≤ r ∧ 3 * e < r' ∧ 2 * e < 1 :=
    ⟨min (min (r / 3) (r' / 4)) (1 / 4), by positivity, by linarith [(min_le_left (min (r / 3) (r' / 4)) (1 / 4)).trans (min_le_left _ _)],
      by linarith [(min_le_left (min (r / 3) (r' / 4)) (1 / 4)).trans (min_le_right _ _)], by linarith [min_le_right (min (r / 3) (r' / 4)) (1 / 4)]⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun v : ℕ => Metric.ball (TopologicalSpace.denseSeq ℍ v) e) (fun _ => Metric.isOpen_ball) fun u _ => by
    obtain ⟨v, hv⟩ := (TopologicalSpace.denseRange_denseSeq ℍ).exists_dist_lt u he0
    exact mem_iUnion.2 ⟨v, Metric.mem_ball.2 hv⟩
  refine ⟨S, e, he0, fun z hz u hu H => ?_⟩
  obtain ⟨v, hv, hb⟩ := mem_iUnion₂.1 (hS hu)
  have H1 := H v hv
  rw [obsO, orbObs_apply, orbObs_apply] at H1
  rw [Metric.mem_ball] at hb
  have u1 : Metric.infDist u (range fun g : W => g • TopologicalSpace.denseSeq ℍ v) < e :=
    (Metric.infDist_le_dist_of_mem (show TopologicalSpace.denseSeq ℍ v ∈ range fun g : W => g • TopologicalSpace.denseSeq ℍ v from ⟨1, one_smul _ _⟩)).trans_lt hb
  have z1 : Metric.infDist z (range fun g : W => g • TopologicalSpace.denseSeq ℍ v) < 2 * e := by
    have k1 := (abs_lt.1 H1).2
    have k2 := min_le_left (Metric.infDist u (range fun g : W => g • TopologicalSpace.denseSeq ℍ v)) 1
    rcases min_lt_iff.1 (show min (Metric.infDist z (range fun g : W => g • TopologicalSpace.denseSeq ℍ v)) 1 < 2 * e by linarith) with k | k
    · exact k
    · linarith
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (Metric.infDist_lt_iff (range_nonempty _)).1 z1
  have d1 : dist (g⁻¹ • z) u < 3 * e := by
    have k1 : dist (g⁻¹ • z) (TopologicalSpace.denseSeq ℍ v) = dist z (g • TopologicalSpace.denseSeq ℍ v) := by rw [← dist_smul g, smul_inv_smul]
    have k2 := dist_triangle (g⁻¹ • z) (TopologicalSpace.denseSeq ℍ v) u
    rw [dist_comm (TopologicalSpace.denseSeq ℍ v) u] at k2
    have k3 : dist z (g • TopologicalSpace.denseSeq ℍ v) < 2 * e := hg
    linarith
  have m1 : g⁻¹ • z ∈ tile := h1 (Metric.mem_cthickening_of_dist_le _ u _ _ hu (d1.le.trans he1))
  rw [eq_one_of_mem_tile hz m1, one_smul] at d1
  have h4 := h3 (a := u) (b := z) (by rw [dist_comm]; linarith) hu
  rw [mem_ofPred_eq, dist_comm, dist_eq_norm] at h4
  exact h4

theorem obsO_separating : Separating obsO := fun z hz w hw hne => by
  by_contra hc
  push Not at hc
  have h0 : 0 < ‖(z : ℂ) - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (UpperHalfPlane.ext h))
  obtain ⟨S, δ, hδ, h⟩ := obs_sees (K := {w}) isCompact_singleton (singleton_subset_iff.2 hw) h0
  exact lt_irrefl _ (h z hz w rfl fun v _ => by rw [hc v, sub_self, abs_zero]; exact hδ)

/-! ## 2. Neighbours and points further apart -/

/-- The distance of two points of the lattice against the coupling. -/
theorem dist_sq_le_coupling {n : ℕ} (z : Fin (n + 1) → ℍ) {i j : Fin (n + 1)} (h : i ≤ j) : dist (z i) (z j) ^ 2 ≤ ((j : ℝ) - i) * coupling z := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℍ, ∀ k : Fin (n + 1), u k = z k := ⟨fun k => if h : k < n + 1 then z ⟨k, h⟩ else z 0, fun k => by simp [k.2]⟩
  have h1 : dist (u i) (u j) ≤ ∑ k ∈ Finset.Ico (i : ℕ) j, dist (u k) (u (k + 1)) := dist_le_Ico_sum_dist u h
  have h2 : (∑ k ∈ Finset.Ico (i : ℕ) j, dist (u k) (u (k + 1))) ^ 2 ≤ ((j : ℝ) - i) * ∑ k ∈ Finset.Ico (i : ℕ) j, dist (u k) (u (k + 1)) ^ 2 := by
    have h' := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (i : ℕ) j) (f := fun k => dist (u k) (u (k + 1)))
    rwa [Nat.card_Ico, Nat.cast_sub (Fin.le_def.1 h)] at h'
  have h3 : ∑ k ∈ Finset.Ico (i : ℕ) j, dist (u k) (u (k + 1)) ^ 2 ≤ coupling z := by
    calc _ ≤ ∑ k ∈ Finset.range n, dist (u k) (u (k + 1)) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            have := j.2
            rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega) fun _ _ _ => sq_nonneg _
      _ = ∑ k : Fin n, ManyPoints.gap k.castSucc z ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range fun k => dist (u k) (u (k + 1)) ^ 2]
          refine Finset.sum_congr rfl fun k _ => ?_
          have e : finRotate (n + 1) k.castSucc = k.succ := Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last k).ne]; simp)
          rw [ManyPoints.gap, e, ← hu, ← hu]; simp
      _ ≤ _ := by rw [coupling, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← hu, ← hu]
  have h4 : (0 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) ≤ j := by exact_mod_cast h
    linarith
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans (h2.trans (mul_le_mul_of_nonneg_left h3 h4))

/-- **On the set where the coupling is at most `M/(n + 1)` the points form an equicontinuous function on `[0, L]`.** -/
theorem dist_sq_le_site {L M : ℝ} (hL : 0 < L) {n : ℕ} (z : Fin (n + 1) → ℍ) (hM : ((n : ℝ) + 1) * coupling z ≤ M) (i j : Fin (n + 1)) :
    dist (z i) (z j) ^ 2 ≤ |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / L * M := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : dist (z i) (z j) ^ 2 ≤ |(i : ℝ) - j| * coupling z := by
    rcases le_total i j with h | h
    · refine (dist_sq_le_coupling z h).trans (mul_le_mul_of_nonneg_right ?_ (coupling_nonneg _ z))
      rw [abs_sub_comm]; exact le_abs_self _
    · rw [dist_comm]
      exact (dist_sq_le_coupling z h).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (coupling_nonneg _ z))
  have e : |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / L = |(i : ℝ) - j| / ((n : ℝ) + 1) := by
    rw [← sub_mul, abs_mul, abs_of_pos (div_pos hL hn)]; field_simp
  rw [e]
  refine key.trans ?_
  calc |(i : ℝ) - j| * coupling z = |(i : ℝ) - j| / ((n : ℝ) + 1) * (((n : ℝ) + 1) * coupling z) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

/-! ## 3. A far point is seen -/

/-- A bump whose arc lies inside `[0, L]` is `0` at the points of `[0, L]` further than `r` from its centre. -/
theorem bump_near {L q r x : ℝ} (hL : 0 < L) (hr : 0 < r) (h1 : r ≤ q) (h2 : q ≤ L - r) (hx : x ∈ Icc 0 L) (h : (bump hL q r).1 x ≠ 0) : |x - q| < r := by
  have h3 := (bump_pos_iff hL q hr.le (by linarith) x).1 h
  rw [circDist, AddCircle.norm_eq] at h3
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round (L⁻¹ * (x - q)) := ⟨_, rfl⟩
  rw [← hk] at h3
  obtain ⟨a, b⟩ := abs_lt.1 h3
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith [hx.1]
  · simpa [hk0] using h3
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [hx.2]

theorem bump_int_pos {L q r : ℝ} (hL : 0 < L) (hr : 0 < r) (h1 : r ≤ q) (h2 : q ≤ L - r) : 0 < ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ := by
  refine intervalIntegral.integral_pos hL (bump hL q r).2.1.continuous.continuousOn (fun x _ => bump_nonneg hL q r x) ⟨q, ⟨by linarith, by linarith⟩, ?_⟩
  refine lt_of_le_of_ne (bump_nonneg hL q r q) (Ne.symm ((bump_pos_iff hL q hr.le (by linarith) q).2 ?_))
  simpa [circDist] using hr

/-- A weighted sum of terms near one term. -/
theorem sum_low {ι : Type*} [Fintype ι] {c D : ι → ℝ} {d δ : ℝ} (hc : ∀ i, 0 ≤ c i) (hd : δ ≤ |d|) (h : ∀ i, c i ≠ 0 → |D i - d| ≤ δ / 2) : δ / 2 * ∑ i, c i ≤ |∑ i, c i * D i| := by
  rcases le_total 0 d with h0 | h0
  · rw [abs_of_nonneg h0] at hd
    refine le_trans ?_ (le_abs_self _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    · nlinarith [hc i, (abs_le.1 (h i hi)).1]
  · rw [abs_of_nonpos h0] at hd
    refine le_trans ?_ (neg_le_abs _)
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    · nlinarith [hc i, (abs_le.1 (h i hi)).2]

/-- **A point far from the path is seen by one of finitely many smeared fields**, for all large numbers of points, on the set where the coupling is at most `M/(n + 1)`. -/
theorem far_detect {L : ℝ} (hL : 0 < L) {w : ℝ → ℍ} (hw : Continuous w) (hin : ∀ θ, w θ ∈ tile) {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    ∃ (S : Finset ℕ) (Q : Finset ℝ) (r : ℝ) (d : ℝ → ℝ), (∀ q ∈ Q, 0 < d q) ∧ ∀ᶠ n : ℕ in atTop, ∀ z : Fin (n + 1) → ℍ, (∀ j, z j ∈ tile) → ((n : ℝ) + 1) * coupling z ≤ M →
      z ∈ far ρ (fun j : Fin (n + 1) => (w (j * (L / ((n : ℝ) + 1))) : ℂ)) → ∃ v ∈ S, ∃ q ∈ Q,
        d q ≤ |smear L (fun _ => obsO) n v (bump hL q r) z - ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)| := by
  obtain ⟨S, δ, hδ, hS⟩ := obs_sees (K := w '' Icc 0 L) (isCompact_Icc.image hw) (by rintro _ ⟨θ, -, rfl⟩; exact hin θ) hρ
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) L) hw.continuousOn) (δ / 4) (by positivity)
  obtain ⟨r, hr, r1, r2, r3⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r ≤ η ∧ 2 * r ≤ L ∧ 3 * r / L * (|M| + 1) ≤ (δ / 4) ^ 2 := by
    refine ⟨min (min (η / 3) (L / 2)) ((δ / 4) ^ 2 * L / (3 * (|M| + 1))), by positivity, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min (η / 3) (L / 2)) ((δ / 4) ^ 2 * L / (3 * (|M| + 1)))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (η / 3) (L / 2)) ((δ / 4) ^ 2 * L / (3 * (|M| + 1)))).trans (min_le_right _ _)]
    · have h := min_le_right (min (η / 3) (L / 2)) ((δ / 4) ^ 2 * L / (3 * (|M| + 1)))
      rw [le_div_iff₀ (by positivity)] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      linarith
  obtain ⟨t, ht, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := r) (b := L - r)) hr
  have hQ : ∀ q ∈ htf.toFinset, r ≤ q ∧ q ≤ L - r := fun q hq => ht (htf.mem_toFinset.1 hq)
  have hI : ∀ q ∈ htf.toFinset, 0 < ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ := fun q hq => bump_int_pos hL hr (hQ q hq).1 (hQ q hq).2
  refine ⟨S, htf.toFinset, r, fun q => δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8, fun q hq => by have := hI q hq; positivity, ?_⟩
  -- the sums over the points are near the integrals
  have e1 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ htf.toFinset, (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 2 < ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (bump hL q r).1 (i * (L / (n + 1))) :=
    (Finset.eventually_all _).2 fun q hq => (tendsto_riemann hL (bump hL q r).2.1.continuous).eventually (lt_mem_nhds (by linarith [hI q hq]))
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ htf.toFinset, ∀ v ∈ S, |∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * ((bump hL q r).1 (i * (L / (n + 1))) * (obsO v).1 (w (i * (L / (n + 1))))) -
      ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)| < δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8 :=
    (Finset.eventually_all _).2 fun q hq => (Finset.eventually_all _).2 fun v _ => by
      have h := Metric.tendsto_nhds.1 (tendsto_riemann hL ((bump hL q r).2.1.continuous.mul ((obsO v).1.continuous.comp hw))) (δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8)
        (by have := hI q hq; positivity)
      exact h
  filter_upwards [e1, e2] with n h1 h2 z hz hM hfar
  obtain ⟨j, hj⟩ := hfar
  have hθ : ∀ i : Fin (n + 1), (i : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) L := fun i => site_mem hL i
  obtain ⟨v, hv, hD⟩ : ∃ v ∈ S, δ ≤ |(obsO v).1 (z j) - (obsO v).1 (w (j * (L / ((n : ℝ) + 1))))| := by
    by_contra hc
    push Not at hc
    exact absurd (hS (z j) (hz j) _ ⟨_, hθ j, rfl⟩ hc) (not_lt.2 hj)
  obtain ⟨q, hq, hqj⟩ : ∃ q ∈ htf.toFinset, |(j : ℝ) * (L / ((n : ℝ) + 1)) - q| < 2 * r := by
    obtain ⟨a, b⟩ := hθ j
    have hm : max r (min ((j : ℝ) * (L / ((n : ℝ) + 1))) (L - r)) ∈ Icc r (L - r) := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    obtain ⟨q, hq, hb⟩ := mem_iUnion₂.1 (hcov hm)
    rw [Metric.mem_ball, Real.dist_eq] at hb
    refine ⟨q, htf.mem_toFinset.2 hq, ?_⟩
    have hn : |(j : ℝ) * (L / ((n : ℝ) + 1)) - max r (min ((j : ℝ) * (L / ((n : ℝ) + 1))) (L - r))| ≤ r := by
      rcases le_total ((j : ℝ) * (L / ((n : ℝ) + 1))) (L - r) with k | k
      · rw [min_eq_left k]
        rcases le_total r ((j : ℝ) * (L / ((n : ℝ) + 1))) with k' | k'
        · rw [max_eq_right k', sub_self, abs_zero]; exact hr.le
        · rw [max_eq_left k', abs_le]; constructor <;> linarith
      · rw [min_eq_right k, max_eq_right (by linarith), abs_le]; constructor <;> linarith
    calc _ ≤ _ := abs_sub_le _ (max r (min ((j : ℝ) * (L / ((n : ℝ) + 1))) (L - r))) _
      _ < _ := by linarith
  refine ⟨v, hv, q, hq, ?_⟩
  have hc : ∀ i : Fin (n + 1), 0 ≤ L / ((n : ℝ) + 1) * (bump hL q r).1 (i * (L / (n + 1))) := fun i => mul_nonneg (by positivity) (bump_nonneg hL _ _ _)
  have h3 := sum_low (D := fun i : Fin (n + 1) => (obsO v).1 (z i) - (obsO v).1 (w (i * (L / ((n : ℝ) + 1))))) hc hD fun i hi => by
    have k1 := bump_near hL hr (hQ q hq).1 (hQ q hq).2 (hθ i) (right_ne_zero_of_mul hi)
    have k2 : |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| < 3 * r := by
      refine (abs_sub_le _ q _).trans_lt ?_
      rw [abs_sub_comm q]; linarith
    have k3 : dist (z i) (z j) ≤ δ / 4 := by
      refine le_of_sq_le_sq ((dist_sq_le_site hL z hM i j).trans (le_trans ?_ r3)) (by positivity)
      have k5 : |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / L ≤ 3 * r / L := div_le_div_of_nonneg_right k2.le hL.le
      exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self M] : M ≤ |M| + 1) (by positivity)).trans (mul_le_mul_of_nonneg_right k5 (by positivity))
    have k4 := hu _ (hθ i) _ (hθ j) (by rw [Real.dist_eq]; linarith)
    have k6 := obsO_lip v (z i) (z j)
    have k7 := obsO_lip v (w (i * (L / ((n : ℝ) + 1)))) (w (j * (L / ((n : ℝ) + 1))))
    rw [abs_le] at k6 k7 ⊢
    constructor <;> linarith
  have e : ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (bump hL q r).1 (i * (L / (n + 1))) * ((obsO v).1 (z i) - (obsO v).1 (w (i * (L / ((n : ℝ) + 1))))) = smear L (fun _ => obsO) n v (bump hL q r) z -
      ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * ((bump hL q r).1 (i * (L / (n + 1))) * (obsO v).1 (w (i * (L / (n + 1))))) := by
    rw [smear_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h3
  have h4 := h1 q hq
  have h5 := h2 q hq v hv
  have h6 := abs_sub_le (smear L (fun _ => obsO) n v (bump hL q r) z) (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ))
    (∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * ((bump hL q r).1 (i * (L / (n + 1))) * (obsO v).1 (w (i * (L / (n + 1))))))
  rw [abs_sub_comm (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ))] at h6
  have h7 := mul_lt_mul_of_pos_left h4 (show 0 < δ / 2 by positivity)
  linarith

/-! ## 4. The exponentials see the value -/

theorem abs_le_two_mul_norm_exp {t : ℝ} (ht : |t| ≤ 1) : |t| ≤ 2 * ‖Complex.exp (Complex.I * t) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have e : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]
  have h1 := Real.mul_abs_le_abs_sin (x := t / 2) (by rw [e]; linarith [Real.pi_gt_three])
  have h2 : 1 / 2 ≤ 2 / π := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
  rw [e] at h1
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ |t| / 2 by positivity)]

/-- The distance of `e^{iφ} x` from `e^{ic} x` through the expectation. -/
theorem norm_phase_sub_sq {x : HN N} (hx : ‖x‖ = 1) (φ : C(Fin N → ℍ, ℝ)) (c : ℝ) :
    ‖phaseOp φ x - Complex.exp ((c : ℂ) * Complex.I) • x‖ ^ 2 ≤ 2 * ‖⟪x, phaseOp φ x⟫_ℂ - Complex.exp ((c : ℂ) * Complex.I)‖ := by
  have ne := norm_phase c
  obtain ⟨e, he⟩ : ∃ e, e = Complex.exp ((c : ℂ) * Complex.I) := ⟨_, rfl⟩
  rw [← he] at ne ⊢
  have h1 := norm_sub_sq (𝕜 := ℂ) (e • x) (phaseOp φ x)
  rw [norm_sub_rev, norm_smul, ne, hx, one_mul, inner_smul_left] at h1
  have h2 := norm_phaseOp_le φ x
  rw [hx] at h2
  have h3 : ‖phaseOp φ x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (phaseOp φ x)]
  have h4 : (conj e * ⟪x, phaseOp φ x⟫_ℂ).re = 1 + (conj e * (⟪x, phaseOp φ x⟫_ℂ - e)).re := by
    rw [mul_sub, Complex.sub_re, Complex.conj_mul', ne]; simp
  have h5 : -‖⟪x, phaseOp φ x⟫_ℂ - e‖ ≤ (conj e * (⟪x, phaseOp φ x⟫_ℂ - e)).re := by
    have h := Complex.abs_re_le_norm (conj e * (⟪x, phaseOp φ x⟫_ℂ - e))
    rw [norm_mul, Complex.norm_conj, ne, one_mul] at h
    exact (abs_le.1 h).1
  have h6 : RCLike.re (conj e * ⟪x, phaseOp φ x⟫_ℂ) = (conj e * ⟪x, phaseOp φ x⟫_ℂ).re := rfl
  rw [h1, h6, h4]
  linarith

/-- The part of a state where `|φ − c| ≥ δ`, against the distance of the exponentials. -/
theorem norm_dev_le {x : HN N} (φ ψ : C(Fin N → ℍ, ℝ)) {c s δ : ℝ} (hψ : ∀ z, ψ z = s * φ z) (hs : 0 < s) (hδ : 0 < δ) (hB : ∀ z, s * |φ z - c| ≤ 1) {A : Set (Fin N → ℍ)} (hA : MeasurableSet A)
    (h : ∀ z ∈ A, δ ≤ |φ z - c|) : ‖indV hA x‖ ≤ 2 / (s * δ) * ‖phaseOp ψ x - Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) • x‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [indV_ae hA x, Lp.coeFn_sub (phaseOp ψ x) (Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) • x), Lp.coeFn_smul (Complex.exp (((s * c : ℝ) : ℂ) * Complex.I)) x, phaseOp_ae ψ x] with z a b1 b2 b3
  rw [a, b1, Pi.sub_apply, b2, Pi.smul_apply, b3, smul_eq_mul]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, ← sub_mul, norm_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    have e : Complex.exp ((ψ z : ℂ) * Complex.I) - Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s * (φ z - c) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one, hψ]; congr 2; push_cast; ring
    have ab : |s * (φ z - c)| = s * |φ z - c| := by rw [abs_mul, abs_of_pos hs]
    have k := abs_le_two_mul_norm_exp (t := s * (φ z - c)) (by rw [ab]; exact hB z)
    rw [ab] at k
    rw [e, norm_mul, norm_phase, one_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left (h z hz) hs.le).trans k
  · rw [indicator_of_notMem hz, norm_zero]; positivity

theorem measurableSet_dev (φ : C(Fin N → ℍ, ℝ)) (c δ : ℝ) : MeasurableSet {z | δ ≤ |φ z - c|} := (isClosed_le continuous_const ((φ.continuous.sub continuous_const).abs)).measurableSet

/-- **If the exponentials of all multiples of a field tend to those of a number, the field is near the number with probability near `1`.** -/
theorem dev_tendsto {L : ℝ} (hL : 0 < L) {n : ℝ → ℕ} {y : ∀ ħ, HN (n ħ + 1)} (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1) {v : ℕ} {h : Test L} {c : ℝ}
    (hf : ∀ s : ℝ, Tendsto (fun ħ => ⟪y ħ, phaseOp (smear L (fun _ => obsO) (n ħ) v (s • h)) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((s * c : ℝ) : ℂ) * Complex.I)))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ħ => ‖indV (measurableSet_dev (smear L (fun _ => obsO) (n ħ) v h) c δ) (y ħ)‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := test_bound hL h
  obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s * (L * B * ‖(obsO v).1‖ + |c|) ≤ 1 := by
    refine ⟨1 / (L * B * ‖(obsO v).1‖ + |c| + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have h1 : Tendsto (fun ħ => 2 / (s * δ) * √(2 * ‖⟪y ħ, phaseOp (smear L (fun _ => obsO) (n ħ) v (s • h)) (y ħ)⟫_ℂ - Complex.exp (((s * c : ℝ) : ℂ) * Complex.I)‖)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (((tendsto_iff_norm_sub_tendsto_zero.1 (hf s)).const_mul 2).sqrt).const_mul (2 / (s * δ))
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [hy] with ħ hħ
  refine (norm_dev_le (smear L (fun _ => obsO) (n ħ) v h) (smear L (fun _ => obsO) (n ħ) v (s • h)) (c := c) (s := s) (δ := δ) (fun z => ?_) hs hδ (fun z => ?_) _ fun z hz => hz).trans ?_
  · rw [smear_apply, smear_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (s • h).1 (i * (L / (n ħ + 1))) = s * h.1 (i * (L / (n ħ + 1))) from rfl]; ring
  · refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans hs1
    exact (abs_sub _ _).trans (add_le_add_left (abs_smear_le hL.le _ _ _ _ hB z) _)
  · refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_phase_sub_sq hħ _ _)) (by positivity)

/-! ## 5. The assembly -/

/-- The part of a state on a set that is covered by finitely many others. -/
theorem norm_sq_indV_le (x : HN N) {ι : Type*} (s : Finset ι) {A B : Set (Fin N → ℍ)} {C : ι → Set (Fin N → ℍ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : ∀ i, MeasurableSet (C i))
    (h : ∀ᵐ z ∂muN N, z ∈ A → z ∈ B ∨ ∃ i ∈ s, z ∈ C i) : ‖indV hA x‖ ^ 2 ≤ ‖indV hB x‖ ^ 2 + ∑ i ∈ s, ‖indV (hC i) x‖ ^ 2 := by
  obtain ⟨a1, a2⟩ := norm_sq_int (indV_ae hA x)
  obtain ⟨b1, b2⟩ := norm_sq_int (indV_ae hB x)
  have c := fun i => norm_sq_int (indV_ae (hC i) x)
  rw [a1, b1, Finset.sum_congr rfl fun i _ => (c i).1, ← integral_finsetSum _ fun i _ => (c i).2, ← integral_add b2 (integrable_finsetSum _ fun i _ => (c i).2)]
  refine integral_mono_ae a2 (b2.add (integrable_finsetSum _ fun i _ => (c i).2)) ?_
  filter_upwards [h] with z hz
  have n1 : 0 ≤ ∑ i ∈ s, ‖(C i).indicator (x : (Fin N → ℍ) → ℂ) z‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hzA : z ∈ A
  · rcases hz hzA with k | ⟨i, hi, k⟩
    · simp only [indicator_of_mem hzA, indicator_of_mem k]
      exact le_add_of_nonneg_right n1
    · have k2 := Finset.single_le_sum (f := fun i => ‖(C i).indicator (x : (Fin N → ℍ) → ℂ) z‖ ^ 2) (fun _ _ => by positivity) hi
      simp only [indicator_of_mem k] at k2
      simp only [Pi.add_apply, indicator_of_mem hzA]
      exact k2.trans (le_add_of_nonneg_left (by positivity))
  · simp only [Pi.add_apply, indicator_of_notMem hzA]
    rw [norm_zero, zero_pow two_ne_zero]
    exact add_nonneg (by positivity) n1

theorem integrable_meanV (q : QN N) : Integrable (fun z => coupling z * ‖embN N q z‖ ^ 2) (muN N) := by
  have h : Integrable (fun z => ∑ i, ‖((ManyPoints.gap i z : ℝ) : ℂ) * embN N q z‖ ^ 2) (muN N) := integrable_finsetSum _ fun i _ => (memLp_couple q i).integrable_norm_pow two_ne_zero
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [coupling, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem measurableSet_coupling (k M : ℝ) : MeasurableSet {z : Fin N → ℍ | M < k * coupling z} :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2))).measurableSet

/-- The coupling is larger than `M/k` with probability at most `k ⟨coupling⟩/M`. -/
theorem norm_sq_coupling_le (q : QN N) {k M : ℝ} (hk : 0 ≤ k) : M * ‖indV (measurableSet_coupling k M) (embN N q)‖ ^ 2 ≤ k * meanV (embN N q) := by
  obtain ⟨b1, b2⟩ := norm_sq_int (indV_ae (measurableSet_coupling k M) (embN N q))
  rw [b1, meanV, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (b2.const_mul M) ((integrable_meanV q).const_mul k) fun z => ?_
  simp only
  by_cases hz : z ∈ {z : Fin N → ℍ | M < k * coupling z}
  · rw [indicator_of_mem hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (by positivity)
  · rw [indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg hk (mul_nonneg (coupling_nonneg N z) (by positivity))

/-- **The states sit on the path uniformly.** Unit states of the lattices on `N ħ + 1` tables with `(N ħ + 1)` times the mean coupling bounded, in which every exponential of a smeared field tends to its value on the closed path `w` in the open table:
the probability that some point of the lattice is at the distance `ρ` or more from the path tends to `0`. -/
theorem concentrate {L : ℝ} (hL : 0 < L) {w : ℝ → ℍ} (hw : Continuous w) (hp : ∀ θ, w (θ + L) = w θ) (hin : ∀ θ, w θ ∈ tile) {N : ℝ → ℕ} (hN : Tendsto N (𝓝[>] 0) atTop) {y : ∀ ħ, HN (N ħ + 1)}
    (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1) {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QN (N ħ + 1), embN (N ħ + 1) q = y ħ ∧ ((N ħ : ℝ) + 1) * meanV (y ħ) ≤ E)
    (hf : ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪y ħ, phaseOp (smear L (fun _ => obsO) (N ħ) v h) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I))))
    {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (fun ħ => ‖indV (measurableSet_far ρ fun j : Fin (N ħ + 1) => (w (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (y ħ)‖) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * (|E| + 1) / ε ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨S, Q, r, d, hd, hdet⟩ := far_detect hL hw hin hρ M
  have hdev : ∀ a : ℕ × ℝ, a ∈ S ×ˢ Q → Tendsto (fun ħ => ‖indV (measurableSet_dev (smear L (fun _ => obsO) (N ħ) a.1 (bump hL a.2 r)) (∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)) (d a.2)) (y ħ)‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := fun a ha => by
    have h := (dev_tendsto hL hy (v := a.1) (h := bump hL a.2 r) (c := ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)) (fun s => ?_) (hd a.2 (Finset.mem_product.1 ha).2)).pow 2
    · simpa using h
    · have h := hf a.1 (s • bump hL a.2 r)
      rwa [show (∫ θ in (0 : ℝ)..L, (s • bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)) = s * ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by
          show s * (bump hL a.2 r).1 θ * _ = _
          ring] at h
  have hsum := (tendsto_finsetSum (S ×ˢ Q) hdev).eventually (gt_mem_nhds (show ∑ _a ∈ S ×ˢ Q, (0 : ℝ) < ε ^ 2 / 2 by rw [Finset.sum_const_zero]; positivity))
  filter_upwards [hE, hsum, hN.eventually hdet] with ħ ⟨q, hq, hE'⟩ h1 h2
  have h3 := norm_sq_indV_le (y ħ) (S ×ˢ Q) (measurableSet_far ρ fun j : Fin (N ħ + 1) => (w (j * (L / ((N ħ : ℝ) + 1))) : ℂ)) (measurableSet_coupling ((N ħ : ℝ) + 1) M)
    (fun a => measurableSet_dev (smear L (fun _ => obsO) (N ħ) a.1 (bump hL a.2 r)) (∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)) (d a.2)) (by
      filter_upwards [ae_mem_tile (N ħ + 1)] with z hz hzf
      by_cases hc : M < ((N ħ : ℝ) + 1) * coupling z
      · exact Or.inl hc
      · obtain ⟨v, hv, q, hq, k⟩ := h2 z hz (not_lt.1 hc) hzf
        exact Or.inr ⟨(v, q), Finset.mem_product.2 ⟨hv, hq⟩, k⟩)
  have h4 : ‖indV (measurableSet_coupling ((N ħ : ℝ) + 1) M) (y ħ)‖ ^ 2 ≤ ε ^ 2 / 4 := by
    have h5 := norm_sq_coupling_le q (k := (N ħ : ℝ) + 1) (M := M) (by positivity)
    rw [hq] at h5
    have h6 : M * (ε ^ 2 / 4) = |E| + 1 := by rw [hM]; field_simp
    refine le_of_mul_le_mul_left ((h5.trans hE').trans ?_) hM0
    rw [h6]; linarith [le_abs_self E]
  rw [dist_zero_right, norm_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have : 0 < ε ^ 2 := by positivity
  linarith

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.obsO_separating
#print axioms RH.GravityLaw.EinsteinLimit.concentrate
