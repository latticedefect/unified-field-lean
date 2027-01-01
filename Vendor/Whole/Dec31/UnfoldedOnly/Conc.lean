import Vendor.Whole.Dec31.UnfoldedOnly.Near
import Vendor.Whole.Dec30.EinsteinLimit.OnlyNear

/-!
# The states sit near the path on an arc, all the points in one copy

Sixteenth file of the second half of Root II on the unfolded lattice. The smeared fields see each point only up to its own relabelling. The energy makes neighbours close, so the points of an arc on which the path is off the walls are near the path after **one** relabelling.

* `dev_le`: the probability that a field is away from a number, by the expectation of its exponential. `big_le`: the probability that the coupling is large, by its mean.
* `one_copy`: points near the path up to their own relabellings, with close neighbours, are near it after one relabelling.
* `detect`: on the set where the coupling is at most `M/(n + 1)`, if finitely many smeared fields have nearly their values on the path, the points of the arc are near the path up to their own relabellings.
* **`conc`**: the part of the states that is far from the path, in the sense of `thF`, tends to `0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (obsO obsO_lip obs_sees dist_sq_le_site bump_near bump_int_pos sum_low tendsto_riemann site_mem abs_le_two_mul_norm_exp coe_mem_tileC)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-! ## 1. Probabilities -/

/-- **The probability that a field is away from a number**, by the expectation of its exponential. -/
theorem dev_le {x : HU N} (hx : ‖x‖ = 1) (φ ψ : C(Cf N, ℝ)) {c s δ : ℝ} (hψ : ∀ z, ψ z = s * φ z) (hs : 0 < s) (hδ : 0 < δ) (hB : ∀ z, s * |φ z - c| ≤ 1) :
    ∫ z in {z | δ ≤ |φ z - c|}, ‖x z‖ ^ 2 ∂muU N ≤ 8 / (s * δ) ^ 2 * ‖⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - Complex.exp (((s * c : ℝ) : ℂ) * Complex.I)‖ := by
  obtain ⟨e, he⟩ : ∃ e, e = Complex.exp (((s * c : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := he ▸ norm_phase _
  have pa : (UnfoldedLattice.phaseU ψ x : Cf N → ℂ) =ᵐ[muU N] fun z => Complex.exp ((ψ z : ℂ) * Complex.I) * x z := mulU_ae _ _ x
  have np : ‖UnfoldedLattice.phaseU ψ x‖ ≤ 1 := by
    rw [← hx]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [pa] with z hz
    rw [hz, norm_mul, norm_phase, one_mul]
  have n1 : ‖UnfoldedLattice.phaseU ψ x - e • x‖ ^ 2 ≤ 2 * ‖⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e‖ := by
    have h1 := norm_sub_sq (𝕜 := ℂ) (e • x) (UnfoldedLattice.phaseU ψ x)
    rw [norm_sub_rev, norm_smul, ne, hx, one_mul, inner_smul_left] at h1
    have h3 : ‖UnfoldedLattice.phaseU ψ x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) np
    have h4 : (conj e * ⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ).re = 1 + (conj e * (⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e)).re := by
      rw [mul_sub, Complex.sub_re, Complex.conj_mul', ne]; simp
    have h5 : -‖⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e‖ ≤ (conj e * (⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e)).re := by
      have h := Complex.abs_re_le_norm (conj e * (⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e))
      rw [norm_mul, Complex.norm_conj, ne, one_mul] at h
      exact (abs_le.1 h).1
    have h6 : RCLike.re (conj e * ⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ) = (conj e * ⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ).re := rfl
    rw [h1, h6, h4]
    linarith
  have hm : MeasurableSet {z : Cf N | δ ≤ |φ z - c|} := (isClosed_le continuous_const ((φ.continuous.sub continuous_const).abs)).measurableSet
  have n2 : ∫ z in {z | δ ≤ |φ z - c|}, ‖x z‖ ^ 2 ∂muU N ≤ 4 / (s * δ) ^ 2 * ‖UnfoldedLattice.phaseU ψ x - e • x‖ ^ 2 := by
    rw [norm_sq_ae (EventuallyEq.refl _ (UnfoldedLattice.phaseU ψ x - e • x : HU N)), ← integral_const_mul, ← integral_indicator hm]
    refine integral_mono_ae ((integrable_sq x).indicator hm) ((integrable_sq _).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub (UnfoldedLattice.phaseU ψ x) (e • x), Lp.coeFn_smul e x, pa] with z b1 b2 b3
    by_cases hz : z ∈ {z | δ ≤ |φ z - c|}
    · rw [indicator_of_mem hz, b1, Pi.sub_apply, b2, Pi.smul_apply, b3, smul_eq_mul, ← sub_mul, norm_mul, mul_pow ‖Complex.exp ((ψ z : ℂ) * Complex.I) - e‖, ← mul_assoc]
      refine le_mul_of_one_le_left (by positivity) ?_
      have e1 : Complex.exp ((ψ z : ℂ) * Complex.I) - e = e * (Complex.exp (Complex.I * ((s * (φ z - c) : ℝ) : ℂ)) - 1) := by
        rw [he, mul_sub, ← Complex.exp_add, mul_one, hψ]; congr 2; push_cast; ring
      have ab : |s * (φ z - c)| = s * |φ z - c| := by rw [abs_mul, abs_of_pos hs]
      have k := abs_le_two_mul_norm_exp (t := s * (φ z - c)) (by rw [ab]; exact hB z)
      rw [ab] at k
      rw [e1, norm_mul, ne, one_mul]
      have k2 : s * δ ≤ 2 * ‖Complex.exp (Complex.I * ((s * (φ z - c) : ℝ) : ℂ)) - 1‖ := (mul_le_mul_of_nonneg_left hz hs.le).trans k
      have k3 := pow_le_pow_left₀ (by positivity) k2 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      nlinarith
    · rw [indicator_of_notMem hz]; positivity
  refine n2.trans ?_
  rw [← he]
  calc _ ≤ 4 / (s * δ) ^ 2 * (2 * ‖⟪x, UnfoldedLattice.phaseU ψ x⟫_ℂ - e‖) := mul_le_mul_of_nonneg_left n1 (by positivity)
    _ = _ := by ring

theorem meas_big (k M : ℝ) : MeasurableSet {z : Cf N | M < k * coupling z} := (isOpen_lt continuous_const (continuous_const.mul continuous_couplingN)).measurableSet

/-- **The probability that the coupling is large**, by its mean. -/
theorem big_le (q : QU N 1) {k M : ℝ} (hk : 0 ≤ k) : M * ∫ z in {z | M < k * coupling z}, ‖embU N 1 q z‖ ^ 2 ∂muU N ≤ k * ∑ i, ‖gapC N i q‖ ^ 2 := by
  obtain ⟨i1, i2⟩ := int_coupling q
  rw [← i2, ← integral_indicator (meas_big k M), ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (((integrable_sq _).indicator (meas_big k M)).const_mul M) (i1.const_mul k) fun z => ?_
  have := coupling_nn z
  simp only
  by_cases hz : z ∈ {z : Cf N | M < k * coupling z}
  · rw [indicator_of_mem hz, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_of_lt hz) (by positivity)
  · rw [indicator_of_notMem hz, mul_zero]; positivity

/-! ## 2. One copy -/

/-- **Points near the path up to their own relabellings, with close neighbours, are near it after one relabelling.** -/
theorem one_copy {n : ℕ} {z : Cf n} {g : Fin (n + 1) → W} {J : Finset (Fin (n + 1))} {ε : ℝ} (hJ : ∀ i j k : Fin (n + 1), i ∈ J → k ∈ J → i ≤ j → j ≤ k → j ∈ J)
    (hg : ∀ j, g j • z j ∈ tile) (hin : ∀ j ∈ J, ∀ x : ℍ, dist x (g j • z j) ≤ ε → x ∈ tile) (hn : ∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → dist (z i) (z j) ≤ ε) {i : Fin (n + 1)} (hi : i ∈ J) {j : Fin (n + 1)} (hj : j ∈ J) : g i = g j := by
  have key : ∀ (k : ℕ) (a b : Fin (n + 1)), a ∈ J → b ∈ J → (b : ℕ) = a + k → g a = g b := fun k => by
    induction k with
    | zero => intro a b _ _ h; rw [Fin.ext (show (a : ℕ) = b by omega)]
    | succ k ih =>
      intro a b ha hb h
      obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), (c : ℕ) = a + k := ⟨⟨a + k, by have := b.2; omega⟩, rfl⟩
      have hcJ : c ∈ J := hJ a c b ha hb (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))
      rw [ih a c ha hcJ hc]
      have h1 : g c • z b ∈ tile := hin c hcJ _ (by rw [dist_smul, dist_comm]; exact hn c b (by omega))
      exact (WallCrossing.copy_unique h1 (subset_closure (hg b))).symm
  rcases le_total i j with h | h
  · exact key ((j : ℕ) - i) i j hi hj (by have := Fin.le_def.1 h; omega)
  · exact (key ((i : ℕ) - j) j i hj hi (by have := Fin.le_def.1 h; omega)).symm

/-! ## 3. Detection -/

/-- **A point of the arc away from the path is seen by one of finitely many smeared fields** on the arc, for all large numbers of points, on the set where the coupling is at most `M/(n + 1)`. -/
theorem detect {L : ℝ} (hL : 0 < L) {w : ℝ → ℍ} (hw : Continuous w) {Z₀ A₀ A₁ Z₁ : ℝ} (h0 : 0 ≤ Z₀) (h1 : Z₀ < A₀) (h3 : A₁ < Z₁) (h4 : Z₁ ≤ L) (S : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ (Q : Finset ℝ) (r : ℝ) (d : ℝ → ℝ), (∀ q ∈ Q, 0 < d q) ∧ (∀ q ∈ Q, ∀ x ∈ Icc 0 L, x ∉ Icc Z₀ Z₁ → (bump hL q r).1 x = 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ z : Cf n, ((n : ℝ) + 1) * coupling z ≤ M →
      ∀ j : Fin (n + 1), (j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc A₀ A₁ → ∀ v ∈ S, δ ≤ |(obsO v).1 (z j) - (obsO v).1 (w (j * (L / ((n : ℝ) + 1))))| → ∃ q ∈ Q,
        d q ≤ |smear L (fun _ => obsO) n v (bump hL q r) z - ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)| := by
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) L) hw.continuousOn) (δ / 4) (by positivity)
  obtain ⟨r, hr, r1, r2, r3, r4⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r ≤ η ∧ 2 * r / L * (|M| + 1) ≤ (δ / 4) ^ 2 ∧ r ≤ A₀ - Z₀ ∧ r ≤ Z₁ - A₁ := by
    have p1 : 0 < A₀ - Z₀ := by linarith
    have p2 : 0 < Z₁ - A₁ := by linarith
    refine ⟨min (min (η / 2) ((δ / 4) ^ 2 * L / (2 * (|M| + 1)))) (min (A₀ - Z₀) (Z₁ - A₁)), by positivity, ?_, ?_, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    · linarith [(min_le_left (min (η / 2) ((δ / 4) ^ 2 * L / (2 * (|M| + 1)))) (min (A₀ - Z₀) (Z₁ - A₁))).trans (min_le_left _ _)]
    · have h := (min_le_left (min (η / 2) ((δ / 4) ^ 2 * L / (2 * (|M| + 1)))) (min (A₀ - Z₀) (Z₁ - A₁))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      linarith
  obtain ⟨t, ht, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := A₀) (b := A₁)) hr
  have hQ : ∀ q ∈ htf.toFinset, A₀ ≤ q ∧ q ≤ A₁ := fun q hq => ht (htf.mem_toFinset.1 hq)
  have hQ' : ∀ q ∈ htf.toFinset, r ≤ q ∧ q ≤ L - r := fun q hq => ⟨by linarith [(hQ q hq).1], by linarith [(hQ q hq).2]⟩
  have hI : ∀ q ∈ htf.toFinset, 0 < ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ := fun q hq => bump_int_pos hL hr (hQ' q hq).1 (hQ' q hq).2
  refine ⟨htf.toFinset, r, fun q => δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8, fun q hq => by have := hI q hq; positivity, fun q hq x hx hxZ => ?_, ?_⟩
  · by_contra h
    have := abs_lt.1 (bump_near hL hr (hQ' q hq).1 (hQ' q hq).2 hx h)
    exact hxZ ⟨by linarith [(hQ q hq).1], by linarith [(hQ q hq).2]⟩
  have e1 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ htf.toFinset, (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 2 < ∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * (bump hL q r).1 (i * (L / (n + 1))) :=
    (Finset.eventually_all _).2 fun q hq => (tendsto_riemann hL (bump hL q r).2.1.continuous).eventually (lt_mem_nhds (by linarith [hI q hq]))
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ q ∈ htf.toFinset, ∀ v ∈ S, |∑ i : Fin (n + 1), L / ((n : ℝ) + 1) * ((bump hL q r).1 (i * (L / (n + 1))) * (obsO v).1 (w (i * (L / (n + 1))))) -
      ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)| < δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8 :=
    (Finset.eventually_all _).2 fun q hq => (Finset.eventually_all _).2 fun v _ => Metric.tendsto_nhds.1 (tendsto_riemann hL ((bump hL q r).2.1.continuous.mul ((obsO v).1.continuous.comp hw))) (δ * (∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ) / 8)
        (by have := hI q hq; positivity)
  filter_upwards [e1, e2] with n h1 h2 z hM j hj v hv hD
  have hθ : ∀ i : Fin (n + 1), (i : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) L := fun i => site_mem hL i
  obtain ⟨q, hq, hb⟩ := mem_iUnion₂.1 (hcov hj)
  rw [Metric.mem_ball, Real.dist_eq] at hb
  have hq := htf.mem_toFinset.2 hq
  refine ⟨q, hq, ?_⟩
  have hc : ∀ i : Fin (n + 1), 0 ≤ L / ((n : ℝ) + 1) * (bump hL q r).1 (i * (L / (n + 1))) := fun i => mul_nonneg (by positivity) (bump_nonneg hL _ _ _)
  have h3 := sum_low (D := fun i : Fin (n + 1) => (obsO v).1 (z i) - (obsO v).1 (w (i * (L / ((n : ℝ) + 1))))) hc hD fun i hi => by
    have k1 := bump_near hL hr (hQ' q hq).1 (hQ' q hq).2 (hθ i) (right_ne_zero_of_mul hi)
    have k2 : |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| < 2 * r := by
      refine (abs_sub_le _ q _).trans_lt ?_
      rw [abs_sub_comm q]; linarith
    have k3 : dist (z i) (z j) ≤ δ / 4 := by
      refine le_of_sq_le_sq ((dist_sq_le_site hL z hM i j).trans (le_trans ?_ r2)) (by positivity)
      have k5 : |(i : ℝ) * (L / ((n : ℝ) + 1)) - j * (L / ((n : ℝ) + 1))| / L ≤ 2 * r / L := div_le_div_of_nonneg_right k2.le hL.le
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

/-! ## 4. The states -/

/-- The places of an arc on the lattice. -/
def arcJ (L : ℝ) (n : ℕ) (A₀ A₁ : ℝ) : Finset (Fin (n + 1)) := open Classical in Finset.univ.filter fun j => (j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc A₀ A₁

theorem mem_arcJ {L : ℝ} {n : ℕ} {A₀ A₁ : ℝ} {j : Fin (n + 1)} : j ∈ arcJ L n A₀ A₁ ↔ (j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc A₀ A₁ := by simp [arcJ]

/-- **The states sit near the path on an arc, all the points in one copy.** -/
theorem conc {L : ℝ} (hL : 0 < L) {w : ℝ → ℍ} (hw : Continuous w) {Z₀ A₀ A₁ Z₁ : ℝ} (h0 : 0 ≤ Z₀) (h1 : Z₀ < A₀) (h2 : A₀ ≤ A₁) (h3 : A₁ < Z₁) (h4 : Z₁ ≤ L) (hin : ∀ θ ∈ Icc Z₀ Z₁, w θ ∈ tile) {n : ℝ → ℕ} (hn : Tendsto n (𝓝[>] 0) atTop)
    {y : ∀ ħ, HU (n ħ)} (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1) {E : ℝ} (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (n ħ) 1, embU (n ħ) 1 q = y ħ ∧ ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i q‖ ^ 2 ≤ E)
    (hf : ∀ (v : ℕ) (h : Test L), (∀ x ∈ Icc 0 L, x ∉ Icc Z₀ Z₁ → h.1 x = 0) → Tendsto (fun ħ => ⟪y ħ, UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I))))
    {ρ : ℝ} (hρ : 0 < ρ) (hρt : ∀ θ ∈ Icc A₀ A₁, ∀ x : ℂ, ‖x - w θ‖ ≤ ρ → x ∈ EinsteinLimit.tileC) :
    ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ ϑ : Cf (n ħ) → ℝ, Continuous ϑ → (∀ z, 0 ≤ ϑ z) → (∀ z, ϑ z ≤ 1) → (∀ z (g : W), (∀ j ∈ arcJ L (n ħ) A₀ A₁, ‖((g • z j : ℍ) : ℂ) - w (j * (L / ((n ħ : ℝ) + 1)))‖ ≤ ρ / 2) → ϑ z = 0) →
      ∫ z, ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε := by
  intro ε hε
  have hKc : IsCompact (w '' Icc A₀ A₁) := isCompact_Icc.image hw
  have hKt : w '' Icc A₀ A₁ ⊆ tile := by rintro _ ⟨θ, hθ, rfl⟩; exact hin θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  -- a neighbourhood in the distance of the half plane
  obtain ⟨κ, hκ, hκt⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ θ ∈ Icc A₀ A₁, ∀ x : ℍ, dist x (w θ) ≤ κ → x ∈ tile := by
    obtain ⟨κ, hκ, hs⟩ := hKc.exists_cthickening_subset_open isOpen_tile hKt
    exact ⟨κ, hκ, fun θ hθ x hx => hs (Metric.mem_cthickening_of_dist_le x _ κ _ ⟨θ, hθ, rfl⟩ hx)⟩
  -- near in the plane is near in the half plane
  obtain ⟨ρ', hρ', hρ'1, hρ'2⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ / 2 ∧ ∀ θ ∈ Icc A₀ A₁, ∀ x : ℍ, ‖(x : ℂ) - w θ‖ < ρ' → dist x (w θ) ≤ κ / 2 := by
    refine ⟨min (ρ / 2) (κ / 4), by positivity, min_le_left _ _, fun θ hθ x hx => ?_⟩
    have b1 : ∀ x : ℍ, x ∈ tile → 1 / 2 ≤ x.im := fun x hx => by have := EinsteinLimit.im_tileC (coe_mem_tileC.2 hx); have h : 3 / 4 ≤ x.im := this; linarith
    have b2 := b1 x (coe_mem_tileC.1 (hρt θ hθ x (by linarith [hx.trans_le (min_le_left _ _)])))
    have b3 := b1 _ (hKt ⟨θ, hθ, rfl⟩)
    have q : 1 / 2 ≤ √(x.im * (w θ).im) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h5 := UpperHalfPlane.dist_le_dist_coe_div_sqrt x (w θ)
    rw [le_div_iff₀ (by linarith), dist_eq_norm] at h5
    have h6 := mul_le_mul_of_nonneg_left q (dist_nonneg (x := x) (y := w θ))
    linarith [hx.trans_le (min_le_right _ _)]
  obtain ⟨S, δ, hδ, hsee⟩ := obs_sees hKc hKt hρ'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (|E| + 1) / ε := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Q, r, d, hd, hsup, hdet⟩ := detect hL hw h0 h1 h3 h4 S hδ M
  -- each event is rare
  have hdev : ∀ v : ℕ, ∀ q ∈ Q, Tendsto (fun ħ => ∫ z in {z | d q ≤ |smear L (fun _ => obsO) (n ħ) v (bump hL q r) z - ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)|}, ‖y ħ z‖ ^ 2 ∂muU (n ħ)) (𝓝[>] 0) (𝓝 0) := fun v q hq => by
    obtain ⟨B, hB0, hB⟩ := test_bound hL (bump hL q r)
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ) := ⟨_, rfl⟩
    obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s * (L * B * ‖(obsO v).1‖ + |c|) ≤ 1 := by
      refine ⟨1 / (L * B * ‖(obsO v).1‖ + |c| + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have hf' := hf v (s • bump hL q r) fun x hx hxZ => by
      show s * (bump hL q r).1 x = 0
      rw [hsup q hq x hx hxZ, mul_zero]
    rw [show (∫ θ in (0 : ℝ)..L, (s • bump hL q r).1 θ * (obsO v).1 (w θ)) = s * c by
      rw [hc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by
        show s * (bump hL q r).1 θ * _ = _
        ring] at hf'
    have t1 := (tendsto_iff_norm_sub_tendsto_zero.1 hf').const_mul (8 / (s * d q) ^ 2)
    rw [mul_zero] at t1
    refine squeeze_zero' (Eventually.of_forall fun ħ => integral_nonneg fun z => by positivity) ?_ t1
    filter_upwards [hy] with ħ hħ
    rw [← hc]
    refine dev_le hħ (smear L (fun _ => obsO) (n ħ) v (bump hL q r)) (smear L (fun _ => obsO) (n ħ) v (s • bump hL q r)) (fun z => ?_) hs (hd q hq) fun z => ?_
    · rw [smear_apply, smear_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (s • bump hL q r).1 (i * (L / (n ħ + 1))) = s * (bump hL q r).1 (i * (L / (n ħ + 1))) from rfl]; ring
    · refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans hs1
      exact (abs_sub _ _).trans (add_le_add_left (abs_smear_le hL.le _ _ _ _ hB z) _)
  have hsum : Tendsto (fun ħ => ∑ a ∈ S ×ˢ Q, ∫ z in {z | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}, ‖y ħ z‖ ^ 2 ∂muU (n ħ)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (S ×ˢ Q) fun a ha => hdev a.1 a.2 (Finset.mem_product.1 ha).2
    simpa using this
  have hsmall : ∀ᶠ m : ℕ in atTop, M / ((m : ℝ) + 1) ≤ (κ / 2) ^ 2 := by
    have : Tendsto (fun m : ℕ => M / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M
      rw [mul_zero] at t
      exact t.congr fun m => mul_one_div _ _
    exact (this.eventually (gt_mem_nhds (show (0 : ℝ) < (κ / 2) ^ 2 by positivity))).mono fun m hm => hm.le
  filter_upwards [hE, hn.eventually hdet, hn.eventually hsmall, hsum.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with ħ hE hdet hsm hsum ϑ cϑ ϑ0 ϑ1 hϑ
  obtain ⟨q, hq, hEq⟩ := hE
  have hnp : (0 : ℝ) < (n ħ : ℝ) + 1 := by positivity
  have iy := integrable_sq (y ħ)
  have mB := meas_big (N := n ħ) ((n ħ : ℝ) + 1) M
  have mD : ∀ a : ℕ × ℝ, MeasurableSet {z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|} := fun a =>
    (isClosed_le continuous_const (((smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r)).continuous.sub continuous_const).abs)).measurableSet
  -- almost every configuration
  have gen : ∀ᵐ z ∂muU (n ħ), ∀ j, ∃ g : W, g • z j ∈ tile := by
    refine ae_all_iff.2 fun j => ?_
    exact (ae_restrict_of_ae (ae_exists_unique (M := n ħ + 1) j)).mono fun z hz => hz.exists
  have pt : ∀ᵐ z ∂muU (n ħ), ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ≤ {z : Cf (n ħ) | M < ((n ħ : ℝ) + 1) * coupling z}.indicator (fun z => ‖y ħ z‖ ^ 2) z +
      ∑ a ∈ S ×ˢ Q, {z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}.indicator (fun z => ‖y ħ z‖ ^ 2) z := by
    filter_upwards [gen] with z hz
    have p0 : 0 ≤ ‖y ħ z‖ ^ 2 := by positivity
    have s0 : 0 ≤ ∑ a ∈ S ×ˢ Q, {z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}.indicator (fun z => ‖y ħ z‖ ^ 2) z :=
      Finset.sum_nonneg fun a _ => indicator_nonneg (fun _ _ => by positivity) _
    have le1 : ϑ z ^ 2 * ‖y ħ z‖ ^ 2 ≤ ‖y ħ z‖ ^ 2 := mul_le_of_le_one_left p0 (pow_le_one₀ (ϑ0 z) (ϑ1 z))
    by_cases hb : M < ((n ħ : ℝ) + 1) * coupling z
    · rw [indicator_of_mem (show z ∈ {z : Cf (n ħ) | M < ((n ħ : ℝ) + 1) * coupling z} from hb)]; linarith
    rw [indicator_of_notMem (show z ∉ {z : Cf (n ħ) | M < ((n ħ : ℝ) + 1) * coupling z} from hb), zero_add]
    by_cases hex : ∃ a ∈ S ×ˢ Q, d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|
    · obtain ⟨a, ha, hda⟩ := hex
      have := Finset.single_le_sum (f := fun a : ℕ × ℝ => {z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}.indicator (fun z => ‖y ħ z‖ ^ 2) z)
        (fun a _ => indicator_nonneg (fun _ _ => by positivity) _) ha
      simp only [indicator_of_mem (show z ∈ {z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|} from hda)] at this
      exact le1.trans this
    · -- no event: the points of the arc are near the path in one copy
      push Not at hex
      choose g hg using hz
      have near : ∀ j ∈ arcJ L (n ħ) A₀ A₁, ‖((g j • z j : ℍ) : ℂ) - w (j * (L / ((n ħ : ℝ) + 1)))‖ < ρ' := fun j hj => by
        have hj' := mem_arcJ.1 hj
        refine hsee _ (hg j) _ ⟨_, hj', rfl⟩ fun v hv => ?_
        rw [(obsO v).2]
        by_contra hcon
        obtain ⟨q', hq', hc⟩ := hdet z (not_lt.1 hb) j hj' v hv (not_lt.1 hcon)
        exact absurd hc (not_le.2 (hex (v, q') (Finset.mem_product.2 ⟨hv, hq'⟩)))
      have clos : ∀ i j : Fin (n ħ + 1), (j : ℕ) = i + 1 → dist (z i) (z j) ≤ κ / 2 := fun i j hij => by
        refine le_of_sq_le_sq ((EinsteinLimit.dist_sq_le_coupling z (Fin.le_def.2 (by omega : (i : ℕ) ≤ j))).trans ?_) (by positivity)
        have e1 : (j : ℝ) - i = 1 := by rw [show (j : ℝ) = ((i : ℕ) + 1 : ℕ) by exact_mod_cast hij]; push_cast; ring
        rw [e1, one_mul]
        refine le_trans ?_ hsm
        rw [le_div_iff₀ hnp, mul_comm]; exact not_lt.1 hb
      have inJ : ∀ i j k : Fin (n ħ + 1), i ∈ arcJ L (n ħ) A₀ A₁ → k ∈ arcJ L (n ħ) A₀ A₁ → i ≤ j → j ≤ k → j ∈ arcJ L (n ħ) A₀ A₁ := fun i j k hi hk hij hjk => by
        have hi := mem_arcJ.1 hi
        have hk := mem_arcJ.1 hk
        have a1 : (i : ℝ) ≤ j := by exact_mod_cast hij
        have a2 : (j : ℝ) ≤ k := by exact_mod_cast hjk
        have a3 : 0 ≤ L / ((n ħ : ℝ) + 1) := by positivity
        exact mem_arcJ.2 ⟨hi.1.trans (mul_le_mul_of_nonneg_right a1 a3), (mul_le_mul_of_nonneg_right a2 a3).trans hk.2⟩
      have hϑ0 : ϑ z = 0 := by
        by_cases hne : (arcJ L (n ħ) A₀ A₁).Nonempty
        · obtain ⟨j₀, hj₀⟩ := hne
          refine hϑ z (g j₀) fun j hj => ?_
          have := one_copy (ε := κ / 2) inJ hg (fun j hj x hx => by
            have hj' := mem_arcJ.1 hj
            refine hκt _ hj' x ?_
            have b1 := hρ'2 _ hj' _ (near j hj)
            have b2 := dist_triangle x (g j • z j) (w (j * (L / ((n ħ : ℝ) + 1))))
            linarith) clos hj₀ hj
          rw [this]
          exact (near j hj).le.trans hρ'1
        · exact hϑ z 1 fun j hj => absurd ⟨j, hj⟩ hne
      rw [hϑ0]; simpa using s0
  have iB := iy.indicator mB
  have iD : ∀ a : ℕ × ℝ, Integrable ({z : Cf (n ħ) | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}.indicator fun z => ‖y ħ z‖ ^ 2) (muU (n ħ)) := fun a => iy.indicator (mD a)
  have iϑ : Integrable (fun z => ϑ z ^ 2 * ‖y ħ z‖ ^ 2) (muU (n ħ)) := iy.bdd_mul (c := 1) (cϑ.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ (ϑ0 z) (ϑ1 z))
  have fin := integral_mono_ae iϑ (iB.add (integrable_finsetSum _ fun a _ => iD a)) pt
  refine fin.trans ?_
  rw [integral_add' iB (integrable_finsetSum _ fun a _ => iD a), integral_finsetSum _ fun a _ => iD a, integral_indicator mB, Finset.sum_congr rfl fun a _ => integral_indicator (mD a)]
  have b1 := big_le (M := M) q (show 0 ≤ (n ħ : ℝ) + 1 by positivity)
  rw [hq] at b1
  have b2 : ∫ z in {z : Cf (n ħ) | M < ((n ħ : ℝ) + 1) * coupling z}, ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε / 2 := by
    have b3 := b1.trans (hEq.trans (le_abs_self E))
    rw [mul_comm, ← le_div_iff₀ hM0] at b3
    refine b3.trans ?_
    rw [hM, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg E]
  linarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.detect
#print axioms RH.GravityLaw.UnfoldedOnly.conc
