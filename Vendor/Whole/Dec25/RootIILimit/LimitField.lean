import Vendor.Whole.Dec25.RootIILimit.Statement

/-!
# The field of the limit

From the convergence of the correlations of products of insertions (`Words.lean`) to a `GowdyField`.

* `LimitSpace`: a Hilbert space with vectors `s (i, w)`, dense, whose inner products are the limits of those of the lattice vectors `act (ω i) w`.
  `exists_limitSpace`: it exists along a subsequence under the uniform bounds.
* `LimitSpace.norm_comb`: the norm of a finite combination is the limit of the lattice norms; so a bound that holds for all large `n` holds in the limit.
* `LimitSpace.exists_W`: the insertions act by unitary operators `W τ v h`. `W_continuous`, `W_test`: strongly continuous in the time and in the test
  function under the uniform bounds.
* `LimitSpace.exists_R`: for starting vectors that the translations of the lattice fix, **every** rotation of the circle acts by a unitary operator,
  strongly continuous, that moves the test functions (`limit_shift`, the analogue of `ManyPoints.limit_translation`).

Used by name: `exists_space`, `exists_unitary`, `tendsto_of_dense` (`Gram.lean`), `exists_subseq_act`, `act_shift_int` (`Words.lean`), `small_shift`
(`ManyPoints/Compactness.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ} {ι : Type}

/-- **The Hilbert space of the limit** of the lattice theories along `r`: vectors `s (i, w)` for the products `w` of insertions on the starting vector
number `i`. -/
structure LimitSpace (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1)) (r : ℕ → ℕ)
    (L : ℝ) where
  H : YM.Hilbert
  s : ι × List (Insertion L) → H
  dense : Dense (Submodule.span ℂ (range s) : Set H)
  lim : ∀ i j, Tendsto (fun n => ⟪act (r n) A (V (r n)) (ω (r n) i.1) i.2, act (r n) A (V (r n)) (ω (r n) j.1) j.2⟫_ℂ) atTop (𝓝 ⟪s i, s j⟫_ℂ)

variable {A : ℝ → ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {ω : ∀ n, ι → HN (n + 1)} {r : ℕ → ℕ}

/-- **Under the uniform bounds every sequence of lattices has a subsequence with a limit.** -/
theorem exists_limitSpace (hL : 0 < L) (hV : Laws V) (hω : ∀ n i, ‖ω n i‖ ≤ 1) (HT : UniformTimes L A V ω) (HF : UniformTests L A V ω)
    (HS : SeedsDense ω) {p : ℕ → ℕ} (hp : StrictMono p) : ∃ q : ℕ → ℕ, StrictMono q ∧ Nonempty (LimitSpace A V ω (p ∘ q) L) := by
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_act hL hV hω HT HF HS hp
  obtain ⟨H, s, h1, h2⟩ := exists_space (fun n (i : ι × List (Insertion L)) => act (p (q n)) A (V (p (q n))) (ω (p (q n)) i.1) i.2) hK
  exact ⟨q, hq, ⟨⟨H, s, h1, fun i j => by rw [h2]; exact hK i j⟩⟩⟩

theorem inner_lc {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : J → E) (a b : J →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ y a, Finsupp.linearCombination ℂ y b⟫_ℂ =
      ∑ i ∈ a.support, ∑ j ∈ b.support, (starRingEnd ℂ (a i) * b j) * ⟪y i, y j⟫_ℂ := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_right, mul_assoc]

namespace LimitSpace

variable (M : LimitSpace A V ω r L)

/-- The lattice vector of an index, with `r n + 1` points. -/
def x (_ : LimitSpace A V ω r L) (n : ℕ) (i : ι × List (Insertion L)) : HN (r n + 1) := act (r n) A (V (r n)) (ω (r n) i.1) i.2

theorem lim' (i j : ι × List (Insertion L)) : Tendsto (fun n => ⟪M.x n i, M.x n j⟫_ℂ) atTop (𝓝 ⟪M.s i, M.s j⟫_ℂ) := M.lim i j

/-- Inner products of finite combinations pass to the limit. -/
theorem inner_comb (a b : ι × List (Insertion L) →₀ ℂ) : Tendsto (fun n => ⟪Finsupp.linearCombination ℂ (M.x n) a,
    Finsupp.linearCombination ℂ (M.x n) b⟫_ℂ) atTop (𝓝 ⟪Finsupp.linearCombination ℂ M.s a, Finsupp.linearCombination ℂ M.s b⟫_ℂ) := by
  rw [inner_lc]
  refine Tendsto.congr (fun n => (inner_lc (M.x n) a b).symm) ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (M.lim' i j).const_mul _

theorem norm_comb (a : ι × List (Insertion L) →₀ ℂ) : Tendsto (fun n => ‖Finsupp.linearCombination ℂ (M.x n) a‖) atTop
    (𝓝 ‖Finsupp.linearCombination ℂ M.s a‖) := by
  have h := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp (M.inner_comb a a))
  have e : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : E), √(⟪y, y⟫_ℂ).re = ‖y‖ := fun {E} _ _ y => by
    rw [@norm_eq_sqrt_re_inner ℂ]; rfl
  rw [e] at h
  exact h.congr fun n => by rw [Function.comp_apply, Function.comp_apply, @norm_eq_sqrt_re_inner ℂ]; rfl

/-- **A bound for all large numbers of points holds in the limit.** -/
theorem norm_comb_le {a : ι × List (Insertion L) →₀ ℂ} {η : ℝ} (h : ∀ᶠ n in atTop, ‖Finsupp.linearCombination ℂ (M.x n) a‖ ≤ η) :
    ‖Finsupp.linearCombination ℂ M.s a‖ ≤ η := le_of_tendsto (M.norm_comb a) h

theorem norm_sub_le {i j : ι × List (Insertion L)} {η : ℝ} (h : ∀ᶠ n in atTop, ‖M.x n i - M.x n j‖ ≤ η) : ‖M.s i - M.s j‖ ≤ η := by
  have h1 := M.norm_comb_le (a := Finsupp.single i 1 - Finsupp.single j 1) (η := η) (by simpa using h)
  simpa using h1

/-- Two indices with the same lattice vectors have the same vector in the limit. -/
theorem eq_of_x {i j : ι × List (Insertion L)} (h : ∀ n, M.x n i = M.x n j) : M.s i = M.s j := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (M.norm_sub_le (Eventually.of_forall fun n => ?_)))
  rw [h, sub_self, norm_zero]

/-! ## 1. The insertions -/

/-- **The insertions act by unitary operators.** -/
theorem exists_W (hV : Laws V) : ∃ W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H, ∀ τ v h i w, W τ v h (M.s (i, w)) = M.s (i, (τ, v, h) :: w) := by
  have key : ∀ τ v h, ∃ W : M.H ≃ₗᵢ[ℂ] M.H, ∀ i : ι × List (Insertion L), W (M.s i) = M.s (i.1, (τ, v, h) :: i.2) := fun τ v h => by
    refine exists_unitary M.dense ?_ fun i j => ?_
    · refine M.dense.mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨i, w⟩, rfl⟩
      refine ⟨(i, (τ, v, -h) :: w), M.eq_of_x fun n => ?_⟩
      exact latU_neg A (hV.1 _) (hV.2 _) τ v h _
    · refine tendsto_nhds_unique (M.lim' (i.1, (τ, v, h) :: i.2) (j.1, (τ, v, h) :: j.2)) ((M.lim' i j).congr fun n => ?_)
      exact ((latU (r n) A (V (r n)) (τ, v, h)).inner_map_map _ _).symm
  choose W hW using key
  exact ⟨W, fun τ v h i w => hW τ v h (i, w)⟩

variable {M} {W : ℝ → ℕ → Test L → M.H ≃ₗᵢ[ℂ] M.H} (hW : ∀ τ v h i w, W τ v h (M.s (i, w)) = M.s (i, (τ, v, h) :: w))
include hW

/-- **The insertions are strongly continuous in the time.** -/
theorem W_continuous (hr : Tendsto r atTop atTop) (HT : UniformTimes L A V ω) (v : ℕ) (h : Test L) (x : M.H) :
    Continuous fun τ => W τ v h x := by
  refine continuous_of_dense M.dense (fun i => ?_) x
  rw [Metric.continuous_iff]
  intro τ η hη
  obtain ⟨δ, h1, h2⟩ := HT i.1 i.2 v h τ (η / 2) (half_pos hη)
  refine ⟨δ, h1, fun τ' hτ' => ?_⟩
  rw [Real.dist_eq] at hτ'
  rw [dist_eq_norm, show i = (i.1, i.2) from rfl, hW, hW]
  refine (M.norm_sub_le ?_).trans_lt (half_lt_self hη)
  filter_upwards [hr.eventually h2] with n hn using hn τ' hτ'

/-- **They are strongly continuous in the test function at `0`.** -/
theorem W_test (hr : Tendsto r atTop atTop) (HF : UniformTests L A V ω) (τ : ℝ) (v : ℕ) (x : M.H) {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ h : Test L, Test.Small k δ h → ‖W τ v h x - x‖ ≤ η := by
  -- the vectors for which this holds form a subspace
  have small : ∀ {k k' : ℕ} {δ δ' : ℝ} {h : Test L}, k' ≤ k → δ ≤ δ' → Test.Small k δ h → Test.Small k' δ' h :=
    fun hk hd H j hj x => (H j (hj.trans hk) x).trans hd
  have h1 : ∀ y ∈ Submodule.span ℂ (range M.s), ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ h : Test L, Test.Small k δ h → ‖W τ v h y - y‖ ≤ η := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro η hη
      obtain ⟨k, δ, a, b⟩ := HF i.1 i.2 v τ η hη
      refine ⟨k, δ, a, fun h hh => ?_⟩
      rw [show i = (i.1, i.2) from rfl, hW]
      exact M.norm_sub_le (by filter_upwards [hr.eventually b] with n hn using hn h hh)
    | zero => exact fun η hη => ⟨0, 1, one_pos, fun h _ => by rw [map_zero, sub_self, norm_zero]; exact hη.le⟩
    | add y z _ _ a b =>
      intro η hη
      obtain ⟨k, δ, a1, a2⟩ := a (η / 2) (half_pos hη)
      obtain ⟨k', δ', b1, b2⟩ := b (η / 2) (half_pos hη)
      refine ⟨max k k', min δ δ', lt_min a1 b1, fun h hh => ?_⟩
      have c1 := a2 h (small (le_max_left _ _) (min_le_left _ _) hh)
      have c2 := b2 h (small (le_max_right _ _) (min_le_right _ _) hh)
      rw [map_add, show W τ v h y + W τ v h z - (y + z) = (W τ v h y - y) + (W τ v h z - z) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    | smul c y _ a =>
      intro η hη
      obtain ⟨k, δ, a1, a2⟩ := a (η / (‖c‖ + 1)) (by positivity)
      refine ⟨k, δ, a1, fun h hh => ?_⟩
      rw [map_smul, ← smul_sub, norm_smul]
      refine (mul_le_mul_of_nonneg_left (a2 h hh) (norm_nonneg _)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg c]
  obtain ⟨y, hy, hd⟩ := Metric.dense_iff.1 M.dense x (η / 3) (by positivity)
  obtain ⟨k, δ, a, b⟩ := h1 y hd (η / 3) (by positivity)
  refine ⟨k, δ, a, fun h hh => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have e : W τ v h x - x = (W τ v h y - y) - W τ v h (y - x) + (y - x) := by rw [map_sub]; abel
  rw [e]
  have k1 := norm_add_le ((W τ v h y - y) - W τ v h (y - x)) (y - x)
  have k2 := _root_.norm_sub_le (W τ v h y - y) (W τ v h (y - x))
  rw [LinearIsometryEquiv.norm_map] at k2
  linarith [b h hh]

/-! ## 2. The rotations -/

omit hW in
/-- A product of insertions moved a little along the circle changes little, uniformly for large numbers of points. -/
theorem shift_close (hL : 0 < L) (hV : Laws V) (HF : UniformTests L A V ω) (a : ℝ) (i : ι) (w : List (Insertion L)) : ∀ η : ℝ, 0 < η →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ b : ℝ, |b - a| < ρ →
      ‖act n A (V n) (ω n i) (w.map (turn b)) - act n A (V n) (ω n i) (w.map (turn a))‖ ≤ η := by
  induction w with
  | nil => exact fun η hη => ⟨1, one_pos, Eventually.of_forall fun n b _ => by
      rw [List.map_nil, List.map_nil, sub_self, norm_zero]; exact hη.le⟩
  | cons l w ih =>
    intro η hη
    obtain ⟨ρ, h1, h2⟩ := ih (η / 2) (half_pos hη)
    obtain ⟨k, δ, k1, k2⟩ := HF i (w.map (turn a)) l.2.1 l.1 (η / 2) (half_pos hη)
    obtain ⟨ρ', k3, k4⟩ := small_shift hL l.2.2 k k1
    refine ⟨min ρ ρ', lt_min h1 k3, ?_⟩
    filter_upwards [h2, k2] with n e1 e2 b hb
    have m1 := e1 b (hb.trans_le (min_le_left _ _))
    have m2 := e2 _ (k4 a b (hb.trans_le (min_le_right _ _)))
    rw [← latU_sub A (hV.1 n) (hV.2 n)] at m2
    have m3 : ‖latU n A (V n) (turn b l) (act n A (V n) (ω n i) (w.map (turn b))) -
        latU n A (V n) (turn b l) (act n A (V n) (ω n i) (w.map (turn a)))‖ ≤ η / 2 := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]; exact m1
    have m4 := norm_sub_le_norm_sub_add_norm_sub (latU n A (V n) (turn b l) (act n A (V n) (ω n i) (w.map (turn b))))
      (latU n A (V n) (turn b l) (act n A (V n) (ω n i) (w.map (turn a)))) (latU n A (V n) (turn a l) (act n A (V n) (ω n i) (w.map (turn a))))
    exact m4.trans (by
      have : ‖latU n A (V n) (turn b l) (act n A (V n) (ω n i) (w.map (turn a))) -
        latU n A (V n) (turn a l) (act n A (V n) (ω n i) (w.map (turn a)))‖ ≤ η / 2 := m2
      linarith)

omit hW in
/-- **The limit is invariant under every rotation of the circle.** -/
theorem limit_shift (hL : 0 < L) (hV : Laws V) (hω : ∀ n i, ‖ω n i‖ ≤ 1) (HF : UniformTests L A V ω) (hr : Tendsto r atTop atTop)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x))
    (hs : ∀ n i, RN (finRotate (n + 1)) (ω n i) = ω n i) (a : ℝ) (i j : ι) (w w' : List (Insertion L)) :
    ⟪M.s (i, w.map (turn a)), M.s (j, w'.map (turn a))⟫_ℂ = ⟪M.s (i, w), M.s (j, w')⟫_ℂ := by
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨ρ, h1, h2⟩ := shift_close hL hV HF a i w (η / 2) (half_pos hη)
  obtain ⟨ρ', h1', h2'⟩ := shift_close hL hV HF a j w' (η / 2) (half_pos hη)
  rw [dist_eq_norm]
  refine le_of_tendsto ((M.lim' _ _).sub (M.lim' _ _)).norm ?_
  have h3 : Tendsto (fun n : ℕ => L / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hr.eventually (h3.eventually (gt_mem_nhds (lt_min h1 h1'))), hr.eventually h2, hr.eventually h2'] with n hn e1 e2
  set s : ℝ := L / ((r n : ℝ) + 1) with hs'
  have hs0 : 0 < s := by positivity
  let k : ℤ := ⌊a / s⌋
  have hk : |k * s - a| < min ρ ρ' := by
    have k1 := Int.floor_le (a / s)
    have k2 := Int.lt_floor_add_one (a / s)
    rw [le_div_iff₀ hs0] at k1
    rw [div_lt_iff₀ hs0] at k2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k1)]
    refine lt_of_le_of_lt ?_ hn
    show a - (⌊a / s⌋ : ℝ) * s ≤ s
    linarith
  have e3 := e1 _ (hk.trans_le (min_le_left _ _))
  have e4 := e2 _ (hk.trans_le (min_le_right _ _))
  have e5 : ⟪M.x n (i, w), M.x n (j, w')⟫_ℂ = _ := (act_shift_int (ht (r n)) (hs (r n) i) (hs (r n) j) k w w').symm
  rw [← hs'] at e5
  rw [e5, norm_sub_rev]
  exact (inner_close (by rw [norm_act]; exact hω _ _) (by show ‖act _ _ _ _ _‖ ≤ 1; rw [norm_act]; exact hω _ _)).trans
    ((add_le_add e3 e4).trans (by linarith))

/-- **The rotations of the circle act by a strongly continuous unitary group** that fixes the starting vectors and moves the test functions. -/
theorem exists_R (hL : 0 < L) (hV : Laws V) (hω : ∀ n i, ‖ω n i‖ ≤ 1) (HF : UniformTests L A V ω) (hr : Tendsto r atTop atTop)
    (ht : ∀ n τ σ x, V n τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V n τ σ x))
    (hs : ∀ n i, RN (finRotate (n + 1)) (ω n i) = ω n i) : ∃ R : ℝ → M.H ≃ₗᵢ[ℂ] M.H, (∀ a b, R (a + b) = R a * R b) ∧
      (∀ x, Continuous fun a => R a x) ∧ (∀ a i, R a (M.s (i, [])) = M.s (i, [])) ∧
      ∀ a τ v h, R a * W τ v h = W τ v (Test.shift a h) * R a := by
  have key : ∀ a, ∃ R : M.H ≃ₗᵢ[ℂ] M.H, ∀ i : ι × List (Insertion L), R (M.s i) = M.s (i.1, i.2.map (turn a)) := fun a => by
    refine exists_unitary M.dense ?_ fun i j => limit_shift hL hV hω HF hr ht hs a i.1 j.1 i.2 j.2
    refine M.dense.mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨i, w⟩, rfl⟩
    exact ⟨(i, w.map (turn (-a))), by beta_reduce; rw [turn_turn, neg_add_cancel, turn_zero]⟩
  choose R hR using key
  refine ⟨R, fun a b => ext_dense M.dense fun i => ?_, fun x => ?_, fun a i => hR a (i, []), fun a τ v h => ext_dense M.dense fun i => ?_⟩
  · show R (a + b) (M.s i) = R a (R b (M.s i))
    rw [hR, hR, hR, turn_turn, add_comm]
  · refine continuous_of_dense M.dense (fun i => ?_) x
    rw [Metric.continuous_iff]
    intro a η hη
    obtain ⟨ρ, h1, h2⟩ := shift_close hL hV HF a i.1 i.2 (η / 2) (half_pos hη)
    refine ⟨ρ, h1, fun b hb => ?_⟩
    rw [Real.dist_eq] at hb
    rw [dist_eq_norm, hR, hR]
    refine (M.norm_sub_le ?_).trans_lt (half_lt_self hη)
    filter_upwards [hr.eventually h2] with n hn using hn b hb
  · show R a (W τ v h (M.s (i.1, i.2))) = W τ v (Test.shift a h) (R a (M.s i))
    rw [hW, hR, hR, hW]
    rfl

end LimitSpace

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_limitSpace
#print axioms RH.GravityLaw.RootIILimit.LimitSpace.exists_W
#print axioms RH.GravityLaw.RootIILimit.LimitSpace.W_continuous
#print axioms RH.GravityLaw.RootIILimit.LimitSpace.W_test
#print axioms RH.GravityLaw.RootIILimit.LimitSpace.exists_R
