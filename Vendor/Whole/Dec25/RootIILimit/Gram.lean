import Vendor.Whole.Nov11.YangmillsYm.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Sequences

/-!
# Limits of families of states: convergence along a subsequence and the Hilbert space of the limit

Nothing here speaks of gravity. `x n i` is a family of vectors of norm at most `1` in Hilbert spaces `E n` that change with `n`.

* `exists_subseq_gram`: if every `x n i` is close, for all large `n`, to some `x n s` with `s` in one countable set, then along a subsequence
  **all** the inner products `⟪x n i, x n j⟫` converge.
* `exists_space`: the limits are the inner products of vectors `s i` that span a dense subspace of one Hilbert space.
* `exists_unitary`: two dense families with the same inner products are carried to each other by a unitary operator.
* `ext_dense`, `continuous_of_dense`: what is true on a dense family is true everywhere.

Used by name: `YM.Kernel.host` (the Gram completion of OpenAI's Yang–Mills Lean, `Vendor/Whole/Nov11/YangmillsYm/Kolmogorov.lean`),
`YM.Analysis.NNKernel.closed` (`Nonnegative.lean` beside it), Mathlib's `Matrix.posSemidef_gram` and `LinearEquiv.extendOfIsometry`.
New: the join, and the diagonal argument for families in spaces that change with `n` (the argument of `ManyPoints.exists_subseq_converges`,
there written for one kernel).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter

open scoped Topology InnerProductSpace

section seq

variable {ι : Type*} {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

theorem inner_close {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {a b c d : F} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖⟪a, b⟫_ℂ - ⟪c, d⟫_ℂ‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  have e : ⟪a, b⟫_ℂ - ⟪c, d⟫_ℂ = ⟪a - c, b⟫_ℂ + ⟪c, b - d⟫_ℂ := by rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)

/-- **All the inner products converge along a subsequence**, when every member of the family is close, uniformly for large `n`, to a member of a
countable subfamily. -/
theorem exists_subseq_gram (x : ∀ n, ι → E n) (hx : ∀ n i, ‖x n i‖ ≤ 1) {S : Set ι} (hS : S.Countable)
    (h : ∀ i (η : ℝ), 0 < η → ∃ s ∈ S, ∀ᶠ n in atTop, ‖x n i - x n s‖ ≤ η) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ K : ι → ι → ℂ, ∀ i j, Tendsto (fun n => ⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) atTop (𝓝 (K i j)) := by
  have := hS.to_subtype
  let k : ℕ → (S × S) → ℂ := fun n a => ⟪x (p n) a.1, x (p n) a.2⟫_ℂ
  have hc : IsCompact (Set.pi univ fun _ : S × S => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨K₀, -, q, hq, hlim⟩ := hc.tendsto_subseq (x := k) fun n a _ => by
    rw [mem_closedBall_zero_iff]
    exact (norm_inner_le_norm _ _).trans (mul_le_one₀ (hx _ _) (norm_nonneg _) (hx _ _))
  have hpq : Tendsto (fun n => p (q n)) atTop atTop := hp.comp hq.tendsto_atTop
  have key : ∀ i j, ∃ z, Tendsto (fun n => ⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) atTop (𝓝 z) := fun i j => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
    obtain ⟨s, hs, h1⟩ := h i (η / 8) (by positivity)
    obtain ⟨t, ht, h2⟩ := h j (η / 8) (by positivity)
    have h3 : Tendsto (fun n => ⟪x (p (q n)) s, x (p (q n)) t⟫_ℂ) atTop (𝓝 (K₀ (⟨s, hs⟩, ⟨t, ht⟩))) :=
      ((continuous_apply ((⟨s, hs⟩, ⟨t, ht⟩) : S × S)).tendsto _).comp hlim
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((hpq.eventually h1).and ((hpq.eventually h2).and
      (h3.eventually (Metric.ball_mem_nhds _ (show 0 < η / 8 by positivity)))))
    have k1 : ∀ n, M ≤ n → dist (⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) (K₀ (⟨s, hs⟩, ⟨t, ht⟩)) < η / 2 := fun n hn => by
      obtain ⟨a, b, c⟩ := hM n hn
      have k2 := inner_close (a := x (p (q n)) i) (b := x (p (q n)) j) (c := x (p (q n)) s) (d := x (p (q n)) t) (hx _ _) (hx _ _)
      have k3 := dist_triangle (⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) (⟪x (p (q n)) s, x (p (q n)) t⟫_ℂ) (K₀ (⟨s, hs⟩, ⟨t, ht⟩))
      rw [dist_eq_norm] at k3
      have c' : dist (⟪x (p (q n)) s, x (p (q n)) t⟫_ℂ) (K₀ (⟨s, hs⟩, ⟨t, ht⟩)) < η / 8 := c
      rw [dist_eq_norm (⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) (⟪x (p (q n)) s, x (p (q n)) t⟫_ℂ)] at k3
      rw [dist_eq_norm]
      linarith
    refine ⟨M, fun n hn => ?_⟩
    have := dist_triangle_right (⟪x (p (q n)) i, x (p (q n)) j⟫_ℂ) (⟪x (p (q M)) i, x (p (q M)) j⟫_ℂ) (K₀ (⟨s, hs⟩, ⟨t, ht⟩))
    linarith [k1 n hn, k1 M le_rfl]
  choose K hK using key
  exact ⟨q, hq, K, hK⟩

end seq

/-- **The Hilbert space of the limit.** Limits of inner products are the inner products of a dense family. -/
theorem exists_space {ι : Type} {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)] (x : ∀ n, ι → E n)
    {K : ι → ι → ℂ} (hK : ∀ i j, Tendsto (fun n => ⟪x n i, x n j⟫_ℂ) atTop (𝓝 (K i j))) :
    ∃ (H : YM.Hilbert) (s : ι → H), Dense (Submodule.span ℂ (range s) : Set H) ∧ ∀ i j, ⟪s i, s j⟫_ℂ = K i j := by
  obtain ⟨G⟩ := YM.Kernel.host (YM.Analysis.NNKernel.closed (fun n i j => ⟪x n i, x n j⟫_ℂ)
    (fun n _ f => Matrix.posSemidef_gram ℂ fun a => x n (f a)) hK)
  exact ⟨G.H, G.plant, G.dense, G.measure⟩

section unitary

variable {ι : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {s : ι → H} {t : ι → H'}

theorem denseRange_comb (hs : Dense (Submodule.span ℂ (range s) : Set H)) : DenseRange (Finsupp.linearCombination ℂ s) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ s) : Set H)
  rwa [Finsupp.range_linearCombination]

theorem inner_comb (h : ∀ i j, ⟪t i, t j⟫_ℂ = ⟪s i, s j⟫_ℂ) (a b : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ t a, Finsupp.linearCombination ℂ t b⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ s a, Finsupp.linearCombination ℂ s b⟫_ℂ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right, h]

/-- **Two dense families with the same inner products are carried to each other by a unitary operator.** -/
theorem exists_unitary [CompleteSpace H] [CompleteSpace H'] (hs : Dense (Submodule.span ℂ (range s) : Set H))
    (ht : Dense (Submodule.span ℂ (range t) : Set H')) (h : ∀ i j, ⟪t i, t j⟫_ℂ = ⟪s i, s j⟫_ℂ) :
    ∃ W : H ≃ₗᵢ[ℂ] H', ∀ i, W (s i) = t i := by
  refine ⟨(LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry (Finsupp.linearCombination ℂ s) (Finsupp.linearCombination ℂ t)
    (denseRange_comb hs) (denseRange_comb ht) fun a => ?_, fun i => ?_⟩
  · rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    exact congrArg (fun z : ℂ => √(RCLike.re z)) (inner_comb h a a)
  · have := (LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry_eq (Finsupp.linearCombination ℂ s) (Finsupp.linearCombination ℂ t)
      (denseRange_comb hs) (denseRange_comb ht) (fun a => by
        rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
        exact congrArg (fun z : ℂ => √(RCLike.re z)) (inner_comb h a a)) (Finsupp.single i 1)
    simpa using this

/-- Two vectors with the same products with a dense family are equal. -/
theorem eq_of_inner (hs : Dense (Submodule.span ℂ (range s) : Set H)) {x y : H} (h : ∀ i, ⟪s i, x⟫_ℂ = ⟪s i, y⟫_ℂ) : x = y := by
  have e : innerSL ℂ x = innerSL ℂ y := ContinuousLinearMap.ext_on hs (by
    rintro _ ⟨i, rfl⟩
    rw [innerSL_apply_apply, innerSL_apply_apply, ← inner_conj_symm, h i, inner_conj_symm])
  exact ext_inner_right ℂ fun v => by rw [← innerSL_apply_apply, e, innerSL_apply_apply]

/-- Two unitary operators that agree on a dense family are equal. -/
theorem ext_dense (hs : Dense (Submodule.span ℂ (range s) : Set H)) {S S' : H ≃ₗᵢ[ℂ] H'} (h : ∀ i, S (s i) = S' (s i)) : S = S' := by
  have e := ContinuousLinearMap.ext_on (f := S.toContinuousLinearEquiv.toContinuousLinearMap)
    (g := S'.toContinuousLinearEquiv.toContinuousLinearMap) hs (by rintro _ ⟨w, rfl⟩; exact h w)
  exact LinearIsometryEquiv.ext fun x => congrArg (fun R : H →L[ℂ] H' => R x) e

/-- A property of vectors that is linear and closed under limits holds everywhere when it holds on a dense family: the form used for families of
unitary operators, `S a → S₀` strongly. -/
theorem tendsto_of_dense {α : Type*} {l : Filter α} (hs : Dense (Submodule.span ℂ (range s) : Set H)) {S : α → H ≃ₗᵢ[ℂ] H'}
    {S₀ : H ≃ₗᵢ[ℂ] H'} (h : ∀ i, Tendsto (fun a => S a (s i)) l (𝓝 (S₀ (s i)))) (x : H) : Tendsto (fun a => S a x) l (𝓝 (S₀ x)) := by
  have h1 : ∀ y ∈ Submodule.span ℂ (range s), Tendsto (fun a => S a y) l (𝓝 (S₀ y)) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
    | zero => simpa using tendsto_const_nhds
    | add y z _ _ a b => simpa using a.add b
    | smul c y _ a => simpa using a.const_smul c
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨y, hy, hd⟩ := Metric.dense_iff.1 hs x (η / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (h1 y hd)) (η / 3) (by positivity)] with a ha
  have k1 : dist (S a x) (S a y) < η / 3 := by rw [LinearIsometryEquiv.dist_map, dist_comm]; exact hy
  have k2 : dist (S₀ y) (S₀ x) < η / 3 := by rw [LinearIsometryEquiv.dist_map]; exact hy
  have k3 := dist_triangle4 (S a x) (S a y) (S₀ y) (S₀ x)
  linarith

/-- Unitary operators that depend continuously on a parameter on a dense family do so on every vector. -/
theorem continuous_of_dense {α : Type*} [TopologicalSpace α] (hs : Dense (Submodule.span ℂ (range s) : Set H)) {S : α → H ≃ₗᵢ[ℂ] H'}
    (h : ∀ i, Continuous fun a => S a (s i)) (x : H) : Continuous fun a => S a x :=
  continuous_iff_continuousAt.2 fun a => tendsto_of_dense hs (fun i => (h i).tendsto a) x

end unitary

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_subseq_gram
#print axioms RH.GravityLaw.RootIILimit.exists_space
#print axioms RH.GravityLaw.RootIILimit.exists_unitary
#print axioms RH.GravityLaw.RootIILimit.continuous_of_dense
