import Vendor.Whole.Dec30.FreeString.Core
import Vendor.Whole.Dec24.GravityLaw.Root.Theory
import Vendor.Whole.Dec25.RootIILimit.Gram
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The quantum theory of the circle of tables: its Hilbert space and its unitary evolution

**`circleExistence`**: `RH.GravityLaw.Root.CircleExistence T` for every wave system, with no hypothesis. Along every sequence of lattices a further subsequence of the correlations converges, for all
words, to a kernel with all the clauses, and there is a Hilbert space with a cyclic vacuum, a Euclidean evolution and a strongly continuous unitary group whose correlations are that kernel.
It is the first half of `RootII` and of `RootIIRen` (`Dec24/GravityLaw/Root/Theory.lean`, `Dec25/RootIILimit/Statement.lean`).

* The vectors `e^{−ζH_n} word_n(w)`, `Re ζ ≥ 0`, have inner products that converge at every `ζ` (`word_complex`), so they have a limit space (`exists_space`). It is the closed span of the words alone
  because a holomorphic function that vanishes at Euclidean times vanishes.
* `exists_contraction`: contractions that permute a family in each space give a contraction of the limit space. The evolutions `e^{−ζH}`, the unitary group and the fields come from it and from
  `exists_unitary`.

The theory is the free field of `Core.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. The closed half plane -/

theorem shift_dco {Φ : ℂ → ℂ} (h : DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re}) {a : ℂ} (ha : 0 ≤ a.re) : DiffContOnCl ℂ (fun ζ => Φ (a + ζ)) {ζ : ℂ | 0 < ζ.re} := by
  refine h.comp ((differentiable_id.const_add a).diffContOnCl) fun ζ hζ => ?_
  show 0 < (a + ζ).re
  rw [Complex.add_re]; exact add_pos_of_nonneg_of_pos ha hζ

theorem split_re_im (ζ : ℂ) : ((ζ.re : ℝ) : ℂ) + (ζ.im : ℂ) * Complex.I = ζ := Complex.re_add_im ζ

/-- Two continuations of the same Euclidean function agree on the closed half plane. -/
theorem continuation_unique' {k : ℝ≥0 → ℂ} {Φ Ψ : ℂ → ℂ} (h1 : DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re}) (h2 : DiffContOnCl ℂ Ψ {ζ : ℂ | 0 < ζ.re})
    (e1 : ∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = k t) (e2 : ∀ t : ℝ≥0, Ψ ((t : ℝ) : ℂ) = k t) {ζ : ℂ} (hζ : 0 ≤ ζ.re) : Φ ζ = Ψ ζ := by
  have ha : 0 ≤ ((ζ.re : ℝ) : ℂ).re := by simpa using hζ
  have cast : ∀ t : ℝ≥0, ((ζ.re : ℝ) : ℂ) + ((t : ℝ) : ℂ) = (((Real.toNNReal ζ.re + t : ℝ≥0) : ℝ) : ℂ) := fun t => by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hζ, Complex.ofReal_add]
  have h := continuation_unique (k := fun t => k (Real.toNNReal ζ.re + t)) (shift_dco h1 ha) (shift_dco h2 ha) (fun t => by rw [cast]; exact e1 _) (fun t => by rw [cast]; exact e2 _) ζ.im
  rwa [split_re_im] at h

/-- **Convergence at Euclidean times gives convergence on the closed half plane.** -/
theorem continuation_closed {f : ℕ → ℂ → ℂ} (hd : ∀ n, DiffContOnCl ℂ (f n) {ζ : ℂ | 0 < ζ.re}) {R : ℝ} (hb : ∀ n ζ, 0 ≤ ζ.re → ‖f n ζ‖ ≤ R)
    (hl : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ ζ ζ' : ℂ, 0 ≤ ζ.re → 0 ≤ ζ'.re → ‖ζ - ζ'‖ ≤ ρ → ‖f n ζ - f n ζ'‖ ≤ η)
    {k : ℝ≥0 → ℂ} (hk : ∀ t : ℝ≥0, Tendsto (fun n => f n ((t : ℝ) : ℂ)) atTop (𝓝 (k t))) :
    ∃ Φ : ℂ → ℂ, DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re} ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → Tendsto (fun n => f n ζ) atTop (𝓝 (Φ ζ)) := by
  obtain ⟨Φ, a1, a2, -⟩ := exists_continuation hd hb hl hk
  refine ⟨Φ, a1, fun ζ hζ => ?_⟩
  set a : ℂ := ((ζ.re : ℝ) : ℂ) with ha'
  have ha : 0 ≤ a.re := by simpa [a] using hζ
  have cast : ∀ t : ℝ≥0, a + ((t : ℝ) : ℂ) = (((Real.toNNReal ζ.re + t : ℝ≥0) : ℝ) : ℂ) := fun t => by
    rw [NNReal.coe_add, Real.coe_toNNReal _ hζ, Complex.ofReal_add]
  have hre : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ (a + z).re := fun z hz => by rw [Complex.add_re]; exact add_nonneg ha hz
  obtain ⟨Ψ, b1, b2, b3⟩ := exists_continuation (f := fun n z => f n (a + z)) (fun n => shift_dco (hd n) ha) (R := R) (fun n z hz => hb n _ (hre z hz))
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := hl η hη
      exact ⟨ρ, hρ, h.mono fun n hn z z' h1 h2 h3 => hn _ _ (hre z h1) (hre z' h2) (by rwa [add_sub_add_left_eq_sub])⟩)
    (k := fun t => k (Real.toNNReal ζ.re + t)) (fun t => by simp only [cast]; exact hk _)
  have h := continuation_unique b1 (shift_dco a1 ha) b2 (fun t => by rw [cast]; exact a2 _) ζ.im
  have h3 := b3 ζ.im
  rw [h] at h3
  simp only [a, split_re_im] at h3
  exact h3

/-- Functions that depend on a vector with a Lipschitz bound, and are holomorphic on a dense set of vectors, are holomorphic for every vector. -/
theorem dco_of_dense {V : Type*} [NormedAddCommGroup V] {f : V → ℂ → ℂ} {C : ℝ} (hf : ∀ u v ζ, 0 ≤ ζ.re → ‖f u ζ - f v ζ‖ ≤ C * ‖u - v‖) {D : Set V} (hD : Dense D)
    (h : ∀ u ∈ D, DiffContOnCl ℂ (f u) {ζ : ℂ | 0 < ζ.re}) (u : V) : DiffContOnCl ℂ (f u) {ζ : ℂ | 0 < ζ.re} := by
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 (hD u)
  have hu : TendstoUniformlyOn (fun k => f (x k)) (f u) atTop (closure {ζ : ℂ | 0 < ζ.re}) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have h1 : Tendsto (fun k => C * ‖u - x k‖) atTop (𝓝 (C * 0)) := by
      refine Tendsto.const_mul C ?_
      have := (tendsto_const_nhds (x := u)).sub hl
      rw [sub_self] at this; simpa using this.norm
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hη)] with k hk ζ hζ
    rw [dist_eq_norm]
    exact (hf _ _ ζ (re_nonneg_of_closure hζ)).trans_lt hk
  exact ⟨(hu.mono subset_closure).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun k => (h _ (hx k)).differentiableOn)
    (isOpen_lt continuous_const Complex.continuous_re), hu.continuousOn (Eventually.of_forall fun k => (h _ (hx k)).continuousOn).frequently⟩

/-! ## 2. Operators of a limit space -/

section limit

variable {ι : Type*} {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)] {y : ∀ n, ι → E n}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : ι → H} (hs : Dense (Submodule.span ℂ (range s) : Set H))
  (hl : ∀ i j, Tendsto (fun n => ⟪y n i, y n j⟫_ℂ) atTop (𝓝 ⟪s i, s j⟫_ℂ))
include hl

theorem lc_tendsto (a : ι →₀ ℂ) : Tendsto (fun n => ‖Finsupp.linearCombination ℂ (y n) a‖) atTop (𝓝 ‖Finsupp.linearCombination ℂ s a‖) := by
  have h1 : Tendsto (fun n => ⟪Finsupp.linearCombination ℂ (y n) a, Finsupp.linearCombination ℂ (y n) a⟫_ℂ) atTop
      (𝓝 ⟪Finsupp.linearCombination ℂ s a, Finsupp.linearCombination ℂ s a⟫_ℂ) := by
    simp only [inner_lc]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hl i j).const_mul _
  simp only [@norm_eq_sqrt_re_inner ℂ]
  exact (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h1)

theorem sub_tendsto (i j : ι) : Tendsto (fun n => ‖y n i - y n j‖) atTop (𝓝 ‖s i - s j‖) := by
  classical
  have h := lc_tendsto hl (Finsupp.single i 1 - Finsupp.single j 1)
  simpa [map_sub, Finsupp.linearCombination_single] using h

theorem eq_of_lat {i j : ι} (h : ∀ n, y n i = y n j) : s i = s j := by
  have h1 := sub_tendsto hl i j
  simp only [h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h1 tendsto_const_nhds))

include hs in
/-- **Contractions that permute the family give a contraction of the limit space.** -/
theorem exists_contraction [CompleteSpace H] (φ : ι → ι) (V : ∀ n, E n →L[ℂ] E n) (hV : ∀ n x, ‖V n x‖ ≤ ‖x‖) (hφ : ∀ n i, V n (y n i) = y n (φ i)) :
    ∃ W : H →L[ℂ] H, (∀ i, W (s i) = s (φ i)) ∧ ∀ x, ‖W x‖ ≤ ‖x‖ := by
  set e := Finsupp.linearCombination ℂ s
  set f := Finsupp.linearCombination ℂ (fun i => s (φ i))
  have hd : DenseRange e := denseRange_comb hs
  have hn : ∀ a, ‖f a‖ ≤ 1 * ‖e a‖ := fun a => by
    have h1 := lc_tendsto (y := fun n i => y n (φ i)) (s := fun i => s (φ i)) (fun i j => hl (φ i) (φ j)) a
    rw [one_mul]
    refine le_of_tendsto_of_tendsto' h1 (lc_tendsto hl a) fun n => ?_
    have : Finsupp.linearCombination ℂ (fun i => y n (φ i)) a = V n (Finsupp.linearCombination ℂ (y n) a) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hφ]
    rw [this]; exact hV n _
  refine ⟨f.extendOfNorm e, fun i => ?_, fun x => ?_⟩
  · have := f.extendOfNorm_eq (e := e) hd ⟨1, hn⟩ (Finsupp.single i 1)
    simpa [e, f, Finsupp.linearCombination_single] using this
  · have := f.norm_extendOfNorm_apply_le (e := e) hd 1 hn x
    rwa [one_mul] at this

end limit

/-! ## 3. The lattice in complex time -/

section lattice

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g : ℕ → ℝ}

theorem evoN_add (n : ℕ) {ζ ζ' : ℂ} (hζ : 0 ≤ ζ.re) (hζ' : 0 ≤ ζ'.re) (x : HN (n + 1)) : evoN T L g n ζ (evoN T L g n ζ' x) = evoN T L g n (ζ + ζ') x := by
  refine Evolution.ext_coef (bN T g n) fun k => ?_
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, evoN_coef, evoN_coef, evoN_coef, mult_of_nonneg _ hζ, mult_of_nonneg _ hζ',
    mult_of_nonneg _ (by rw [Complex.add_re]; exact add_nonneg hζ hζ'), ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem evoN_zero (n : ℕ) (x : HN (n + 1)) : evoN T L g n 0 x = x := by
  have h := evoN_real T L g n 0
  rw [NNReal.coe_zero, Complex.ofReal_zero] at h
  rw [h, heat_zero]

variable (hg : Tuned T errN g)
include hg

/-- The correlations converge at every complex time. -/
theorem word_complex (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) (w w' : List (Letter L)) :
    ∃ Φ : ℂ → ℂ, DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re} ∧ ∀ ζ : ℂ, 0 ≤ ζ.re →
      Tendsto (fun k => ⟪word T L g (insA g) (p k) w, evoN T L g (p k) ζ (word T L g (insA g) (p k) w')⟫_ℂ) atTop (𝓝 (Φ ζ)) := by
  have h1 : ∀ n w, ‖word T L g (insA g) n w‖ ≤ 1 := norm_word_le T L g (insA g)
  exact continuation_closed (f := fun k ζ => ⟪word T L g (insA g) (p k) w, evoN T L g (p k) ζ (word T L g (insA g) (p k) w')⟫_ℂ) (R := 1)
    (fun k => inner_evo_diff T L (p k) _ _)
    (fun k ζ _ => (norm_inner_le_norm _ _).trans (mul_le_one₀ (h1 _ _) (norm_nonneg _) ((norm_evoN_le T L g _ ζ _).trans (h1 _ _))))
    (fun η hη => by
      obtain ⟨ρ, hρ, h⟩ := evo_modulus T L (x := fun n => word T L g (insA g) n w') (fun n => h1 n w') (fun η hη => word_time hg hL (finApprox_word hg hL w') η hη) η hη
      refine ⟨ρ, hρ, (hp.tendsto_atTop.eventually h).mono fun k hk ζ ζ' a b c => ?_⟩
      rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h1 _ _)).trans (hk ζ ζ' a b c)))
    (k := fun t => K w (Letter.evolve t :: w')) (fun t => by
      refine (hK w (Letter.evolve t :: w')).congr fun k => ?_
      rw [evoN_real]; rfl)

/-- The closed half plane. -/
abbrev Hp : Type := {ζ : ℂ // 0 ≤ ζ.re}

omit hg in
/-- The sum of two times. -/
def Hp.plus (ζ ξ : Hp) : Hp := ⟨ζ.1 + ξ.1, by rw [Complex.add_re]; exact add_nonneg ζ.2 ξ.2⟩

set_option maxHeartbeats 1000000 in
-- one construction: the space, its evolutions, its fields
/-- **The limit has a Hilbert space with a cyclic vacuum and a unitary evolution.** -/
theorem exists_theory (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) :
    ∃ M : CircleTheory L, M.Reconstructs K ∧ M.Cyclic := by
  have hw1 : ∀ n w, ‖word T L g (insA g) n w‖ ≤ 1 := norm_word_le T L g (insA g)
  choose Φ hΦ hlim using word_complex hg hL hp hK
  let y : ∀ n, Hp × List (Letter L) → HN (p n + 1) := fun n i => evoN T L g (p n) i.1.1 (word T L g (insA g) (p n) i.2)
  have hconj : ∀ ζ : Hp, 0 ≤ (conj ζ.1).re := fun ζ => by rw [Complex.conj_re]; exact ζ.2
  have hin : ∀ i j : Hp × List (Letter L), Tendsto (fun n => ⟪y n i, y n j⟫_ℂ) atTop (𝓝 (Φ i.2 j.2 (conj i.1.1 + j.1.1))) := fun i j => by
    refine (hlim i.2 j.2 _ (by rw [Complex.add_re]; exact add_nonneg (hconj _) j.1.2)).congr fun n => ?_
    show _ = ⟪evoN T L g (p n) i.1.1 _, evoN T L g (p n) j.1.1 _⟫_ℂ
    rw [evoN_adjoint, evoN_add _ (hconj _) j.1.2]
  obtain ⟨H, s, hd, hs⟩ := exists_space y hin
  have hl : ∀ i j, Tendsto (fun n => ⟪y n i, y n j⟫_ℂ) atTop (𝓝 ⟪s i, s j⟫_ℂ) := fun i j => by rw [hs]; exact hin i j
  have hy1 : ∀ n i, ‖y n i‖ ≤ 1 := fun n i => (norm_evoN_le T L g _ _ _).trans (hw1 _ _)
  let o : Hp := ⟨0, by simp⟩
  let re : ℝ≥0 → Hp := fun t => ⟨((t : ℝ) : ℂ), by simp⟩
  let im : ℝ → Hp := fun τ => ⟨(τ : ℂ) * Complex.I, by simp⟩
  -- the evolutions
  have hE : ∀ ζ : Hp, ∃ W : H →L[ℂ] H, (∀ i, W (s i) = s (ζ.plus i.1, i.2)) ∧ ∀ x, ‖W x‖ ≤ ‖x‖ := fun ζ =>
    exists_contraction hd hl (fun i => (ζ.plus i.1, i.2)) (fun n => evoN T L g (p n) ζ.1) (fun n x => norm_evoN_le T L g _ _ x) fun n i => evoN_add _ ζ.2 i.1.2 _
  choose E hE1 hE2 using hE
  -- Euclidean times stay among the words
  have hword : ∀ (t : ℝ≥0) (w : List (Letter L)), s ((re t).plus o, w) = s (o, Letter.evolve t :: w) := fun t w => eq_of_lat hl fun n => by
    show evoN T L g (p n) (((t : ℝ) : ℂ) + 0) _ = evoN T L g (p n) 0 (heat T (p n + 1) (epsL_nonneg g (p n)) (scaleL L g (p n)) t _)
    rw [add_zero, evoN_zero, evoN_real]
  have hplus : ∀ ζ : Hp, ζ.plus o = ζ := fun ζ => Subtype.ext (add_zero _)
  -- a vector paired with the evolution of a member of the family is holomorphic
  let Ê : ℂ → H →L[ℂ] H := fun ζ => if h : 0 ≤ ζ.re then E ⟨ζ, h⟩ else 0
  have hÊ : ∀ ζ : Hp, Ê ζ.1 = E ζ := fun ζ => by simp only [Ê, dif_pos ζ.2]
  have hÊ1 : ∀ ζ x, ‖Ê ζ x‖ ≤ ‖x‖ := fun ζ x => by
    by_cases h : 0 ≤ ζ.re
    · simp only [Ê, dif_pos h]; exact hE2 _ x
    · simp only [Ê, dif_neg h]; simp
  have hol0 : ∀ i j : Hp × List (Letter L), DiffContOnCl ℂ (fun ζ => ⟪s i, Ê ζ (s j)⟫_ℂ) {ζ : ℂ | 0 < ζ.re} := fun i j => by
    have h1 := shift_dco (hΦ i.2 j.2) (a := conj i.1.1 + j.1.1) (by rw [Complex.add_re]; exact add_nonneg (hconj _) j.1.2)
    have h2 : EqOn (fun ζ => ⟪s i, Ê ζ (s j)⟫_ℂ) (fun ζ => Φ i.2 j.2 (conj i.1.1 + j.1.1 + ζ)) (closure {ζ : ℂ | 0 < ζ.re}) := fun ζ hζ => by
      have h3 := re_nonneg_of_closure hζ
      show ⟪s i, Ê ζ (s j)⟫_ℂ = _
      rw [show Ê ζ = E ⟨ζ, h3⟩ from hÊ ⟨ζ, h3⟩, hE1, hs]
      show Φ i.2 j.2 (conj i.1.1 + (ζ + j.1.1)) = _
      congr 1; ring
    exact ⟨h1.differentiableOn.congr fun ζ hζ => h2 (subset_closure hζ), h1.continuousOn.congr h2⟩
  have hol1 : ∀ (x : H) (j : Hp × List (Letter L)), DiffContOnCl ℂ (fun ζ => ⟪x, Ê ζ (s j)⟫_ℂ) {ζ : ℂ | 0 < ζ.re} := fun x j => by
    refine dco_of_dense (f := fun x ζ => ⟪x, Ê ζ (s j)⟫_ℂ) (C := ‖s j‖) (fun u v ζ _ => ?_) hd (fun u hu => ?_) x
    · rw [← inner_sub_left, mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hÊ1 _ _) (norm_nonneg _))
    · induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨i, rfl⟩ := hu; exact hol0 i j
      | zero => simpa using (differentiable_const (0 : ℂ)).diffContOnCl
      | add u v _ _ a b =>
        have e : (fun ζ => ⟪u + v, Ê ζ (s j)⟫_ℂ) = (fun ζ => ⟪u, Ê ζ (s j)⟫_ℂ) + fun ζ => ⟪v, Ê ζ (s j)⟫_ℂ := funext fun ζ => inner_add_left _ _ _
        rw [e]; exact a.add b
      | smul c u _ a =>
        have e : (fun ζ => ⟪c • u, Ê ζ (s j)⟫_ℂ) = conj c • fun ζ => ⟪u, Ê ζ (s j)⟫_ℂ := funext fun ζ => inner_smul_left _ _ _
        rw [e]; exact a.const_smul _
  have hol : ∀ x z : H, DiffContOnCl ℂ (fun ζ => ⟪x, Ê ζ z⟫_ℂ) {ζ : ℂ | 0 < ζ.re} := fun x z => by
    refine dco_of_dense (f := fun z ζ => ⟪x, Ê ζ z⟫_ℂ) (C := ‖x‖) (fun u v ζ _ => ?_) hd (fun u hu => ?_) z
    · rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hÊ1 _ _) (norm_nonneg _))
    · induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨i, rfl⟩ := hu; exact hol1 x i
      | zero => simpa using (differentiable_const (0 : ℂ)).diffContOnCl
      | add u v _ _ a b =>
        have e : (fun ζ => ⟪x, Ê ζ (u + v)⟫_ℂ) = (fun ζ => ⟪x, Ê ζ u⟫_ℂ) + fun ζ => ⟪x, Ê ζ v⟫_ℂ := funext fun ζ => by
          rw [map_add, inner_add_right]; rfl
        rw [e]; exact a.add b
      | smul c u _ a =>
        have e : (fun ζ => ⟪x, Ê ζ (c • u)⟫_ℂ) = c • fun ζ => ⟪x, Ê ζ u⟫_ℂ := funext fun ζ => by
          rw [map_smul, inner_smul_right]; rfl
        rw [e]; exact a.const_smul _
  -- the words alone are dense
  have hcyc : Dense (Submodule.span ℂ (range fun w : List (Letter L) => s (o, w)) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro v hv
    have h1 : ∀ w, ⟪v, s (o, w)⟫_ℂ = 0 := fun w => by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ v).1 hv _ (Submodule.subset_span ⟨w, rfl⟩), map_zero]
    have h2 : ∀ (ζ : Hp) w, ⟪v, s (ζ, w)⟫_ℂ = 0 := fun ζ w => by
      have h3 := continuation_unique' (k := fun _ => 0) (hol v (s (o, w))) (differentiable_const (0 : ℂ)).diffContOnCl (fun t => by
        show ⟪v, Ê (re t).1 (s (o, w))⟫_ℂ = 0
        rw [hÊ, hE1, hword]; exact h1 _) (fun _ => rfl) ζ.2
      rw [hÊ, hE1, hplus] at h3; exact h3
    exact eq_of_inner hd fun i => by rw [inner_zero_right, ← inner_conj_symm, h2, map_zero]
  -- the unitary group
  have hU : ∀ τ : ℝ, ∃ W : H ≃ₗᵢ[ℂ] H, ∀ i, W (s i) = s ((im τ).plus i.1, i.2) := fun τ => by
    refine exists_unitary hd (t := fun i => s ((im τ).plus i.1, i.2)) (hd.mono (Submodule.span_mono ?_)) fun i j => ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨((im (-τ)).plus i.1, i.2), congrArg s (Prod.ext (Subtype.ext ?_) rfl)⟩
      show (τ : ℂ) * Complex.I + (((-τ : ℝ) : ℂ) * Complex.I + i.1.1) = i.1.1
      push_cast; ring
    · rw [hs, hs]
      show Φ i.2 j.2 (conj ((τ : ℂ) * Complex.I + i.1.1) + ((τ : ℂ) * Complex.I + j.1.1)) = _
      congr 1
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  choose U hU using hU
  have hUE : ∀ τ x, E (im τ) x = U τ x := fun τ x => by
    have := ContinuousLinearMap.ext_on (f := E (im τ)) (g := (U τ).toContinuousLinearEquiv.toContinuousLinearMap) hd (by
      rintro _ ⟨i, rfl⟩; rw [hE1]; exact (hU τ i).symm)
    exact congrArg (fun R : H →L[ℂ] H => R x) this
  -- the fields
  have hW : ∀ (v : ℕ) (h : Test L), ∃ W : H ≃ₗᵢ[ℂ] H, ∀ w, W (s (o, w)) = s (o, Letter.weyl v h :: w) := fun v h => by
    refine exists_unitary hcyc (t := fun w => s (o, Letter.weyl v h :: w)) (hcyc.mono (Submodule.span_mono ?_)) fun w w' => ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨Letter.weyl v (-h) :: w, eq_of_lat hl fun n => ?_⟩
      show evoN T L g (p n) 0 (phaseOp (smear L (insA g) (p n) v h) (phaseOp (smear L (insA g) (p n) v (-h)) _)) = evoN T L g (p n) 0 _
      rw [smear_neg, phaseOp_add, add_neg_cancel, phaseOp_zero]
    · refine tendsto_nhds_unique (hl _ _) ((hl (o, w) (o, w')).congr fun n => ?_)
      show ⟪evoN T L g (p n) 0 _, evoN T L g (p n) 0 _⟫_ℂ = ⟪evoN T L g (p n) 0 (phaseOp (smear L (insA g) (p n) v h) _), evoN T L g (p n) 0 (phaseOp (smear L (insA g) (p n) v h) _)⟫_ℂ
      rw [evoN_zero, evoN_zero, evoN_zero, evoN_zero, phaseOp_adjoint, phaseOp_add, neg_add_cancel, phaseOp_zero]
  choose W hW using hW
  let M : CircleTheory L := { H := H, vacuum := s (o, []), heat := fun t => E (re t), U := U, weyl := W }
  have hstate : ∀ w, M.state w = s (o, w) := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      cases a with
      | evolve t =>
        show E (re t) (M.state w) = _
        rw [ih, hE1]; exact hword t w
      | weyl v h =>
        show W v h (M.state w) = _
        rw [ih, hW]
  refine ⟨M, ⟨fun w w' => ?_, fun σ τ => ?_, fun x => ?_, fun τ => ?_, fun x z => ?_⟩, ?_⟩
  · rw [hstate, hstate]
    refine tendsto_nhds_unique (hl _ _) ((hK w w').congr fun n => ?_)
    show latK T L g (insA g) (p n) w w' = ⟪evoN T L g (p n) 0 _, evoN T L g (p n) 0 _⟫_ℂ
    rw [evoN_zero, evoN_zero]; rfl
  · refine ext_dense hd fun i => ?_
    show U (σ + τ) (s i) = U σ (U τ (s i))
    rw [hU, hU, hU]
    refine congrArg s (Prod.ext (Subtype.ext ?_) rfl)
    show ((σ + τ : ℝ) : ℂ) * Complex.I + i.1.1 = (σ : ℂ) * Complex.I + ((τ : ℂ) * Complex.I + i.1.1)
    push_cast; ring
  · refine continuous_of_dense hd (S := U) (fun i => ?_) x
    simp only [hU]
    rw [Metric.continuous_iff]
    intro τ η hη
    obtain ⟨ρ, hρ, h⟩ := evo_modulus T L (x := fun n => word T L g (insA g) n i.2) (fun n => hw1 n i.2) (fun η hη => word_time hg hL (finApprox_word hg hL i.2) η hη) (η / 2) (by positivity)
    refine ⟨ρ, hρ, fun τ' hτ' => ?_⟩
    rw [dist_eq_norm]
    have h4 : ‖((im τ').plus i.1).1 - ((im τ).plus i.1).1‖ ≤ ρ := by
      show ‖((τ' : ℂ) * Complex.I + i.1.1) - ((τ : ℂ) * Complex.I + i.1.1)‖ ≤ ρ
      rw [add_sub_add_right_eq_sub, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact hτ'.le
    have h5 : ∀ᶠ n in atTop, ‖y n ((im τ').plus i.1, i.2) - y n ((im τ).plus i.1, i.2)‖ ≤ η / 2 := by
      filter_upwards [hp.tendsto_atTop.eventually h] with n hn
      exact hn ((im τ').plus i.1).1 ((im τ).plus i.1).1 ((im τ').plus i.1).2 ((im τ).plus i.1).2 h4
    exact (le_of_tendsto (sub_tendsto hl ((im τ').plus i.1, i.2) ((im τ).plus i.1, i.2)) h5).trans_lt (half_lt_self hη)
  · show U τ (s (o, [])) = s (o, [])
    rw [hU]
    refine eq_of_lat hl fun n => ?_
    show evoN T L g (p n) _ (vac T (p n + 1) (epsL_nonneg g (p n))) = evoN T L g (p n) _ (vac T (p n + 1) (epsL_nonneg g (p n)))
    rw [evoN_vac T L g (p n) ((im τ).plus o).2, evoN_vac T L g (p n) o.2]
  · refine ⟨fun ζ => ⟪x, Ê ζ z⟫_ℂ, hol x z, fun t => ?_, fun τ => ?_⟩
    · show ⟪x, Ê (re t).1 z⟫_ℂ = _
      rw [hÊ]
    · show ⟪x, Ê (im τ).1 z⟫_ℂ = _
      rw [hÊ, hUE]
  · show Dense (Submodule.span ℂ (range M.state) : Set H)
    rw [show M.state = fun w => s (o, w) from funext hstate]
    exact hcyc

end lattice

/-! ## 4. The statement -/

variable {κ : Type*} (T : WaveSystem κ)

/-- **The quantum theory of the circle of tables, with its Hilbert space and its unitary evolution.** No hypothesis. -/
theorem circleExistence : CircleExistence T := fun L hL => by
  obtain ⟨g, hg⟩ := exists_couplings T
  refine ⟨g, insA g, hg.pos, fun p hp => ?_⟩
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_converges hL (uniformTime hg hL) (uniformField hg hL) p
  have hpq := hp.comp hq
  exact ⟨q, hq, K, hK, KernelAxioms.of_tendsto (fun n => latK_axioms T L g (insA g) ((p ∘ q) n)) hK,
    ⟨limit_time (uniformTime hg hL) hK, limit_field (uniformField hg hL) hK, limit_translation hL (uniformField hg hL) hpq.tendsto_atTop hK,
      speedOne hg hL hpq hK, interacting hg hL hpq hK, clustering hg hL hpq hK⟩, exists_theory hg hL hpq hK⟩

end RH.GravityLaw.FreeString
