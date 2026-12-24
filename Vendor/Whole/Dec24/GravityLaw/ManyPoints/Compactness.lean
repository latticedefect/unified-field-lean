import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Continuum
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeFourier

/-!
# What uniform continuity gives in the continuum

Two bounds on the lattice theories, uniform in the number of points: `UniformTime`, the evolution is continuous at time `0`, and
`UniformField`, the exponentials of the smeared fields are continuous in the test function at `0`.

* `uniformField_of_bounded`: the second holds when the insertions of each field are bounded uniformly.
* `exists_countable_tests`: the test functions have a countable subset dense for the uniform convergence of all derivatives.
* `exists_subseq_converges`: under the two bounds every sequence of lattices has a subsequence along which the correlations of
  **all** words converge.
* `limit_time`, `limit_field`, `limit_translation`: under them every limit is continuous in time and in the test functions, and
  invariant under **every** rotation of the circle.
* `limit_clustering`: if the energy gap of the lattice Hamiltonians is bounded below, every limit has a unique vacuum.
* `continuumExistence_of_core`: so the continuum theory `ContinuumExistence` follows from `ContinuumCore`: couplings and insertions
  with the two bounds, every limit of which has signals of speed one, a spectrum that is not free, and a unique vacuum.

On the proof path: convergence, continuity and rotation invariance in the target become two estimates on the finite theories.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

/-! ## 1. The two bounds -/

section bounds

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs) (L : ℝ)

/-- The evolution is continuous at time `0`, uniformly in the number of points. -/
def UniformTime : Prop := ∀ (w : List (Letter L)) (η : ℝ), 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
  ∀ (n : ℕ) (t : ℝ≥0), t ≤ δ → ‖latK T L g A n w (Letter.evolve t :: w) - latK T L g A n w w‖ ≤ η

/-- The exponentials of the smeared fields are continuous in the test function, uniformly in the number of points. -/
def UniformField : Prop := ∀ (v : ℕ) (w : List (Letter L)) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ (n : ℕ) (h : Test L), Test.Small r δ h → ‖latK T L g A n w (Letter.weyl v h :: w) - latK T L g A n w w‖ ≤ η

/-- **Insertions bounded uniformly in the number of points give the second bound.** -/
theorem uniformField_of_bounded (hL : 0 < L) (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) : UniformField T g A L := fun v w η hη => by
  obtain ⟨C, hC⟩ := hA v
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨0, η / (L * (C + 1)), by positivity, fun n h hh => ?_⟩
  refine (latK_field_sub_le T g A hL.le n v h (fun x => by simpa using hh 0 le_rfl x) w w).trans ?_
  refine (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_
  have h1 : L * (η / (L * (C + 1))) * C = η * (C / (C + 1)) := by field_simp
  rw [h1]
  exact mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by positivity))

end bounds

/-! ## 2. Test functions -/

section tests

variable {L : ℝ}

/-- The derivatives of a test function are test functions. -/
theorem iterate_D (h : Test L) (j : ℕ) : ((Test.D^[j]) h).1 = iteratedDeriv j h.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, ← ih]
    rfl

theorem D_sub (h f : Test L) : Test.D (h - f) = Test.D h - Test.D f :=
  Subtype.ext (funext fun x => ((Test.hasDerivAt h x).sub (Test.hasDerivAt f x)).deriv)

theorem iterate_D_sub (h f : Test L) (j : ℕ) : (Test.D^[j]) (h - f) = (Test.D^[j]) h - (Test.D^[j]) f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, D_sub, Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem D_shift (a : ℝ) (h : Test L) : Test.D (Test.shift a h) = Test.shift a (Test.D h) :=
  Subtype.ext (funext fun x => (HasDerivAt.comp_sub_const x a (Test.hasDerivAt h (x - a))).deriv)

theorem iterate_D_shift (a : ℝ) (h : Test L) (j : ℕ) : (Test.D^[j]) (Test.shift a h) = Test.shift a ((Test.D^[j]) h) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, D_shift, Function.iterate_succ_apply']

/-- The test function as a real continuous function on the circle. -/
def rcf (h : Test L) : C(AddCircle L, ℝ) := ⟨h.2.2.lift, continuous_coinduced_dom.2 h.2.1.continuous⟩

/-- Moving a test function a little changes finitely many derivatives a little. -/
theorem small_shift (hL : 0 < L) (h : Test L) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b : ℝ, |b - a| < ρ →
    Test.Small r δ (Test.shift b h - Test.shift a h) := by
  have h1 : ∀ j : ℕ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x y : ℝ, |x - y| < ρ → |((Test.D^[j]) h).1 x - ((Test.D^[j]) h).1 y| < δ := fun j => by
    have : Fact (0 < L) := ⟨hL⟩
    have hu := CompactSpace.uniformContinuous_of_continuous (rcf ((Test.D^[j]) h)).continuous
    obtain ⟨ρ, h2, h3⟩ := Metric.uniformContinuous_iff.1 hu δ hδ
    filter_upwards [Ioo_mem_nhdsGT h2] with ρ' h4 x y hxy
    refine h3 (a := (x : AddCircle L)) (b := (y : AddCircle L)) ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (circDist_le_abs x y).trans_lt (hxy.trans h4.2)
  obtain ⟨ρ, h2, h3⟩ := (((Finset.range (r + 1)).eventually_all.2 fun j _ => h1 j).and self_mem_nhdsWithin).exists
  refine ⟨ρ, h3, fun a b hab j hj x => ?_⟩
  rw [← iterate_D, iterate_D_sub, iterate_D_shift, iterate_D_shift]
  exact (h2 j (Finset.mem_range_succ_iff.2 hj) (x - b) (x - a) (by
    rw [show x - b - (x - a) = -(b - a) by ring, abs_neg]; exact hab)).le

/-- **A countable set of test functions is dense** for the uniform convergence of all derivatives. -/
theorem exists_countable_tests (hL : 0 < L) : ∃ S : Set (Test L), S.Countable ∧
    ∀ (h : Test L) (r : ℕ) (δ : ℝ), 0 < δ → ∃ s ∈ S, Test.Small r δ (h - s) := by
  have : Fact (0 < L) := ⟨hL⟩
  let φ : Test L → ℕ → C(AddCircle L, ℝ) := fun h j => rcf ((Test.D^[j]) h)
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (range φ)
  refine ⟨(fun y : range φ => y.2.choose) '' D, hD.image _, fun h r δ hδ => ?_⟩
  let O : Set (range φ) := {y | ∀ j ∈ Finset.range (r + 1), dist (y.1 j) (φ h j) < δ}
  have hO : IsOpen O := by
    have : O = ⋂ j ∈ Finset.range (r + 1), {y : range φ | dist (y.1 j) (φ h j) < δ} := by ext y; simp [O]
    rw [this]
    refine isOpen_biInter_finset fun j _ => isOpen_lt ?_ continuous_const
    exact ((continuous_apply j).comp continuous_subtype_val).dist continuous_const
  obtain ⟨y, hyD, hyO⟩ := hDd.exists_mem_open hO ⟨⟨φ h, h, rfl⟩, fun j _ => by
    show dist (φ h j) (φ h j) < δ
    rwa [dist_self]⟩
  refine ⟨_, ⟨y, hyD, rfl⟩, fun j hj x => ?_⟩
  have hs : φ y.2.choose = y.1 := y.2.choose_spec
  have h1 := hyO j (Finset.mem_range_succ_iff.2 hj)
  rw [← hs, dist_comm] at h1
  have h2 := (ContinuousMap.dist_apply_le_dist (f := φ h j) (g := φ y.2.choose j) (x : AddCircle L)).trans h1.le
  rw [← iterate_D, iterate_D_sub]
  exact h2

end tests

/-! ## 3. Words -/

section words

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs) {L : ℝ}

/-- A contraction moves a vector little when it changes its square norm little. -/
theorem contraction_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x y : E} (h : ‖y‖ ≤ ‖x‖) :
    ‖y - x‖ ^ 2 ≤ 2 * ‖⟪x, y⟫_ℂ - ⟪x, x⟫_ℂ‖ := by
  have h1 := norm_sub_sq (𝕜 := ℂ) y x
  have h2 : RCLike.re ⟪y, x⟫_ℂ = (⟪x, y⟫_ℂ).re := by rw [← inner_conj_symm]; exact Complex.conj_re _
  have h3 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h4 := Complex.abs_re_le_norm (⟪x, y⟫_ℂ - ⟪x, x⟫_ℂ)
  rw [Complex.sub_re, h3] at h4
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h6 := neg_abs_le ((⟪x, y⟫_ℂ).re - ‖x‖ ^ 2)
  rw [h1, h2]
  linarith

theorem le_of_sq_bound {a b η : ℝ} (hη : 0 < η) (h : a ^ 2 ≤ 2 * b) (hb : b ≤ η ^ 2 / 2) : a ≤ η :=
  le_of_sq_le_sq (by linarith) hη.le

variable {T g A}

theorem evolve_close (H : UniformTime T g A L) (w : List (Letter L)) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ≥0, 0 < δ ∧
    ∀ (n : ℕ) (s t : ℝ≥0), t ≤ s → s ≤ t + δ →
      ‖word T L g A n (Letter.evolve s :: w) - word T L g A n (Letter.evolve t :: w)‖ ≤ η := by
  obtain ⟨δ, h1, h2⟩ := H w (η ^ 2 / 2) (by positivity)
  refine ⟨δ, h1, fun n s t hts hst => ?_⟩
  set x := word T L g A n w
  have hε := epsL_nonneg g n
  have e : word T L g A n (Letter.evolve s :: w) - word T L g A n (Letter.evolve t :: w) =
      heat T (n + 1) hε (scaleL L g n) t (heat T (n + 1) hε (scaleL L g n) (s - t) x - x) := by
    rw [map_sub, heat_add, add_tsub_cancel_of_le hts]; rfl
  rw [e]
  refine (norm_heat_le _ _ _ _ _ _).trans ?_
  exact le_of_sq_bound hη (contraction_sub_sq (norm_heat_le _ _ _ _ _ _))
    (h2 n (s - t) (tsub_le_iff_left.2 hst))

theorem weyl_close (H : UniformField T g A L) (v : ℕ) (w : List (Letter L)) {η : ℝ} (hη : 0 < η) : ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ (n : ℕ) (h f : Test L), Test.Small r δ (h - f) →
      ‖word T L g A n (Letter.weyl v h :: w) - word T L g A n (Letter.weyl v f :: w)‖ ≤ η := by
  obtain ⟨r, δ, h1, h2⟩ := H v w (η ^ 2 / 2) (by positivity)
  refine ⟨r, δ, h1, fun n h f hhf => ?_⟩
  set x := word T L g A n w
  have e : word T L g A n (Letter.weyl v h :: w) - word T L g A n (Letter.weyl v f :: w) =
      phaseOp (smear L A n v f) (phaseOp (smear L A n v (h - f)) x - x) := by
    rw [map_sub, phaseOp_add, ← smear_add, add_sub_cancel]; rfl
  rw [e]
  refine (norm_phaseOp_le _ _).trans ?_
  exact le_of_sq_bound hη (contraction_sub_sq (norm_phaseOp_le _ _)) (h2 n _ hhf)

/-- A letter acts as a contraction. -/
theorem cons_close (n : ℕ) (l : Letter L) (w w' : List (Letter L)) :
    ‖word T L g A n (l :: w) - word T L g A n (l :: w')‖ ≤ ‖word T L g A n w - word T L g A n w'‖ := by
  cases l with
  | evolve t =>
    show ‖heat _ _ _ _ t _ - heat _ _ _ _ t _‖ ≤ _
    rw [← map_sub]; exact norm_heat_le _ _ _ _ _ _
  | weyl v h =>
    show ‖phaseOp _ _ - phaseOp _ _‖ ≤ _
    rw [← map_sub]; exact norm_phaseOp_le _ _

theorem latK_close (n : ℕ) (w w' u u' : List (Letter L)) : ‖latK T L g A n w w' - latK T L g A n u u'‖ ≤
    ‖word T L g A n w - word T L g A n u‖ + ‖word T L g A n w' - word T L g A n u'‖ := by
  have e : latK T L g A n w w' - latK T L g A n u u' = ⟪word T L g A n w - word T L g A n u, word T L g A n w'⟫_ℂ +
      ⟪word T L g A n u, word T L g A n w' - word T L g A n u'⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, latK, latK]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_word_le T L g A n w'))
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_word_le T L g A n u))

/-- The letters with times in `R` and test functions in `S`. -/
def letters (R : Set ℝ≥0) (S : Set (Test L)) : Set (Letter L) :=
  Letter.evolve '' R ∪ (fun q : ℕ × Test L => Letter.weyl q.1 q.2) '' (univ ×ˢ S)

/-- **Every word is close, uniformly in the number of points, to a word in a countable set of letters.** -/
theorem word_approx (HT : UniformTime T g A L) (HF : UniformField T g A L) {R : Set ℝ≥0} (hR : Dense R) {S : Set (Test L)}
    (hS : ∀ (h : Test L) (r : ℕ) (δ : ℝ), 0 < δ → ∃ s ∈ S, Test.Small r δ (h - s)) (w : List (Letter L)) :
    ∀ η : ℝ, 0 < η → ∃ u : List (Letter L), (∀ l ∈ u, l ∈ letters R S) ∧
      ∀ n, ‖word T L g A n w - word T L g A n u‖ ≤ η := by
  induction w with
  | nil => exact fun η hη => ⟨[], by simp, fun n => by rw [sub_self, norm_zero]; exact hη.le⟩
  | cons a w ih =>
    intro η hη
    obtain ⟨u, h1, h2⟩ := ih (η / 2) (half_pos hη)
    obtain ⟨b, hb, h3⟩ : ∃ b ∈ letters R S, ∀ n, ‖word T L g A n (a :: w) - word T L g A n (b :: w)‖ ≤ η / 2 := by
      cases a with
      | evolve t =>
        obtain ⟨δ, k1, k2⟩ := evolve_close HT w (half_pos hη)
        obtain ⟨s, hs, k3, k4⟩ := hR.exists_between (lt_add_of_pos_right t k1)
        refine ⟨Letter.evolve s, Or.inl ⟨s, hs, rfl⟩, fun n => ?_⟩
        rw [norm_sub_rev]
        exact k2 n s t k3.le k4.le
      | weyl v h =>
        obtain ⟨r, δ, k1, k2⟩ := weyl_close HF v w (half_pos hη)
        obtain ⟨s, hs, k3⟩ := hS h r δ k1
        exact ⟨Letter.weyl v s, Or.inr ⟨(v, s), ⟨mem_univ _, hs⟩, rfl⟩, fun n => k2 n h s k3⟩
    refine ⟨b :: u, fun l hl => ?_, fun n => ?_⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact hb
      · exact h1 l hl
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (word T L g A n (b :: w)) _).trans ?_
      have := (cons_close (T := T) (g := g) (A := A) n b w u).trans (h2 n)
      linarith [h3 n]

/-- **Convergence of all the correlations along a subsequence.** -/
theorem exists_subseq_converges (hL : 0 < L) (HT : UniformTime T g A L) (HF : UniformField T g A L) (p : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ K, Converges L T g A (p ∘ q) K := by
  obtain ⟨R, hRc, hRd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  obtain ⟨S, hSc, hS⟩ := exists_countable_tests hL
  have hlc : (letters R S).Countable := (hRc.image _).union (((countable_univ).prod hSc).image _)
  have hW : {u : List (Letter L) | ∀ l ∈ u, l ∈ letters R S}.Countable := by
    have := hlc.to_subtype
    rw [← Set.range_list_map_coe]
    exact countable_range _
  obtain ⟨q, K₀, hq, -, hlim⟩ := exists_limit_countable T g A p _ hW
  have key : ∀ w w', ∃ z, Tendsto (fun n => latK T L g A (p (q n)) w w') atTop (𝓝 z) := fun w w' => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
    obtain ⟨u, h1, h2⟩ := word_approx HT HF hRd hS w (η / 8) (by positivity)
    obtain ⟨u', h1', h2'⟩ := word_approx HT HF hRd hS w' (η / 8) (by positivity)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.1 (hlim u h1 u' h1').cauchySeq (η / 4) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    have k : ∀ n, ‖latK T L g A (p (q n)) w w' - latK T L g A (p (q n)) u u'‖ ≤ η / 4 := fun n => by
      have := latK_close (T := T) (g := g) (A := A) (p (q n)) w w' u u'
      linarith [h2 (p (q n)), h2' (p (q n))]
    have k1 := hM n hn
    rw [dist_eq_norm] at k1 ⊢
    have k2 := k M
    rw [norm_sub_rev] at k2
    have e : latK T L g A (p (q n)) w w' - latK T L g A (p (q M)) w w' =
        (latK T L g A (p (q n)) w w' - latK T L g A (p (q n)) u u') +
          ((latK T L g A (p (q n)) u u' - latK T L g A (p (q M)) u u') +
            (latK T L g A (p (q M)) u u' - latK T L g A (p (q M)) w w')) := by ring
    rw [e]
    have k3 := norm_add_le (latK T L g A (p (q n)) w w' - latK T L g A (p (q n)) u u')
      ((latK T L g A (p (q n)) u u' - latK T L g A (p (q M)) u u') +
        (latK T L g A (p (q M)) u u' - latK T L g A (p (q M)) w w'))
    have k4 := norm_add_le (latK T L g A (p (q n)) u u' - latK T L g A (p (q M)) u u')
      (latK T L g A (p (q M)) u u' - latK T L g A (p (q M)) w w')
    linarith [k n]
  choose K hK using key
  exact ⟨q, hq, K, hK⟩

/-! ## 4. Limits -/

variable {ι : Type*} {𝓕 : Filter ι} [𝓕.NeBot] {p : ι → ℕ} {K : List (Letter L) → List (Letter L) → ℂ}

/-- **Limits are continuous in time.** -/
theorem limit_time (HT : UniformTime T g A L) (hK : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) :
    TimeContinuous K := fun w => by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ, h1, h2⟩ := HT w (η / 2) (half_pos hη)
  filter_upwards [Iic_mem_nhds h1] with t ht
  rw [dist_eq_norm]
  exact (le_of_tendsto ((hK _ _).sub (hK _ _)).norm (Eventually.of_forall fun n => h2 (p n) t ht)).trans_lt (half_lt_self hη)

/-- **Limits are continuous in the test functions.** -/
theorem limit_field (HF : UniformField T g A L) (hK : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) :
    FieldContinuous K := fun v w η hη => by
  obtain ⟨r, δ, h1, h2⟩ := HF v w η hη
  exact ⟨r, δ, h1, fun h hh => le_of_tendsto ((hK _ _).sub (hK _ _)).norm (Eventually.of_forall fun n => h2 (p n) h hh)⟩

/-- A word moved a little along the circle changes little, uniformly in the number of points. -/
theorem shift_close (hL : 0 < L) (HF : UniformField T g A L) (a : ℝ) (w : List (Letter L)) : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (n : ℕ) (b : ℝ), |b - a| < ρ → ‖word T L g A n (w.map (Letter.shift b)) - word T L g A n (w.map (Letter.shift a))‖ ≤ η := by
  induction w with
  | nil => exact fun η hη => ⟨1, one_pos, fun n b _ => by rw [List.map_nil, List.map_nil, sub_self, norm_zero]; exact hη.le⟩
  | cons l w ih =>
    intro η hη
    cases l with
    | evolve t =>
      obtain ⟨ρ, h1, h2⟩ := ih η hη
      exact ⟨ρ, h1, fun n b hb => (cons_close n (Letter.evolve t) _ _).trans (h2 n b hb)⟩
    | weyl v h =>
      obtain ⟨ρ, h1, h2⟩ := ih (η / 2) (half_pos hη)
      obtain ⟨r, δ, k1, k2⟩ := weyl_close HF v (w.map (Letter.shift a)) (half_pos hη)
      obtain ⟨ρ', k3, k4⟩ := small_shift hL h r k1
      refine ⟨min ρ ρ', lt_min h1 k3, fun n b hb => ?_⟩
      have m1 := (cons_close (T := T) (g := g) (A := A) n (Letter.weyl v (Test.shift b h)) _ _).trans
        (h2 n b (hb.trans_le (min_le_left _ _)))
      have m2 := k2 n _ _ (k4 a b (hb.trans_le (min_le_right _ _)))
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (word T L g A n (Letter.weyl v (Test.shift b h) :: w.map (Letter.shift a))) _).trans ?_
      exact (add_le_add m1 m2).trans (by linarith)

/-- **Limits are invariant under every rotation of the circle.** -/
theorem limit_translation (hL : 0 < L) (HF : UniformField T g A L) (hp : Tendsto p 𝓕 atTop)
    (hK : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) : TranslationInvariant K := fun a w w' => by
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨ρ, h1, h2⟩ := shift_close hL HF a w (η / 2) (half_pos hη)
  obtain ⟨ρ', h1', h2'⟩ := shift_close hL HF a w' (η / 2) (half_pos hη)
  rw [dist_eq_norm]
  refine le_of_tendsto ((hK _ _).sub (hK _ _)).norm ?_
  have h3 : Tendsto (fun n : ℕ => L / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hp.eventually (h3.eventually (gt_mem_nhds (lt_min h1 h1')))] with n hn
  set s : ℝ := L / ((p n : ℝ) + 1) with hs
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
  rw [← latK_translation_int T g A (p n) k w w', norm_sub_rev]
  have := latK_close (T := T) (g := g) (A := A) (p n) (w.map (Letter.shift (k * s))) (w'.map (Letter.shift (k * s)))
    (w.map (Letter.shift a)) (w'.map (Letter.shift a))
  linarith [h2 (p n) _ (hk.trans_le (min_le_left _ _)), h2' (p n) _ (hk.trans_le (min_le_right _ _))]

/-- **Limits have a unique vacuum when the energy gap does not close**: if the gap of the lattice Hamiltonian, `g²/2a` times
`λ_1 − λ_0`, is at least `γ > 0` at every number of points, correlations in the limit factorise at the rate `γ`. -/
theorem limit_clustering {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ n, γ ≤ scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n)))
    (hK : ∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) :
    (∀ (t : ℝ≥0) (w w' : List (Letter L)), ‖K w (Letter.evolve t :: w') - K w [] * K [] w'‖ ≤ Real.exp (-(t * γ))) ∧
      Clustering K := by
  have h1 : ∀ (t : ℝ≥0) (w w' : List (Letter L)), ‖K w (Letter.evolve t :: w') - K w [] * K [] w'‖ ≤ Real.exp (-(t * γ)) :=
    fun t w w' => by
      refine le_of_tendsto ((hK _ _).sub ((hK _ _).mul (hK _ _))).norm (Eventually.of_forall fun n => ?_)
      refine (latK_clustering T g A (p n) t w w').trans (Real.exp_le_exp.2 (neg_le_neg ?_))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgap (p n)) t.2
  refine ⟨h1, fun w w' => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => h1 t w w')
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hγ))

end words

/-! ## 5. What is left of the target -/

section core

variable {κ : Type*} (T : WaveSystem κ)

/-- Couplings and insertions with the two uniform bounds, such that in every limit signals travel with speed one, the spectrum is
not free and the vacuum is unique. -/
def ContinuumCore : Prop := ∀ L : ℝ, 0 < L → ∃ (g : ℕ → ℝ) (A : ℕ → ℕ → Obs), (∀ n, 0 < g n) ∧ UniformTime T g A L ∧
  UniformField T g A L ∧ ∀ (p : ℕ → ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p → Converges L T g A p K →
    SpeedOne K ∧ Interacting K ∧ Clustering K

/-- **The continuum theory follows from it**: convergence of all the correlations along a subsequence, the clauses of
`KernelAxioms`, continuity in time and in the test functions, and rotation invariance are proved from the two bounds. -/
theorem continuumExistence_of_core (H : ContinuumCore T) : ContinuumExistence T := fun L hL => by
  obtain ⟨g, A, h0, HT, HF, h1⟩ := H L hL
  refine ⟨g, A, h0, fun p hp => ?_⟩
  obtain ⟨q, hq, K, hK⟩ := exists_subseq_converges hL HT HF p
  obtain ⟨h2, h3, h4⟩ := h1 (p ∘ q) K (hp.comp hq) hK
  exact ⟨q, hq, K, hK, KernelAxioms.of_tendsto (fun n => latK_axioms T L g A ((p ∘ q) n)) hK, limit_time HT hK, limit_field HF hK,
    limit_translation hL HF (hp.comp hq).tendsto_atTop hK, h2, h3, h4⟩

end core

end RH.GravityLaw.ManyPoints
