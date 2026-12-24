import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Lattice
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundState
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Shift

/-!
# The lattice correlations: independence of choices, translation, and decay in time

* `heat_eigen`, `heat_unique`: the Euclidean evolution acts on every eigenvector of the Hamiltonian by its exponential, so it
  does not depend on the eigenbasis used to define it.
* `latK_vacuum`: the correlations are the same for every normalised state of lowest energy.
* `latK_translation`: they are invariant under the translation of the circle by the lattice spacing.
* `latK_clustering`: `|K(w, e_t w') − K(w, 1) K(1, w')| ≤ e^{−t c (λ_1 − λ_0)}`: at every number of
  points correlations factorise at large times, at the rate of the energy gap. `latK_clusters`: the limit statement.
* `latK_time_continuous`: the evolution is continuous at time `0`. `latK_field_sub_le`: the smeared fields are continuous in the
  test function.

On the proof path: what the lattice theory with a unique vacuum satisfies exactly, before the limit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal BoundedContinuousFunction

section heat

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

theorem isGround_vac : IsGround T N ε (vac T N hε) := (isGround_iff_ham T N hε _).2 (eigB_eigen T N hε 0)

/-- Eigenvectors of the Hamiltonian for different eigenvalues are orthogonal. -/
theorem eig_orth {x : HN N} {μ : ℝ} (hx : ∃ h : x ∈ (ham T N hε).domain, ham T N hε ⟨x, h⟩ = (μ : ℂ) • x) (n : ℕ)
    (hn : lamN T N n ε ≠ μ) : ⟪eigB T N hε n, x⟫_ℂ = 0 := by
  obtain ⟨h, e⟩ := hx
  obtain ⟨h', e'⟩ := eigB_eigen T N hε n
  have h1 := op_formalAdjoint (formE T N) (one_le_formM N hε) ⟨eigB T N hε n, h'⟩ ⟨x, h⟩
  have h2 : ⟪(lamN T N n ε : ℂ) • eigB T N hε n, x⟫_ℂ = ⟪eigB T N hε n, (μ : ℂ) • x⟫_ℂ := by
    rw [← e, ← e']; exact h1
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
  have h3 : ((lamN T N n ε - μ : ℝ) : ℂ) * ⟪eigB T N hε n, x⟫_ℂ = 0 := by push_cast; linear_combination h2
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast sub_ne_zero.2 hn)

/-- **The Euclidean evolution acts on every eigenvector of the Hamiltonian by its exponential.** -/
theorem heat_eigen (c t : ℝ≥0) {x : HN N} {μ : ℝ}
    (hx : ∃ h : x ∈ (ham T N hε).domain, ham T N hε ⟨x, h⟩ = (μ : ℂ) • x) :
    heat T N hε c t x = ((Real.exp (-(t * c * (μ - lamN T N 0 ε))) : ℝ) : ℂ) • x := by
  refine Evolution.ext_coef (eigB T N hε) fun n => ?_
  rw [heat, Evolution.repr_diag, Evolution.repr_smul', decay]
  by_cases h : lamN T N n ε = μ
  · rw [h]
  · rw [HilbertBasis.repr_apply_apply, eig_orth T N hε hx n h, mul_zero, mul_zero]

/-- **It is the only bounded operator that does**: the Euclidean evolution does not depend on the eigenbasis. -/
theorem heat_unique (c t : ℝ≥0) (S : HN N →L[ℂ] HN N) (hS : ∀ (x : HN N) (μ : ℝ),
    (∃ h : x ∈ (ham T N hε).domain, ham T N hε ⟨x, h⟩ = (μ : ℂ) • x) →
      S x = ((Real.exp (-(t * c * (μ - lamN T N 0 ε))) : ℝ) : ℂ) • x) : S = heat T N hε c t := by
  have hd : Dense (Submodule.span ℂ (range (eigB T N hε)) : Set (HN N)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact (eigB T N hε).dense_span
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨n, rfl⟩
  rw [hS _ _ (eigB_eigen T N hε n), heat_eigen T N hε c t (eigB_eigen T N hε n)]

/-- **Every normalised state of lowest energy is the vacuum up to a phase.** -/
theorem vac_unique {x : HN N} (hx : IsGround T N ε x) (h1 : ‖x‖ = 1) : ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • vac T N hε := by
  obtain ⟨w, -, hw1, -, -, hu⟩ := ground_unique (N := N) T hε
  obtain ⟨a, ha⟩ := hu x hx
  obtain ⟨b, hb⟩ := hu _ (isGround_vac T N hε)
  have na : ‖a‖ = 1 := by rw [ha, norm_smul, hw1, mul_one] at h1; exact h1
  have nb : ‖b‖ = 1 := by have := norm_vac T N hε; rw [hb, norm_smul, hw1, mul_one] at this; exact this
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at nb; exact zero_ne_one nb
  refine ⟨a * b⁻¹, by rw [norm_mul, norm_inv, na, nb]; norm_num, ?_⟩
  rw [hb, smul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  exact ha

/-- The evolution brings every state to its vacuum component, at the rate of the energy gap. -/
theorem heat_gap (c t : ℝ≥0) (F : HN N) : ‖heat T N hε c t F - ⟪vac T N hε, F⟫_ℂ • vac T N hε‖ ≤
    Real.exp (-(t * c * (lamN T N 1 ε - lamN T N 0 ε))) * ‖F‖ := by
  classical
  let m : ℕ → ℂ := fun n => decay T N (ε := ε) c t n - if n = 0 then 1 else 0
  have hm : ∀ n, ‖m n‖ ≤ Real.exp (-(t * c * (lamN T N 1 ε - lamN T N 0 ε))) := fun n => by
    by_cases h : n = 0
    · subst h
      simp only [m, decay, if_true, sub_self, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, norm_zero]
      exact (Real.exp_pos _).le
    · simp only [m, if_neg h, sub_zero]
      rw [decay, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
      have := lamN_mono T N hε (Nat.one_le_iff_ne_zero.2 h)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right this _) (by positivity)
  have e : heat T N hε c t F - ⟪vac T N hε, F⟫_ℂ • vac T N hε = Evolution.diag (eigB T N hε) m _ hm F := by
    refine Evolution.ext_coef (eigB T N hε) fun n => ?_
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, heat, Evolution.repr_diag, Evolution.repr_smul', Evolution.repr_diag, vac,
      Evolution.repr_basis, HilbertBasis.repr_apply_apply]
    by_cases h : n = 0
    · subst h; simp only [m, if_true]; ring
    · simp only [m, if_neg h]; ring
  rw [e]
  exact Evolution.norm_diag_le _ hm F

/-- The evolution is strongly continuous at time `0`. -/
theorem heat_tendsto_zero (c : ℝ≥0) (F G : HN N) :
    Tendsto (fun t : ℝ≥0 => ⟪G, heat T N hε c t F⟫_ℂ) (𝓝 0) (𝓝 ⟪G, F⟫_ℂ) := by
  have k : ∀ A B : HN N, ⟪A, B⟫_ℂ = ∑' n, conj ((eigB T N hε).repr A n) * (eigB T N hε).repr B n := fun A B => by
    rw [← (eigB T N hε).repr.inner_map_map, lp.inner_eq_tsum]
    exact tsum_congr fun n => by rw [RCLike.inner_apply, mul_comm]
  rw [k G F]
  simp only [k G, heat, Evolution.repr_diag]
  have hs : Summable fun n => ‖(eigB T N hε).repr G n‖ * ‖(eigB T N hε).repr F n‖ := by
    have h1 := Evolution.memL2_iff.1 (lp.memℓp ((eigB T N hε).repr G))
    have h2 := Evolution.memL2_iff.1 (lp.memℓp ((eigB T N hε).repr F))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
    nlinarith [sq_nonneg (‖(eigB T N hε).repr G n‖ - ‖(eigB T N hε).repr F n‖), sq_nonneg ‖(eigB T N hε).repr G n‖,
      sq_nonneg ‖(eigB T N hε).repr F n‖]
  refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_) (Eventually.of_forall fun t n => ?_)
  · have h1 : Continuous fun t : ℝ≥0 => decay T N (ε := ε) c t n := by unfold decay; fun_prop
    have h2 : decay T N (ε := ε) c 0 n = 1 := by simp [decay]
    have h3 := h1.tendsto 0
    rw [h2] at h3
    simpa using (h3.mul_const ((eigB T N hε).repr F n)).const_mul (conj ((eigB T N hε).repr G n))
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_decay_le T N hε c t n)

/-! ## 1. The translation -/

/-- **The translation of the circle commutes with the Euclidean evolution.** -/
theorem heat_shift (c t : ℝ≥0) (F : HN N) :
    heat T N hε c t (RN (finRotate N) F) = RN (finRotate N) (heat T N hε c t F) := by
  have hd : Dense (Submodule.span ℂ (range (eigB T N hε)) : Set (HN N)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact (eigB T N hε).dense_span
  have h := ContinuousLinearMap.ext_on (f := heat T N hε c t ∘L (RN (finRotate N)).toContinuousLinearMap)
    (g := (RN (finRotate N)).toContinuousLinearMap ∘L heat T N hε c t) hd (by
      rintro _ ⟨n, rfl⟩
      show heat T N hε c t (RN (finRotate N) (eigB T N hε n)) = RN (finRotate N) (heat T N hε c t (eigB T N hε n))
      obtain ⟨h1, e1⟩ := eigB_eigen T N hε n
      obtain ⟨h2, e2⟩ := ham_translation T hε ⟨_, h1⟩
      rw [heat_eigen T N hε c t ⟨h1, e1⟩, heat_eigen T N hε c t (μ := lamN T N n ε) ⟨h2, by
        rw [e2, e1, map_smul]⟩, map_smul])
  exact congrArg (fun S : HN N →L[ℂ] HN N => S F) h

theorem phaseOp_shift {s t : C(Fin N → ℍ, ℝ)} (h : ∀ z, t z = s (z ∘ finRotate N)) (F : HN N) :
    phaseOp t (RN (finRotate N) F) = RN (finRotate N) (phaseOp s F) := by
  refine Lp.ext ?_
  have h2 := (mp_perm (finRotate N)).quasiMeasurePreserving.ae (phaseOp_ae s F)
  filter_upwards [phaseOp_ae t (RN (finRotate N) F), RN_ae (finRotate N) F, RN_ae (finRotate N) (phaseOp s F), h2]
    with z a b c d
  rw [a, b, c, d, h]

theorem RN_vac : ∃ c : ℂ, ‖c‖ = 1 ∧ RN (finRotate N) (vac T N hε) = c • vac T N hε := by
  refine vac_unique T N hε ((isGround_iff_ham T N hε _).2 ?_) (by rw [LinearIsometry.norm_map, norm_vac])
  obtain ⟨h1, e1⟩ := eigB_eigen T N hε 0
  obtain ⟨h2, e2⟩ := ham_translation T hε ⟨_, h1⟩
  exact ⟨h2, e2.trans (by rw [e1, map_smul]; rfl)⟩

end heat

/-! ## 2. The correlations -/

/-- A letter moved along the circle by `a`. -/
def Letter.shift {L : ℝ} (a : ℝ) : Letter L → Letter L
  | Letter.evolve t => Letter.evolve t
  | Letter.weyl v h => Letter.weyl v (Test.shift a h)

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- A word applied to any state of the lattice theory. -/
def wordOn (n : ℕ) (x : HN (n + 1)) : List (Letter L) → HN (n + 1)
  | [] => x
  | Letter.evolve t :: w => heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (wordOn n x w)
  | Letter.weyl v h :: w => phaseOp (smear L A n v h) (wordOn n x w)

theorem wordOn_vac (n : ℕ) (w : List (Letter L)) :
    wordOn T L g A n (vac T (n + 1) (epsL_nonneg g n)) w = word T L g A n w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp only [wordOn, word, ih]

theorem wordOn_smul (n : ℕ) (c : ℂ) (x : HN (n + 1)) (w : List (Letter L)) :
    wordOn T L g A n (c • x) w = c • wordOn T L g A n x w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp only [wordOn, ih, map_smul]

/-- **The correlations do not depend on the choice of the vacuum**: they are those of every normalised state of lowest
energy. -/
theorem latK_vacuum (n : ℕ) {x : HN (n + 1)} (hx : IsGround T (n + 1) (epsL g n) x) (h1 : ‖x‖ = 1)
    (w w' : List (Letter L)) : ⟪wordOn T L g A n x w, wordOn T L g A n x w'⟫_ℂ = latK T L g A n w w' := by
  obtain ⟨c, hc, rfl⟩ := vac_unique T (n + 1) (epsL_nonneg g n) hx h1
  rw [wordOn_smul, wordOn_smul, wordOn_vac, wordOn_vac, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.conj_mul', hc]
  simp [latK]

variable {L}

/-- Moving the test function by the lattice spacing is moving the points by one step. -/
theorem smear_shift (n v : ℕ) (h : Test L) (z : Fin (n + 1) → ℍ) :
    smear L A n v (Test.shift (L / (n + 1)) h) z = smear L A n v h (z ∘ finRotate (n + 1)) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [smear_apply, smear_apply]
  refine (Equiv.sum_comp (finRotate (n + 1)) _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have e : (Test.shift (L / (n + 1)) h).1 ((finRotate (n + 1) i : ℕ) * (L / (n + 1))) = h.1 (i * (L / (n + 1))) := by
    show h.1 _ = _
    rw [coe_finRotate]
    by_cases hl : i = Fin.last n
    · rw [if_pos hl, hl, Fin.val_last]
      have := h.2.2 (((0 : ℕ) : ℝ) * (L / (n + 1)) - L / (n + 1))
      rw [← this]
      push_cast
      field_simp
      ring_nf
    · rw [if_neg hl]
      push_cast
      ring_nf
  rw [e]
  rfl

/-- **The correlations are invariant under the translation of the circle by the lattice spacing.** -/
theorem latK_translation (n : ℕ) (w w' : List (Letter L)) :
    latK T L g A n (w.map (Letter.shift (L / (n + 1)))) (w'.map (Letter.shift (L / (n + 1)))) = latK T L g A n w w' := by
  obtain ⟨c, hc, hv⟩ := RN_vac T (n + 1) (epsL_nonneg g n)
  have key : ∀ w : List (Letter L), c • word T L g A n (w.map (Letter.shift (L / (n + 1)))) =
      RN (finRotate (n + 1)) (word T L g A n w) := by
    intro w
    induction w with
    | nil => exact hv.symm
    | cons a w ih =>
      cases a with
      | evolve t =>
        simp only [List.map_cons, Letter.shift, word]
        rw [← heat_shift, ← ih, map_smul]
      | weyl v h =>
        simp only [List.map_cons, Letter.shift, word]
        rw [← phaseOp_shift (N := n + 1) (smear_shift A n v h), ← ih, map_smul]
  have h : ⟪c • word T L g A n (w.map (Letter.shift (L / (n + 1)))), c • word T L g A n (w'.map (Letter.shift (L / (n + 1))))⟫_ℂ =
      latK T L g A n w w' := by rw [key, key, LinearIsometry.inner_map_map]; rfl
  rw [← h, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hc]
  simp [latK]

/-- **Correlations factorise at large times at the rate of the energy gap**, at every number of points. -/
theorem latK_clustering (n : ℕ) (t : ℝ≥0) (w w' : List (Letter L)) :
    ‖latK T L g A n w (Letter.evolve t :: w') - latK T L g A n w [] * latK T L g A n [] w'‖ ≤
      Real.exp (-(t * scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n)))) := by
  have h1 : latK T L g A n w (Letter.evolve t :: w') - latK T L g A n w [] * latK T L g A n [] w' =
      ⟪word T L g A n w, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word T L g A n w') -
        ⟪vac T (n + 1) (epsL_nonneg g n), word T L g A n w'⟫_ℂ • vac T (n + 1) (epsL_nonneg g n)⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, mul_comm]; rfl
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 := heat_gap T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word T L g A n w')
  have h3 := norm_word_le T L g A n w
  have h4 := norm_word_le T L g A n w'
  have h5 := Real.exp_pos (-(t * scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n))))
  calc _ ≤ 1 * (Real.exp (-(t * scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n)))) * 1) :=
        mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h4 h5.le)) (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- **The lattice theory has a unique vacuum**: its correlations factorise at large times. -/
theorem latK_clusters (hL : 0 < L) (n : ℕ) (hg : 0 < g n) (w w' : List (Letter L)) :
    Tendsto (fun t : ℝ≥0 => latK T L g A n w (Letter.evolve t :: w')) atTop
      (𝓝 (latK T L g A n w [] * latK T L g A n [] w')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => latK_clustering T g A n t w w') ?_
  have hs : (0 : ℝ) < scaleL L g n := by
    rw [scaleL, Real.coe_toNNReal _ (by positivity)]; positivity
  have hgap := sub_pos.2 (lamN_gap (N := n + 1) T (epsL_nonneg g n))
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ) * (scaleL L g n * (lamN T (n + 1) 1 (epsL g n) - lamN T (n + 1) 0 (epsL g n))))
      atTop atTop := (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (mul_pos hs hgap)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun t => ?_
  rw [Function.comp_apply, mul_assoc (t : ℝ)]

/-- The Euclidean evolution of the lattice theory is continuous at time `0`. -/
theorem latK_time_continuous (n : ℕ) (w w' : List (Letter L)) :
    Tendsto (fun t : ℝ≥0 => latK T L g A n w (Letter.evolve t :: w')) (𝓝 0) (𝓝 (latK T L g A n w w')) :=
  heat_tendsto_zero T (n + 1) (epsL_nonneg g n) (scaleL L g n) (word T L g A n w') (word T L g A n w)

/-- **The exponential of a field smeared with a small test function is close to the identity**, with a bound in which the
number of points enters only through the size of the insertion. -/
theorem latK_field_sub_le (hL : 0 ≤ L) (n v : ℕ) (h : Test L) {δ : ℝ} (hδ : ∀ x, |h.1 x| ≤ δ) (w w' : List (Letter L)) :
    ‖latK T L g A n w (Letter.weyl v h :: w') - latK T L g A n w w'‖ ≤ L * δ * ‖(A n v).1‖ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have h1 : latK T L g A n w (Letter.weyl v h :: w') - latK T L g A n w w' =
      ⟪word T L g A n w, phaseOp (smear L A n v h) (word T L g A n w') - word T L g A n w'⟫_ℂ := by
    rw [inner_sub_right]; rfl
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 := norm_phaseOp_sub_le (smear L A n v h) (abs_smear_le hL A n v h hδ) (word T L g A n w')
  have h3 := norm_word_le T L g A n w
  have h4 := norm_word_le T L g A n w'
  have h5 : 0 ≤ L * δ * ‖(A n v).1‖ := by positivity
  calc _ ≤ 1 * (L * δ * ‖(A n v).1‖ * 1) :=
        mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h4 h5)) (norm_nonneg _) zero_le_one
    _ = _ := by ring

end lattice

end RH.GravityLaw.ManyPoints
