import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled
import Vendor.Whole.Dec24.GravityLaw.Evolution.Diagonal

/-!
# The lattice theory of a circle of `n + 1` points and its correlations

A circle of length `L` carries `n + 1` points at spacing `a = L/(n+1)`. With the quantum coupling `g` the Hamiltonian of
the wave map `½ ∫ (g² |π|² + g⁻² |∂_θ z|²) dθ` on the lattice is
`(g²/2a) (∑_i −y_i²Δ_i + g⁻⁴ ∑_i d(z_i, z_{i+1})²) = (g²/2a) ham T (n+1) (g⁻⁴)`.

* `Obs`: the observables at one point, bounded continuous real functions on the half plane invariant under the reflection
  group `W` of the table. `Test L`: the smooth real functions on the circle.
* An insertion `A n v` is the observable that stands for the field number `v` on the lattice with `n + 1` points; it depends on
  `n`, so it may be subtracted and rescaled with the number of points. `smear L A n v h = ∑_i a h(x_i) (A n v)(z_i)`: the field
  number `v` smeared along the circle with the test function `h`. `phaseOp`: multiplication by `e^{i s(z)}`, so
  `phaseOp (smear L A n v h)` is `e^{iΦ_v(h)}`, unitary whatever the size of the insertion.
* `heat`: the Euclidean evolution `e^{−t(H − E₀)}`, `E₀` the lowest eigenvalue; `vac`: a normalised lowest eigenvector.
* `Letter`, `word`: a word in evolutions and exponentials of smeared fields, applied to the vacuum.
* `latK`: the correlations `⟪word w, word w'⟫` of the lattice theory; for `w` read backwards this is the reflected word, so
  the kernel is the reflection-positive form of the Euclidean correlations.
* `latK_axioms`: the properties of `latK` that hold at every number of points, for every choice of insertions, listed in
  `KernelAxioms`; one of them is the bound `‖latK w w'‖ ≤ 1`.

On the proof path: the finite theories whose limit is the quantum wave map from the circle into the table.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal BoundedContinuousFunction

/-! ## 1. Observables, test functions and fields -/

/-- **The observables at one point of space**: bounded continuous real functions of the point of the half plane, invariant
under the reflection group of the table. -/
def Obs : Type := {f : ℍ →ᵇ ℝ // ∀ (g : W) (z : ℍ), f (g • z) = f z}

/-- **The test functions on the circle of length `L`**: smooth real functions of period `L`. -/
def Test (L : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {h | ContDiff ℝ (⊤ : ℕ∞) h ∧ Function.Periodic h L}
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  add_mem' := fun h k => ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' := fun c _ h => ⟨contDiff_const.mul h.1, fun x => congrArg (c * ·) (h.2 x)⟩

/-- The test function moved along the circle by `a`: `x ↦ h(x − a)`. -/
def Test.shift {L : ℝ} (a : ℝ) (h : Test L) : Test L :=
  ⟨fun x => h.1 (x - a), h.2.1.comp (contDiff_id.sub contDiff_const), fun x => by
    show h.1 (x + L - a) = h.1 (x - a)
    rw [show x + L - a = x - a + L by ring, h.2.2]⟩

theorem norm_phase (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem memLp_phase {N : ℕ} (s : C(Fin N → ℍ, ℝ)) (F : HN N) :
    MemLp (fun z => Complex.exp ((s z : ℂ) * Complex.I) * F z) 2 (muN N) := by
  refine MemLp.of_le (Lp.memLp F) ?_ (ae_of_all _ fun z => ?_)
  · have hc : Continuous fun z => Complex.exp ((s z : ℂ) * Complex.I) := by fun_prop
    exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)
  · rw [norm_mul, norm_phase, one_mul]

/-- **Multiplication by `e^{i s(z)}`** for a real continuous function `s` of the configuration. -/
def phaseOp {N : ℕ} (s : C(Fin N → ℍ, ℝ)) : HN N →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_phase s F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with z h
        rw [h]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with z h
        rw [h]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring } 1 fun F => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_phase s F).coeFn_toLp] with z h
    show ‖((memLp_phase s F).toLp _ : HN N) z‖ ≤ _
    rw [h, norm_mul, norm_phase]

theorem phaseOp_ae {N : ℕ} (s : C(Fin N → ℍ, ℝ)) (F : HN N) :
    (phaseOp s F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => Complex.exp ((s z : ℂ) * Complex.I) * F z :=
  (memLp_phase s F).coeFn_toLp

theorem norm_phaseOp_le {N : ℕ} (s : C(Fin N → ℍ, ℝ)) (F : HN N) : ‖phaseOp s F‖ ≤ ‖F‖ := by
  have := (phaseOp s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) F
  rwa [one_mul] at this

theorem phaseOp_adjoint {N : ℕ} (s : C(Fin N → ℍ, ℝ)) (F G : HN N) :
    ⟪phaseOp s F, G⟫_ℂ = ⟪F, phaseOp (-s) G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [phaseOp_ae s F, phaseOp_ae (-s) G] with z a b
  rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ContinuousMap.neg_apply]
  push_cast
  rw [neg_mul, mul_neg]
  ring

theorem phaseOp_add {N : ℕ} (s t : C(Fin N → ℍ, ℝ)) (F : HN N) : phaseOp s (phaseOp t F) = phaseOp (s + t) F := by
  refine Lp.ext ?_
  filter_upwards [phaseOp_ae s (phaseOp t F), phaseOp_ae t F, phaseOp_ae (s + t) F] with z a b c
  rw [a, b, c, ← mul_assoc, ← Complex.exp_add, ContinuousMap.add_apply]
  push_cast
  rw [add_mul]

theorem phaseOp_comm {N : ℕ} (s t : C(Fin N → ℍ, ℝ)) (F : HN N) : phaseOp s (phaseOp t F) = phaseOp t (phaseOp s F) := by
  rw [phaseOp_add, phaseOp_add, add_comm]

theorem phaseOp_zero {N : ℕ} (F : HN N) : phaseOp 0 F = F := by
  refine Lp.ext ?_
  filter_upwards [phaseOp_ae 0 F] with z a
  rw [a]
  simp

/-- The exponential of a small field is close to the identity. -/
theorem norm_phaseOp_sub_le {N : ℕ} (s : C(Fin N → ℍ, ℝ)) {C : ℝ} (hC : ∀ z, |s z| ≤ C) (F : HN N) :
    ‖phaseOp s F - F‖ ≤ C * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (phaseOp s F) F, phaseOp_ae s F] with z a b
  rw [a, Pi.sub_apply, b, ← sub_one_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (hC z)

/-- **The field number `v` smeared along the circle** with the test function `h`: `∑_i a h(x_i) (A n v)(z_i)`, `a = L/(n+1)`,
`x_i = i a`. -/
def smear (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) (h : Test L) : C(Fin (n + 1) → ℍ, ℝ) where
  toFun z := ∑ i : Fin (n + 1), L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (z i)
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((A n v).1.continuous.comp (continuous_apply i))

theorem smear_apply (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) (h : Test L) (z : Fin (n + 1) → ℍ) :
    smear L A n v h z = ∑ i : Fin (n + 1), L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (z i) := rfl

theorem smear_add (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) (h k : Test L) :
    smear L A n v (h + k) = smear L A n v h + smear L A n v k := by
  ext z
  rw [ContinuousMap.add_apply, smear_apply, smear_apply, smear_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (h + k).1 (i * (L / (n + 1))) = h.1 (i * (L / (n + 1))) + k.1 (i * (L / (n + 1))) from rfl]
  ring

theorem smear_zero (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) : smear L A n v 0 = 0 := by
  have h := smear_add L A n v 0 0
  rwa [add_zero, left_eq_add] at h

theorem smear_neg (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) (h : Test L) : smear L A n v (-h) = -smear L A n v h := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← smear_add, neg_add_cancel, smear_zero]

/-- The smeared field is bounded by the length of the circle and the bounds of the test function and of the insertion. -/
theorem abs_smear_le {L : ℝ} (hL : 0 ≤ L) (A : ℕ → ℕ → Obs) (n v : ℕ) (h : Test L) {δ : ℝ} (hδ : ∀ x, |h.1 x| ≤ δ)
    (z : Fin (n + 1) → ℍ) : |smear L A n v h z| ≤ L * δ * ‖(A n v).1‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  rw [smear_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), |L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (z i)| ≤
      L / (n + 1) * δ * ‖(A n v).1‖ := fun i _ => by
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ L / ((n : ℝ) + 1) by positivity)]
    have h2 := (A n v).1.norm_coe_le_norm (z i)
    rw [Real.norm_eq_abs] at h2
    have h3 := hδ (i * (L / (n + 1)))
    gcongr
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-! ## 2. The evolution -/

section heat

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

/-- A Hilbert basis of eigenvectors of the Hamiltonian, eigenvalues `lamN T N n ε`. -/
def eigB : HilbertBasis ℕ ℂ (HN N) := (exists_ham_eigenbasis T N hε).choose

theorem eigB_eigen (n : ℕ) : ∃ h : eigB T N hε n ∈ (ham T N hε).domain,
    ham T N hε ⟨eigB T N hε n, h⟩ = (lamN T N n ε : ℂ) • eigB T N hε n :=
  (exists_ham_eigenbasis T N hε).choose_spec.1 n

include hε in
theorem lamN_mono : Monotone fun n => lamN T N n ε := (exists_ham_eigenbasis T N hε).choose_spec.2.1

/-- The decay factor `e^{−t c (λ_n − λ_0)}`. -/
def decay (c t : ℝ≥0) (n : ℕ) : ℂ := ((Real.exp (-(t * c * (lamN T N n ε - lamN T N 0 ε))) : ℝ) : ℂ)

include hε in
theorem norm_decay_le (c t : ℝ≥0) (n : ℕ) : ‖decay T N (ε := ε) c t n‖ ≤ 1 := by
  rw [decay, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  have := lamN_mono T N hε (Nat.zero_le n)
  exact mul_nonneg (by positivity) (sub_nonneg.2 this)

/-- **The Euclidean evolution** `e^{−t c (ham − λ_0)}`. -/
def heat (c t : ℝ≥0) : HN N →L[ℂ] HN N := Evolution.diag (eigB T N hε) (decay T N (ε := ε) c t) 1 (norm_decay_le T N hε c t)

/-- **The vacuum**: a normalised eigenvector of the lowest eigenvalue. -/
def vac : HN N := eigB T N hε 0

theorem norm_vac : ‖vac T N hε‖ = 1 := (eigB T N hε).orthonormal.1 0

theorem norm_heat_le (c t : ℝ≥0) (F : HN N) : ‖heat T N hε c t F‖ ≤ ‖F‖ := by
  have := Evolution.norm_diag_le (eigB T N hε) (norm_decay_le T N hε c t) F
  rwa [one_mul] at this

theorem heat_symm (c t : ℝ≥0) (F G : HN N) : ⟪heat T N hε c t F, G⟫_ℂ = ⟪F, heat T N hε c t G⟫_ℂ := by
  rw [← (eigB T N hε).repr.inner_map_map, ← (eigB T N hε).repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [heat, Evolution.repr_diag, Evolution.repr_diag, RCLike.inner_apply, RCLike.inner_apply, map_mul, decay,
    Complex.conj_ofReal]
  ring

theorem heat_add (c s t : ℝ≥0) (F : HN N) : heat T N hε c s (heat T N hε c t F) = heat T N hε c (s + t) F := by
  refine Evolution.ext_coef (eigB T N hε) fun n => ?_
  rw [heat, heat, heat, Evolution.repr_diag, Evolution.repr_diag, Evolution.repr_diag, ← mul_assoc]
  congr 1
  rw [decay, decay, decay, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem heat_zero (c : ℝ≥0) (F : HN N) : heat T N hε c 0 F = F := by
  refine Evolution.ext_coef (eigB T N hε) fun n => ?_
  rw [heat, Evolution.repr_diag, decay]
  simp

theorem heat_vac (c t : ℝ≥0) : heat T N hε c t (vac T N hε) = vac T N hε := by
  refine Evolution.ext_coef (eigB T N hε) fun n => ?_
  rw [heat, Evolution.repr_diag, vac, Evolution.repr_basis]
  by_cases h : n = 0
  · subst h; simp [decay]
  · simp [h]

end heat

/-! ## 3. Words and correlations -/

/-- A letter: Euclidean evolution by a time `t ≥ 0`, or the exponential `e^{iΦ_v(h)}` of the field number `v` smeared along
the circle with the test function `h`. -/
inductive Letter (L : ℝ) : Type
  | evolve (t : ℝ≥0)
  | weyl (v : ℕ) (h : Test L)

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- The coupling `g⁻⁴` of the lattice Hamiltonian. -/
def epsL (n : ℕ) : ℝ := (g n ^ 4)⁻¹

theorem epsL_nonneg (n : ℕ) : 0 ≤ epsL g n := by unfold epsL; positivity

/-- The scale `g²/2a = g² (n + 1)/(2L)` of the lattice Hamiltonian. -/
def scaleL (n : ℕ) : ℝ≥0 := Real.toNNReal (g n ^ 2 * ((n : ℝ) + 1) / (2 * L))

/-- A word applied to the vacuum of the lattice theory with `n + 1` points. -/
def word (n : ℕ) : List (Letter L) → HN (n + 1)
  | [] => vac T (n + 1) (epsL_nonneg g n)
  | Letter.evolve t :: w => heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word n w)
  | Letter.weyl v h :: w => phaseOp (smear L A n v h) (word n w)

/-- **The correlations of the lattice theory with `n + 1` points.** -/
def latK (n : ℕ) (w w' : List (Letter L)) : ℂ := ⟪word T L g A n w, word T L g A n w'⟫_ℂ

theorem norm_word_le (n : ℕ) (w : List (Letter L)) : ‖word T L g A n w‖ ≤ 1 := by
  induction w with
  | nil => exact (norm_vac _ _ _).le
  | cons a w ih =>
    cases a with
    | evolve t => exact (norm_heat_le _ _ _ _ _ _).trans ih
    | weyl v h => exact (norm_phaseOp_le _ _).trans ih

/-- **The correlations are bounded by `1`**, whatever the number of points and the size of the insertions. -/
theorem norm_latK_le (n : ℕ) (w w' : List (Letter L)) : ‖latK T L g A n w w'‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans
    (mul_le_one₀ (norm_word_le T L g A n w) (norm_nonneg _) (norm_word_le T L g A n w'))

end lattice

/-- **The properties of the correlations that hold at every number of points**: a normalised, bounded, hermitian,
reflection-positive kernel on words, with a symmetric contraction semigroup that fixes the vacuum, and unitary exponentials of
real smeared fields, additive in the test function and commuting at equal times. -/
structure KernelAxioms (L : ℝ) (K : List (Letter L) → List (Letter L) → ℂ) : Prop where
  normalised : K [] [] = 1
  bounded : ∀ w w', ‖K w w'‖ ≤ 1
  hermitian : ∀ w w', K w w' = conj (K w' w)
  reflection_positive : ∀ (s : Finset (List (Letter L))) (a : List (Letter L) → ℂ),
    0 ≤ (∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * K w w').re
  evolve_symmetric : ∀ t w w', K (Letter.evolve t :: w) w' = K w (Letter.evolve t :: w')
  evolve_semigroup : ∀ r t w w', K w (Letter.evolve r :: Letter.evolve t :: w') = K w (Letter.evolve (r + t) :: w')
  evolve_zero : ∀ w w', K w (Letter.evolve 0 :: w') = K w w'
  evolve_contraction : ∀ t w, (K (Letter.evolve t :: w) (Letter.evolve t :: w)).re ≤ (K w w).re
  vacuum_invariant : ∀ t w, K w [Letter.evolve t] = K w []
  weyl_adjoint : ∀ v h w w', K (Letter.weyl v h :: w) w' = K w (Letter.weyl v (-h) :: w')
  weyl_add : ∀ v h k w w', K w (Letter.weyl v h :: Letter.weyl v k :: w') = K w (Letter.weyl v (h + k) :: w')
  weyl_zero : ∀ v w w', K w (Letter.weyl v 0 :: w') = K w w'
  weyl_commute : ∀ v h u k w w', K w (Letter.weyl v h :: Letter.weyl u k :: w') =
    K w (Letter.weyl u k :: Letter.weyl v h :: w')

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

theorem re_inner_self' {N : ℕ} (x : HN N) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- **The lattice theory with any number of points satisfies all of them**, for every choice of couplings and insertions. -/
theorem latK_axioms (n : ℕ) : KernelAxioms L (latK T L g A n) where
  normalised := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vac T (n + 1) (epsL_nonneg g n))
    rw [norm_vac] at h
    show ⟪vac T (n + 1) (epsL_nonneg g n), vac T (n + 1) (epsL_nonneg g n)⟫_ℂ = 1
    rw [h]
    simp
  bounded := norm_latK_le T L g A n
  hermitian w w' := (inner_conj_symm _ _).symm
  reflection_positive s a := by
    have h : ∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * latK T L g A n w w' =
        ⟪∑ w ∈ s, a w • word T L g A n w, ∑ w ∈ s, a w • word T L g A n w⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [inner_smul_left, inner_smul_right, latK]
      ring
    rw [h, re_inner_self']
    positivity
  evolve_symmetric t w w' := heat_symm _ _ _ _ _ _ _
  evolve_semigroup r t w w' := by
    show ⟪_, heat _ _ _ _ r (heat _ _ _ _ t _)⟫_ℂ = ⟪_, heat _ _ _ _ (r + t) _⟫_ℂ
    rw [heat_add]
  evolve_zero w w' := by
    show ⟪_, heat _ _ _ _ 0 _⟫_ℂ = _
    rw [heat_zero]
    rfl
  evolve_contraction t w := by
    show (⟪heat _ _ _ _ t _, heat _ _ _ _ t _⟫_ℂ).re ≤ (⟪_, _⟫_ℂ).re
    rw [re_inner_self', re_inner_self']
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_heat_le _ _ _ _ _ _) 2
  vacuum_invariant t w := by
    show ⟪_, heat _ _ _ _ t (vac _ _ _)⟫_ℂ = ⟪_, vac _ _ _⟫_ℂ
    rw [heat_vac]
  weyl_adjoint v h w w' := by
    show ⟪phaseOp _ _, _⟫_ℂ = ⟪_, phaseOp (smear L A n v (-h)) _⟫_ℂ
    rw [phaseOp_adjoint, smear_neg]
  weyl_add v h k w w' := by
    show ⟪_, phaseOp _ (phaseOp _ _)⟫_ℂ = ⟪_, phaseOp (smear L A n v (h + k)) _⟫_ℂ
    rw [phaseOp_add, smear_add]
  weyl_zero v w w' := by
    show ⟪_, phaseOp (smear L A n v 0) _⟫_ℂ = _
    rw [smear_zero, phaseOp_zero]
    rfl
  weyl_commute v h u k w w' := by
    show ⟪_, phaseOp _ (phaseOp _ _)⟫_ℂ = ⟪_, phaseOp _ (phaseOp _ _)⟫_ℂ
    rw [phaseOp_comm]

end lattice

end RH.GravityLaw.ManyPoints
