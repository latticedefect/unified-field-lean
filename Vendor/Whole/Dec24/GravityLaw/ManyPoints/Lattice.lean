import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled
import Vendor.Whole.Dec24.GravityLaw.Evolution.Diagonal

/-!
# The lattice theory of a circle of `n + 1` points and its correlations

A circle of length `L` carries `n + 1` points at spacing `a = L/(n+1)`. With the quantum coupling `g` the Hamiltonian of
the wave map `½ ∫ (g² |π|² + g⁻² |∂_θ z|²) dθ` on the lattice is
`(g²/2a) (∑_i −y_i²Δ_i + g⁻⁴ ∑_i d(z_i, z_{i+1})²) = (g²/2a) ham T (n+1) (g⁻⁴)`.

* `Obs`: the observables at one point, bounded continuous real functions on the half plane invariant under the reflection
  group `W` of the table. `fieldOp i f`: multiplication by `f(z_i)`.
* `heat`: the Euclidean evolution `e^{−t(H − E₀)}`, `E₀` the lowest eigenvalue; `vac`: a normalised lowest eigenvector.
* `Letter`, `word`: a word in evolutions and fields, applied to the vacuum.
* `latK`: the correlations `⟪word w, word w'⟫` of the lattice theory; for `w` read backwards this is the reflected word, so
  the kernel is the reflection-positive form of the Euclidean correlations.
* `latK_axioms`: the properties of `latK` that hold at every number of points, listed in `KernelAxioms`; `norm_latK_le`: a
  bound independent of the number of points.

On the proof path: the finite theories whose limit is the quantum wave map from the circle into the table.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal BoundedContinuousFunction

/-! ## 1. Observables and fields -/

/-- **The observables at one point of space**: bounded continuous real functions of the point of the half plane, invariant
under the reflection group of the table. -/
def Obs : Type := {f : ℍ →ᵇ ℝ // ∀ (g : W) (z : ℍ), f (g • z) = f z}

theorem memLp_field {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) (F : HN N) :
    MemLp (fun z => ((f (z i) : ℝ) : ℂ) * F z) 2 (muN N) := by
  refine MemLp.of_le_mul (c := ‖f‖) (Lp.memLp F) ?_ (ae_of_all _ fun z => ?_)
  · exact (Complex.continuous_ofReal.comp (f.continuous.comp (continuous_apply i))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

/-- **The field**: multiplication by the observable `f` of the value at the point `i`. -/
def fieldOp {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) : HN N →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_field i f F).toLp _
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
        ring } ‖f‖ fun F => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_field i f F).coeFn_toLp] with z h
    show ‖((memLp_field i f F).toLp _ : HN N) z‖ ≤ _
    rw [h, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

theorem fieldOp_ae {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) (F : HN N) :
    (fieldOp i f F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((f (z i) : ℝ) : ℂ) * F z := (memLp_field i f F).coeFn_toLp

theorem norm_fieldOp_le {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) (F : HN N) : ‖fieldOp i f F‖ ≤ ‖f‖ * ‖F‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg _))

theorem fieldOp_symm {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) (F G : HN N) : ⟪fieldOp i f F, G⟫_ℂ = ⟪F, fieldOp i f G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fieldOp_ae i f F, fieldOp_ae i f G] with z a b
  rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem fieldOp_comm {N : ℕ} (i j : Fin N) (f h : ℍ →ᵇ ℝ) (F : HN N) :
    fieldOp i f (fieldOp j h F) = fieldOp j h (fieldOp i f F) := by
  refine Lp.ext ?_
  filter_upwards [fieldOp_ae i f (fieldOp j h F), fieldOp_ae j h F, fieldOp_ae j h (fieldOp i f F), fieldOp_ae i f F]
    with z a b c d
  rw [a, b, c, d]
  ring

theorem fieldOp_mul {N : ℕ} (i : Fin N) (f h k : ℍ →ᵇ ℝ) (hk : ∀ z, k z = f z * h z) (F : HN N) :
    fieldOp i f (fieldOp i h F) = fieldOp i k F := by
  refine Lp.ext ?_
  filter_upwards [fieldOp_ae i f (fieldOp i h F), fieldOp_ae i h F, fieldOp_ae i k F] with z a b c
  rw [a, b, c, hk]
  push_cast
  ring

theorem fieldOp_one {N : ℕ} (i : Fin N) (f : ℍ →ᵇ ℝ) (hf : ∀ z, f z = 1) (F : HN N) : fieldOp i f F = F := by
  refine Lp.ext ?_
  filter_upwards [fieldOp_ae i f F] with z a
  rw [a, hf]
  simp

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

/-- A letter: Euclidean evolution by a time `t ≥ 0`, or the observable `f` of the field at the point `x` of the circle. -/
inductive Letter : Type
  | evolve (t : ℝ≥0)
  | field (x : ℝ) (f : Obs)

/-- The lattice point of the circle of length `L` with `n + 1` points that carries `x`: `⌊(n+1)x/L⌋` modulo `n + 1`. -/
def site (n : ℕ) (L x : ℝ) : Fin (n + 1) :=
  ⟨(⌊((n : ℝ) + 1) * x / L⌋ % ((n : ℤ) + 1)).toNat, by
    have h1 := Int.emod_nonneg ⌊((n : ℝ) + 1) * x / L⌋ (show ((n : ℤ) + 1) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos ⌊((n : ℝ) + 1) * x / L⌋ (show 0 < ((n : ℤ) + 1) by omega)
    omega⟩

theorem site_period (n : ℕ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) : site n L (x + L) = site n L x := by
  have h : ((n : ℝ) + 1) * (x + L) / L = ((n : ℝ) + 1) * x / L + (((n : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [Fin.ext_iff, site, site]
  simp only
  rw [h, Int.floor_add_intCast, Int.add_emod_right]

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ)

/-- The coupling `g⁻⁴` of the lattice Hamiltonian. -/
def epsL (n : ℕ) : ℝ := (g n ^ 4)⁻¹

theorem epsL_nonneg (n : ℕ) : 0 ≤ epsL g n := by unfold epsL; positivity

/-- The scale `g²/2a = g² (n + 1)/(2L)` of the lattice Hamiltonian. -/
def scaleL (n : ℕ) : ℝ≥0 := Real.toNNReal (g n ^ 2 * ((n : ℝ) + 1) / (2 * L))

/-- A word applied to the vacuum of the lattice theory with `n + 1` points. -/
def word (n : ℕ) : List Letter → HN (n + 1)
  | [] => vac T (n + 1) (epsL_nonneg g n)
  | Letter.evolve t :: w => heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (word n w)
  | Letter.field x f :: w => fieldOp (site n L x) f.1 (word n w)

/-- **The correlations of the lattice theory with `n + 1` points.** -/
def latK (n : ℕ) (w w' : List Letter) : ℂ := ⟪word T L g n w, word T L g n w'⟫_ℂ

/-- The bound of a word: the product of the sup norms of its observables. -/
def wbound : List Letter → ℝ
  | [] => 1
  | Letter.evolve _ :: w => wbound w
  | Letter.field _ f :: w => ‖f.1‖ * wbound w

theorem norm_word_le (n : ℕ) (w : List Letter) : ‖word T L g n w‖ ≤ wbound w := by
  induction w with
  | nil => exact (norm_vac _ _ _).le
  | cons a w ih =>
    cases a with
    | evolve t => exact (norm_heat_le _ _ _ _ _ _).trans ih
    | field x f => exact (norm_fieldOp_le _ _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- **The correlations are bounded independently of the number of points.** -/
theorem norm_latK_le (n : ℕ) (w w' : List Letter) : ‖latK T L g n w w'‖ ≤ wbound w * wbound w' :=
  (norm_inner_le_norm _ _).trans (mul_le_mul (norm_word_le T L g n w) (norm_word_le T L g n w') (norm_nonneg _)
    ((norm_nonneg _).trans (norm_word_le T L g n w)))

end lattice

/-- **The properties of the correlations that hold at every number of points**: a normalised, hermitian,
reflection-positive kernel on words, with a symmetric contraction semigroup that fixes the vacuum, and bounded real
commuting fields that multiply as functions and are periodic on the circle. -/
structure KernelAxioms (L : ℝ) (K : List Letter → List Letter → ℂ) : Prop where
  normalised : K [] [] = 1
  hermitian : ∀ w w', K w w' = conj (K w' w)
  reflection_positive : ∀ (s : Finset (List Letter)) (a : List Letter → ℂ),
    0 ≤ (∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * K w w').re
  evolve_symmetric : ∀ t w w', K (Letter.evolve t :: w) w' = K w (Letter.evolve t :: w')
  evolve_semigroup : ∀ r t w w', K w (Letter.evolve r :: Letter.evolve t :: w') = K w (Letter.evolve (r + t) :: w')
  evolve_zero : ∀ w w', K w (Letter.evolve 0 :: w') = K w w'
  evolve_contraction : ∀ t w, (K (Letter.evolve t :: w) (Letter.evolve t :: w)).re ≤ (K w w).re
  vacuum_invariant : ∀ t w, K w [Letter.evolve t] = K w []
  field_symmetric : ∀ x f w w', K (Letter.field x f :: w) w' = K w (Letter.field x f :: w')
  field_commute : ∀ x f y h w w', K w (Letter.field x f :: Letter.field y h :: w') =
    K w (Letter.field y h :: Letter.field x f :: w')
  field_mul : ∀ x (f h k : Obs), (∀ z, k.1 z = f.1 z * h.1 z) → ∀ w w',
    K w (Letter.field x f :: Letter.field x h :: w') = K w (Letter.field x k :: w')
  field_one : ∀ x (f : Obs), (∀ z, f.1 z = 1) → ∀ w w', K w (Letter.field x f :: w') = K w w'
  field_bounded : ∀ x (f : Obs) w,
    (K (Letter.field x f :: w) (Letter.field x f :: w)).re ≤ ‖f.1‖ ^ 2 * (K w w).re
  periodic : ∀ x f w w', K w (Letter.field (x + L) f :: w') = K w (Letter.field x f :: w')

section lattice

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : L ≠ 0) (g : ℕ → ℝ)
include hL

theorem re_inner_self' {N : ℕ} (x : HN N) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- **The lattice theory with any number of points satisfies all of them.** -/
theorem latK_axioms (n : ℕ) : KernelAxioms L (latK T L g n) where
  normalised := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (vac T (n + 1) (epsL_nonneg g n))
    rw [norm_vac] at h
    show ⟪vac T (n + 1) (epsL_nonneg g n), vac T (n + 1) (epsL_nonneg g n)⟫_ℂ = 1
    rw [h]
    simp
  hermitian w w' := (inner_conj_symm _ _).symm
  reflection_positive s a := by
    have h : ∑ w ∈ s, ∑ w' ∈ s, conj (a w) * a w' * latK T L g n w w' =
        ⟪∑ w ∈ s, a w • word T L g n w, ∑ w ∈ s, a w • word T L g n w⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [inner_smul_left, inner_smul_right, latK]
      ring
    rw [h, re_inner_self' hL]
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
    rw [re_inner_self' hL, re_inner_self' hL]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_heat_le _ _ _ _ _ _) 2
  vacuum_invariant t w := by
    show ⟪_, heat _ _ _ _ t (vac _ _ _)⟫_ℂ = ⟪_, vac _ _ _⟫_ℂ
    rw [heat_vac]
  field_symmetric x f w w' := fieldOp_symm _ _ _ _
  field_commute x f y h w w' := by
    show ⟪_, fieldOp _ _ (fieldOp _ _ _)⟫_ℂ = ⟪_, fieldOp _ _ (fieldOp _ _ _)⟫_ℂ
    rw [fieldOp_comm]
  field_mul x f h k hk w w' := by
    show ⟪_, fieldOp _ _ (fieldOp _ _ _)⟫_ℂ = ⟪_, fieldOp _ _ _⟫_ℂ
    rw [fieldOp_mul _ _ _ _ hk]
  field_one x f hf w w' := by
    show ⟪_, fieldOp _ _ _⟫_ℂ = _
    rw [fieldOp_one _ _ hf]
    rfl
  field_bounded x f w := by
    show (⟪fieldOp _ _ _, fieldOp _ _ _⟫_ℂ).re ≤ _ * (⟪_, _⟫_ℂ).re
    rw [re_inner_self' hL, re_inner_self' hL, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fieldOp_le _ _ _) 2
  periodic x f w w' := by
    show ⟪_, fieldOp (site n L (x + L)) _ _⟫_ℂ = ⟪_, fieldOp (site n L x) _ _⟫_ℂ
    rw [site_period n hL]

end lattice

end RH.GravityLaw.ManyPoints
