import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeFourier
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# A free field that satisfies the clauses

The massless free field `φ` of speed one on the circle of length `L`, seen through its derivative: `Φ(h) = φ(h')`. Its quanta have
the momenta `2πk/L`, `k ≠ 0`, and the energies `ω_k = 2π|k|/L`; the one-quantum state made by `h` is
`a_h(k) = i √|k| ĥ(k)`. In the Fock space over `ℓ²(ℤ)`, `e^{iΦ(h)}` takes the exponential vector `e(u)` to
`e^{−‖a‖²/2 − ⟪a, u⟫} e(u + a)`, `a = a_h`, and `⟪e(u), e(u')⟫ = e^{⟪u, u'⟫}`; so a word applied to the vacuum is a number times an
exponential vector, `freeS w`, and the correlations are `freeK`.

* `freeK_axioms`: all the clauses of `KernelAxioms`; `freeK_time`, `freeK_field`, `freeK_translation`, `freeK_clustering`: the
  clauses of the same names.
* `freeK_realTime`: the correlations in real time.
* `exp_gram_nonneg`: the kernel `e^{⟪u, u'⟫}` is positive.

On the proof path: `RH.GravityLaw.ManyPoints.FreeSpeed` completes it to a kernel with every clause of the continuum theory
except `Interacting`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Set Filter Matrix

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal ComplexOrder

/-- The square-summable functions of the momentum. -/
abbrev Mom : Type := lp (fun _ : ℤ => ℂ) 2

theorem mom_inner (u v : Mom) : ⟪u, v⟫_ℂ = ∑' k, conj (u k) * v k := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun k => by rw [RCLike.inner_apply, mul_comm]

theorem mom_summable (u v : Mom) : Summable fun k => ‖conj (u k) * v k‖ := by
  refine (lp.summable_inner (𝕜 := ℂ) u v).norm.congr fun k => ?_
  rw [RCLike.inner_apply, mul_comm]

theorem mom_norm_sq (u : Mom) : ‖u‖ ^ 2 = ∑' k, ‖u k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simpa using h

theorem mom_mem {f : ℤ → ℂ} (h : Summable fun k => ‖f k‖ ^ 2) : Memℓp f 2 := by
  refine memℓp_gen ?_
  simpa using h

/-- Multiplication by a function of the momentum bounded by `1`. -/
def mulV (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) (u : Mom) : Mom :=
  ⟨fun k => m k * u k, mom_mem (by
    have h : Summable fun k => ‖u k‖ ^ 2 := by simpa using (lp.memℓp u).summable (by norm_num)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hm k)) 2)⟩

theorem mulV_apply (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) (u : Mom) (k : ℤ) : mulV m hm u k = m k * u k := rfl

theorem norm_mulV_le (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) (u : Mom) : ‖mulV m hm u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h : Summable fun k => ‖u k‖ ^ 2 := by simpa using (lp.memℓp u).summable (by norm_num)
  have h' : Summable fun k => ‖mulV m hm u k‖ ^ 2 := by simpa using (lp.memℓp (mulV m hm u)).summable (by norm_num)
  rw [mom_norm_sq, mom_norm_sq]
  refine h'.tsum_le_tsum (fun k => ?_) h
  rw [mulV_apply, norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hm k)) 2

/-- The energy `2π|k|/L` of a massless quantum. -/
def om (L : ℝ) (k : ℤ) : ℝ := 2 * π * |(k : ℝ)| / L

section model

variable {L : ℝ} [hL : Fact (0 < L)]

theorem om_nonneg (k : ℤ) : 0 ≤ om L k := by have := hL.out; unfold om; positivity

theorem om_pos {k : ℤ} (hk : k ≠ 0) : 0 < om L k := by
  have := hL.out
  have h : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  unfold om; positivity

theorem norm_exp_om_le (t : ℝ≥0) (k : ℤ) : ‖((Real.exp (-(t * om L k)) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg t.2 (om_nonneg k)

/-- The evolution of the quanta. -/
def evoV (L : ℝ) [Fact (0 < L)] (t : ℝ≥0) : Mom → Mom := mulV (fun k => ((Real.exp (-(t * om L k)) : ℝ) : ℂ)) (norm_exp_om_le t)

theorem norm_sqrt_fc (h : Test L) (k : ℤ) :
    ‖Complex.I * ((√|(k : ℝ)| : ℝ) : ℂ) * fc h k‖ ^ 2 = |(k : ℝ)| * ‖fc h k‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (abs_nonneg _)]

theorem weight_le (h : Test L) (k : ℤ) :
    |(k : ℝ)| * ‖fc h k‖ ^ 2 ≤ ‖fc h k‖ ^ 2 + (L / (2 * π)) ^ 2 * ‖fc (Test.D h) k‖ ^ 2 := by
  have h0 := hL.out
  have h1 : ‖fc (Test.D h) k‖ = 2 * π * |(k : ℝ)| / L * ‖fc h k‖ := by
    rw [fc_deriv, norm_mul]
    congr 1
    simp only [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_pos h0, abs_of_pos Real.pi_pos, mul_one]
  have h2 : (L / (2 * π)) ^ 2 * ‖fc (Test.D h) k‖ ^ 2 = |(k : ℝ)| ^ 2 * ‖fc h k‖ ^ 2 := by
    rw [h1]
    have := Real.pi_pos
    field_simp
  rw [h2]
  nlinarith [sq_nonneg ‖fc h k‖, mul_nonneg (sq_nonneg (|(k : ℝ)| - 1)) (sq_nonneg ‖fc h k‖), mul_nonneg (abs_nonneg (k : ℝ)) (sq_nonneg ‖fc h k‖)]

theorem summable_weight (h : Test L) : Summable fun k : ℤ => |(k : ℝ)| * ‖fc h k‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (weight_le h)
    ((summable_fc h).add ((summable_fc (Test.D h)).mul_left _))

/-- **The one-quantum state made by the test function `h`**: `i √|k| ĥ(k)`. -/
def quant (h : Test L) : Mom := ⟨fun k => Complex.I * ((√|(k : ℝ)| : ℝ) : ℂ) * fc h k, mom_mem (by
  simp only [norm_sqrt_fc]; exact summable_weight h)⟩

theorem quant_apply (h : Test L) (k : ℤ) : quant h k = Complex.I * ((√|(k : ℝ)| : ℝ) : ℂ) * fc h k := rfl

theorem quant_zero_mode (h : Test L) : quant h 0 = 0 := by rw [quant_apply]; simp

theorem quant_add (h f : Test L) : quant (h + f) = quant h + quant f := by
  ext k
  rw [lp.coeFn_add, Pi.add_apply, quant_apply, quant_apply, quant_apply, fc_add]; ring

theorem quant_neg (h : Test L) : quant (-h) = -quant h := by
  ext k
  rw [lp.coeFn_neg, Pi.neg_apply, quant_apply, quant_apply, fc_neg]; ring

theorem quant_zero : quant (0 : Test L) = 0 := by
  have := quant_add (0 : Test L) 0
  rwa [add_zero, left_eq_add] at this

theorem norm_quant_sq_le (h : Test L) {δ : ℝ} (hδ : ∀ x, |h.1 x| ≤ δ) (hδ' : ∀ x, |(Test.D h).1 x| ≤ δ) :
    ‖quant h‖ ^ 2 ≤ (1 + (L / (2 * π)) ^ 2) * δ ^ 2 := by
  rw [mom_norm_sq]
  simp only [quant_apply, norm_sqrt_fc]
  have h1 := (summable_weight h).tsum_le_tsum (weight_le h) ((summable_fc h).add ((summable_fc (Test.D h)).mul_left _))
  rw [(summable_fc h).tsum_add ((summable_fc (Test.D h)).mul_left _), tsum_mul_left] at h1
  have h2 := tsum_fc_le h hδ
  have h3 := mul_le_mul_of_nonneg_left (tsum_fc_le _ hδ') (sq_nonneg (L / (2 * π)))
  linarith

theorem quant_term (h f : Test L) (k : ℤ) : conj (quant h k) * quant f k = |(k : ℝ)| * (conj (fc h k) * fc f k) := by
  rw [quant_apply, quant_apply, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h1 : ((√|(k : ℝ)| : ℝ) : ℂ) * ((√|(k : ℝ)| : ℝ) : ℂ) = ((|(k : ℝ)| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  linear_combination (conj (fc h k) * fc f k) * h1 - ((√|(k : ℝ)| : ℝ) : ℂ) ^ 2 * (conj (fc h k) * fc f k) * Complex.I_mul_I

/-- The inner products of the one-quantum states are real: the fields commute at equal times. -/
theorem quant_symm (h f : Test L) : ⟪quant h, quant f⟫_ℂ = ⟪quant f, quant h⟫_ℂ := by
  rw [mom_inner, mom_inner, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [Equiv.neg_apply, quant_term, quant_term, ← fc_conj h k, ← fc_conj f k, Complex.conj_conj]
  push_cast
  rw [abs_neg]
  ring

/-! ## 1. The words -/

/-- A word applied to the vacuum: the number and the one-quantum vector of the exponential vector. -/
def freeS : List (Letter L) → ℂ × Mom
  | [] => (1, 0)
  | Letter.evolve t :: w => ((freeS w).1, evoV L t (freeS w).2)
  | Letter.weyl _ h :: w => ((freeS w).1 * Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w).2⟫_ℂ),
      (freeS w).2 + quant h)

variable (L) in
/-- **The correlations of the free field.** -/
def freeK (w w' : List (Letter L)) : ℂ := conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, (freeS w').2⟫_ℂ

theorem freeS_zero_mode (w : List (Letter L)) : (freeS w).2 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | evolve t => show _ * (freeS w).2 0 = 0; rw [ih, mul_zero]
    | weyl v h => show (freeS w).2 0 + quant h 0 = 0; rw [ih, quant_zero_mode, add_zero]

theorem mom_self (u : Mom) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [this]; push_cast; rfl

/-- The vectors of words have norm at most `1`. -/
theorem freeS_norm (w : List (Letter L)) : ‖(freeS w).1‖ * Real.exp (‖(freeS w).2‖ ^ 2 / 2) ≤ 1 := by
  induction w with
  | nil => simp [freeS]
  | cons a w ih =>
    cases a with
    | evolve t =>
      refine le_trans ?_ ih
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_mulV_le _ (norm_exp_om_le (L := L) t) (freeS w).2) 2
      exact div_le_div_of_nonneg_right this (by norm_num)
    | weyl v h =>
      refine le_trans (le_of_eq ?_) ih
      show ‖(freeS w).1 * Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w).2⟫_ℂ)‖ *
        Real.exp (‖(freeS w).2 + quant h‖ ^ 2 / 2) = _
      rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
      congr 2
      have h1 := norm_add_sq (𝕜 := ℂ) (freeS w).2 (quant h)
      have h2 : RCLike.re ⟪(freeS w).2, quant h⟫_ℂ = (⟪quant h, (freeS w).2⟫_ℂ).re := by
        rw [← inner_conj_symm]; exact Complex.conj_re _
      rw [h1, h2, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      ring

/-- **The kernel `e^{⟪u, u'⟫}` is positive.** -/
theorem exp_gram_nonneg {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Finset ι) (a : ι → ℂ) (u : ι → E) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * Complex.exp ⟪u i, u j⟫_ℂ).re := by
  classical
  let M : Matrix s s ℂ := gram ℂ fun i : s => u i
  have hp : ∀ n : ℕ, (Matrix.of fun i j : s => M i j ^ n).PosSemidef := fun n => by
    induction n with
    | zero =>
      have h := posSemidef_gram ℂ fun _ : s => (1 : ℂ)
      have e : (Matrix.of fun i j : s => M i j ^ 0) = gram ℂ fun _ : s => (1 : ℂ) := by
        ext i j; simp [gram_apply]
      rw [e]; exact h
    | succ n ih =>
      have e : (Matrix.of fun i j : s => M i j ^ (n + 1)) = (Matrix.of fun i j : s => M i j ^ n) ⊙ M := by
        ext i j; simp [pow_succ]
      rw [e]; exact ih.hadamard (posSemidef_gram ℂ _)
  have h1 : ∀ n : ℕ, 0 ≤ (∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * ⟪u i, u j⟫_ℂ ^ n).re := fun n => by
    have h2 := (hp n).re_dotProduct_nonneg fun i : s => a i
    refine h2.trans (le_of_eq ?_)
    show Complex.re _ = _
    congr 1
    rw [dotProduct, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Matrix.of_apply, M, gram_apply, RCLike.star_def]
    ring
  have h3 : HasSum (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * (((n.factorial : ℂ))⁻¹ * ⟪u i, u j⟫_ℂ ^ n))
      (∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * Complex.exp ⟪u i, u j⟫_ℂ) := by
    refine hasSum_sum fun i _ => hasSum_sum fun j _ => HasSum.mul_left _ ?_
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ⟪u i, u j⟫_ℂ
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr_fun fun n => ?_
    rw [div_eq_inv_mul]
  refine (Complex.hasSum_re h3).nonneg fun n => ?_
  have e : ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * (((n.factorial : ℂ))⁻¹ * ⟪u i, u j⟫_ℂ ^ n) =
      (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i ∈ s, ∑ j ∈ s, conj (a i) * a j * ⟪u i, u j⟫_ℂ ^ n := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (h1 n)

theorem evoV_inner (t : ℝ≥0) (u v : Mom) : ⟪evoV L t u, v⟫_ℂ = ⟪u, evoV L t v⟫_ℂ := by
  rw [mom_inner, mom_inner]
  refine tsum_congr fun k => ?_
  rw [evoV, mulV_apply, mulV_apply, map_mul, Complex.conj_ofReal]
  ring

theorem evoV_add (r t : ℝ≥0) (u : Mom) : evoV L r (evoV L t u) = evoV L (r + t) u := by
  ext k
  rw [evoV, evoV, evoV, mulV_apply, mulV_apply, mulV_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  push_cast
  ring

theorem evoV_zero (u : Mom) : evoV L 0 u = u := by
  ext k
  rw [evoV, mulV_apply]
  simp

/-- **The free field has every property that the lattice theories have at every number of points.** -/
theorem freeK_axioms : KernelAxioms L (freeK L) where
  normalised := by simp [freeK, freeS]
  bounded w w' := by
    have h1 : ‖freeK L w w'‖ ≤ (‖(freeS w).1‖ * Real.exp (‖(freeS w).2‖ ^ 2 / 2)) *
        (‖(freeS w').1‖ * Real.exp (‖(freeS w').2‖ ^ 2 / 2)) := by
      rw [freeK, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp, mul_mul_mul_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (freeS w).2 (freeS w').2)
      nlinarith [sq_nonneg (‖(freeS w).2‖ - ‖(freeS w').2‖)]
    exact h1.trans (mul_le_one₀ (freeS_norm w) (by positivity) (freeS_norm w'))
  hermitian w w' := by
    rw [freeK, freeK, map_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj, inner_conj_symm]
    ring
  reflection_positive s a := by
    refine (exp_gram_nonneg s (fun w => a w * (freeS w).1) fun w => (freeS w).2).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [freeK, map_mul]; ring
  evolve_symmetric t w w' := by
    show conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪evoV L t (freeS w).2, (freeS w').2⟫_ℂ =
      conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, evoV L t (freeS w').2⟫_ℂ
    rw [evoV_inner]
  evolve_semigroup r t w w' := by
    show conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, evoV L r (evoV L t (freeS w').2)⟫_ℂ =
      conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, evoV L (r + t) (freeS w').2⟫_ℂ
    rw [evoV_add]
  evolve_zero w w' := by
    show conj (freeS w).1 * (freeS w').1 * Complex.exp ⟪(freeS w).2, evoV L 0 (freeS w').2⟫_ℂ = _
    rw [evoV_zero]; rfl
  evolve_contraction t w := by
    have e : ∀ u : Mom, conj (freeS w).1 * (freeS w).1 * Complex.exp ⟪u, u⟫_ℂ =
        ((‖(freeS w).1‖ ^ 2 * Real.exp (‖u‖ ^ 2) : ℝ) : ℂ) := fun u => by
      rw [mom_self, ← Complex.ofReal_exp, Complex.conj_mul']; push_cast; rfl
    show (conj (freeS w).1 * (freeS w).1 * Complex.exp ⟪evoV L t (freeS w).2, evoV L t (freeS w).2⟫_ℂ).re ≤
      (conj (freeS w).1 * (freeS w).1 * Complex.exp ⟪(freeS w).2, (freeS w).2⟫_ℂ).re
    rw [e, e, Complex.ofReal_re, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_mulV_le _ _ _) 2)) (by positivity)
  vacuum_invariant t w := by
    have e : evoV L t 0 = 0 := by ext k; rw [evoV, mulV_apply]; simp
    show conj (freeS w).1 * 1 * Complex.exp ⟪(freeS w).2, evoV L t 0⟫_ℂ = conj (freeS w).1 * 1 * Complex.exp ⟪(freeS w).2, 0⟫_ℂ
    rw [e]
  weyl_adjoint v h w w' := by
    show conj ((freeS w).1 * Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w).2⟫_ℂ)) * (freeS w').1 *
        Complex.exp ⟪(freeS w).2 + quant h, (freeS w').2⟫_ℂ =
      conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant (-h)‖ ^ 2 / 2 : ℝ) - ⟪quant (-h), (freeS w').2⟫_ℂ)) *
        Complex.exp ⟪(freeS w).2, (freeS w').2 + quant (-h)⟫_ℂ
    rw [quant_neg, norm_neg, inner_neg_left, inner_add_left, inner_add_right, inner_neg_right, map_mul, ← Complex.exp_conj,
      map_sub, map_neg, Complex.conj_ofReal, inner_conj_symm]
    have h1 : ∀ x y z w : ℂ, x * Complex.exp y * z * Complex.exp w = x * z * Complex.exp (y + w) := fun x y z w => by
      rw [Complex.exp_add]; ring
    have h2 : ∀ x y z w : ℂ, x * (z * Complex.exp y) * Complex.exp w = x * z * Complex.exp (y + w) := fun x y z w => by
      rw [Complex.exp_add]; ring
    rw [h1, h2]
    congr 2
    ring
  weyl_add v h f w w' := by
    show conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant f‖ ^ 2 / 2 : ℝ) - ⟪quant f, (freeS w').2⟫_ℂ) *
        Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w').2 + quant f⟫_ℂ)) *
          Complex.exp ⟪(freeS w).2, (freeS w').2 + quant f + quant h⟫_ℂ =
      conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant (h + f)‖ ^ 2 / 2 : ℝ) - ⟪quant (h + f), (freeS w').2⟫_ℂ)) *
        Complex.exp ⟪(freeS w).2, (freeS w').2 + quant (h + f)⟫_ℂ
    have e1 : ((‖quant h + quant f‖ ^ 2 : ℝ) : ℂ) =
        ((‖quant h‖ ^ 2 : ℝ) : ℂ) + ((‖quant f‖ ^ 2 : ℝ) : ℂ) + 2 * ⟪quant h, quant f⟫_ℂ := by
      rw [← mom_self, ← mom_self, ← mom_self, inner_add_left, inner_add_right, inner_add_right, quant_symm f h]; ring
    rw [quant_add, add_assoc (freeS w').2, add_comm (quant f) (quant h), mul_assoc (freeS w').1, ← Complex.exp_add]
    congr 4
    rw [inner_add_right, inner_add_left]
    push_cast at e1 ⊢
    linear_combination (1 / 2 : ℂ) * e1
  weyl_zero v w w' := by
    show conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant (0 : Test L)‖ ^ 2 / 2 : ℝ) - ⟪quant (0 : Test L), (freeS w').2⟫_ℂ)) *
        Complex.exp ⟪(freeS w).2, (freeS w').2 + quant (0 : Test L)⟫_ℂ = _
    rw [quant_zero, inner_zero_left, add_zero]
    simp [freeK]
  weyl_commute v h u f w w' := by
    show conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant f‖ ^ 2 / 2 : ℝ) - ⟪quant f, (freeS w').2⟫_ℂ) *
        Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w').2 + quant f⟫_ℂ)) *
          Complex.exp ⟪(freeS w).2, (freeS w').2 + quant f + quant h⟫_ℂ =
      conj (freeS w).1 * ((freeS w').1 * Complex.exp (-(‖quant h‖ ^ 2 / 2 : ℝ) - ⟪quant h, (freeS w').2⟫_ℂ) *
        Complex.exp (-(‖quant f‖ ^ 2 / 2 : ℝ) - ⟪quant f, (freeS w').2 + quant h⟫_ℂ)) *
          Complex.exp ⟪(freeS w).2, (freeS w').2 + quant h + quant f⟫_ℂ
    rw [add_right_comm, mul_assoc (freeS w').1, mul_assoc (freeS w').1, ← Complex.exp_add, ← Complex.exp_add]
    congr 4
    rw [inner_add_right, inner_add_right, quant_symm f h]
    ring

/-! ## 2. Real time, continuity, translation, clustering -/

/-- The inner product of the vectors of two words at complex time `ζ`. -/
def freeG (u v : Mom) (ζ : ℂ) : ℂ := ∑' k, conj (u k) * v k * Complex.exp (-(ζ * (om L k : ℂ)))

theorem freeG_real (u v : Mom) (t : ℝ≥0) : ⟪u, evoV L t v⟫_ℂ = freeG (L := L) u v ((t : ℝ) : ℂ) := by
  rw [mom_inner, freeG]
  refine tsum_congr fun k => ?_
  rw [evoV, mulV_apply]
  push_cast
  ring

theorem freeG_holo (u v : Mom) : DiffContOnCl ℂ (freeG (L := L) u v) {ζ : ℂ | 0 < ζ.re} :=
  diffContOnCl_tsum_exp (mom_summable u v) om_nonneg

/-- **The correlations of the free field in complex time.** -/
theorem freeK_realTime (w w' : List (Letter L)) : RealTime (freeK L) w w' fun ζ =>
    conj (freeS w).1 * (freeS w').1 * Complex.exp (freeG (L := L) (freeS w).2 (freeS w').2 ζ) where
  holo := by
    have h := freeG_holo (L := L) (freeS w).2 (freeS w').2
    exact ⟨(h.differentiableOn.cexp).const_mul _, continuousOn_const.mul h.continuousOn.cexp⟩
  euclid t := by
    rw [← freeG_real]; rfl

/-- A bounded factor in the terms of an inner product passes to the limit. -/
theorem tendsto_inner_mul {ι : Type*} {l : Filter ι} (u v : Mom) {m : ι → ℤ → ℂ} (hm : ∀ i k, ‖m i k‖ ≤ 1) {c : ℤ → ℂ}
    (hc : ∀ k, Tendsto (fun i => conj (u k) * (m i k * v k)) l (𝓝 (c k))) :
    Tendsto (fun i => ⟪u, mulV (m i) (hm i) v⟫_ℂ) l (𝓝 (∑' k, c k)) := by
  simp only [mom_inner, mulV_apply]
  refine tendsto_tsum_of_dominated_convergence (mom_summable u v) hc (Eventually.of_forall fun i k => ?_)
  rw [norm_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hm i k)) (norm_nonneg _)

theorem freeK_time : TimeContinuous (freeK L) := fun w => by
  refine Tendsto.const_mul _ ((Complex.continuous_exp.tendsto _).comp ?_)
  show Tendsto (fun t : ℝ≥0 => ⟪(freeS w).2, evoV L t (freeS w).2⟫_ℂ) _ _
  rw [mom_inner]
  refine tendsto_inner_mul _ _ norm_exp_om_le fun k => ?_
  have h : Continuous fun t : ℝ≥0 => conj ((freeS w).2 k) * (((Real.exp (-(t * om L k)) : ℝ) : ℂ) * (freeS w).2 k) := by fun_prop
  have := h.tendsto 0
  simpa using this

theorem freeK_clustering : Clustering (freeK L) := fun w w' => by
  have e : freeK L w [] * freeK L [] w' = conj (freeS w).1 * (freeS w').1 * Complex.exp 0 := by
    simp [freeK, freeS]
  rw [e]
  refine Tendsto.const_mul _ ((Complex.continuous_exp.tendsto _).comp ?_)
  show Tendsto (fun t : ℝ≥0 => ⟪(freeS w).2, evoV L t (freeS w').2⟫_ℂ) _ _
  rw [show (0 : ℂ) = ∑' _ : ℤ, (0 : ℂ) from tsum_zero.symm]
  refine tendsto_inner_mul _ _ norm_exp_om_le fun k => ?_
  by_cases hk : k = 0
  · subst hk; simp [freeS_zero_mode]
  · have h1 : Tendsto (fun t : ℝ≥0 => Real.exp (-(t * om L k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (om_pos hk))
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const ((freeS w').2 k) |>.const_mul (conj ((freeS w).2 k))
    simpa using h2

theorem freeK_field : FieldContinuous (freeK L) := fun v w η hη => by
  -- the correlation is a continuous function of the one-quantum state at `0`
  let F : Mom → ℂ := fun a => conj (freeS w).1 * ((freeS w).1 * Complex.exp (-(‖a‖ ^ 2 / 2 : ℝ) - ⟪a, (freeS w).2⟫_ℂ)) *
    Complex.exp ⟪(freeS w).2, (freeS w).2 + a⟫_ℂ
  have hF : Continuous F := by
    have h1 : Continuous fun a : Mom => ⟪a, (freeS w).2⟫_ℂ := continuous_id.inner continuous_const
    have h2 : Continuous fun a : Mom => ⟪(freeS w).2, (freeS w).2 + a⟫_ℂ := continuous_const.inner (continuous_const.add continuous_id)
    have h3 : Continuous fun a : Mom => ((‖a‖ ^ 2 / 2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
    exact (continuous_const.mul (continuous_const.mul (h3.neg.sub h1).cexp)).mul h2.cexp
  have hF0 : F 0 = freeK L w w := by simp [F, freeK]
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (hF.continuousAt (x := 0)) η hη
  let C : ℝ := 1 + (L / (2 * π)) ^ 2
  have hC : 0 < C := by positivity
  refine ⟨1, ρ / (2 * √C), by positivity, fun h hh => ?_⟩
  have h2 : ∀ x, |h.1 x| ≤ ρ / (2 * √C) := fun x => by simpa using hh 0 zero_le_one x
  have h3 : ∀ x, |(Test.D h).1 x| ≤ ρ / (2 * √C) := fun x => by
    have := hh 1 le_rfl x
    rwa [iteratedDeriv_one] at this
  have h4 : ‖quant h‖ < ρ := by
    refine lt_of_pow_lt_pow_left₀ 2 hρ.le ((norm_quant_sq_le h h2 h3).trans_lt ?_)
    show C * (ρ / (2 * √C)) ^ 2 < ρ ^ 2
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le]
    field_simp
    nlinarith [pow_pos hρ 2]
  have h5 := h1 (x := quant h) (by rwa [dist_zero_right])
  rw [hF0, dist_eq_norm] at h5
  exact h5.le

/-- The phase of a translation by `a`. -/
def shiftV (L a : ℝ) : Mom → Mom := mulV (fun k => Complex.exp (((-(2 * π * k * a / L) : ℝ) : ℂ) * Complex.I)) fun _ =>
  (Complex.norm_exp_ofReal_mul_I _).le

theorem inner_shiftV (a : ℝ) (u v : Mom) : ⟪shiftV L a u, shiftV L a v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [mom_inner, mom_inner]
  refine tsum_congr fun k => ?_
  rw [shiftV, mulV_apply, mulV_apply, map_mul, mul_mul_mul_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
  simp

theorem quant_shift (a : ℝ) (h : Test L) : quant (Test.shift a h) = shiftV L a (quant h) := by
  ext k
  rw [shiftV, mulV_apply, quant_apply, quant_apply, fc_shift]
  rw [show (-(2 * π * Complex.I * k * a / L) : ℂ) = ((-(2 * π * k * a / L) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  ring

theorem freeS_shift (a : ℝ) (w : List (Letter L)) :
    freeS (w.map (Letter.shift a)) = ((freeS w).1, shiftV L a (freeS w).2) := by
  induction w with
  | nil =>
    refine Prod.ext rfl ?_
    ext k; show (0 : ℂ) = _ * (0 : ℂ); rw [mul_zero]
  | cons b w ih =>
    cases b with
    | evolve t =>
      show ((freeS (w.map (Letter.shift a))).1, evoV L t (freeS (w.map (Letter.shift a))).2) = _
      rw [ih]
      refine Prod.ext rfl ?_
      ext k
      show evoV L t (shiftV L a (freeS w).2) k = shiftV L a (evoV L t (freeS w).2) k
      simp only [evoV, shiftV, mulV_apply]
      ring
    | weyl v h =>
      show ((freeS (w.map (Letter.shift a))).1 * Complex.exp (-(‖quant (Test.shift a h)‖ ^ 2 / 2 : ℝ) -
        ⟪quant (Test.shift a h), (freeS (w.map (Letter.shift a))).2⟫_ℂ), (freeS (w.map (Letter.shift a))).2 + quant (Test.shift a h)) = _
      have hn : ((‖shiftV L a (quant h)‖ ^ 2 : ℝ)) = ‖quant h‖ ^ 2 := by
        have := inner_shiftV (L := L) a (quant h) (quant h)
        rw [mom_self, mom_self] at this
        exact_mod_cast this
      rw [ih, quant_shift]
      refine Prod.ext ?_ ?_
      · show _ * Complex.exp (-(‖shiftV L a (quant h)‖ ^ 2 / 2 : ℝ) - ⟪shiftV L a (quant h), shiftV L a (freeS w).2⟫_ℂ) = _
        rw [hn, inner_shiftV]; rfl
      · ext k
        show shiftV L a (freeS w).2 k + shiftV L a (quant h) k = shiftV L a ((freeS w).2 + quant h) k
        simp only [shiftV, mulV_apply, lp.coeFn_add, Pi.add_apply]
        ring

theorem freeK_translation : TranslationInvariant (freeK L) := fun a w w' => by
  rw [freeK, freeK, freeS_shift, freeS_shift, inner_shiftV]

end model

end RH.GravityLaw.ManyPoints
