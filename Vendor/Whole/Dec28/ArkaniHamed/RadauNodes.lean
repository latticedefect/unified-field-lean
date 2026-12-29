import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-!
# A polynomial orthogonal to the lower powers on finitely many real points

The polynomial half of `BlockFlips.lean` (Tom, 2026-12-28: "Wire it"). `T` is a finite set of real nodes `t j` with positive weights `μ j`, more than `k` of them, and `P` a nonzero polynomial of degree
at most `k` with `∑ μ_j P(t_j) q(t_j) = 0` for every `q` of degree below `k` (`Orth`).

* **`no_nonneg_factor`**: `P` is never `h · q` with `h ≥ 0` on the nodes and `q` of degree below `k`. Then `∑ μ h q²` would be `0`, and `P` would vanish at every node. The rest is this one line with
  five choices of `h`:
* `orth_natDegree` (`h = 1`): the degree is exactly `k`. `orth_no_complex` (`h = |x − z|²`): no root off the real line. `orth_nodup` (`h = (x − r)²`): no double root. `orth_below`, `orth_above`
  (`h = ±(x − r)`): every root has a node on each side. **`orth_between`** (`h = (x − r)(x − r')`): between two roots there is a node.
* `orth_card_roots`: so `P` has `k` real roots, all different.
* **`quadrature`**: if the monic polynomial with the `k + 1` roots `S` is orthogonal to the degrees below `k`, then every polynomial of degree at most `2k` has the same weighted sum over the nodes as over `S`, with
  the weights `lam`; `lam_pos`: those weights are positive.

**What is classical.** All of it: the zeros of orthogonal polynomials (Chebyshev, Markov, Stieltjes) and Radau's rule of 1880. Mathlib at this pin has neither, and the tree had the Hankel matrices without the polynomials.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ArkaniHamedJoin

open Polynomial Finset

variable {ι : Type*} {k : ℕ} {T : Finset ι} {t μ : ι → ℝ} {P : ℝ[X]}

/-- `P` is orthogonal to every polynomial of degree below `k`, for the weights `μ` at the nodes `t`. -/
def Orth (T : Finset ι) (t μ : ι → ℝ) (k : ℕ) (P : ℝ[X]) : Prop :=
  ∀ q : ℝ[X], q.degree < k → ∑ j ∈ T, μ j * (P.eval (t j) * q.eval (t j)) = 0

theorem eq_zero_of_nodes (ht : Function.Injective t) (hdeg : P.natDegree < T.card) (h : ∀ j ∈ T, P.eval (t j) = 0) : P = 0 := by
  classical
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (T.image t) (fun x hx => ?_) (by rwa [Finset.card_image_of_injective _ ht])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact h j hj

/-- **The one line behind the rest**: an orthogonal polynomial has no factor that is nonnegative on the nodes and leaves a degree below `k`. -/
theorem no_nonneg_factor (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P)
    {h q : ℝ[X]} (hf : P = h * q) (hq : q.degree < k) (hh : ∀ j ∈ T, 0 ≤ h.eval (t j)) : False := by
  have h1 : ∀ j ∈ T, μ j * (P.eval (t j) * q.eval (t j)) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j hj => ?_).1 (ho q hq)
    rw [hf, eval_mul, show h.eval (t j) * q.eval (t j) * q.eval (t j) = h.eval (t j) * q.eval (t j) ^ 2 by ring]
    exact mul_nonneg (hμ j hj).le (mul_nonneg (hh j hj) (sq_nonneg _))
  refine hP (eq_zero_of_nodes ht (hdeg.trans_lt hT) fun j hj => ?_)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 (h1 j hj)).resolve_left (hμ j hj).ne') with h2 | h2
  · exact h2
  · rw [hf, eval_mul, h2, mul_zero]

theorem factor_degree (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) {h q : ℝ[X]} (hf : P = h * q) (hh : 0 < h.natDegree) : q.degree < k := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hP (by rw [hf, mul_zero])
  rw [← natDegree_lt_iff_degree_lt hq0]
  have h1 := natDegree_mul hh0 hq0
  rw [← hf] at h1
  omega

/-- The degree is exactly `k`. -/
theorem orth_natDegree (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P) :
    P.natDegree = k := by
  by_contra hne
  refine no_nonneg_factor ht hμ hT hP hdeg ho (one_mul P).symm ((natDegree_lt_iff_degree_lt hP).1 (by omega)) fun j _ => ?_
  simp

/-- No root off the real line. -/
theorem orth_no_complex (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P)
    {z : ℂ} (hz : aeval z P = 0) : z.im = 0 := by
  by_contra him
  obtain ⟨q, hq⟩ := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hz him
  refine no_nonneg_factor ht hμ hT hP hdeg ho hq (factor_degree hP hdeg hq ?_) fun j _ => ?_
  · have : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by compute_degree!
    omega
  · have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, h1]
    nlinarith [sq_nonneg (t j - z.re), sq_nonneg z.im]

/-- No double root. -/
theorem orth_nodup (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P) :
    P.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro r
  by_contra hr
  rw [count_roots] at hr
  obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff hP).1 (show 2 ≤ rootMultiplicity r P by omega)
  refine no_nonneg_factor ht hμ hT hP hdeg ho hq (factor_degree hP hdeg hq ?_) fun j _ => ?_
  · rw [natDegree_pow, natDegree_X_sub_C]
    norm_num
  · rw [eval_pow]
    exact sq_nonneg _

/-- Every root has a node below it. -/
theorem orth_below (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P)
    {r : ℝ} (hr : P.eval r = 0) : ∃ j ∈ T, t j < r := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
  refine no_nonneg_factor ht hμ hT hP hdeg ho hq (factor_degree hP hdeg hq (by rw [natDegree_X_sub_C]; exact one_pos)) fun j hj => ?_
  rw [eval_sub, eval_X, eval_C]
  exact sub_nonneg.2 (hc j hj)

/-- Every root has a node above it. -/
theorem orth_above (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P)
    {r : ℝ} (hr : P.eval r = 0) : ∃ j ∈ T, r < t j := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
  have hq' : P = -(X - C r) * -q := by rw [neg_mul_neg]; exact hq
  refine no_nonneg_factor ht hμ hT hP hdeg ho hq' (factor_degree hP hdeg hq' (by rw [natDegree_neg, natDegree_X_sub_C]; exact one_pos)) fun j hj => ?_
  rw [eval_neg, eval_sub, eval_X, eval_C, neg_sub]
  exact sub_nonneg.2 (hc j hj)

/-- **Between two roots there is a node.** -/
theorem orth_between (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P)
    {r r' : ℝ} (hr : P.eval r = 0) (hr' : P.eval r' = 0) (hlt : r < r') : ∃ j ∈ T, r < t j ∧ t j < r' := by
  by_contra hc
  push Not at hc
  obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.2 hr
  have h1 : q₁.eval r' = 0 := by
    rw [hq₁, eval_mul, eval_sub, eval_X, eval_C] at hr'
    exact (mul_eq_zero.1 hr').resolve_left (sub_pos.2 hlt).ne'
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 h1
  have hf : P = (X - C r) * (X - C r') * q := by rw [mul_assoc, ← hq, ← hq₁]
  refine no_nonneg_factor ht hμ hT hP hdeg ho hf (factor_degree hP hdeg hf ?_) fun j hj => ?_
  · rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero r'), natDegree_X_sub_C, natDegree_X_sub_C]
    norm_num
  · simp only [eval_mul, eval_sub, eval_X, eval_C]
    rcases le_or_gt (t j) r with h2 | h2
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h3 := hc j hj h2
      exact mul_nonneg (by linarith) (by linarith)

/-- **`k` real roots.** -/
theorem orth_card_roots (ht : Function.Injective t) (hμ : ∀ j ∈ T, 0 < μ j) (hT : k < T.card) (hP : P ≠ 0) (hdeg : P.natDegree ≤ k) (ho : Orth T t μ k P) :
    P.roots.card = k := by
  obtain ⟨q, hq, hcard, hroots⟩ := exists_prod_multiset_X_sub_C_mul P
  have hk := orth_natDegree ht hμ hT hP hdeg ho
  suffices h0 : q.natDegree = 0 by omega
  by_contra hne
  have hqd : q.degree ≠ 0 := fun h => hne (natDegree_eq_of_degree_eq_some h)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hqd
  have hzP : aeval z P = 0 := by rw [← hq, map_mul, hz, mul_zero]
  have him := orth_no_complex ht hμ hT hP hdeg ho hzP
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hne
  have hre : q.eval z.re = 0 := by
    rw [hzr] at hz
    have h2 : aeval (z.re : ℂ) q = ((q.eval z.re : ℝ) : ℂ) := by
      rw [show ((z.re : ℝ) : ℂ) = algebraMap ℝ ℂ z.re from rfl, aeval_algebraMap_apply]
      simp
    rw [h2] at hz
    exact_mod_cast hz
  have : z.re ∈ q.roots := (mem_roots hq0).2 hre
  rw [hroots] at this
  exact absurd this (Multiset.notMem_zero _)

/-! ## The same weighted sums from `k + 1` points -/

/-- The weight of the root `x`: the weighted sum over the nodes of Lagrange's polynomial of `x` in `S`. -/
def lam (T : Finset ι) (t w : ι → ℝ) (S : Finset ℝ) (x : ℝ) : ℝ := ∑ j ∈ T, w j * (Lagrange.basis S id x).eval (t j)

/-- **`k + 1` points in place of all the nodes**: if the monic polynomial with the roots `S` is orthogonal to the degrees below `k`, every polynomial of degree at most `2k` has the same weighted sum over
the nodes as over `S`. -/
theorem quadrature {w : ι → ℝ} {S : Finset ℝ} (hS : S.card = k + 1) (ho : Orth T t w k (Lagrange.nodal S id)) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * k) :
    ∑ j ∈ T, w j * p.eval (t j) = ∑ x ∈ S, lam T t w S x * p.eval x := by
  classical
  set N := Lagrange.nodal S id with hN
  have hmon : N.Monic := Lagrange.nodal_monic
  have hNd : N.natDegree = k + 1 := by rw [hN, Lagrange.natDegree_nodal, hS]
  have hdiv := modByMonic_add_div p N
  have hqd : (p /ₘ N).degree < k := by
    by_cases h0 : p /ₘ N = 0
    · rw [h0, degree_zero]
      exact WithBot.bot_lt_coe k
    · have h1 : ¬ p.degree < N.degree := fun h => h0 ((divByMonic_eq_zero_iff hmon).2 h)
      have hp0 : p ≠ 0 := by
        rintro rfl
        simp at h0
      have h2 : N.natDegree ≤ p.natDegree := by
        rw [degree_eq_natDegree hp0, degree_eq_natDegree hmon.ne_zero] at h1
        exact_mod_cast not_lt.1 h1
      rw [← natDegree_lt_iff_degree_lt h0, natDegree_divByMonic p hmon]
      omega
  have hr : (p %ₘ N) = Lagrange.interpolate S id fun x => p.eval x := by
    refine Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn ?_ fun x hx => ?_
    · rw [hS, ← hNd, ← degree_eq_natDegree hmon.ne_zero]
      exact degree_modByMonic_lt p hmon
    · have h3 : N.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
      have h4 := congrArg (eval x) hdiv
      rw [eval_add, eval_mul, h3, zero_mul, add_zero] at h4
      exact h4
  calc ∑ j ∈ T, w j * p.eval (t j) = ∑ j ∈ T, (w j * (p %ₘ N).eval (t j) + w j * (N.eval (t j) * (p /ₘ N).eval (t j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, ← eval_mul, ← eval_add, hdiv]
    _ = ∑ j ∈ T, w j * (p %ₘ N).eval (t j) := by rw [Finset.sum_add_distrib, ho _ hqd, add_zero]
    _ = ∑ j ∈ T, ∑ x ∈ S, w j * (Lagrange.basis S id x).eval (t j) * p.eval x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hr, Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [eval_mul, eval_C]
        ring
    _ = ∑ x ∈ S, lam T t w S x * p.eval x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lam, Finset.sum_mul]

/-- The weights are positive. -/
theorem lam_pos (ht : Function.Injective t) {w : ι → ℝ} (hw : ∀ j ∈ T, 0 < w j) (hT : k < T.card) {S : Finset ℝ} (hS : S.card = k + 1)
    (ho : Orth T t w k (Lagrange.nodal S id)) {x : ℝ} (hx : x ∈ S) : 0 < lam T t w S x := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) S := Function.injective_id.injOn
  have hbd : (Lagrange.basis S id x).natDegree = k := by rw [Lagrange.natDegree_basis hinj hx, hS]; rfl
  have h1 := quadrature hS ho (p := Lagrange.basis S id x ^ 2) (natDegree_pow_le.trans (by rw [hbd]))
  have h2 : ∑ y ∈ S, lam T t w S y * (Lagrange.basis S id x ^ 2).eval y = lam T t w S x := by
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hne => ?_]
    · have := Lagrange.eval_basis_self hinj hx
      simp only [id] at this
      rw [eval_pow, this]
      ring
    · have := Lagrange.eval_basis_of_ne (v := (id : ℝ → ℝ)) (Ne.symm hne) hy
      simp only [id] at this
      rw [eval_pow, this]
      ring
  rw [← h2, ← h1]
  have hnn : ∀ j ∈ T, 0 ≤ w j * (Lagrange.basis S id x ^ 2).eval (t j) := fun j hj => by
    rw [eval_pow]
    exact mul_nonneg (hw j hj).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) fun h0 => ?_
  refine Lagrange.basis_ne_zero hinj hx (eq_zero_of_nodes ht (T := T) (by rw [hbd]; exact hT) fun j hj => ?_)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm j hj
  rw [eval_pow] at h3
  exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h3).resolve_left (hw j hj).ne')

end RH.ArkaniHamedJoin

#print axioms RH.ArkaniHamedJoin.no_nonneg_factor
#print axioms RH.ArkaniHamedJoin.orth_between
#print axioms RH.ArkaniHamedJoin.orth_card_roots
#print axioms RH.ArkaniHamedJoin.quadrature
#print axioms RH.ArkaniHamedJoin.lam_pos
