import Mathlib

/-!
# The sums of powers, from the second on, give every value that is not zero, with its multiplicity

First file of `ShortCounts`. No hypothesis. For infinitely many values `z i`, each with a multiplicity `c i`, and `Σ c z²` absolutely convergent.

OpenAI (*Spectral determinants and the zeros of completed L-functions*, §19.1) reads the values off the poles of `Σ b_n w^(n−2)`. Here it is by testing with polynomials: `(x/λ)^k q(x)`, with `q` zero at the finitely many other values that are not smaller than `λ`, tends to `q(λ)` at `λ` and to `0` at every other value (`fiber_limit`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShortCounts

open Filter Topology Polynomial

variable {ι κ : Type*} {c : ι → ℕ} {z : ι → ℂ} {b : ℕ → ℂ}

theorem large_finite (hs : Summable fun i => (c i : ℂ) * z i ^ 2) {r : ℝ} (hr : 0 < r) : {i | c i ≠ 0 ∧ r ≤ ‖z i‖}.Finite := by
  have h := hs.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0 : ℝ) < r ^ 2 by positivity))
  refine (show {i | ¬‖(c i : ℂ) * z i ^ 2‖ < r ^ 2}.Finite from h).subset fun i hi => ?_
  have h1 : (1 : ℝ) ≤ c i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi.1
  have h2 : r ^ 2 ≤ ‖z i‖ ^ 2 := pow_le_pow_left₀ hr.le hi.2 2
  show ¬‖(c i : ℂ) * z i ^ 2‖ < r ^ 2
  rw [not_lt, norm_mul, norm_pow, Complex.norm_natCast]
  nlinarith [sq_nonneg ‖z i‖]

/-- The sums against every polynomial. -/
theorem poly_sum (h : ∀ n, HasSum (fun i => (c i : ℂ) * z i ^ (n + 2)) (b n)) (P : ℂ[X]) : HasSum (fun i => (c i : ℂ) * z i ^ 2 * P.eval (z i)) (∑ n ∈ P.support, P.coeff n * b n) := by
  have e : (fun i => (c i : ℂ) * z i ^ 2 * P.eval (z i)) = fun i => ∑ n ∈ P.support, P.coeff n * ((c i : ℂ) * z i ^ (n + 2)) := funext fun i => by
    rw [eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  exact hasSum_sum fun n _ => (h n).mul_left (P.coeff n)

/-- The test at `l`. -/
def probe (l : ℂ) (F : Finset ℂ) (k : ℕ) : ℂ[X] := (C l⁻¹ * X) ^ k * ∏ w ∈ F, (X - C w)

theorem probe_eval (l : ℂ) (F : Finset ℂ) (k : ℕ) (x : ℂ) : (probe l F k).eval x = (l⁻¹ * x) ^ k * ∏ w ∈ F, (x - w) := by
  simp [probe, eval_prod]

/-- **The tests single out the value `l`.** -/
theorem fiber_limit (hs : Summable fun i => (c i : ℂ) * z i ^ 2) {l : ℂ} (hl : l ≠ 0) {F : Finset ℂ} (hF : ∀ i, c i ≠ 0 → ‖l‖ ≤ ‖z i‖ → z i ≠ l → z i ∈ F) :
    Tendsto (fun k => ∑' i, (c i : ℂ) * z i ^ 2 * (probe l F k).eval (z i)) atTop (𝓝 (∑' i, (if z i = l then (c i : ℂ) else 0) * (l ^ 2 * ∏ w ∈ F, (l - w)))) := by
  have hl' : 0 < ‖l‖ := norm_pos_iff.2 hl
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ‖l‖).exists_bound_of_continuousOn (f := fun x : ℂ => ∏ w ∈ F, (x - w)) (by fun_prop)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖(c i : ℂ) * z i ^ 2‖ * B) (hs.norm.mul_right B) (fun i => ?_) (Eventually.of_forall fun k i => ?_)
  · simp only [probe_eval]
    by_cases hc : c i = 0
    · simp [hc]
    by_cases hi : z i = l
    · rw [if_pos hi, hi, inv_mul_cancel₀ hl]; simp only [one_pow, one_mul, mul_assoc]; exact tendsto_const_nhds
    rw [if_neg hi, zero_mul]
    by_cases hn : ‖l‖ ≤ ‖z i‖
    · rw [Finset.prod_eq_zero (hF i hc hn hi) (sub_self _)]; simp
    · have h1 : ‖l⁻¹ * z i‖ < 1 := by rw [norm_mul, norm_inv, inv_mul_lt_one₀ hl']; exact not_le.1 hn
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const (∏ w ∈ F, (z i - w))).const_mul ((c i : ℂ) * z i ^ 2)
  · rw [norm_mul]
    by_cases hc : c i = 0
    · simp [hc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [probe_eval, norm_mul, norm_pow]
    by_cases hn : ‖z i‖ ≤ ‖l‖
    · have h1 : ‖l⁻¹ * z i‖ ≤ 1 := by rw [norm_mul, norm_inv, inv_mul_le_one₀ hl']; exact hn
      calc _ ≤ 1 * B := mul_le_mul (pow_le_one₀ (norm_nonneg _) h1) (hB _ (by simpa using hn)) (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · have hz : z i ≠ l := fun e => hn (by rw [e])
      rw [Finset.prod_eq_zero (hF i hc (not_le.1 hn).le hz) (sub_self _), norm_zero, mul_zero]; exact hB0

/-- **Two families with the same sums of `n`-th powers for every `n ≥ 2` have every value that is not zero the same number of times.** -/
theorem same_values {c' : κ → ℕ} {z' : κ → ℂ} (h : ∀ n, HasSum (fun i => (c i : ℂ) * z i ^ (n + 2)) (b n)) (h' : ∀ n, HasSum (fun i => (c' i : ℂ) * z' i ^ (n + 2)) (b n)) {l : ℂ} (hl : l ≠ 0) :
    ∑' i, (if z i = l then (c i : ℂ) else 0) = ∑' i, if z' i = l then (c' i : ℂ) else 0 := by
  classical
  have hs := (h 0).summable
  have hs' := (h' 0).summable
  have hl' : 0 < ‖l‖ := norm_pos_iff.2 hl
  let F : Finset ℂ := ((large_finite hs hl').toFinset.image z ∪ (large_finite hs' hl').toFinset.image z').erase l
  have hF : ∀ i, c i ≠ 0 → ‖l‖ ≤ ‖z i‖ → z i ≠ l → z i ∈ F := fun i h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((large_finite hs hl').mem_toFinset.2 ⟨h1, h2⟩))⟩
  have hF' : ∀ i, c' i ≠ 0 → ‖l‖ ≤ ‖z' i‖ → z' i ≠ l → z' i ∈ F := fun i h1 h2 h3 =>
    Finset.mem_erase.2 ⟨h3, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((large_finite hs' hl').mem_toFinset.2 ⟨h1, h2⟩))⟩
  have t1 := fiber_limit hs hl hF
  have t2 := fiber_limit hs' hl hF'
  simp only [(poly_sum h _).tsum_eq] at t1
  simp only [(poly_sum h' _).tsum_eq] at t2
  have e := tendsto_nhds_unique t1 t2
  rw [tsum_mul_right, tsum_mul_right] at e
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hl) (Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 fun e' => ?_)) e
  exact (Finset.mem_erase.1 hw).1 e'.symm

/-- And no value is there that the other does not have. -/
theorem value_mem {c' : κ → ℕ} {z' : κ → ℂ} (h : ∀ n, HasSum (fun i => (c i : ℂ) * z i ^ (n + 2)) (b n)) (h' : ∀ n, HasSum (fun i => (c' i : ℂ) * z' i ^ (n + 2)) (b n)) {j : κ} (hj : c' j ≠ 0) (hz : z' j ≠ 0) : ∃ i, z i = z' j := by
  classical
  by_contra hc
  push Not at hc
  have e := same_values h h' hz
  simp only [hc, if_false, tsum_zero] at e
  have hfin := large_finite (h' 0).summable (norm_pos_iff.2 hz)
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    by_cases h1 : z' i = z' j
    · rw [if_pos h1]
      by_contra h2
      exact hi (hfin.mem_toFinset.2 ⟨by exact_mod_cast h2, by rw [h1]⟩)
    · rw [if_neg h1]] at e
  have e' : ∑ i ∈ hfin.toFinset, (if z' i = z' j then c' i else 0) = 0 := by
    have : ((∑ i ∈ hfin.toFinset, (if z' i = z' j then c' i else 0) : ℕ) : ℂ) = 0 := by push_cast; exact e.symm
    exact_mod_cast this
  have h3 := Finset.sum_eq_zero_iff.1 e' j (hfin.mem_toFinset.2 ⟨hj, le_rfl⟩)
  rw [if_pos rfl] at h3
  exact hj h3

end RH.ShortCounts

#print axioms RH.ShortCounts.same_values
#print axioms RH.ShortCounts.value_mem
