import Mathlib

/-!
# No extremal Myers–Perry hole has a spin switched off

Tom, 2027-01-02: "there was a lot of little nuggets". Reader A, item 6 (`intake/raw/plans_2027-01-01/fresh_start_second/reader_A.md`),
extending the tree's `RH.ThesisCh4.extremal_ratio` (`Dec31/ThesisCh4/Substrate.lean:38`) from equal spins to any spins.

The horizon function of a Myers–Perry hole with spins `a₁, …, a_N` is `X(r) = ∏ᵢ (r² + aᵢ²) − μ rᵖ`, with `p = 1` in even
dimension and `p = 2` in odd; the hole is extremal when `X` has a double root `r > 0`.

* **`extremal_spins_on`**: if `X(r) = X′(r) = 0` at `r > 0`, with `p = 1`, or `p = 2` and `N ≥ 2`, then every `aᵢ ≠ 0`. With a spin
  off, the factor `r²` makes `X′(r) > 0` at the root: `r Q(r) + (≥ 0)` for `p = 1`, and a sum of positive terms for `p = 2`.

So an extremal hole turns in every one of its planes. (With `p = 2` and `N = 1`, the five-dimensional hole with its one spin off is
`r²(1 − μ)`, a double root at every `r` when `μ = 1`: that case is excluded, as it must be.)
-/

set_option autoImplicit false

namespace RH.FreshNuggets

open Finset

/-- The derivative of `∏ᵢ (r² + aᵢ²)`, written out. -/
def prodDeriv {N : ℕ} (a : Fin N → ℝ) (r : ℝ) : ℝ := ∑ i, 2 * r * ∏ j ∈ univ.erase i, (r ^ 2 + a j ^ 2)

theorem hasDerivAt_prod {N : ℕ} (a : Fin N → ℝ) (r : ℝ) :
    HasDerivAt (fun r => ∏ i, (r ^ 2 + a i ^ 2)) (prodDeriv a r) r := by
  have h := HasDerivAt.finset_prod (u := univ) (f := fun i r => r ^ 2 + a i ^ 2) (f' := fun _ => 2 * r) (x := r)
    fun i _ => by simpa using ((hasDerivAt_pow 2 r).add_const (a i ^ 2))
  have hf : (∏ i, fun r : ℝ => r ^ 2 + a i ^ 2) = fun r => ∏ i, (r ^ 2 + a i ^ 2) := by
    funext r; rw [Finset.prod_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  unfold prodDeriv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

/-- **No extremal hole has a spin switched off.** -/
theorem extremal_spins_on {N p : ℕ} (hp : p = 1 ∨ (p = 2 ∧ 2 ≤ N)) (a : Fin N → ℝ) {r μ : ℝ} (hr : 0 < r)
    (hX : ∏ i, (r ^ 2 + a i ^ 2) - μ * r ^ p = 0)
    (hX' : prodDeriv a r - μ * p * r ^ (p - 1) = 0) : ∀ k, a k ≠ 0 := by
  intro k hk
  set Q := ∏ j ∈ univ.erase k, (r ^ 2 + a j ^ 2) with hQ
  have hQpos : 0 < Q := Finset.prod_pos fun j _ => by positivity
  have hprod : ∏ i, (r ^ 2 + a i ^ 2) = r ^ 2 * Q := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ k), hk]
    ring
  have hterm : ∀ i ∈ univ.erase k, 0 < 2 * r * ∏ j ∈ univ.erase i, (r ^ 2 + a j ^ 2) := fun i _ => by
    have : 0 < ∏ j ∈ univ.erase i, (r ^ 2 + a j ^ 2) := Finset.prod_pos fun j _ => by
      rcases eq_or_ne j k with rfl | h
      · rw [hk]; positivity
      · positivity
    positivity
  set S := ∑ i ∈ univ.erase k, 2 * r * ∏ j ∈ univ.erase i, (r ^ 2 + a j ^ 2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi => (hterm i hi).le
  have hderiv : prodDeriv a r = 2 * r * Q + S := by
    unfold prodDeriv
    rw [← Finset.add_sum_erase univ _ (mem_univ k)]
  rcases hp with rfl | ⟨rfl, hN⟩
  · -- `p = 1`: `μ = rQ`, and `X′ = rQ + S > 0`
    have hμ : μ = r * Q := by
      have : r * (r * Q - μ) = 0 := by rw [hprod] at hX; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hr.ne'
      · linarith
    rw [hderiv, hμ] at hX'
    norm_num at hX'
    nlinarith [mul_pos hr hQpos]
  · -- `p = 2`: `μ = Q`, and `X′ = S > 0` since another plane turns
    have hμ : μ = Q := by
      have : r ^ 2 * (Q - μ) = 0 := by rw [hprod] at hX; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    have hne : (univ.erase k).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ k := by
        by_contra h
        push_neg at h
        have : Fintype.card (Fin N) ≤ 1 := Fintype.card_le_one_iff.2 fun x y => (h x).trans (h y).symm
        simp at this
        omega
      exact ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
    have hSpos : 0 < S := Finset.sum_pos hterm hne
    rw [hderiv, hμ] at hX'
    norm_num at hX'
    linarith

end RH.FreshNuggets
