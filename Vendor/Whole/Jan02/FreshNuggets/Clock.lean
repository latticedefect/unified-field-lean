import Mathlib

/-!
# The clock of the network: the network beats as one, and falls back at the rate of Ramanujan's gap

Tom, 2027-01-02: "there was a lot of little nuggets". Reader B, N4 (`intake/raw/plans_2027-01-01/fresh_start_second/reader_B.md`).

On a network with step matrix `B` whose rows sum to `q + 1` (the tree's Hecke networks at every prime level, `ward`), put a clock on
each place with the Kuramoto–Sakaguchi coupling `θᵢ′ = K Σⱼ Bᵢⱼ sin(θⱼ − θᵢ − α)`.

* **`clock_sync`**: all the clocks together, `θᵢ(t) = θ₀ − (q + 1) K sin α · t`, is a solution: the network runs slow by the lag `α`.
* **`clock_linear`**: about any common phase the flow's derivative along `w` is `K cos α (Bw − (q + 1) w)`.
* **`clock_decay`**: so a wave `w` of `B` with value `λ` falls back at the rate `K cos α (q + 1 − λ)`, and when `λ ≤ 2√q`
  (Ramanujan's bound, the tree's `RH.FltInputs.ramanujan_every_level`) that rate is at least `K cos α (√q − 1)²`.

The slowest return of the clocks to beating together is Ramanujan's gap `(√q − 1)²`, the same that bounds the lattice's mass gap
(`RH.ThesisCh9.tower_gap`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreshNuggets

open Real Matrix Finset

variable {n : Type*} [Fintype n]

/-- The Kuramoto–Sakaguchi flow on the network `B`. -/
def kuramoto (K α : ℝ) (B : Matrix n n ℝ) (θ : n → ℝ) (i : n) : ℝ := K * ∑ j, B i j * sin (θ j - θ i - α)

/-- **The network beats as one**: `θᵢ(t) = θ₀ − (q + 1) K sin α · t` solves the flow when the rows of `B` sum to `q + 1`. -/
theorem clock_sync (K α q θ₀ : ℝ) (B : Matrix n n ℝ) (hB : ∀ i, ∑ j, B i j = q + 1) (t : ℝ) (i : n) :
    HasDerivAt (fun t => θ₀ - (q + 1) * K * sin α * t)
      (kuramoto K α B (fun _ => θ₀ - (q + 1) * K * sin α * t) i) t := by
  have h := ((hasDerivAt_id' t).const_mul ((q + 1) * K * sin α)).const_sub θ₀
  have e : kuramoto K α B (fun _ => θ₀ - (q + 1) * K * sin α * t) i = -((q + 1) * K * sin α * 1) := by
    simp only [kuramoto, sub_self, zero_sub, sin_neg, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hB i]
    ring
  rw [e]
  exact h

/-- **The flow about a common phase**: its derivative along `w` is `K cos α ((Bw)ᵢ − (Σⱼ Bᵢⱼ) wᵢ)`. -/
theorem clock_linear (K α c : ℝ) (B : Matrix n n ℝ) (w : n → ℝ) (i : n) :
    HasDerivAt (fun s => kuramoto K α B (fun j => c + s * w j) i) (K * cos α * ((B *ᵥ w) i - (∑ j, B i j) * w i)) 0 := by
  have hj : ∀ j, HasDerivAt (fun s => B i j * sin (c + s * w j - (c + s * w i) - α))
      (B i j * (cos (c + 0 * w j - (c + 0 * w i) - α) * (w j - w i))) 0 := fun j => by
    have h1 : HasDerivAt (fun s : ℝ => c + s * w j - (c + s * w i) - α) (w j - w i) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add c).sub (((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add c)
      simpa using this.sub_const α
    exact (h1.sin).const_mul (B i j)
  have hs := HasDerivAt.sum (u := univ) fun j _ => hj j
  have hf : (∑ j ∈ univ, fun s => B i j * sin (c + s * w j - (c + s * w i) - α)) =
      fun s => ∑ j, B i j * sin (c + s * w j - (c + s * w i) - α) := by
    funext s; rw [Finset.sum_apply]
  rw [hf] at hs
  unfold kuramoto
  refine (hs.const_mul K).congr_deriv ?_
  simp only [zero_mul, add_zero, sub_self, zero_sub, cos_neg]
  rw [show (B *ᵥ w) i = ∑ j, B i j * w j from rfl, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The clocks fall back at the rate of Ramanujan's gap.** For a wave `Bw = λw`, the flow along `w` is `−K cos α (q + 1 − λ) w`;
with `λ ≤ 2√q` and `q ≥ 0` the rate `q + 1 − λ` is at least `(√q − 1)²`. -/
theorem clock_decay (K α c q lam : ℝ) (B : Matrix n n ℝ) (hB : ∀ i, ∑ j, B i j = q + 1) (w : n → ℝ)
    (hw : B *ᵥ w = lam • w) (i : n) :
    HasDerivAt (fun s => kuramoto K α B (fun j => c + s * w j) i) (-(K * cos α * (q + 1 - lam) * w i)) 0 ∧
      (0 ≤ q → lam ≤ 2 * √q → (√q - 1) ^ 2 ≤ q + 1 - lam) := by
  refine ⟨?_, fun hq hl => ?_⟩
  · refine (clock_linear K α c B w i).congr_deriv ?_
    rw [hw, hB i, Pi.smul_apply, smul_eq_mul]
    ring
  · have hs := sq_sqrt hq
    nlinarith

end RH.FreshNuggets

end
