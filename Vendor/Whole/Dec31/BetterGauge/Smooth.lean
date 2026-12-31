import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NoncommRing

/-!
# A lazy walk smooths, and a twist kills what is left

Tom, 2026-12-31: "Build it". Section 6 of `BETTER_GAUGE.md` needs the size, from bounded fields to bounded fields, of the inverse `G` of the wave operator `∑_μ (2 − T_μ − T_μ⁻¹)`, of `G ∇` and of `∇ G ∇`. They follow from one property of an isometry `T`, with no sum over waves.

* `cb_le`: the middle binomial coefficient is at most `4ⁿ/√(2n+1)`.
* **`dif_half`**: `‖(1 − T) ((1 + T)/2)²ⁿ‖ ≤ 2/√(2n+1)`: the coefficients of the powers rise to the middle one and fall again, so their changes add to twice the middle one.
* **`dif_Q`**: for the walk `Q = ¼ ∑_μ (2 + T_μ + T_μ⁻¹)/4` in four commuting directions, `‖(1 − T_μ) Qⁿ‖ ≤ 4/√(n+1)`.
* **`Q_small`**: if `T_νˡ = −1` for one direction, then `‖Qⁿ‖ ≤ 2l/√(n+1)`: at most `½` after `16 l²` steps.
* **`green_sup`**, **`green_div`**, **`green_two`**: so if `∑_μ (2 − T_μ − T_μ⁻¹) ω` is `g`, `(1 − T_μ) g`, `(1 − T_μ)(1 − T_ν) g`, then `‖ω‖` is at most `2l²`, `4l`, `4 (1 + log 16l²)` times `‖g‖`.

**Triviality check.** The three rates are those of the lattice wave operator with a gap `1/l²` in four dimensions. That they hold in the supremum norm, where there is no orthogonality to use, is the content.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Finset Real

/-! ## The middle binomial coefficient -/

/-- The middle binomial coefficient over `4ⁿ`. -/
def cb (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem cb_pos (n : ℕ) : 0 < cb n := div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem cb_succ (n : ℕ) : cb (n + 1) = cb n * ((2 * n + 1) / (2 * n + 2)) := by
  have h : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold cb
  have h1 : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by rw [eq_div_iff (by positivity)]; linarith
  rw [h1, pow_succ]; field_simp; ring

theorem cb_sq (n : ℕ) : cb n ^ 2 * (2 * n + 1) ≤ 1 := by
  induction n with
  | zero => simp [cb]
  | succ n ih =>
    have h1 : cb (n + 1) ^ 2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) = cb n ^ 2 * (2 * n + 1) * ((2 * n + 1) * (2 * n + 3) / (2 * n + 2) ^ 2) := by
      rw [cb_succ]; push_cast; field_simp; ring
    have h2 : ((2 * n + 1) * (2 * n + 3) / (2 * n + 2) ^ 2 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    rw [h1]
    exact mul_le_one₀ ih (by positivity) h2

theorem cb_le (n : ℕ) : cb n ≤ 1 / √(2 * n + 1) := by
  rw [le_div_iff₀ (sqrt_pos.2 (by positivity))]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, sq_sqrt (by positivity), one_pow]; exact cb_sq n

theorem two_cb_le (n : ℕ) : 2 * cb n ≤ 2 / √(n + 1) := by
  have h : 1 / √(2 * n + 1) ≤ 1 / √((n : ℝ) + 1) := one_div_le_one_div_of_le (sqrt_pos.2 (by positivity)) (sqrt_le_sqrt (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
  calc 2 * cb n ≤ 2 * (1 / √(n + 1)) := by linarith [cb_le n]
    _ = _ := by ring

/-- The binomial weights. -/
def bw (n k : ℕ) : ℝ := ((2 * n).choose k : ℝ) / 4 ^ n

theorem bw_nonneg (n k : ℕ) : 0 ≤ bw n k := by unfold bw; positivity
theorem bw_mid (n : ℕ) : bw n n = cb n := by unfold bw cb; rw [Nat.centralBinom_eq_two_mul_choose]

theorem bw_up {n k : ℕ} (h : k < n) : bw n k ≤ bw n (k + 1) := by
  unfold bw
  have := Nat.choose_le_succ_of_lt_half_left (r := k) (n := 2 * n) (by omega)
  gcongr

theorem bw_down {n k : ℕ} (h : n ≤ k) : bw n (k + 1) ≤ bw n k := by
  unfold bw
  have h1 := Nat.choose_succ_right_eq (2 * n) k
  have h2 : (2 * n).choose (k + 1) ≤ (2 * n).choose k := by
    by_contra hcon
    push Not at hcon
    have h3 : (2 * n).choose k * (2 * n - k) ≤ (2 * n).choose k * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (2 * n).choose k * (k + 1) < (2 * n).choose (k + 1) * (k + 1) := Nat.mul_lt_mul_of_pos_right hcon (by omega)
    omega
  gcongr

/-- The changes of the weights. -/
def bd (n : ℕ) : ℕ → ℝ
  | 0 => bw n 0
  | k + 1 => bw n (k + 1) - bw n k

theorem sum_up (n : ℕ) : ∀ m ≤ n, ∑ k ∈ range (m + 1), |bd n k| = bw n m := by
  intro m
  induction m with
  | zero => intro _; rw [sum_range_one]; exact abs_of_nonneg (bw_nonneg _ _)
  | succ m ih =>
    intro h
    rw [sum_range_succ, ih (by omega), bd, abs_of_nonneg (sub_nonneg.2 (bw_up (by omega)))]; ring

theorem sum_down (n j : ℕ) : ∑ k ∈ range (n + j + 1), |bd n k| = 2 * bw n n - bw n (n + j) := by
  induction j with
  | zero => rw [add_zero, sum_up n n le_rfl]; ring
  | succ j ih =>
    rw [show n + (j + 1) + 1 = n + j + 1 + 1 by ring, sum_range_succ, ih, bd, abs_of_nonpos (sub_nonpos.2 (bw_down (by omega))), show n + (j + 1) = n + j + 1 by ring]; ring

/-! ## One direction -/

section one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- Half of a step. -/
def half (u : A) : A := (1 / 2 : ℝ) • (1 + u)

theorem pow_le_one' {u : A} (h : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n‖ ≤ 1 := (norm_pow_le u n).trans (pow_le_one₀ (norm_nonneg _) h)

theorem half_le {u : A} (h : ‖u‖ ≤ 1) : ‖half u‖ ≤ 1 := by
  unfold half
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := norm_add_le (1 : A) u
  rw [norm_one] at this
  linarith

theorem half_pow (u : A) (n : ℕ) : half u ^ (2 * n) = ∑ k ∈ range (2 * n + 1), bw n k • u ^ k := by
  unfold half
  rw [smul_pow, add_comm, (Commute.one_right u).add_pow, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  unfold bw
  rw [one_div, inv_pow, pow_mul]; norm_num; ring

theorem abel_sum (u : A) (b d : ℕ → ℝ) (h0 : d 0 = b 0) (h1 : ∀ k, d (k + 1) = b (k + 1) - b k) (M : ℕ) :
    (1 - u) * ∑ k ∈ range (M + 1), b k • u ^ k = ∑ k ∈ range (M + 1), d k • u ^ k - b M • u ^ (M + 1) := by
  induction M with
  | zero => simp [h0, smul_sub]
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ _ (M + 1), h1, sub_mul, one_mul, mul_smul_comm, ← pow_succ', sub_smul]
    abel

/-- **`(1 − u) ((1 + u)/2)²ⁿ` is small.** -/
theorem dif_half {u : A} (h : ‖u‖ ≤ 1) (n : ℕ) : ‖(1 - u) * half u ^ (2 * n)‖ ≤ 2 * cb n := by
  rw [half_pow, abel_sum u (bw n) (bd n) rfl (fun _ => rfl)]
  have h1 : ∀ (c : ℝ) (k : ℕ), ‖c • u ^ k‖ ≤ |c| := fun c k => by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one' h k)
  have h2 := sum_down n n
  rw [show n + n = 2 * n by ring, bw_mid] at h2
  calc _ ≤ ∑ k ∈ range (2 * n + 1), |bd n k| + |bw n (2 * n)| := (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun k _ => h1 _ _)) (h1 _ _))
    _ = _ := by rw [h2, abs_of_nonneg (bw_nonneg _ _)]; ring

/-- One lazy step, forward or back. -/
def lz (u v : A) : A := v * half u ^ 2

theorem lz_eq {u v : A} (h : v * u = 1) : lz u v = (1 / 4 : ℝ) • (2 + u + v) := by
  have e : v * (1 + u) ^ 2 = 2 + u + v := by
    calc v * (1 + u) ^ 2 = v + (v * u) + (v * u) + (v * u) * u := by noncomm_ring
      _ = _ := by rw [h, one_mul, ← one_add_one_eq_two]; abel
  unfold lz half
  rw [smul_pow, mul_smul_comm, e]; norm_num

theorem lz_pow {u v : A} (h : v * u = 1) (h' : u * v = 1) (n : ℕ) : lz u v ^ n = v ^ n * half u ^ (2 * n) := by
  have hc : Commute v (half u) := by
    unfold half
    refine Commute.smul_right ?_ _
    show v * (1 + u) = (1 + u) * v
    rw [mul_add, add_mul, h, h', mul_one, one_mul]
  unfold lz
  rw [(hc.pow_right 2).mul_pow, pow_mul]

theorem lz_le {u v : A} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖lz u v‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hv (norm_nonneg _) (pow_le_one' (half_le hu) 2))

theorem dif_lz {u v : A} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : v * u = 1) (h' : u * v = 1) (n : ℕ) : ‖(1 - u) * lz u v ^ n‖ ≤ 2 / √(n + 1) := by
  have hc : Commute (1 - u) (v ^ n) := by
    refine Commute.pow_right ?_ n
    show (1 - u) * v = v * (1 - u)
    rw [sub_mul, mul_sub, h, h', mul_one, one_mul]
  rw [lz_pow h h', ← mul_assoc, hc.eq, mul_assoc]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' hv n)).trans ((dif_half hu n).trans (two_cb_le n)))

/-- **A twist kills one direction**: if `l` steps are `−1`, then `n` lazy steps have the size `l/√(n+1)`. -/
theorem lz_small {u v : A} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : v * u = 1) (h' : u * v = 1) {l : ℕ} (hl : u ^ l = -1) (n : ℕ) : ‖lz u v ^ n‖ ≤ l / √(n + 1) := by
  have h1 : ∀ j : ℕ, ‖(1 - u ^ j) * lz u v ^ n‖ ≤ j * (2 / √(n + 1)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (1 - u ^ (j + 1)) * lz u v ^ n = (1 - u ^ j) * lz u v ^ n + u ^ j * ((1 - u) * lz u v ^ n) := by rw [pow_succ]; noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add ih ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' hu j)))).trans ?_)
      push_cast; linarith [dif_lz hu hv h h' n]
  have h2 := h1 l
  have e : ‖(1 - -1) * lz u v ^ n‖ = 2 * ‖lz u v ^ n‖ := by
    rw [sub_neg_eq_add, one_add_one_eq_two, two_mul, ← two_smul ℝ, norm_smul]; norm_num
  rw [hl, e] at h2
  have e2 : (l : ℝ) * (2 / √(n + 1)) = 2 * (l / √(n + 1)) := by ring
  linarith

/-- What a lazy step takes away is a second difference. -/
theorem one_sub_lz {u v : A} (h : v * u = 1) : 1 - lz u v = -((1 / 4 : ℝ) • (v * ((1 - u) * (1 - u)))) := by
  have two : (2 : A) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have e : v * ((1 - u) * (1 - u)) = v - (2 : ℝ) • 1 + u := by
    calc v * ((1 - u) * (1 - u)) = v * 1 - v * u - v * u + v * u * u := by simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel
      _ = _ := by rw [h, one_mul, mul_one, ← two, ← one_add_one_eq_two]; abel
  rw [lz_eq h, e, two]; module

/-- The same, after `n` steps: one of the two differences is smoothed. -/
theorem loss_eq {u v : A} (h : v * u = 1) (h' : u * v = 1) (n : ℕ) : lz u v ^ n * (1 - lz u v) = -((1 / 4 : ℝ) • (v * ((1 - u) * lz u v ^ n * (1 - u)))) := by
  have cu : Commute (lz u v) u := by
    rw [lz_eq h]
    refine Commute.smul_left (((Commute.ofNat_left 2 u).add_left (Commute.refl u)).add_left ?_) _
    show v * u = u * v
    rw [h, h']
  have cv : Commute (lz u v) v := by
    rw [lz_eq h]
    refine Commute.smul_left (((Commute.ofNat_left 2 v).add_left ?_).add_left (Commute.refl v)) _
    show u * v = v * u
    rw [h, h']
  have c1 : lz u v ^ n * v = v * lz u v ^ n := (cv.pow_left n).eq
  have c2 : lz u v ^ n * (1 - u) = (1 - u) * lz u v ^ n := ((Commute.one_right _).sub_right (cu.pow_left n)).eq
  rw [one_sub_lz h, mul_neg, mul_smul_comm, ← mul_assoc, c1, mul_assoc, ← mul_assoc (lz u v ^ n), c2]

/-- `∑ C(n,k) 3^{n−k}/(k+1) ≤ 4^{n+1}/(n+1)`. -/
theorem sum_inv (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * 3 ^ (n - k) * (1 / (k + 1)) ≤ 4 ^ (n + 1) / (n + 1) := by
  have h1 : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * 3 ^ (n - k) * (1 / (k + 1)) = 1 / (n + 1) * (((n + 1).choose (k + 1) : ℝ) * 3 ^ (n + 1 - (k + 1))) := fun k _ => by
    have h : ((n : ℝ) + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
    have h2 : (n.choose k : ℝ) = (n + 1).choose (k + 1) * (k + 1) / (n + 1) := by rw [eq_div_iff (by positivity)]; linarith
    rw [h2, Nat.add_sub_add_right]; field_simp
  have h2 := add_pow (1 : ℝ) 3 (n + 1)
  rw [sum_range_succ' _ (n + 1)] at h2
  simp only [one_pow, one_mul, pow_zero] at h2
  rw [sum_congr rfl h1, ← mul_sum]
  have h3 : ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * 3 ^ (n + 1 - (k + 1)) ≤ 4 ^ (n + 1) := by
    have e : ∀ k, ((n + 1).choose (k + 1) : ℝ) * 3 ^ (n + 1 - (k + 1)) = 3 ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) := fun k => mul_comm _ _
    simp only [e]
    norm_num at h2 ⊢
    have h4 : (0 : ℝ) ≤ 3 ^ (n + 1) := by positivity
    linarith
  calc _ ≤ 1 / ((n : ℝ) + 1) * 4 ^ (n + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **A step that goes in one direction a quarter of the time still smooths it.** -/
theorem dif_mix {p r D : A} (hc : Commute p r) (hr : ‖r‖ ≤ 3) (hD : ∀ k : ℕ, ‖D * p ^ k‖ ≤ 2 / √(k + 1)) (n : ℕ) : ‖D * ((1 / 4 : ℝ) • (p + r)) ^ n‖ ≤ 4 / √(n + 1) := by
  set s := √((n : ℝ) + 1) with hs
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = n + 1 := sq_sqrt (by positivity)
  have e : D * ((1 / 4 : ℝ) • (p + r)) ^ n = (1 / 4 : ℝ) ^ n • ∑ k ∈ range (n + 1), (n.choose k : ℝ) • (D * p ^ k * r ^ (n - k)) := by
    rw [smul_pow, mul_smul_comm, hc.add_pow, mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, mul_assoc]
  have h1 : ∀ k ∈ range (n + 1), ‖(n.choose k : ℝ) • (D * p ^ k * r ^ (n - k))‖ ≤ (n.choose k : ℝ) * 3 ^ (n - k) * (s / 2 * (1 / (k + 1)) + 2 / s) := fun k _ => by
    have a1 : ‖r ^ (n - k)‖ ≤ 3 ^ (n - k) := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hr _)
    set y := √((k : ℝ) + 1) with hy
    have hy0 : 0 < y := sqrt_pos.2 (by positivity)
    have hy2 : y ^ 2 = k + 1 := sq_sqrt (by positivity)
    have a2 : 2 / y ≤ s / 2 * (1 / (k + 1)) + 2 / s := by
      rw [← hy2, ← sub_nonneg]
      have : s / 2 * (1 / y ^ 2) + 2 / s - 2 / y = (s - 2 * y) ^ 2 / (2 * s * y ^ 2) := by field_simp; ring
      rw [this]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (n.choose k : ℝ) from Nat.cast_nonneg _)]
    have key : ‖D * p ^ k * r ^ (n - k)‖ ≤ 3 ^ (n - k) * (s / 2 * (1 / (k + 1)) + 2 / s) := calc
      _ ≤ ‖D * p ^ k‖ * ‖r ^ (n - k)‖ := norm_mul_le _ _
      _ ≤ (s / 2 * (1 / (k + 1)) + 2 / s) * 3 ^ (n - k) := mul_le_mul ((hD k).trans a2) a1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) _)).trans (le_of_eq (by ring))
  have h2 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * 3 ^ (n - k) = 4 ^ n := by
    have h := add_pow (1 : ℝ) 3 n
    simp only [one_pow, one_mul] at h
    norm_num at h
    rw [h]; exact sum_congr rfl fun k _ => mul_comm _ _
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h3 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * 3 ^ (n - k) * (s / 2 * (1 / (k + 1)) + 2 / s) = s / 2 * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * 3 ^ (n - k) * (1 / (k + 1)) + 2 / s * 4 ^ n := by
    rw [← h2, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have h4 := (norm_sum_le _ _).trans (sum_le_sum h1)
  rw [h3] at h4
  have h5 := mul_le_mul_of_nonneg_left (sum_inv n) (show 0 ≤ s / 2 by positivity)
  calc _ ≤ (1 / 4 : ℝ) ^ n * (s / 2 * (4 ^ (n + 1) / (n + 1)) + 2 / s * 4 ^ n) := mul_le_mul_of_nonneg_left (h4.trans (by linarith)) (by positivity)
    _ = 4 / s := by rw [← hs2, one_div, inv_pow, pow_succ]; field_simp; ring

end one

/-! ## Four directions -/

section four

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- Four commuting isometries and their inverses. -/
structure Steps (u v : Fin 4 → A) : Prop where
  vu : ∀ μ, v μ * u μ = 1
  uv : ∀ μ, u μ * v μ = 1
  comm : ∀ μ ν, Commute (u μ) (u ν)
  nu : ∀ μ, ‖u μ‖ ≤ 1
  nv : ∀ μ, ‖v μ‖ ≤ 1

variable {u v : Fin 4 → A}

theorem Steps.commv (h : Steps u v) (μ ν : Fin 4) : Commute (u μ) (v ν) := by
  show u μ * v ν = v ν * u μ
  calc u μ * v ν = v ν * u ν * u μ * v ν := by rw [h.vu, one_mul]
    _ = v ν * (u μ * u ν) * v ν := by rw [(h.comm μ ν).eq]; noncomm_ring
    _ = v ν * u μ * (u ν * v ν) := by noncomm_ring
    _ = _ := by rw [h.uv, mul_one]

theorem Steps.commvv (h : Steps u v) (μ ν : Fin 4) : Commute (v μ) (v ν) := by
  show v μ * v ν = v ν * v μ
  calc v μ * v ν = v μ * v ν * (u μ * v μ) := by rw [h.uv, mul_one]
    _ = v μ * (v ν * u μ) * v μ := by noncomm_ring
    _ = v μ * u μ * v ν * v μ := by rw [← (h.commv μ ν).eq]; noncomm_ring
    _ = _ := by rw [h.vu, one_mul]

/-- The walk. -/
def Q (u v : Fin 4 → A) : A := (1 / 4 : ℝ) • ∑ μ, lz (u μ) (v μ)

/-- The wave operator. -/
def wv (u v : Fin 4 → A) : A := ∑ μ, (2 - u μ - v μ)

theorem Steps.lz_comm (h : Steps u v) (μ : Fin 4) {x : A} (h1 : Commute x (u μ)) (h2 : Commute x (v μ)) : Commute x (lz (u μ) (v μ)) := by
  rw [lz_eq (h.vu μ)]
  exact (((Commute.ofNat_right x 2).add_right h1).add_right h2).smul_right _

theorem Steps.comm_Q (h : Steps u v) {x : A} (h1 : ∀ μ, Commute x (u μ)) (h2 : ∀ μ, Commute x (v μ)) : Commute x (Q u v) :=
  (Commute.sum_right _ _ _ fun μ _ => h.lz_comm μ (h1 μ) (h2 μ)).smul_right _

theorem Steps.wv_eq (h : Steps u v) : wv u v = (16 : ℝ) • (1 - Q u v) := by
  have two : (2 : A) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have e : ∀ μ, 2 - u μ - v μ = (4 : ℝ) • (1 - lz (u μ) (v μ)) := fun μ => by rw [lz_eq (h.vu μ), two]; module
  unfold wv Q
  simp only [e, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

theorem Steps.wv_lz (h : Steps u v) : wv u v = ∑ μ, (4 : ℝ) • (1 - lz (u μ) (v μ)) := by
  have two : (2 : A) = (2 : ℝ) • 1 := by rw [two_smul, one_add_one_eq_two]
  exact Finset.sum_congr rfl fun μ _ => by rw [lz_eq (h.vu μ), two]; module

theorem Steps.Q_le (h : Steps u v) : ‖Q u v‖ ≤ 1 := by
  unfold Q
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have h1 : ‖∑ μ, lz (u μ) (v μ)‖ ≤ 4 := (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun μ _ => lz_le (h.nu μ) (h.nv μ)).trans (by simp))
  linarith

/-- **The walk smooths every direction.** -/
theorem Steps.dif_Q (h : Steps u v) (μ : Fin 4) (n : ℕ) : ‖(1 - u μ) * Q u v ^ n‖ ≤ 4 / √(n + 1) := by
  have e : Q u v = (1 / 4 : ℝ) • (lz (u μ) (v μ) + ∑ ν ∈ univ.erase μ, lz (u ν) (v ν)) := by
    unfold Q; congr 1; exact (add_sum_erase univ (fun ν => lz (u ν) (v ν)) (mem_univ μ)).symm
  rw [e]
  refine dif_mix ?_ ?_ (fun k => dif_lz (h.nu μ) (h.nv μ) (h.vu μ) (h.uv μ) k) n
  · refine Commute.sum_right _ _ _ fun ν _ => h.lz_comm ν ?_ ?_
    · exact (h.lz_comm μ (h.comm ν μ) (h.commv ν μ)).symm
    · exact (h.lz_comm μ (h.commv μ ν).symm (h.commvv ν μ)).symm
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun ν _ => lz_le (h.nu ν) (h.nv ν)).trans ?_)
    rw [card_erase_of_mem (mem_univ μ)]; simp

/-- `j` steps in one direction against the walk. -/
theorem Steps.pow_dif (h : Steps u v) (ν : Fin 4) (n j : ℕ) : ‖(1 - u ν ^ j) * Q u v ^ n‖ ≤ j * (4 / √(n + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (1 - u ν ^ (j + 1)) * Q u v ^ n = (1 - u ν ^ j) * Q u v ^ n + u ν ^ j * ((1 - u ν) * Q u v ^ n) := by rw [pow_succ]; noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ih ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' (h.nu ν) j)))).trans ?_)
    push_cast; linarith [h.dif_Q ν n]

/-- **A twist kills what is left**: if `l` steps in one direction are `−1`, then `‖Qⁿ‖ ≤ 2l/√(n+1)`. -/
theorem Steps.Q_small (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl : u ν ^ l = -1) (n : ℕ) : ‖Q u v ^ n‖ ≤ 2 * l / √(n + 1) := by
  have h1 := h.pow_dif ν n
  have h2 := h1 l
  have e : ‖(1 - -1) * Q u v ^ n‖ = 2 * ‖Q u v ^ n‖ := by
    rw [sub_neg_eq_add, one_add_one_eq_two, two_mul, ← two_smul ℝ, norm_smul]; norm_num
  rw [hl, e] at h2
  have e2 : (l : ℝ) * (4 / √(n + 1)) = 2 * (2 * l / √(n + 1)) := by ring
  linarith

theorem Steps.Q_half (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl : u ν ^ l = -1) : ‖Q u v ^ (16 * l ^ 2)‖ ≤ 1 / 2 := by
  refine (h.Q_small hl _).trans ?_
  have h1 : 4 * (l : ℝ) ≤ √(((16 * l ^ 2 : ℕ) : ℝ) + 1) := by
    refine le_sqrt_of_sq_le ?_; push_cast; nlinarith
  rw [div_le_iff₀ (sqrt_pos.2 (by positivity))]
  linarith

end four

/-! ## The inverse of the wave operator -/

section green

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {u v : Fin 4 → V →L[ℝ] V}

theorem geom_steps (q : V →L[ℝ] V) (N : ℕ) (w : V) : w = ∑ n ∈ range N, (q ^ n) ((1 - q) w) + (q ^ N) w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have : (q ^ N) ((1 - q) w) + (q ^ (N + 1)) w = (q ^ N) w := by
      rw [pow_succ]; simp [map_sub]
    rw [add_assoc, this]; exact ih

/-- What the wave operator sees bounds a field that `N` steps of the walk halve. -/
theorem Steps.inv_half (h : Steps u v) {N : ℕ} {w : V} (hN : ‖(Q u v ^ N) w‖ ≤ 1 / 2 * ‖w‖) : ‖w‖ ≤ 1 / 8 * ∑ n ∈ range N, ‖(Q u v ^ n) (wv u v w)‖ := by
  have h1 := geom_steps (Q u v) N w
  have h2 : (1 - Q u v) w = (1 / 16 : ℝ) • wv u v w := by rw [h.wv_eq]; show _ = (1 / 16 : ℝ) • ((16 : ℝ) • (1 - Q u v) w); rw [smul_smul]; norm_num
  have h4 : ‖∑ n ∈ range N, (Q u v ^ n) ((1 - Q u v) w)‖ ≤ 1 / 16 * ∑ n ∈ range N, ‖(Q u v ^ n) (wv u v w)‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => le_of_eq ?_)
    rw [h2, map_smul, norm_smul]; norm_num
  have h5 : ‖w‖ ≤ ‖∑ n ∈ range N, (Q u v ^ n) ((1 - Q u v) w)‖ + ‖(Q u v ^ N) w‖ := by
    conv_lhs => rw [h1]
    exact norm_add_le _ _
  linarith

theorem Steps.inv_le (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl : u ν ^ l = -1) (w : V) : ‖w‖ ≤ 1 / 8 * ∑ n ∈ range (16 * l ^ 2), ‖(Q u v ^ n) (wv u v w)‖ :=
  h.inv_half (((Q u v ^ _).le_opNorm w).trans (mul_le_mul_of_nonneg_right (h.Q_half hl) (norm_nonneg _)))

/-- **`‖G‖ ≤ 2 l²`.** -/
theorem Steps.green_sup (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl : u ν ^ l = -1) (w : V) : ‖w‖ ≤ 2 * l ^ 2 * ‖wv u v w‖ := by
  refine (h.inv_le hl w).trans ?_
  have h1 : ∀ n ∈ range (16 * l ^ 2), ‖(Q u v ^ n) (wv u v w)‖ ≤ ‖wv u v w‖ := fun n _ =>
    ((Q u v ^ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' h.Q_le n))
  have h2 := sum_le_card_nsmul _ _ _ h1
  rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  linarith

theorem sum_inv_sqrt (N : ℕ) : ∑ n ∈ range N, 1 / √((n : ℝ) + 1) ≤ 2 * √N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    set x := √((N : ℝ) + 1) with hx
    have hx0 : 0 < x := sqrt_pos.2 (by positivity)
    have h1 : √(N : ℝ) * x ≤ x ^ 2 - 1 / 2 := by
      have e1 : x ^ 2 = N + 1 := sq_sqrt (by positivity)
      have e2 : √(N : ℝ) ^ 2 = N := sq_sqrt (Nat.cast_nonneg _)
      nlinarith [sq_nonneg (√(N : ℝ) - x)]
    have h2 : 1 / x ≤ 2 * x - 2 * √(N : ℝ) := by rw [div_le_iff₀ hx0]; nlinarith
    push_cast
    linarith

theorem sum_inv_log (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ range N, 1 / ((n : ℝ) + 1) ≤ 1 + log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_range_succ]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
    rw [log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (N : ℝ) / (N + 1) = 1 / (N + 1) := by field_simp; ring
    push_cast
    linarith

/-- **`‖G ∇‖ ≤ 4 l`.** -/
theorem Steps.green_div (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl : u ν ^ l = -1) {μ : Fin 4} {w g : V} (hw : wv u v w = (1 - u μ) g) : ‖w‖ ≤ 4 * l * ‖g‖ := by
  refine (h.inv_le hl w).trans ?_
  have hc : ∀ n, Commute (1 - u μ) (Q u v ^ n) := fun n => ((Commute.one_left _).sub_left (h.comm_Q (h.comm μ) (h.commv μ))).pow_right n
  have h1 : ∀ n ∈ range (16 * l ^ 2), ‖(Q u v ^ n) (wv u v w)‖ ≤ 4 * ‖g‖ * (1 / √((n : ℝ) + 1)) := fun n _ => by
    have e : (Q u v ^ n) (wv u v w) = ((1 - u μ) * Q u v ^ n) g := by rw [hw, (hc n).eq]; rfl
    rw [e]
    calc _ ≤ 4 / √((n : ℝ) + 1) * ‖g‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.dif_Q μ n) (norm_nonneg _))
      _ = _ := by ring
  have h2 := sum_le_sum h1
  rw [← mul_sum] at h2
  have h3 := sum_inv_sqrt (16 * l ^ 2)
  have h4 : √((16 * l ^ 2 : ℕ) : ℝ) = 4 * l := by
    push_cast; rw [show (16 : ℝ) * l ^ 2 = (4 * l) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * ‖g‖ by positivity)
  linarith

/-- **`‖∇ G ∇‖ ≤ 4 (1 + log 16 l²)`**, in the form: two differences of a field on the right. -/
theorem Steps.green_two (h : Steps u v) {ν : Fin 4} {l : ℕ} (hl0 : 1 ≤ l) (hl : u ν ^ l = -1) {μ κ : Fin 4} {w g : V} (hw : wv u v w = (1 - u μ) ((1 - u κ) g)) :
    ‖w‖ ≤ 4 * (1 + log (16 * l ^ 2)) * ‖g‖ := by
  refine (h.inv_le hl w).trans ?_
  have hc : ∀ (μ : Fin 4) n, Commute (1 - u μ) (Q u v ^ n) := fun μ n => ((Commute.one_left _).sub_left (h.comm_Q (h.comm μ) (h.commv μ))).pow_right n
  have h1 : ∀ n ∈ range (16 * l ^ 2), ‖(Q u v ^ n) (wv u v w)‖ ≤ 32 * ‖g‖ * (1 / ((n : ℝ) + 1)) := fun n _ => by
    set a := n / 2
    set b := n - n / 2
    have hab : a + b = n := by omega
    have e : (Q u v ^ n) (wv u v w) = ((1 - u μ) * Q u v ^ a) (((1 - u κ) * Q u v ^ b) g) := by
      rw [hw, ← hab, pow_add]
      have e1 : (1 - u μ) * Q u v ^ a * ((1 - u κ) * Q u v ^ b) = Q u v ^ a * Q u v ^ b * ((1 - u μ) * (1 - u κ)) := by
        rw [(hc κ b).eq, (hc μ a).eq, mul_assoc, ← mul_assoc (1 - u μ), (hc μ b).eq]; noncomm_ring
      have e2 := congrArg (fun T : V →L[ℝ] V => T g) e1
      exact e2.symm
    have k1 : ((n : ℝ) + 1) / 2 ≤ √((a : ℝ) + 1) * √((b : ℝ) + 1) := by
      rw [← sqrt_mul (by positivity)]
      refine le_sqrt_of_sq_le ?_
      have a1 : ((n : ℝ) + 1) / 2 ≤ a + 1 := by
        have : n ≤ 2 * a + 1 := by omega
        have : (n : ℝ) ≤ 2 * a + 1 := by exact_mod_cast this
        linarith
      have a2 : ((n : ℝ) + 1) / 2 ≤ b + 1 := by
        have : n ≤ 2 * b := by omega
        have : (n : ℝ) ≤ 2 * b := by exact_mod_cast this
        linarith
      rw [sq]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
    have sa : 0 < √((a : ℝ) + 1) := sqrt_pos.2 (by positivity)
    have sb : 0 < √((b : ℝ) + 1) := sqrt_pos.2 (by positivity)
    rw [e]
    calc _ ≤ 4 / √((a : ℝ) + 1) * (4 / √((b : ℝ) + 1) * ‖g‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h.dif_Q μ a) ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.dif_Q κ b) (norm_nonneg _))) (norm_nonneg _) (by positivity))
      _ = 16 * ‖g‖ / (√((a : ℝ) + 1) * √((b : ℝ) + 1)) := by field_simp; ring
      _ ≤ 16 * ‖g‖ / (((n : ℝ) + 1) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) k1
      _ = _ := by field_simp; ring
  have h2 := sum_le_sum h1
  rw [← mul_sum] at h2
  have h3 := sum_inv_log (16 * l ^ 2) (by nlinarith)
  push_cast at h3
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * ‖g‖ by positivity)
  linarith

/-- One difference after `n` steps of the walk. -/
theorem Steps.q_dif (h : Steps u v) (μ : Fin 4) (n : ℕ) (g : V) : ‖(Q u v ^ n) ((1 - u μ) g)‖ ≤ 4 * ‖g‖ * (1 / √((n : ℝ) + 1)) := by
  have hc : Commute (1 - u μ) (Q u v ^ n) := ((Commute.one_left _).sub_left (h.comm_Q (h.comm μ) (h.commv μ))).pow_right n
  have e : (Q u v ^ n) ((1 - u μ) g) = ((1 - u μ) * Q u v ^ n) g := by rw [hc.eq]; rfl
  rw [e]
  calc _ ≤ 4 / √((n : ℝ) + 1) * ‖g‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h.dif_Q μ n) (norm_nonneg _))
    _ = _ := by ring

/-- Two differences after `n` steps of the walk. -/
theorem Steps.q_two (h : Steps u v) (μ κ : Fin 4) (n : ℕ) (g : V) : ‖(Q u v ^ n) ((1 - u μ) ((1 - u κ) g))‖ ≤ 32 * ‖g‖ * (1 / ((n : ℝ) + 1)) := by
  set a := n / 2
  set b := n - n / 2
  have hab : a + b = n := by omega
  have hc : Commute (1 - u μ) (Q u v ^ b) := ((Commute.one_left _).sub_left (h.comm_Q (h.comm μ) (h.commv μ))).pow_right b
  have e : (Q u v ^ n) ((1 - u μ) ((1 - u κ) g)) = (Q u v ^ a) ((1 - u μ) ((Q u v ^ b) ((1 - u κ) g))) := by
    have e1 : Q u v ^ n * ((1 - u μ) * (1 - u κ)) = Q u v ^ a * ((1 - u μ) * (Q u v ^ b * (1 - u κ))) := by
      rw [← hab, pow_add, mul_assoc, ← mul_assoc (Q u v ^ b), ← hc.eq, mul_assoc]
    exact congrArg (fun T : V →L[ℝ] V => T g) e1
  have k1 : ((n : ℝ) + 1) / 2 ≤ √((a : ℝ) + 1) * √((b : ℝ) + 1) := by
    rw [← sqrt_mul (by positivity)]
    refine le_sqrt_of_sq_le ?_
    have a1 : ((n : ℝ) + 1) / 2 ≤ a + 1 := by
      have : n ≤ 2 * a + 1 := by omega
      have : (n : ℝ) ≤ 2 * a + 1 := by exact_mod_cast this
      linarith
    have a2 : ((n : ℝ) + 1) / 2 ≤ b + 1 := by
      have : n ≤ 2 * b := by omega
      have : (n : ℝ) ≤ 2 * b := by exact_mod_cast this
      linarith
    rw [sq]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have sa : 0 < √((a : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have sb : 0 < √((b : ℝ) + 1) := sqrt_pos.2 (by positivity)
  rw [e]
  calc _ ≤ 4 * ‖(Q u v ^ b) ((1 - u κ) g)‖ * (1 / √((a : ℝ) + 1)) := h.q_dif μ a _
    _ ≤ 4 * (4 * ‖g‖ * (1 / √((b : ℝ) + 1))) * (1 / √((a : ℝ) + 1)) := by gcongr; exact h.q_dif κ b g
    _ = 16 * ‖g‖ / (√((a : ℝ) + 1) * √((b : ℝ) + 1)) := by field_simp; ring
    _ ≤ 16 * ‖g‖ / (((n : ℝ) + 1) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) k1
    _ = _ := by field_simp; ring

/-- **A field from a source and four differences.** -/
theorem Steps.green_mix (h : Steps u v) {N : ℕ} {w a : V} {b : Fin 4 → V} (hN : ‖(Q u v ^ N) w‖ ≤ 1 / 2 * ‖w‖) (hw : wv u v w = a + ∑ μ, (1 - u μ) (b μ)) :
    ‖w‖ ≤ N / 8 * ‖a‖ + √N * ∑ μ, ‖b μ‖ := by
  have hb : 0 ≤ ∑ μ, ‖b μ‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ∀ n ∈ range N, ‖(Q u v ^ n) (wv u v w)‖ ≤ ‖a‖ + 4 * (∑ μ, ‖b μ‖) * (1 / √((n : ℝ) + 1)) := fun n _ => by
    rw [hw, map_add, map_sum, mul_sum, sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (((Q u v ^ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' h.Q_le n))) ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun μ _ => h.q_dif μ n _)
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_sqrt N) (show 0 ≤ 4 * ∑ μ, ‖b μ‖ by positivity)
  have h4 := h.inv_half hN
  linarith

/-- **Its differences from the same.** -/
theorem Steps.green_grad (h : Steps u v) {N : ℕ} (hN1 : 1 ≤ N) {w a : V} {b : Fin 4 → V} (ν : Fin 4) (hN : ‖(Q u v ^ N) ((1 - u ν) w)‖ ≤ 1 / 2 * ‖(1 - u ν) w‖) (hw : wv u v w = a + ∑ μ, (1 - u μ) (b μ)) :
    ‖(1 - u ν) w‖ ≤ √N * ‖a‖ + 4 * (1 + log N) * ∑ μ, ‖b μ‖ := by
  have hb : 0 ≤ ∑ μ, ‖b μ‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hc : Commute (1 - u ν) (wv u v) := (Commute.one_left _).sub_left (Commute.sum_right _ _ _ fun μ _ => ((Commute.ofNat_right _ 2).sub_right (h.comm ν μ)).sub_right (h.commv ν μ))
  have hw' : wv u v ((1 - u ν) w) = (1 - u ν) a + ∑ μ, (1 - u ν) ((1 - u μ) (b μ)) := by
    have e : wv u v ((1 - u ν) w) = (1 - u ν) (wv u v w) := (congrArg (fun T : V →L[ℝ] V => T w) hc.eq).symm
    rw [e, hw, map_add, map_sum]
  have h1 : ∀ n ∈ range N, ‖(Q u v ^ n) (wv u v ((1 - u ν) w))‖ ≤ 4 * ‖a‖ * (1 / √((n : ℝ) + 1)) + 32 * (∑ μ, ‖b μ‖) * (1 / ((n : ℝ) + 1)) := fun n _ => by
    rw [hw', map_add, map_sum, mul_sum, sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (h.q_dif ν n _) ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun μ _ => h.q_two ν μ n _)
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_sqrt N) (show 0 ≤ 4 * ‖a‖ by positivity)
  have h5 := mul_le_mul_of_nonneg_left (sum_inv_log N hN1) (show 0 ≤ 32 * ∑ μ, ‖b μ‖ by positivity)
  have h4 := h.inv_half hN
  linarith

end green

end RH.BetterGauge

end

#print axioms RH.BetterGauge.dif_half
#print axioms RH.BetterGauge.Steps.dif_Q
#print axioms RH.BetterGauge.Steps.Q_small
#print axioms RH.BetterGauge.Steps.green_sup
#print axioms RH.BetterGauge.Steps.green_div
#print axioms RH.BetterGauge.Steps.green_two
