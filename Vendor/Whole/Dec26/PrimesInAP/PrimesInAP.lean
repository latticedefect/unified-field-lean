import Vendor.Whole.Dec26.PrimesInAP.DirichletRiesz
import Vendor.Whole.Dec25.InputJoins.DedekindFERat

/-!
# Primes in arithmetic progressions with square-root error, from the tree's GRH (2026-12-26)

Tom: "do primes in progressions from the tree's GRH".

**`psiAP_bound_uniform`**: there is one `C` such that for every modulus `Q ≥ 1`, every unit `a` mod `Q` and every
`x ≥ 16`, `|ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x`, `ψ(x; Q, a) = Σ_{n ≤ x, n ≡ a} Λ(n)` (Mathlib's
`ArithmeticFunction.vonMangoldt.residueClass`); `psiAP_bound` is the form at one modulus. This is GRH strength for every
Dirichlet `L`-function; the tree proves GRH (`RH.AlpogePortTargets.dirichletCriticalLine`), and the record's earlier route
to this bound (`RH.ExplicitPull.psi_grh_bound`) pulled an explicit formula from a tree no longer on disk.

The chain, with `W = (1 + log(Q + 1))²`:
* `ψ₁(y; Q, a) = Σ_{n ≤ y, n ≡ a} Λ(n)(y − n) = φ(Q)⁻¹ Σ_χ χ(a)⁻¹ ψ₁(y, χ)` (Mathlib's `residueClass_apply`,
  `rieszW_residueClass`);
* `χ ≠ 1`: `|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C W (h √y log² y + √h y^{3/4} + 1)` (`riesz_error_chi`, `DirichletRiesz`);
* `χ = 1`: `ψ₁(·, 1) = ψ₁(·) − ψ₁^{bad}`, the Riesz mean of `ℚ` (`RH.NFExplicit.riesz_error` at `K = ℚ`, with
  `Λ_ℚ = Λ`) less the prime powers dividing a power of `Q`, whose sum to `y` is at most `2 log(Q + 1) log y`
  (`sumW_bad_le`: they divide `p^{⌊log_p y⌋}`, `Σ_{d ∣ m} Λ(d) = log m`, and `2^{ω(Q)} ≤ Q`);
* at most `φ(Q)` characters `χ ≠ 1` (`card_erase_one_le`), so their sum cancels the `φ(Q)⁻¹` (`ap_combine`);
* `ψ(·; Q, a)` increases, so `h ψ(x; Q, a) ≤ ψ₁(x + h; Q, a) − ψ₁(x; Q, a) ≤ h ψ(x + h; Q, a)`, and `h = √x`
  (`bound_of_riesz`, the squeeze of `RieszVonKoch` for any nonnegative weights and main term `c x`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimesInAP

open Complex RH.NFExplicit
open scoped ArithmeticFunction.vonMangoldt

/-! ### Riesz means of nonnegative weights, and the squeeze -/

/-- `Σ_{n ≤ y} w(n)(y − n)`. -/
def rieszW (w : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, w n * (y - n)

/-- `Σ_{n ≤ y} w(n)`. -/
def sumW (w : ℕ → ℝ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, w n

theorem rieszW_eq_sum_max (w : ℕ → ℝ) {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) :
    rieszW w y = ∑ n ∈ Finset.Icc 1 N, w n * max (y - n) 0 := by
  have hsub := Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hN)
    (f := fun n => w n * max (y - n) 0) (fun n hn hnot => by
      have h1 : ¬ n ≤ ⌊y⌋₊ := fun h => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      have hn' : y < n := (Nat.floor_lt hy).mp (not_le.mp h1)
      rw [max_eq_right (by linarith), mul_zero])
  rw [← hsub, rieszW]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy)
  rw [max_eq_left (by linarith)]

theorem sumW_eq_sum_ind (w : ℕ → ℝ) {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : ⌊y⌋₊ ≤ N) :
    sumW w y = ∑ n ∈ Finset.Icc 1 N, w n * (if (n : ℝ) ≤ y then 1 else 0) := by
  have hsub := Finset.sum_subset (Finset.Icc_subset_Icc (le_refl 1) hN)
    (f := fun n => w n * (if (n : ℝ) ≤ y then 1 else 0)) (fun n hn hnot => by
      have h1 : ¬ n ≤ ⌊y⌋₊ := fun h => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
      have hn' : y < n := (Nat.floor_lt hy).mp (not_le.mp h1)
      rw [if_neg (by linarith), mul_zero])
  rw [← hsub, sumW]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hy)
  rw [if_pos this, mul_one]

/-- **Nonnegative weights**: `h S(x) ≤ R(x + h) − R(x) ≤ h S(x + h)`. -/
theorem rieszW_sub_bounds (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    h * sumW w x ≤ rieszW w (x + h) - rieszW w x ∧ rieszW w (x + h) - rieszW w x ≤ h * sumW w (x + h) := by
  set N := ⌊x + h⌋₊ with hN
  have hN1 : ⌊x⌋₊ ≤ N := Nat.floor_le_floor (by linarith)
  rw [rieszW_eq_sum_max w (by linarith) (le_refl N), rieszW_eq_sum_max w hx hN1, sumW_eq_sum_ind w hx hN1,
    sumW_eq_sum_ind w (by linarith) (le_refl N), ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw n)
    split_ifs with h1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith : x - (n : ℝ) ≤ 0), mul_zero, sub_zero]
      exact le_max_right _ _
  · refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw n)
    split_ifs with h1
    · rw [max_eq_left (by linarith), mul_one]
      have := le_max_left (x - (n : ℝ)) 0
      linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, sub_zero]

/-- **The squeeze**: if the Riesz difference of nonnegative weights `w` is `c((x + h)² − x²)/2` up to
`C (h √(x + h) log²(x + h) + √h (x + h)^{3/4} + 1)`, then for `x ≥ 16`,
`|Σ_{n ≤ x} w(n) − c x| ≤ (c/2 + 11 C) √x log² x` (`h = √x`). -/
theorem bound_of_riesz (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hE : ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
      |rieszW w (x + h) - rieszW w x - c * (((x + h) ^ 2 - x ^ 2) / 2)| ≤
        C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1)) :
    ∀ x : ℝ, 16 ≤ x → |sumW w x - c * x| ≤ (c / 2 + 11 * C) * Real.sqrt x * Real.log x ^ 2 := by
  intro x hx
  have hx0 : 0 < x := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = Real.sqrt x := ⟨_, rfl⟩
  rw [← hh]
  have hh0 : 0 < h := by rw [hh]; exact Real.sqrt_pos.mpr hx0
  have hh4 : 4 ≤ h := by
    rw [hh, show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : h * h = x := by rw [hh]; exact Real.mul_self_sqrt hx0.le
  have hhx : h ≤ x / 4 := by nlinarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  have hL2 : 1 ≤ Real.log x ^ 2 := by nlinarith
  have hxL : x ≤ x * Real.log x ^ 2 := le_mul_of_one_le_right hx0.le hL2
  have hup := hE x h (by linarith) hh0 (by linarith)
  have hlo := hE (x - h) h (by linarith) hh0 (by linarith)
  rw [sub_add_cancel, ← hh] at hlo
  have hy : x + h ≤ 2 * x := by linarith
  have hsy : Real.sqrt (x + h) ≤ 2 * h := by
    calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * h := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), hh]
  have hly : Real.log (x + h) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow hx0, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hly0 : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  have hq : Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) ≤ 2 * x := by
    calc Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) ≤ Real.sqrt h * (2 * x) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hy (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ 2 * x := by rw [hh]; exact sqrt_sqrt_mul_le hx0
  have hq' : Real.sqrt h * x ^ (3 / 4 : ℝ) ≤ 2 * x := by
    calc Real.sqrt h * x ^ (3 / 4 : ℝ) ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ 2 * x := hq
  have hP : h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 ≤ 8 * (x * Real.log x ^ 2) := by
    have h4 : Real.log (x + h) ^ 2 ≤ 4 * Real.log x ^ 2 := by
      calc Real.log (x + h) ^ 2 ≤ (2 * Real.log x) ^ 2 := pow_le_pow_left₀ hly0 hly 2
        _ = 4 * Real.log x ^ 2 := by ring
    calc h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 ≤ h * (2 * h) * (4 * Real.log x ^ 2) := by gcongr
      _ = 8 * ((h * h) * Real.log x ^ 2) := by ring
      _ = 8 * (x * Real.log x ^ 2) := by rw [hsq]
  have hE1 : C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) ≤
      C * (11 * (x * Real.log x ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hE2 : C * (h * h * Real.log x ^ 2 + Real.sqrt h * x ^ (3 / 4 : ℝ) + 1) ≤
      C * (11 * (x * Real.log x ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [hsq]; linarith
  have hup' := (abs_le.mp (hup.trans hE1)).2
  have hlo' := (abs_le.mp (hlo.trans hE2)).1
  obtain ⟨hb1, -⟩ := rieszW_sub_bounds w hw hx0.le hh0.le
  obtain ⟨-, hb2⟩ := rieszW_sub_bounds w hw (x := x - h) (h := h) (by linarith) hh0.le
  rw [sub_add_cancel] at hb2
  have e1 : c * (((x + h) ^ 2 - x ^ 2) / 2) = h * (c * x) + h * (c * h / 2) := by ring
  have e2 : c * ((x ^ 2 - (x - h) ^ 2) / 2) = h * (c * x) - h * (c * h / 2) := by ring
  rw [e1] at hup'
  rw [e2] at hlo'
  have hxQ : x * Real.log x ^ 2 = h * (h * Real.log x ^ 2) := by rw [← mul_assoc, hsq]
  have hCQ : C * (11 * (x * Real.log x ^ 2)) = h * (11 * C * (h * Real.log x ^ 2)) := by rw [hxQ]; ring
  have hhh : h * (c * h / 2) ≤ h * (c * (h * Real.log x ^ 2) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    have : h ≤ h * Real.log x ^ 2 := le_mul_of_one_le_right hh0.le hL2
    have := mul_le_mul_of_nonneg_left this hc
    linarith
  have hup2 : h * (sumW w x - c * x) ≤ h * ((c / 2 + 11 * C) * (h * Real.log x ^ 2)) := by
    have e : h * ((c / 2 + 11 * C) * (h * Real.log x ^ 2)) =
        h * (c * (h * Real.log x ^ 2) / 2) + h * (11 * C * (h * Real.log x ^ 2)) := by ring
    rw [e, mul_sub]
    linarith
  have hlo2 : h * (-((c / 2 + 11 * C) * (h * Real.log x ^ 2))) ≤ h * (sumW w x - c * x) := by
    have e : h * (-((c / 2 + 11 * C) * (h * Real.log x ^ 2))) =
        -(h * (c * (h * Real.log x ^ 2) / 2)) - h * (11 * C * (h * Real.log x ^ 2)) := by ring
    rw [e, mul_sub]
    linarith
  have hupper := le_of_mul_le_mul_left hup2 hh0
  have hlower := le_of_mul_le_mul_left hlo2 hh0
  rw [abs_le]
  constructor
  · calc -((c / 2 + 11 * C) * h * Real.log x ^ 2) = -((c / 2 + 11 * C) * (h * Real.log x ^ 2)) := by ring
      _ ≤ sumW w x - c * x := hlower
  · calc sumW w x - c * x ≤ (c / 2 + 11 * C) * (h * Real.log x ^ 2) := hupper
      _ = (c / 2 + 11 * C) * h * Real.log x ^ 2 := by ring

/-! ### The trivial character -/

variable {Q : ℕ} [NeZero Q]

/-- `Λ` on the `n` not prime to `Q`. -/
def badW (Q : ℕ) (n : ℕ) : ℝ := if IsUnit (n : ZMod Q) then 0 else Λ n

theorem badW_nonneg (n : ℕ) : 0 ≤ badW Q n := by
  unfold badW; split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- **The prime powers that are not prime to `Q`**: `Σ_{n ≤ y, (n, Q) > 1} Λ(n) ≤ 2 log(Q + 1) log y`. Each is `p^k`
with `p ∣ Q`, a divisor of `p^{⌊log_p y⌋}`, and `Σ_{d ∣ m} Λ(d) = log m ≤ log y`; there are `ω(Q)` such `p`, and
`2^{ω(Q)} ≤ Q`. -/
theorem sumW_bad_le {y : ℝ} (hy : 1 ≤ y) : sumW (badW Q) y ≤ 2 * Real.log ((Q : ℝ) + 1) * Real.log y := by
  classical
  set N := ⌊y⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hN0 : N ≠ 0 := by omega
  set D : ℕ → Finset ℕ := fun p => (p ^ Nat.log p N).divisors with hD
  -- each term is at most the sum over the primes of `Q` of its share in `D p`
  have hpt : ∀ n ∈ Finset.Icc 1 N, badW Q n ≤ ∑ p ∈ Q.primeFactors, if n ∈ D p then Λ n else 0 := by
    intro n hn
    unfold badW
    split_ifs with hu
    · exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
    · by_cases hΛ : Λ n = 0
      · rw [hΛ]; exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp
      obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
      have hpQ : p ∣ Q := by
        by_contra hnd
        have hcop : Nat.Coprime p Q := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
        have : Nat.Coprime n Q := by rw [← hpk]; exact Nat.Coprime.pow_left k hcop
        exact hu ((ZMod.isUnit_iff_coprime n Q).mpr this)
      have hpF : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpQ, NeZero.ne Q⟩
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hkle : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (by rw [hpk]; exact hnN)
      have hmem : n ∈ D p := by
        rw [hD, Nat.mem_divisors]
        refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
        rw [← hpk]; exact pow_dvd_pow p hkle
      have hsingle := Finset.single_le_sum (f := fun q => if n ∈ D q then Λ n else 0)
        (fun q _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpF
      simp only [if_pos hmem] at hsingle
      exact hsingle
  have h1 : sumW (badW Q) y ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Q.primeFactors, if n ∈ D p then Λ n else 0 :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at h1
  have h2 : ∀ p ∈ Q.primeFactors, (∑ n ∈ Finset.Icc 1 N, if n ∈ D p then Λ n else 0) ≤ Real.log y := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [← Finset.sum_filter]
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ D p), Λ n ≤ ∑ n ∈ D p, Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
      _ ≤ Real.log y := by
          refine Real.log_le_log (by exact_mod_cast pow_pos hp'.pos _) ?_
          exact (Nat.cast_le.mpr (Nat.pow_log_le_self p hN0)).trans (Nat.floor_le (by linarith))
  have hcard : (Q.primeFactors.card : ℝ) ≤ 2 * Real.log ((Q : ℝ) + 1) := by
    have hpow : 2 ^ Q.primeFactors.card ≤ ∏ p ∈ Q.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have hprod : ∏ p ∈ Q.primeFactors, p ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (Nat.prod_primeFactors_dvd Q)
    have h2 : (2 : ℝ) ^ Q.primeFactors.card ≤ (Q : ℝ) + 1 := by
      have : 2 ^ Q.primeFactors.card ≤ Q + 1 := (hpow.trans hprod).trans (Nat.le_succ Q)
      exact_mod_cast this
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have hc0 : (0 : ℝ) ≤ Q.primeFactors.card := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0
    linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  calc sumW (badW Q) y ≤ ∑ p ∈ Q.primeFactors, ∑ n ∈ Finset.Icc 1 N, (if n ∈ D p then Λ n else 0) := h1
    _ ≤ ∑ _p ∈ Q.primeFactors, Real.log y := Finset.sum_le_sum h2
    _ = (Q.primeFactors.card : ℝ) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log ((Q : ℝ) + 1) * Real.log y := mul_le_mul_of_nonneg_right hcard hlog0

/-- `ψ₁(y, 1) = ψ₁(y) − ψ₁^{bad}(y)`, with `ψ₁` the Riesz mean of `Λ`. -/
theorem psi1Chi_one (y : ℝ) :
    psi1Chi (1 : DirichletCharacter ℂ Q) y = ((rieszW (fun n => Λ n) y - rieszW (badW Q) y : ℝ) : ℂ) := by
  simp only [psi1Chi, rieszW, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [chiLam_apply]
  unfold badW
  by_cases hu : IsUnit (n : ZMod Q)
  · rw [MulChar.one_apply hu, if_pos hu]; push_cast; ring
  · rw [MulChar.map_nonunit _ hu, if_neg hu]; ring

/-- `ψ₁(y)` is the Riesz mean of `ℚ`: `Λ_ℚ = Λ`. -/
theorem rieszW_vonMangoldt (y : ℝ) : rieszW (fun n => Λ n) y = psi1 ℚ y := by
  unfold rieszW psi1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [RH.InputJoins.DedekindFE.vonMangoldtK_rat (by have := (Finset.mem_Icc.mp hn).1; omega)]

/-- `log y ≤ 2 √y log² y` for `y ≥ 2`. -/
theorem log_le_sqrt_log_sq {y : ℝ} (hy : 2 ≤ y) : Real.log y ≤ 2 * (Real.sqrt y * Real.log y ^ 2) := by
  have hl : 1 / 2 ≤ Real.log y :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hy)
  have hs : 1 ≤ Real.sqrt y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_le_mul hs hl (by norm_num) (by positivity)]

/-- `|(a₁ − b₁) − (a₀ − b₀) − d| ≤ |a₁ − a₀ − d| + (b₁ − b₀)` when `b₁ ≥ b₀`. -/
theorem abs_bad_le {a₁ b₁ a₀ b₀ d : ℝ} (hv : 0 ≤ b₁ - b₀) :
    |a₁ - b₁ - (a₀ - b₀) - d| ≤ |a₁ - a₀ - d| + (b₁ - b₀) := by
  have e : a₁ - b₁ - (a₀ - b₀) - d = (a₁ - a₀ - d) - (b₁ - b₀) := by ring
  rw [e]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (a₁ - a₀ - d)], by linarith [le_abs_self (a₁ - a₀ - d)]⟩

/-- `C₀ E + 4ℓP ≤ (C₀ + 4) W E` for `ℓ ≤ W`, `1 ≤ W`, `0 ≤ P ≤ E`. -/
theorem combine_W {C₀ ℓ W P E A B : ℝ} (hC₀ : 0 ≤ C₀) (hW1 : 1 ≤ W) (hℓW : ℓ ≤ W) (hP : 0 ≤ P)
    (hPE : P ≤ E) (hA : A ≤ C₀ * E) (hB : B ≤ 4 * ℓ * P) : A + B ≤ (C₀ + 4) * W * E := by
  have hE : 0 ≤ E := hP.trans hPE
  have h1 : C₀ * E ≤ C₀ * W * E := by
    nlinarith [mul_nonneg (mul_nonneg hC₀ hE) (sub_nonneg.mpr hW1)]
  have h2 : ℓ * P ≤ W * E := mul_le_mul hℓW hPE hP (by linarith)
  linarith

/-- **The trivial character, one constant for every modulus**: `|ψ₁(x + h, 1) − ψ₁(x, 1) − ((x + h)² − x²)/2| ≤
C (1 + log(Q + 1))² (…)`, von Koch's Riesz difference at `K = ℚ` (`RH.NFExplicit.riesz_error`) and the bad prime
powers (`sumW_bad_le`). -/
theorem riesz_error_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q], ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
    ‖psi1Chi (1 : DirichletCharacter ℂ Q) (x + h) - psi1Chi (1 : DirichletCharacter ℂ Q) x -
        ((((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ)‖ ≤
      C * (1 + Real.log (Q + 1)) ^ 2 *
        (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  obtain ⟨g, hd, hg1, he, -⟩ := RH.InputJoins.DedekindFE.exists_continuation_erh_fe ℚ
  obtain ⟨C₀, hC₀, hE₀⟩ := riesz_error ℚ g ⟨hd, hg1, he⟩
  refine ⟨C₀ + 4, by positivity, fun Q _ x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h := hh0.le
  have hy2 : 2 ≤ x + h := by linarith
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q); linarith)
  obtain ⟨hW, hW1, -, -⟩ := weight_facts hℓ0
  have e0 := hE₀ x h hx hh0 hhx
  rw [← rieszW_vonMangoldt, ← rieszW_vonMangoldt] at e0
  obtain ⟨hb1, hb2⟩ := rieszW_sub_bounds (badW Q) badW_nonneg hx0.le hh
  have hbad := sumW_bad_le (Q := Q) (y := x + h) (by linarith)
  have hbad' : rieszW (badW Q) (x + h) - rieszW (badW Q) x ≤
      4 * Real.log ((Q : ℝ) + 1) * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbad hh
    have h2 := log_le_sqrt_log_sq hy2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hh (by linarith) : (0 : ℝ) ≤ h * (2 * Real.log ((Q : ℝ) + 1)))
    linarith
  have hv : 0 ≤ rieszW (badW Q) (x + h) - rieszW (badW Q) x :=
    (mul_nonneg hh (Finset.sum_nonneg fun n _ => badW_nonneg n)).trans hb1
  rw [psi1Chi_one, psi1Chi_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hP0 : 0 ≤ h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 := by positivity
  have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
  exact (abs_bad_le hv).trans (combine_W hC₀ hW1 (by linarith) hP0 (by linarith) e0 hbad')

/-! ### Orthogonality and the bound -/

/-- `ψ(x; Q, a) = Σ_{n ≤ x, n ≡ a} Λ(n)`. -/
def psiAP (a : ZMod Q) (x : ℝ) : ℝ := sumW (ArithmeticFunction.vonMangoldt.residueClass a) x

/-- **Orthogonality**: `ψ₁(y; Q, a) = φ(Q)⁻¹ Σ_χ χ(a)⁻¹ ψ₁(y, χ)` (Mathlib's `residueClass_apply`). -/
theorem rieszW_residueClass {a : ZMod Q} (ha : IsUnit a) (y : ℝ) :
    ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y : ℝ) : ℂ) =
      ((Q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * psi1Chi χ y := by
  have hterm : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ) * ((y : ℂ) - n) =
      ((Q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * (chiLam χ n * ((y : ℂ) - n)) := by
    intro n
    rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha n, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [chiLam_apply]; ring
  calc ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) y : ℝ) : ℂ)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((Q.totient : ℂ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * (chiLam χ n * ((y : ℂ) - n)) := by
        simp only [rieszW]; push_cast
        exact Finset.sum_congr rfl fun n _ => hterm n
    _ = ((Q.totient : ℂ))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * (chiLam χ n * ((y : ℂ) - n)) := by rw [Finset.mul_sum]
    _ = ((Q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
          ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, χ a⁻¹ * (chiLam χ n * ((y : ℂ) - n)) := by rw [Finset.sum_comm]
    _ = ((Q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ a⁻¹ * psi1Chi χ y := by
        simp only [psi1Chi, Finset.mul_sum]

/-- `φ⁻¹ S ≤ (C₁ + Cχ) W E` from `S ≤ C₁ W E + φ Cχ W E`, `φ ≥ 1`: the `φ(Q)` characters cancel the `1/φ(Q)`. -/
theorem ap_combine {φ S C₁ Cχ W E : ℝ} (hφ : 1 ≤ φ) (hC₁ : 0 ≤ C₁) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hS : S ≤ C₁ * W * E + φ * (Cχ * W * E)) : φ⁻¹ * S ≤ (C₁ + Cχ) * W * E := by
  have hφ0 : 0 < φ := by linarith
  have hA : 0 ≤ C₁ * W * E := mul_nonneg (mul_nonneg hC₁ hW) hE
  have h1 : φ⁻¹ * S ≤ φ⁻¹ * (C₁ * W * E + φ * (Cχ * W * E)) :=
    mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hφ0.le)
  have e : φ⁻¹ * (C₁ * W * E + φ * (Cχ * W * E)) = φ⁻¹ * (C₁ * W * E) + Cχ * W * E := by
    rw [mul_add, ← mul_assoc φ⁻¹ φ, inv_mul_cancel₀ hφ0.ne', one_mul]
  have h2 : φ⁻¹ * (C₁ * W * E) ≤ 1 * (C₁ * W * E) :=
    mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hφ) hA
  rw [e] at h1
  linarith

/-- There are at most `φ(Q)` nontrivial characters mod `Q`. -/
theorem card_erase_one_le : ((Finset.univ.erase (1 : DirichletCharacter ℂ Q)).card : ℝ) ≤ Q.totient := by
  have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ Q))) (a := 1)
  have h2 : (Finset.univ : Finset (DirichletCharacter ℂ Q)).card = Q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
  rw [h2] at h1
  exact_mod_cast h1

/-- **The Riesz difference of the progression, one constant for every modulus**:
`|ψ₁(x + h; Q, a) − ψ₁(x; Q, a) − ((x + h)² − x²)/(2φ(Q))| ≤ C (1 + log(Q + 1))² (…)`. -/
theorem riesz_error_AP : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a →
    ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
    |rieszW (ArithmeticFunction.vonMangoldt.residueClass a) (x + h) -
        rieszW (ArithmeticFunction.vonMangoldt.residueClass a) x -
        ((Q.totient : ℝ))⁻¹ * (((x + h) ^ 2 - x ^ 2) / 2)| ≤
      C * (1 + Real.log (Q + 1)) ^ 2 *
        (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  classical
  obtain ⟨C₁, hC₁, hE₁⟩ := riesz_error_one
  obtain ⟨Cχ, hCχ, hEχ⟩ := riesz_error_chi
  refine ⟨C₁ + Cχ, by positivity, fun Q _ a ha x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ,
      E = h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 + Real.log ((Q : ℝ) + 1)) ^ 2 := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  rw [← hEdef, ← hWdef]
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hφ0 : (0 : ℝ) < Q.totient := by linarith
  set F : DirichletCharacter ℂ Q → ℂ := fun χ => χ a⁻¹ * (psi1Chi χ (x + h) - psi1Chi χ x) with hF
  have hinv : IsUnit a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  have hF1 : F 1 = psi1Chi (1 : DirichletCharacter ℂ Q) (x + h) - psi1Chi (1 : DirichletCharacter ℂ Q) x := by
    simp only [hF, MulChar.one_apply hinv, one_mul]
  -- the progression's Riesz difference through the characters
  have hdiff : ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) (x + h) -
      rieszW (ArithmeticFunction.vonMangoldt.residueClass a) x - ((Q.totient : ℝ))⁻¹ * (((x + h) ^ 2 - x ^ 2) / 2) :
        ℝ) : ℂ) =
      ((Q.totient : ℂ))⁻¹ * ((psi1Chi (1 : DirichletCharacter ℂ Q) (x + h) - psi1Chi (1 : DirichletCharacter ℂ Q) x - ((((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ)) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), F χ) := by
    have hsum : ∑ χ : DirichletCharacter ℂ Q, F χ = F 1 + ∑ χ ∈ Finset.univ.erase 1, F χ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
    have hR : ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) (x + h) : ℝ) : ℂ) -
        ((rieszW (ArithmeticFunction.vonMangoldt.residueClass a) x : ℝ) : ℂ) =
        ((Q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ Q, F χ := by
      rw [rieszW_residueClass ha, rieszW_residueClass ha, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun χ _ => by rw [hF]; ring
    push_cast
    rw [hR, hsum, hF1]
    have hφc : ((Q.totient : ℂ)) ≠ 0 := by exact_mod_cast hφ0.ne'
    field_simp
    ring
  have hrest : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), F χ‖ ≤ (Q.totient : ℝ) * (Cχ * W * E) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Cχ * W * E) fun χ hχ => ?_).trans ?_)
    · have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      rw [hF, norm_mul]
      have h1 : ‖χ a⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have h2 := hEχ Q χ hχ1 x h hx hh0 hhx
      rw [← hEdef, ← hWdef] at h2
      calc ‖χ a⁻¹‖ * ‖psi1Chi χ (x + h) - psi1Chi χ x‖ ≤ 1 * (Cχ * W * E) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = Cχ * W * E := one_mul _
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card_erase_one_le (mul_nonneg (mul_nonneg hCχ hW0) hE0)
  have h1 := hE₁ Q x h hx hh0 hhx
  rw [← hEdef, ← hWdef] at h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  exact ap_combine hφ hC₁ hW0 hE0 ((norm_add_le _ _).trans (add_le_add h1 hrest))

/-- `(φ⁻¹/2 + 11 C W) s l ≤ (1/2 + 11 C) W s l` for `φ⁻¹ ≤ 1 ≤ W`. -/
theorem uniform_const {φi C W s l : ℝ} (hφi : φi ≤ 1) (hW1 : 1 ≤ W) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    (φi / 2 + 11 * (C * W)) * s * l ≤ (1 / 2 + 11 * C) * W * s * l := by
  have k : φi / 2 + 11 * (C * W) ≤ (1 / 2 + 11 * C) * W := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k hs) hl

/-- **Primes in arithmetic progressions with square-root error, one constant for every modulus**, from the tree's GRH:
there is one `C` such that for every modulus `Q ≥ 1`, every unit `a` mod `Q` and every `x ≥ 16`,
`|ψ(x; Q, a) − x/φ(Q)| ≤ C (1 + log(Q + 1))² √x log² x`. -/
theorem psiAP_bound_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a → ∀ x : ℝ, 16 ≤ x →
    |psiAP a x - x / Q.totient| ≤ C * (1 + Real.log (Q + 1)) ^ 2 * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hE⟩ := riesz_error_AP
  refine ⟨1 / 2 + 11 * C, by positivity, fun Q _ a ha x hx => ?_⟩
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q); linarith)
  obtain ⟨-, hW1, -, -⟩ := weight_facts hℓ0
  have hW0 : 0 ≤ (1 + Real.log ((Q : ℝ) + 1)) ^ 2 := by positivity
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hb := bound_of_riesz (ArithmeticFunction.vonMangoldt.residueClass a)
    (ArithmeticFunction.vonMangoldt.residueClass_nonneg a) (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg hC hW0) (hE Q a ha) x hx
  rw [psiAP, div_eq_inv_mul]
  exact hb.trans (uniform_const (inv_le_one_of_one_le₀ hφ) hW1 (Real.sqrt_nonneg _) (by positivity))

/-- **Primes in arithmetic progressions with square-root error** at one modulus: `|ψ(x; Q, a) − x/φ(Q)| ≤ C √x log² x`
(`psiAP_bound_uniform` with `C (1 + log(Q + 1))²`). -/
theorem psiAP_bound {a : ZMod Q} (ha : IsUnit a) : ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |psiAP a x - x / Q.totient| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, -, h⟩ := psiAP_bound_uniform
  exact ⟨C * (1 + Real.log ((Q : ℝ) + 1)) ^ 2, 16, h Q a ha⟩

/-- **The test at `Q = 4`, `a = 3`**: `ψ(x; 4, 3) = x/2 + O(√x log² x)`, the primes `≡ 3 mod 4` (`φ(4) = 2`). -/
theorem psiAP_four_three : ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |psiAP (3 : ZMod 4) x - x / 2| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  have hu : IsUnit (3 : ZMod 4) := by
    have := (ZMod.isUnit_iff_coprime 3 4).mpr (by norm_num)
    simpa using this
  have h2 : ((Nat.totient 4 : ℕ) : ℝ) = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]; norm_num
  obtain ⟨C, X₀, h⟩ := psiAP_bound hu
  exact ⟨C, X₀, fun x hx => by rw [← h2]; exact h x hx⟩

end RH.PrimesInAP

end
