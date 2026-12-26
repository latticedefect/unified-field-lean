import Vendor.Whole.Dec26.PrimesInAP.DirichletRiesz
import Vendor.Whole.Dec25.InputJoins.DedekindFERat

/-!
# Primes in arithmetic progressions with square-root error, from the tree's GRH (2026-12-26)

Tom: "do primes in progressions from the tree's GRH".

**`psiAP_bound`**: for every modulus `Q ≥ 1` and every unit `a` mod `Q`,
`|ψ(x; Q, a) − x/φ(Q)| ≤ C √x log² x`, `ψ(x; Q, a) = Σ_{n ≤ x, n ≡ a} Λ(n)` (Mathlib's
`ArithmeticFunction.vonMangoldt.residueClass`). This is GRH strength for every Dirichlet `L`-function mod `Q`; the tree
proves GRH (`RH.AlpogePortTargets.dirichletCriticalLine`), and the record's earlier route to this bound
(`RH.ExplicitPull.psi_grh_bound`) pulled an explicit formula from a tree no longer on disk.

The chain:
* `ψ₁(y; Q, a) = Σ_{n ≤ y, n ≡ a} Λ(n)(y − n) = φ(Q)⁻¹ Σ_χ χ(a)⁻¹ ψ₁(y, χ)` (Mathlib's `residueClass_apply`,
  `rieszW_residueClass`);
* `χ ≠ 1`: `|ψ₁(x + h, χ) − ψ₁(x, χ)| ≤ C (h √y log² y + √h y^{3/4} + 1)` (`riesz_error_chi`, `DirichletRiesz`);
* `χ = 1`: `ψ₁(·, 1) = ψ₁(·) − ψ₁^{bad}`, the Riesz mean of `ℚ` (`RH.NFExplicit.riesz_error` at `K = ℚ`, with
  `Λ_ℚ = Λ`) less the prime powers dividing a power of `Q`, whose sum to `y` is at most `(Q + 1) log y`
  (`sumW_bad_le`: they divide `p^{⌊log_p y⌋}`, and `Σ_{d ∣ m} Λ(d) = log m`);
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
`C (h √(x + h) log²(x + h) + √h (x + h)^{3/4} + 1)`, then `|Σ_{n ≤ x} w(n) − c x| ≤ C' √x log² x` (`h = √x`). -/
theorem bound_of_riesz (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hE : ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
      |rieszW w (x + h) - rieszW w x - c * (((x + h) ^ 2 - x ^ 2) / 2)| ≤
        C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1)) :
    ∃ C' X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → |sumW w x - c * x| ≤ C' * Real.sqrt x * Real.log x ^ 2 := by
  refine ⟨c / 2 + 11 * C, 16, fun x hx => ?_⟩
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

/-- **The prime powers that are not prime to `Q`**: `Σ_{n ≤ y, (n, Q) > 1} Λ(n) ≤ (Q + 1) log y`. Each is `p^k` with
`p ∣ Q`, a divisor of `p^{⌊log_p y⌋}`, and `Σ_{d ∣ m} Λ(d) = log m ≤ log y`. -/
theorem sumW_bad_le {y : ℝ} (hy : 1 ≤ y) : sumW (badW Q) y ≤ ((Q : ℝ) + 1) * Real.log y := by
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
  have hcard : (Q.primeFactors.card : ℝ) ≤ (Q : ℝ) + 1 := by
    have hsub : Q.primeFactors ⊆ Finset.range (Q + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q))
        (Nat.dvd_of_mem_primeFactors hp)))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  calc sumW (badW Q) y ≤ ∑ p ∈ Q.primeFactors, ∑ n ∈ Finset.Icc 1 N, (if n ∈ D p then Λ n else 0) := h1
    _ ≤ ∑ _p ∈ Q.primeFactors, Real.log y := Finset.sum_le_sum h2
    _ = (Q.primeFactors.card : ℝ) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Q : ℝ) + 1) * Real.log y := mul_le_mul_of_nonneg_right hcard hlog0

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

/-- **The trivial character**: `|ψ₁(x + h, 1) − ψ₁(x, 1) − ((x + h)² − x²)/2| ≤ C (…)`, von Koch's Riesz difference at
`K = ℚ` (`RH.NFExplicit.riesz_error`) and the bad prime powers. -/
theorem riesz_error_one : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
    ‖psi1Chi (1 : DirichletCharacter ℂ Q) (x + h) - psi1Chi (1 : DirichletCharacter ℂ Q) x - ((((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ)‖ ≤
      C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  obtain ⟨g, hd, hg1, he, -⟩ := RH.InputJoins.DedekindFE.exists_continuation_erh_fe ℚ
  obtain ⟨C₀, hC₀, hE₀⟩ := riesz_error ℚ g ⟨hd, hg1, he⟩
  refine ⟨C₀ + 2 * ((Q : ℝ) + 1), by positivity, fun x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hh : 0 ≤ h := hh0.le
  have hy2 : 2 ≤ x + h := by linarith
  have e0 := hE₀ x h hx hh0 hhx
  rw [← rieszW_vonMangoldt, ← rieszW_vonMangoldt] at e0
  obtain ⟨hb1, hb2⟩ := rieszW_sub_bounds (badW Q) badW_nonneg hx0.le hh
  have hbad := sumW_bad_le (Q := Q) (y := x + h) (by linarith)
  have hbad' : rieszW (badW Q) (x + h) - rieszW (badW Q) x ≤
      2 * ((Q : ℝ) + 1) * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbad hh
    have h2 := log_le_sqrt_log_sq hy2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ h * ((Q : ℝ) + 1))
    nlinarith
  have hS0 : 0 ≤ h * sumW (badW Q) x :=
    mul_nonneg hh (Finset.sum_nonneg fun n _ => badW_nonneg n)
  rw [psi1Chi_one, psi1Chi_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hP0 : 0 ≤ h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 := by positivity
  have hQ0 : 0 ≤ Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) := by positivity
  have key : |rieszW (fun n => Λ n) (x + h) - rieszW (badW Q) (x + h) -
      (rieszW (fun n => Λ n) x - rieszW (badW Q) x) - ((x + h) ^ 2 - x ^ 2) / 2| ≤
      |rieszW (fun n => Λ n) (x + h) - rieszW (fun n => Λ n) x - ((x + h) ^ 2 - x ^ 2) / 2| +
        (rieszW (badW Q) (x + h) - rieszW (badW Q) x) := by
    rw [abs_le]
    have := abs_le.mp (le_refl |rieszW (fun n => Λ n) (x + h) - rieszW (fun n => Λ n) x -
      ((x + h) ^ 2 - x ^ 2) / 2|)
    constructor <;> nlinarith [abs_nonneg (rieszW (fun n => Λ n) (x + h) - rieszW (fun n => Λ n) x -
      ((x + h) ^ 2 - x ^ 2) / 2), le_abs_self (rieszW (fun n => Λ n) (x + h) - rieszW (fun n => Λ n) x -
      ((x + h) ^ 2 - x ^ 2) / 2), neg_abs_le (rieszW (fun n => Λ n) (x + h) - rieszW (fun n => Λ n) x -
      ((x + h) ^ 2 - x ^ 2) / 2)]
  refine key.trans ?_
  nlinarith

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

/-- **The Riesz difference of the progression**: `|ψ₁(x + h; Q, a) − ψ₁(x; Q, a) − ((x + h)² − x²)/(2φ(Q))| ≤ C (…)`. -/
theorem riesz_error_AP {a : ZMod Q} (ha : IsUnit a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
    |rieszW (ArithmeticFunction.vonMangoldt.residueClass a) (x + h) -
        rieszW (ArithmeticFunction.vonMangoldt.residueClass a) x -
        ((Q.totient : ℝ))⁻¹ * (((x + h) ^ 2 - x ^ 2) / 2)| ≤
      C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1) := by
  classical
  obtain ⟨C₁, hC₁, hE₁⟩ := riesz_error_one (Q := Q)
  have hchi : ∀ χ : DirichletCharacter ℂ Q, ∃ C : ℝ, 0 ≤ C ∧ (χ ≠ 1 → ∀ x h : ℝ, 2 ≤ x → 0 < h → h ≤ x →
      ‖psi1Chi χ (x + h) - psi1Chi χ x‖ ≤
        C * (h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1)) := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, le_rfl, fun h => absurd hχ h⟩
    · obtain ⟨C, hC, hE⟩ := riesz_error_chi χ hχ
      exact ⟨C, hC, fun _ => hE⟩
  choose Cχ hCχ0 hCχ using hchi
  set Cs := ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), Cχ χ with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun χ _ => hCχ0 χ
  refine ⟨C₁ + Cs, by positivity, fun x h hx hh0 hhx => ?_⟩
  have hx0 : 0 < x := by linarith
  set E := h * Real.sqrt (x + h) * Real.log (x + h) ^ 2 + Real.sqrt h * (x + h) ^ (3 / 4 : ℝ) + 1 with hEdef
  have hE0 : 0 ≤ E := by positivity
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
  have hrest : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), F χ‖ ≤ Cs * E := by
    refine (norm_sum_le _ _).trans ?_
    rw [hCs, Finset.sum_mul]
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    rw [hF, norm_mul]
    have h1 : ‖χ a⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 := hCχ χ hχ1 x h hx hh0 hhx
    calc ‖χ a⁻¹‖ * ‖psi1Chi χ (x + h) - psi1Chi χ x‖ ≤ 1 * (Cχ χ * E) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = Cχ χ * E := one_mul _
  have h1 := hE₁ x h hx hh0 hhx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hφinv : ((Q.totient : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hφ
  calc ((Q.totient : ℝ))⁻¹ * ‖(psi1Chi (1 : DirichletCharacter ℂ Q) (x + h) - psi1Chi (1 : DirichletCharacter ℂ Q) x - ((((x + h) ^ 2 - x ^ 2) / 2 : ℝ) : ℂ)) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ Q), F χ‖
      ≤ 1 * (C₁ * E + Cs * E) :=
        mul_le_mul hφinv ((norm_add_le _ _).trans (add_le_add h1 hrest)) (norm_nonneg _) zero_le_one
    _ = (C₁ + Cs) * E := by ring

/-- **Primes in arithmetic progressions with square-root error**, from the tree's GRH: for every modulus `Q ≥ 1` and
every unit `a` mod `Q`, `|ψ(x; Q, a) − x/φ(Q)| ≤ C √x log² x`. -/
theorem psiAP_bound {a : ZMod Q} (ha : IsUnit a) : ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    |psiAP a x - x / Q.totient| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, hE⟩ := riesz_error_AP ha
  obtain ⟨C', X₀, h⟩ := bound_of_riesz (ArithmeticFunction.vonMangoldt.residueClass a)
    (ArithmeticFunction.vonMangoldt.residueClass_nonneg a) (inv_nonneg.mpr (Nat.cast_nonneg _)) hC hE
  refine ⟨C', X₀, fun x hx => ?_⟩
  have := h x hx
  rw [psiAP, div_eq_inv_mul]
  exact this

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
