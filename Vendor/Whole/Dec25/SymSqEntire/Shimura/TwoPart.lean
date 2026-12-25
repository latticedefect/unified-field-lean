import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.FLT.P2M.Sol.S_ModularCurve_SiegelUnit_sum_levelBernoulliWeight_add_mul

/-!
# The 2-part `K(n, 2^a)` of the Eisenstein coefficients

`twoPart : TwoPart` (piece 4 of `GaussInterface.lean`), nothing assumed. For `a ≥ 3` the summand of `K(n, 2^a)`, extended by
`0` to even `d`, is a function `κ(2^a, d) e(nd/2^a)` on `ℕ` whose symbol depends only on `d` modulo `8` (`sym_add_eight`).

* `n ≠ 0`: moving `d` to `d + 8` permutes the residues modulo `2^a` and multiplies the sum by `e(8n/2^a)`, so
  `K(n, 2^a) = e(8n/2^a) K(n, 2^a)` (`gaussK_shift`, true for every `n`). If `K(n, 2^a) ≠ 0` then `8n/2^a` is an integer. For
  `a = 2` there is nothing to prove, `4 ∣ 8n`.
* `n = 0`: the sum is `2^{a−3}` times the sum over `d = 1, 3, 5, 7`, which is `2(1 + i)` for `a` even and
  `1 − i − 1 + i = 0` for `a` odd; `a = 2` is `1 + i`.

**Used by name.** `gaussK`, `kappa`, `epsD` (`Interface.lean`), `TwoPart` (`GaussInterface.lean`),
`Ws18BDist.sum_range_mul_of_periodic` (`Vendor/FLT/P2M/Sol/S_ModularCurve_SiegelUnit_sum_levelBernoulliWeight_add_mul.lean`: the
sum of a periodic function over several periods), Mathlib's `jacobiSym.at_two`, `jacobiSym.pow_left`,
`Complex.exp_eq_one_iff`. **New**: the rest.

Numerics (stdout, 2026-12-25): `n = 0`, `2 ≤ a ≤ 12`, and `1 ≤ |n| ≤ 70`, `n = ±128, 96`, `2 ≤ a ≤ 11`: no failure. The
divisor `8n` cannot be replaced by `4n`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

namespace TwoP

open Complex Finset

/-- The symbol `κ(2^a, d)`, extended by `0` to even `d`. -/
def sym (a d : ℕ) : ℂ := if Odd d then kappa ((2 ^ a : ℕ) : ℤ) d else 0

theorem sym_odd (a : ℕ) {d : ℕ} (hd : Odd d) :
    sym a d = (((ZMod.χ₈ (d : ZMod 8)) ^ a : ℤ) : ℂ) * epsD d := by
  rw [sym, if_pos hd, kappa, Int.natAbs_natCast]
  push_cast
  rw [jacobiSym.pow_left, jacobiSym.at_two hd]
  push_cast
  rfl

theorem sym_add_eight (a d : ℕ) : sym a (d + 8) = sym a d := by
  by_cases hd : Odd d
  · have hd' : Odd (d + 8) := hd.add_even (by decide)
    have h1 : ((d + 8 : ℕ) : ZMod 8) = (d : ZMod 8) := by
      push_cast
      rw [show (8 : ZMod 8) = 0 from rfl, add_zero]
    have h2 : epsD ((d + 8 : ℕ) : ℤ) = epsD (d : ℤ) := by
      unfold epsD
      rw [show ((d + 8 : ℕ) : ℤ) % 4 = (d : ℤ) % 4 by omega]
    rw [sym_odd a hd, sym_odd a hd', h1, h2]
  · have hd' : ¬ Odd (d + 8) := by
      rw [Nat.odd_iff] at hd ⊢
      omega
    rw [sym, sym, if_neg hd, if_neg hd']

theorem gaussK_two_pow (n : ℤ) {a : ℕ} (ha : a ≠ 0) :
    gaussK n (2 ^ a) = ∑ d ∈ range (2 ^ a),
      sym a d * cexp (2 * Real.pi * I * (((n : ℝ) * d / (2 ^ a : ℕ) : ℝ) : ℂ)) := by
  unfold gaussK
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : Nat.Coprime d (2 ^ a) ↔ Odd d := by
    rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero ha), Nat.coprime_two_right]
  simp only [this, sym, ite_mul, zero_mul]

/-- The sum of an `N`-periodic function over `range N` does not change under a shift. -/
theorem sum_shift (f : ℕ → ℂ) (N : ℕ) (hf : ∀ d, f (d + N) = f d) (k : ℕ) :
    ∑ d ∈ range N, f (d + k) = ∑ d ∈ range N, f d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun d => f (d + k)) N
    have h2 := Finset.sum_range_succ' (fun d => f (d + k)) N
    have h3 : f (N + k) = f (0 + k) := by rw [add_comm N k, hf, zero_add]
    rw [h1, h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    exact Finset.sum_congr rfl fun d _ => by rw [show d + 1 + k = d + (k + 1) by ring]

theorem sym_periodic {a : ℕ} (ha : 3 ≤ a) (d : ℕ) : sym a (d + 2 ^ a) = sym a d := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 2 ^ (3 + b) = 2 ^ b * 8 by rw [pow_add]; ring, add_comm d]
  exact P2MW.S_ModularCurve_SiegelUnit_sum_levelBernoulliWeight_add_mul.Ws18BDist.periodic_shift 8 (sym (3 + b))
    (sym_add_eight _) _ _

theorem e_add (r s : ℝ) : cexp (2 * Real.pi * I * ((r + s : ℝ) : ℂ)) =
    cexp (2 * Real.pi * I * (r : ℂ)) * cexp (2 * Real.pi * I * (s : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_int (n : ℤ) : cexp (2 * Real.pi * I * (((n : ℤ) : ℝ) : ℂ)) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨n, by push_cast; ring⟩

/-- `K(n, 2^a) = e(8n/2^a) K(n, 2^a)` for `a ≥ 3` and every `n`. -/
theorem gaussK_shift (n : ℤ) {a : ℕ} (ha : 3 ≤ a) :
    gaussK n (2 ^ a) = gaussK n (2 ^ a) *
      cexp (2 * Real.pi * I * (((n : ℝ) * 8 / (2 ^ a : ℕ) : ℝ) : ℂ)) := by
  have hN : ((2 ^ a : ℕ) : ℝ) ≠ 0 := by positivity
  rw [gaussK_two_pow n (by omega)]
  set f : ℕ → ℂ := fun d => sym a d * cexp (2 * Real.pi * I * (((n : ℝ) * d / (2 ^ a : ℕ) : ℝ) : ℂ)) with hf
  have hper : ∀ d, f (d + 2 ^ a) = f d := fun d => by
    simp only [hf]
    rw [sym_periodic ha, show (n : ℝ) * ((d + 2 ^ a : ℕ) : ℝ) / (2 ^ a : ℕ) = (n : ℝ) * d / (2 ^ a : ℕ) + ((n : ℤ) : ℝ) by
      rw [Nat.cast_add]; field_simp, e_add, e_int, mul_one]
  change ∑ d ∈ range (2 ^ a), f d = (∑ d ∈ range (2 ^ a), f d) * _
  rw [Finset.sum_mul]
  conv_lhs => rw [← sum_shift f _ hper 8]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [hf]
  rw [sym_add_eight, mul_assoc (sym a d), ← e_add]
  congr 4
  push_cast
  ring

theorem dvd_of_ne_zero (n : ℤ) {a : ℕ} (ha : 2 ≤ a) (h : gaussK n (2 ^ a) ≠ 0) : (2 : ℤ) ^ a ∣ 8 * n := by
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    exact ⟨2 * n, by ring⟩
  · have h1 := (mul_eq_left₀ h).1 (gaussK_shift n h3).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    have h2 : (((n : ℝ) * 8 / (2 ^ a : ℕ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
      refine mul_left_cancel₀ Complex.two_pi_I_ne_zero (hm.trans ?_)
      push_cast
      ring
    have h4 : (n : ℝ) * 8 = m * (2 ^ a : ℕ) := by
      rwa [Complex.ofReal_inj, div_eq_iff (by positivity)] at h2
    refine ⟨m, ?_⟩
    have h5 : n * 8 = m * 2 ^ a := by exact_mod_cast h4
    linarith

theorem sym_values (a : ℕ) : sym a 0 = 0 ∧ sym a 1 = 1 ∧ sym a 2 = 0 ∧ sym a 3 = (-1) ^ a * I ∧ sym a 4 = 0 ∧
    sym a 5 = (-1) ^ a ∧ sym a 6 = 0 ∧ sym a 7 = I := by
  have x1 : ZMod.χ₈ ((1 : ℕ) : ZMod 8) = 1 := by decide
  have x3 : ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 := by decide
  have x5 : ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 := by decide
  have x7 : ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 := by decide
  refine ⟨if_neg (by decide), ?_, if_neg (by decide), ?_, if_neg (by decide), ?_, if_neg (by decide), ?_⟩
  · rw [sym_odd a (by decide), x1]; simp [epsD]
  · rw [sym_odd a (by decide), x3]; simp [epsD]
  · rw [sym_odd a (by decide), x5]; simp [epsD]
  · rw [sym_odd a (by decide), x7]; simp [epsD]

theorem gaussK_zero_two_pow {a : ℕ} (ha : 2 ≤ a) :
    gaussK 0 (2 ^ a) = if Even a then (1 + I) / 2 * (2 : ℂ) ^ (a - 1) else 0 := by
  have h0 : gaussK 0 (2 ^ a) = ∑ d ∈ range (2 ^ a), sym a d := by
    rw [gaussK_two_pow 0 (by omega)]
    exact Finset.sum_congr rfl fun d _ => by simp
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := sym_values a
  rw [h0]
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    rw [if_pos (by decide), show 2 ^ 2 = 4 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3]
    norm_num
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [show 2 ^ (3 + b) = 2 ^ b * 8 by rw [pow_add]; ring,
      P2MW.S_ModularCurve_SiegelUnit_sum_levelBernoulliWeight_add_mul.Ws18BDist.sum_range_mul_of_periodic 8 (2 ^ b) _
        (sym_add_eight _)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
    split_ifs with he
    · rw [he.neg_one_pow, show 3 + b - 1 = b + 2 by omega, pow_add, nsmul_eq_mul]
      push_cast
      ring
    · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow, nsmul_eq_mul]
      ring

end TwoP

/-- **Piece 4 of `GaussInterface.lean`**: `K(0, 2^a) = (1 + i)/2 · 2^{a−1}` for `a` even and `0` for `a` odd, and for `n ≠ 0`
`K(n, 2^a) = 0` unless `2^a ∣ 8n` (`a ≥ 2`). -/
theorem twoPart : TwoPart :=
  ⟨fun _ ha => TwoP.gaussK_zero_two_pow ha, fun n _ _ ha h => TwoP.dvd_of_ne_zero n ha h⟩

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.TwoP.gaussK_shift
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.TwoP.gaussK_zero_two_pow
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.TwoP.dvd_of_ne_zero
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.twoPart
