import Vendor.Whole.Dec26.PrimesInAP.PrimesInAP

/-!
# The least prime in an arithmetic progression, from the tree's GRH (2026-12-26)

Tom: "yes derive the least prime in a progression".

**`least_prime_AP`**: there is one `K` such that every progression `a mod Q`, `a` a unit, holds a prime
`p ≤ K Q² (1 + log(Q + 1))⁸`. Dirichlet's theorem (Mathlib's `Nat.setOf_prime_and_eq_mod_infinite`) gives a prime in each
progression with no bound; unconditionally the best exponent known is Linnik's (`p ≪ Q⁵`); under GRH the classical bound
is `p ≪ (φ(Q) log Q)²`, of which this is the form the square-root error `√x log² x` of `psiAP_bound_uniform` reaches.
grh-compact's `exists_prime_modEq_one_log_mem` (`Ports/GrhCompact`) is the unconditional window lemma: a prime
`≡ 1 mod M^k` with `log p` in a window of width `W`, exponential in `W`.

The chain:
* the prime powers `p^k`, `k ≥ 2`, up to `x` weigh at most `2 √x log x` (Mathlib's `Chebyshev.psi_sub_theta_le`, through
  `psi_sub_theta_eq_sum_not_prime`): `sumW_not_prime_le`;
* if no prime `p ≤ x` is `≡ a`, then `ψ(x; Q, a)` sees only those, so `ψ(x; Q, a) ≤ 2 √x log x`
  (`psiAP_le_of_no_prime`); with `|ψ(x; Q, a) − x/φ(Q)| ≤ C W √x log² x` this forces `√x ≤ (C W + 2) φ(Q) log² x`
  (`threshold_contra`), so every `x ≥ 16` past that threshold has a prime `p ≤ x`, `p ≡ a` (`exists_prime_AP_of_sqrt`);
* at `x = (e^u Q (1 + log(Q + 1))⁴)²`, `log x ≤ (2u + 10)(1 + log(Q + 1))` (`log_Y_le`), and `e^u ≥ u³/6` beats
  `(C + 2)(2u + 10)²` once `u ≥ 54(C + 2) + 20` (`exp_beats`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimesInAP

open scoped ArithmeticFunction.vonMangoldt

/-! ### The prime powers that are not primes -/

/-- **The squares, cubes, … of primes**: `Σ_{n ≤ x, n not prime} Λ(n) ≤ 2 √x log x` (Mathlib's
`Chebyshev.psi_sub_theta_le`, since `ψ − θ` is that sum). -/
theorem sumW_not_prime_le {x : ℝ} (hx : 1 ≤ x) :
    sumW (fun n => if n.Prime then 0 else Λ n) x ≤ 2 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le hx
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter] at h
  refine Eq.trans_le ?_ h
  have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  unfold sumW
  rw [hI]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime <;> simp [hp]

variable {Q : ℕ} [NeZero Q]

/-- **No prime of the progression below `x`**: then `ψ(x; Q, a) ≤ 2 √x log x`, since every `n ≤ x` with `n ≡ a` and
`Λ(n) ≠ 0` is a prime power that is not a prime. -/
theorem psiAP_le_of_no_prime {a : ZMod Q} {x : ℝ} (hx : 1 ≤ x)
    (h : ∀ p : ℕ, p.Prime → (p : ZMod Q) = a → x < p) : psiAP a x ≤ 2 * Real.sqrt x * Real.log x := by
  refine le_trans ?_ (sumW_not_prime_le hx)
  unfold psiAP sumW
  refine Finset.sum_le_sum fun n hn => ?_
  have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
  split_ifs with h1 h2 h2
  · exact absurd hnx (not_le.mpr (h n h2 h1))
  · exact le_rfl
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-! ### The threshold -/

/-- The arithmetic of the threshold: `|ψ − x/φ| ≤ A s L²`, `ψ ≤ 2 s L`, `x = s²` and `(A + 2) φ L² < s` cannot all hold. -/
theorem threshold_contra {A φ x s L ψa : ℝ} (hφ : 1 ≤ φ) (hs : 0 < s) (hxs : s * s = x) (hL : 1 ≤ L)
    (hB : |ψa - x / φ| ≤ A * s * L ^ 2) (hψ : ψa ≤ 2 * s * L) (hlt : (A + 2) * φ * L ^ 2 < s) : False := by
  have hφ0 : 0 < φ := by linarith
  have h1 := (abs_le.mp hB).1
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hsL : 2 * s * L ≤ 2 * s * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by linarith)
  have h2 : x / φ ≤ (A + 2) * s * L ^ 2 := by linarith
  have h3 : x ≤ (A + 2) * s * L ^ 2 * φ := by rwa [div_le_iff₀ hφ0] at h2
  have h4 : (A + 2) * φ * L ^ 2 * s < s * s := mul_lt_mul_of_pos_right hlt hs
  linarith

/-- **A prime of the progression below every `x` past the threshold**: one `C` such that for every `Q`, every unit `a`
mod `Q` and every `x ≥ 16` with `(C (1 + log(Q + 1))² + 2) φ(Q) log² x < √x`, some prime `p ≤ x` has `p ≡ a mod Q`. -/
theorem exists_prime_AP_of_sqrt : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a →
    ∀ x : ℝ, 16 ≤ x → (C * (1 + Real.log (Q + 1)) ^ 2 + 2) * Q.totient * Real.log x ^ 2 < Real.sqrt x →
      ∃ p : ℕ, p.Prime ∧ (p : ZMod Q) = a ∧ (p : ℝ) ≤ x := by
  obtain ⟨C, hC, hb⟩ := psiAP_bound_uniform
  refine ⟨C, hC, fun Q _ a ha x hx hlt => ?_⟩
  by_contra! hne
  have hx0 : 0 < x := by linarith
  have hle := psiAP_le_of_no_prime (a := a) (by linarith) fun p hp hpa => hne p hp hpa
  have hφ : (1 : ℝ) ≤ Q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith [Real.exp_one_lt_d9]
  exact threshold_contra hφ (Real.sqrt_pos.mpr hx0) (Real.mul_self_sqrt hx0.le) hL1 (hb Q a ha x hx) hle hlt

/-! ### The explicit bound -/

/-- `e^u` beats `D (2u + 10)²` once `u ≥ 54 D + 20` (`e^u ≥ u³/6`). -/
theorem exp_beats {D u : ℝ} (hD : 0 ≤ D) (hu : 54 * D + 20 ≤ u) : D * (2 * u + 10) ^ 2 < Real.exp u := by
  have hu0 : 20 ≤ u := by linarith
  have h1 : (2 * u + 10) ^ 2 ≤ 9 * u ^ 2 := by nlinarith
  have h2 : u ^ 3 / 6 ≤ Real.exp u := by
    have := Real.pow_div_factorial_le_exp u (by linarith) 3
    simpa [Nat.factorial] using this
  have h3 : D * (9 * u ^ 2) < u ^ 3 / 6 := by
    nlinarith [mul_pos (by positivity : (0 : ℝ) < u ^ 2) (by linarith : (0 : ℝ) < u - 54 * D)]
  calc D * (2 * u + 10) ^ 2 ≤ D * (9 * u ^ 2) := mul_le_mul_of_nonneg_left h1 hD
    _ < u ^ 3 / 6 := h3
    _ ≤ Real.exp u := h2

/-- `log(e^u q L⁴) ≤ (u + 5) L` for `u ≥ 0`, `q ≥ 1`, `L ≥ 1`, `log q ≤ L − 1`. -/
theorem log_Y_le {q L u : ℝ} (hu : 0 ≤ u) (hq : 1 ≤ q) (hL1 : 1 ≤ L) (hqL : Real.log q ≤ L - 1) :
    Real.log (Real.exp u * q * L ^ 4) ≤ (u + 5) * L := by
  have hq0 : 0 < q := by linarith
  have hL0 : 0 < L := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hq0.ne', Real.log_exp,
    Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hL0
  have h2 : u ≤ u * L := le_mul_of_one_le_right hu hL1
  push_cast
  linarith

/-- `(C L² + 2) φ ℓ_Y² < e^u q L⁴` from `φ ≤ q`, `0 ≤ ℓ_Y ≤ (2u + 10) L` and `(C + 2)(2u + 10)² < e^u`. -/
theorem final_ineq {C L φ q u lY : ℝ} (hC : 0 ≤ C) (hL1 : 1 ≤ L) (hφ0 : 0 ≤ φ) (hφq : φ ≤ q) (hq : 1 ≤ q)
    (hlY0 : 0 ≤ lY) (hlY : lY ≤ (2 * u + 10) * L) (hexp : (C + 2) * (2 * u + 10) ^ 2 < Real.exp u) :
    (C * L ^ 2 + 2) * φ * lY ^ 2 < Real.exp u * q * L ^ 4 := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have h1 : C * L ^ 2 + 2 ≤ (C + 2) * L ^ 2 := by nlinarith
  have h2 : lY ^ 2 ≤ (2 * u + 10) ^ 2 * L ^ 2 := by
    have := pow_le_pow_left₀ hlY0 hlY 2
    rwa [mul_pow] at this
  have h3 : (C * L ^ 2 + 2) * φ * lY ^ 2 ≤ ((C + 2) * L ^ 2) * q * ((2 * u + 10) ^ 2 * L ^ 2) :=
    mul_le_mul (mul_le_mul h1 hφq hφ0 (by positivity)) h2 (by positivity) (by positivity)
  have hqL : 0 < q * L ^ 4 := by positivity
  have h4 : (C + 2) * (2 * u + 10) ^ 2 * (q * L ^ 4) < Real.exp u * (q * L ^ 4) := mul_lt_mul_of_pos_right hexp hqL
  have e1 : ((C + 2) * L ^ 2) * q * ((2 * u + 10) ^ 2 * L ^ 2) = (C + 2) * (2 * u + 10) ^ 2 * (q * L ^ 4) := by ring
  have e2 : Real.exp u * q * L ^ 4 = Real.exp u * (q * L ^ 4) := by ring
  rw [e2]
  rw [e1] at h3
  exact lt_of_le_of_lt h3 h4

/-- **The least prime in an arithmetic progression**, from the tree's GRH: there is one `K` such that for every modulus
`Q ≥ 1` and every unit `a` mod `Q`, some prime `p ≡ a mod Q` has `p ≤ K Q² (1 + log(Q + 1))⁸`. -/
theorem least_prime_AP : ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℕ) [NeZero Q] (a : ZMod Q), IsUnit a →
    ∃ p : ℕ, p.Prime ∧ (p : ZMod Q) = a ∧ (p : ℝ) ≤ K * Q ^ 2 * (1 + Real.log (Q + 1)) ^ 8 := by
  obtain ⟨C, hC, hthr⟩ := exists_prime_AP_of_sqrt
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 54 * (C + 2) + 20 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  refine ⟨Real.exp u ^ 2, by positivity, fun Q _ a ha => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hℓ0 : 0 ≤ Real.log ((Q : ℝ) + 1) := Real.log_nonneg (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + Real.log ((Q : ℝ) + 1) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Real.exp u * Q * L ^ 4 := ⟨_, rfl⟩
  have hexp1 : 21 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hY4 : 4 ≤ Y := by
    have h1 : 21 ≤ Real.exp u * Q := by nlinarith
    rw [hY]; nlinarith
  have hXY : Real.exp u ^ 2 * (Q : ℝ) ^ 2 * L ^ 8 = Y ^ 2 := by rw [hY]; ring
  rw [← hL, hXY]
  have hsq : Real.sqrt (Y ^ 2) = Y := Real.sqrt_sq (by linarith)
  have hX16 : (16 : ℝ) ≤ Y ^ 2 := by nlinarith
  apply hthr Q a ha (Y ^ 2) hX16
  rw [hsq, ← hL]
  have hqL : Real.log Q ≤ L - 1 := by
    rw [hL, add_sub_cancel_left]; exact Real.log_le_log (by linarith) (by linarith)
  have hlY : Real.log (Y ^ 2) ≤ (2 * u + 10) * L := by
    have := log_Y_le hu0 hQ1 hL1 hqL
    rw [← hY] at this
    rw [Real.log_pow]; push_cast; linarith
  have hlY0 : 0 ≤ Real.log (Y ^ 2) := Real.log_nonneg (by nlinarith)
  have hφQ : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have key := final_ineq hC hL1 (Nat.cast_nonneg _) hφQ hQ1 hlY0 hlY (exp_beats (by linarith) hu.symm.le)
  exact key.trans_eq hY.symm


end RH.PrimesInAP

end
