import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The `L`-function of Hartnoll–Yang's wave is an Euler product

For `b : ℕ → ℂ` with `b 1 = 1` and Hecke's recursion `b(p) b(n) = b(pn) + [p ∣ n] b(n/p)` at every prime:

* `HeckeRec.mul_pow`: `b(p^k m) = b(p^k) b(m)` for `p ∤ m`, and `HeckeRec.mul`: `b` is multiplicative on coprime arguments.
* `HeckeRec.norm_le`: if `|b(p)| ≤ 2√p` at every prime, then `|b(n)| ≤ n³`.
* `HeckeRec.local_hasSum`: `∑_e b(p^e) X^e = (1 − b(p) X + X²)⁻¹` for `p³|X| < 1`.
* `HeckeRec.euler`: `∑ b(n) n^{−s} = ∏_p (1 − b(p) p^{−s} + p^{−2s})⁻¹` for `Re s > 4` (Mathlib's `eulerProduct_tprod`).

For every odd Hecke wave (`HeckeWave.euler`; `wave_euler` for the wave of `exists_hecke_wave`): the first coefficient
`C_1` is nonzero (otherwise the recursion kills every `C_n` and the Fourier series `wave_hasSum` makes `ψ = 0`),
`b(n) = C_n/C_1` satisfies the recursion with `b(p) = λ_p/√p`, and `|b(p)| ≤ (p + 1)/√p ≤ 2√p` (Hecke's trivial bound),
so the wave's `L`-series is the Euler product above.

On the proof path: this is the global object that glues the local factors of Hartnoll–Yang's eq. 117. Their GL₁ glue forces
`b(p) = 2cos(ε log p)` at every prime (`RH.Glue.gl1_glue`), which would make this product `ζ(s − iε)ζ(s + iε)`; the
continuation of the wave's `L`-function is what rules that out.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Complex Real Set Filter

/-! ## 1. Hecke's recursion -/

/-- `b 1 = 1` and `b(p) b(n) = b(pn) + [p ∣ n] b(n/p)` for every prime `p` and `n ≥ 1`. -/
structure HeckeRec (b : ℕ → ℂ) : Prop where
  one : b 1 = 1
  hecke : ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n → b p * b n = b (p * n) + if p ∣ n then b (n / p) else 0

theorem two_sqrt_le {p : ℕ} (hp : p.Prime) : 2 * √(p : ℝ) ≤ (p : ℝ) ^ 3 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : √(p : ℝ) ≤ p := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have : 2 * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hp2 (show (0 : ℝ) ≤ p by linarith)
    nlinarith
  linarith

namespace HeckeRec

variable {b : ℕ → ℂ} (hb : HeckeRec b)
include hb

theorem coprime_prime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬p ∣ n) : b (p * n) = b p * b n := by
  have h := hb.hecke p hp n hn
  rw [if_neg hpn, add_zero] at h
  exact h.symm

theorem pow_two_step {p : ℕ} (hp : p.Prime) (k : ℕ) : b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - b (p ^ k) := by
  have h := hb.hecke p hp (p ^ (k + 1)) (pow_pos hp.pos _)
  have e : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero k)), ← pow_succ', e] at h
  show b (p ^ (k + 1 + 1)) = b p * b (p ^ (k + 1)) - b (p ^ k)
  linear_combination -h

theorem mul_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬p ∣ m) (k : ℕ) :
    b (p ^ k * m) = b (p ^ k) * b m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hb.one]
    | 1 => simpa using hb.coprime_prime hp hm hpm
    | k + 2 =>
      have hpos : 0 < p ^ (k + 1) * m := Nat.mul_pos (pow_pos hp.pos _) hm
      have h := hb.hecke p hp (p ^ (k + 1) * m) hpos
      have hd : p ∣ p ^ (k + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero k)) m
      rw [if_pos hd] at h
      have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 2) * m := by ring
      have e2 : p ^ (k + 1) * m / p = p ^ k * m := by
        rw [show p ^ (k + 1) * m = p * (p ^ k * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
      rw [e1, e2, ih (k + 1) (by omega), ih k (by omega)] at h
      rw [hb.pow_two_step hp k]
      linear_combination -h

/-- **`b` is multiplicative on coprime arguments.** -/
theorem mul : ∀ m n : ℕ, Nat.Coprime m n → b (m * n) = b m * b n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hmn
    rcases Nat.lt_trichotomy m 1 with h0 | h1 | h2
    · have : m = 0 := by omega
      subst this
      have hn : n = 1 := by simpa using hmn
      subst hn
      simp [hb.one]
    · subst h1
      simp [hb.one]
    · have hm0 : m ≠ 0 := by omega
      set p := m.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨k, m', hpm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
      have hm'0 : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h, mul_zero] at hm
          exact absurd hm hm0
        · exact h
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hm
        exact hpm' (hm ▸ Nat.minFac_dvd m)
      have hlt : m' < m := by
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk p)
        rw [hm]
        nlinarith
      have hpn : ¬p ∣ n := by
        intro hd
        have h1 : p ∣ 1 := by
          rw [← Nat.Coprime.gcd_eq_one hmn]
          exact Nat.dvd_gcd (Nat.minFac_dvd m) hd
        exact hp.ne_one (Nat.dvd_one.1 h1)
      have hn0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          simp at hmn
          omega
        · exact h
      have hcop' : Nat.Coprime m' n := Nat.Coprime.coprime_dvd_left ⟨p ^ k, by rw [hm]; ring⟩ hmn
      have hpm'n : ¬p ∣ m' * n := fun h => (hp.dvd_mul.1 h).elim hpm' hpn
      calc b (m * n) = b (p ^ k * (m' * n)) := by rw [hm, mul_assoc]
        _ = b (p ^ k) * b (m' * n) := hb.mul_pow hp (Nat.mul_pos hm'0 hn0) hpm'n k
        _ = b (p ^ k) * (b m' * b n) := by rw [ih m' hlt n hcop']
        _ = b m * b n := by rw [hm, hb.mul_pow hp hm'0 hpm' k]; ring

/-- **The prime powers**: `|b(p^k)| ≤ p^{3k}` when `|b(p)| ≤ 2√p`. -/
theorem norm_pow_le {p : ℕ} (hp : p.Prime) (hbp : ‖b p‖ ≤ 2 * √(p : ℝ)) (k : ℕ) :
    ‖b (p ^ k)‖ ≤ (p : ℝ) ^ (3 * k) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : √(p : ℝ) ≤ p := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [hb.one]
    | 1 => simpa using hbp.trans (two_sqrt_le hp)
    | k + 2 =>
      rw [hb.pow_two_step hp k]
      have i1 := ih (k + 1) (by omega)
      have i0 := ih k (by omega)
      have hpk : 0 ≤ (p : ℝ) ^ (3 * k) := by positivity
      calc ‖b p * b (p ^ (k + 1)) - b (p ^ k)‖ ≤ ‖b p‖ * ‖b (p ^ (k + 1))‖ + ‖b (p ^ k)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (2 * √(p : ℝ)) * (p : ℝ) ^ (3 * (k + 1)) + (p : ℝ) ^ (3 * k) := by gcongr
        _ ≤ (p : ℝ) ^ (3 * (k + 2)) := by
            have e1 : (p : ℝ) ^ (3 * (k + 1)) = (p : ℝ) ^ (3 * k) * (p : ℝ) ^ 3 := by rw [← pow_add]; ring_nf
            have e2 : (p : ℝ) ^ (3 * (k + 2)) = (p : ℝ) ^ (3 * k) * (p : ℝ) ^ 6 := by rw [← pow_add]; ring_nf
            rw [e1, e2]
            have h4 : 2 * √(p : ℝ) * (p : ℝ) ^ 3 + 1 ≤ (p : ℝ) ^ 6 := by
              have hA : 2 * √(p : ℝ) * (p : ℝ) ^ 3 ≤ 2 * (p : ℝ) ^ 4 := by
                have := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ (p : ℝ) ^ 3 by positivity)
                nlinarith
              have h4' : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
              have h16 : (16 : ℝ) ≤ (p : ℝ) ^ 4 := by nlinarith
              have := mul_le_mul_of_nonneg_left h4' (show (0 : ℝ) ≤ (p : ℝ) ^ 4 by positivity)
              nlinarith
            have := mul_le_mul_of_nonneg_left h4 hpk
            nlinarith

/-- **`|b(n)| ≤ n³`** when `|b(p)| ≤ 2√p` at every prime. -/
theorem norm_le (hbp : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ)) : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      simp [hb.one]
    · have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨k, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hnm
          exact absurd hnm hn0
        · exact h
      have hk : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hnm
        exact hpm (hnm ▸ Nat.minFac_dvd n)
      have hlt : m < n := by
        have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk p)
        rw [hnm]
        nlinarith
      rw [hnm, HeckeRec.mul_pow hb hp hm0 hpm k, norm_mul]
      have h1 := hb.norm_pow_le hp (hbp p hp) k
      have h2 := ih m hlt hm0
      push_cast
      calc ‖b (p ^ k)‖ * ‖b m‖ ≤ (p : ℝ) ^ (3 * k) * (m : ℝ) ^ 3 := by gcongr
        _ = ((p : ℝ) ^ k * m) ^ 3 := by ring

/-! ## 2. The local factor -/

/-- **The local factor**: `∑_e b(p^e) X^e = (1 − b(p) X + X²)⁻¹` when `p³ |X| < 1` and `|b(p)| ≤ 2√p`. -/
theorem local_hasSum {p : ℕ} (hp : p.Prime) (hbp : ‖b p‖ ≤ 2 * √(p : ℝ)) {X : ℂ}
    (hX : (p : ℝ) ^ 3 * ‖X‖ < 1) :
    HasSum (fun e : ℕ => b (p ^ e) * X ^ e) (1 - b p * X + X ^ 2)⁻¹ := by
  set c : ℕ → ℂ := fun e => b (p ^ e) * X ^ e with hc
  have hsum : Summable c := by
    refine Summable.of_norm_bounded (g := fun e : ℕ => ((p : ℝ) ^ 3 * ‖X‖) ^ e)
      (summable_geometric_of_lt_one (by positivity) hX) fun e => ?_
    rw [hc, norm_mul, norm_pow, _root_.mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (hb.norm_pow_le hp hbp e) (by positivity)
  set S := ∑' e, c e with hS
  have h1 : S = c 0 + c 1 + ∑' e, c (e + 2) := by
    rw [hS, ← hsum.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have h2 : ∀ e, c (e + 2) = b p * X * c (e + 1) - X ^ 2 * c e := by
    intro e
    simp only [hc]
    rw [hb.pow_two_step hp e]
    ring
  have hs1 : Summable fun e => c (e + 1) := (summable_nat_add_iff 1).2 hsum
  have hshift : ∑' e, c (e + 1) = S - c 0 := by
    rw [hS, hsum.tsum_eq_zero_add]
    ring
  have h3 : ∑' e, c (e + 2) = b p * X * (S - c 0) - X ^ 2 * S := by
    rw [tsum_congr h2, (hs1.mul_left (b p * X)).tsum_sub (hsum.mul_left (X ^ 2)), tsum_mul_left, tsum_mul_left,
      hshift]
  have hc0 : c 0 = 1 := by simp [hc, hb.one]
  have hc1 : c 1 = b p * X := by simp [hc]
  have hmul : S * (1 - b p * X + X ^ 2) = 1 := by
    have := h1
    rw [h3, hc0, hc1] at this
    linear_combination this
  have hne : (1 - b p * X + X ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [show (1 - b p * X + X ^ 2)⁻¹ = S from (eq_inv_of_mul_eq_one_left hmul).symm]
  exact hsum.hasSum

/-! ## 3. The Euler product -/

/-- **The Euler product**: for `Re s > 4`, `∑ b(n) n^{−s} = ∏_p (1 − b(p) p^{−s} + p^{−2s})⁻¹`. -/
theorem euler (hb0 : b 0 = 0) (hbp : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ)) {s : ℂ} (hs : 4 < s.re) :
    ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-s) + ((p : ℂ) ^ (-s)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-s) := by
  set f : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-s) with hf
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hf1 : f 1 = 1 := by simp [hf, hb.one]
  have hf0 : f 0 = 0 := by simp [hf, hb0]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n h
    simp only [hf]
    rw [hb.mul m n h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hsum : Summable (fun n => ‖f n‖) := by
    have hg : Summable fun n : ℕ => (n : ℝ) ^ (3 - s.re) := Real.summable_nat_rpow.2 (by linarith)
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp [hf0]
      exact Real.rpow_nonneg le_rfl _
    · simp only [hf]
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos h, neg_re]
      have hn : (0 : ℝ) < n := by exact_mod_cast h
      calc ‖b n‖ * (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hb.norm_le hbp n h) (by positivity)
        _ = (n : ℝ) ^ (3 - s.re) := by
            rw [sub_eq_add_neg, Real.rpow_add hn]
            norm_cast
  have he := EulerProduct.eulerProduct_tprod hf1 hmul hsum hf0
  rw [← he]
  congr 1
  funext p
  have hpp := p.2
  have hX : (p : ℝ) ^ 3 * ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hpp.pos, neg_re]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have : (p : ℝ) ^ (3 : ℝ) * (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (3 - s.re) := by
      rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
    rw [← Real.rpow_natCast, Nat.cast_ofNat, this]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hloc := hb.local_hasSum hpp (hbp p hpp) hX
  rw [← hloc.tsum_eq]
  congr 1
  funext e
  simp only [hf]
  congr 1
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end HeckeRec

/-! ## 4. The wave -/

open scoped MatrixGroups ContDiff

/-- The coefficients of the wave are odd in `n`. -/
theorem wave_coeff_odd {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z)
    (hodd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    coeffLine ψ (-n) y = -coeffLine ψ n y := by
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  rw [← hfc, ← hfc]
  refine fc_neg_of_odd (slice_periodic hinv hy) (fun x => ?_) n
  have hz : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
  have h := hodd ⟨(x : ℂ) + (y : ℂ) * I, hz⟩
  simp only [slice]
  rw [← h]
  congr 1
  apply Complex.ext <;> simp

/-- The wave is its Fourier series on every line. -/
theorem wave_hasSum {ψ : ℂ → ℂ} (hsm : ∀ n : ℕ, ContDiffOn ℝ n ψ upper)
    (hinv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun n : ℤ => coeffLine ψ n y * cexp (2 * π * I * n * x)) (ψ ((x : ℂ) + (y : ℂ) * I)) := by
  have hfc : ∀ m : ℤ, fc (slice ψ y) m = coeffLine ψ m y := fun m => by rw [fc_eq_integral]; rfl
  have hsl := contDiff_slice hsm hy
  have hper := slice_periodic hinv hy
  have hd1 : ContDiff ℝ ∞ (deriv (slice ψ y)) := by simpa using ContDiff.iterate_deriv 1 hsl
  have hd2 : ContDiff ℝ ∞ (deriv (deriv (slice ψ y))) := by simpa using ContDiff.iterate_deriv 2 hsl
  have hf : ∀ x, HasDerivAt (slice ψ y) (deriv (slice ψ y) x) x := fun x =>
    ((hsl.differentiable (by simp)).differentiableAt).hasDerivAt
  have hf' : ∀ x, HasDerivAt (deriv (slice ψ y)) (deriv (deriv (slice ψ y)) x) x := fun x =>
    ((hd1.differentiable (by simp)).differentiableAt).hasDerivAt
  have h := hasSum_fc hper (periodic_deriv hper) hf hf' hd2.continuous x
  simp only [hfc] at h
  exact h

namespace HeckeWave

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
include h

/-- **The `L`-function of an odd Hecke wave is an Euler product.** There are `C₁ ≠ 0` and `b : ℕ → ℂ` with Hecke's
recursion (`HeckeRec`), `a_n(y) = C₁ b(n) √y K_{s−½}(2π n y)` for `n ≥ 1`, `b(p) = λ_p/√p`, `|b(n)| ≤ n³`, and for
`Re w > 4` `∑ b(n) n^{−w} = ∏_p (1 − b(p) p^{−w} + p^{−2w})⁻¹`. -/
theorem euler : ∃ (C₁ : ℂ) (b : ℕ → ℂ),
    C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
    (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
    ∀ w : ℂ, 4 < w.re →
      ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-w) := by
  obtain ⟨C, hcoef, hrec⟩ := h.coeff_numbers
  have hsm := h.smooth
  have hne := h.ne
  have hinv := h.inv
  have hodd := h.odd
  have hbd : ∀ p : ℕ, p.Prime → ‖lam p‖ ≤ p + 1 := fun p hp => h.lam_le hp
  -- the recursion at a natural number
  have hrecN : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      lam p * C m = (√(p : ℝ) : ℂ) * (C ((p * m : ℕ) : ℤ) + if p ∣ m then C ((m / p : ℕ) : ℤ) else 0) := by
    intro p hp m hm
    have h := hrec p hp m (by exact_mod_cast hm.ne')
    have e1 : ((m : ℤ) * (p : ℤ)) = ((p * m : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h
    by_cases hd : p ∣ m
    · rw [if_pos (Int.natCast_dvd_natCast.2 hd), ← Int.natCast_div] at h
      rw [if_pos hd]
      exact h
    · rw [if_neg (fun h' => hd (Int.natCast_dvd_natCast.1 h'))] at h
      rw [if_neg hd]
      exact h
  have hsp : ∀ p : ℕ, p.Prime → (√(p : ℝ) : ℂ) ≠ 0 := fun p hp => by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hp.pos : (0 : ℝ) < p)).ne'
  -- `C₁ ≠ 0`
  have hC1 : C 1 ≠ 0 := by
    intro h0
    have hall : ∀ n : ℕ, 0 < n → C n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases Nat.lt_or_ge n 2 with h | h
        · have : n = 1 := by omega
          subst this
          exact_mod_cast h0
        · set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          obtain ⟨m, hm⟩ := Nat.minFac_dvd n
          have hm0 : 0 < m := by
            rcases Nat.eq_zero_or_pos m with h' | h'
            · rw [h', mul_zero] at hm
              omega
            · exact h'
          have hlt : m < n := by
            have := hp.two_le
            rw [hm]
            nlinarith
          have h1 := hrecN p hp m hm0
          rw [ih m hlt hm0, mul_zero, ← hm] at h1
          have h2 : (if p ∣ m then C ((m / p : ℕ) : ℤ) else 0) = 0 := by
            split_ifs with hd
            · have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hd) hp.pos
              exact ih (m / p) (lt_of_le_of_lt (Nat.div_le_self m p) hlt) hq
            · rfl
          rw [h2, add_zero] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left (hsp p hp)
    obtain ⟨q, hq, hψq⟩ := hne
    have hq2 : 0 < q.2 := hq.2.2.1
    apply hψq
    have hzero : ∀ n : ℤ, coeffLine ψ n q.2 = 0 := by
      intro n
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have hn' : 0 < -n := by omega
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn'.le
        have hk0 : 0 < k := by omega
        have := wave_coeff_odd hsm hinv hodd hq2 (-n)
        rw [neg_neg] at this
        rw [this, hk, hcoef _ (by exact_mod_cast hk0.ne') _ hq2, hall k hk0, zero_mul, neg_zero]
      · subst hn
        have := wave_coeff_odd hsm hinv hodd hq2 0
        rw [neg_zero] at this
        linear_combination this / 2
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn.le
        have hk0 : 0 < k := by omega
        rw [hk, hcoef _ (by exact_mod_cast hk0.ne') _ hq2, hall k hk0, zero_mul]
    have hs := wave_hasSum hsm hinv hq2 q.1
    simp only [hzero, zero_mul] at hs
    exact hs.unique hasSum_zero
  -- the normalised coefficients
  set b : ℕ → ℂ := fun n => if n = 0 then 0 else C n / C 1 with hbdef
  have hb1 : b 1 = 1 := by simp [hbdef, div_self hC1]
  have hbn : ∀ n : ℕ, 0 < n → b n = C n / C 1 := fun n hn => by simp [hbdef, hn.ne']
  have hbp : ∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ) := by
    intro p hp
    have h := hrecN p hp 1 one_pos
    rw [if_neg (Nat.Prime.not_dvd_one hp), add_zero, Nat.mul_one, Nat.cast_one] at h
    rw [hbn p hp.pos, div_eq_div_iff hC1 (hsp p hp)]
    linear_combination (-1 : ℂ) * h
  have hHR : HeckeRec b := by
    refine ⟨hb1, fun p hp n hn => ?_⟩
    have h := hrecN p hp n hn
    rw [hbp p hp, hbn n hn, hbn (p * n) (Nat.mul_pos hp.pos hn)]
    split_ifs at h ⊢ with hd
    · rw [hbn (n / p) (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)]
      field_simp [hsp p hp]
      linear_combination h
    · field_simp [hsp p hp]
      linear_combination h
  have hb0 : b 0 = 0 := by simp [hbdef]
  have hbound : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
    rw [hbp p hp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, div_le_iff₀ hs0]
    have hss : √(p : ℝ) * √(p : ℝ) = p := Real.mul_self_sqrt hp0.le
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have := hbd p hp
    nlinarith
  refine ⟨C 1, b, hC1, hHR, hb0, fun n hn y hy => ?_, hbp, hHR.norm_le hbound, fun w hw => hHR.euler hb0 hbound hw⟩
  rw [hcoef n (by exact_mod_cast hn.ne') y hy, hbn n hn]
  field_simp

end HeckeWave

/-- **The wave's `L`-function is an Euler product**, for the wave of `exists_hecke_wave`, `s = ½ + iε`
(`HeckeWave.euler`). -/
theorem wave_euler : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) (C₁ : ℂ) (b : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ (∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z) ∧
    (∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
    (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
    ∀ w : ℂ, 4 < w.re →
      ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-w) := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  obtain ⟨C₁, b, h1, h2, h3, h4, h5, h6, h7⟩ := h.euler
  exact ⟨ψ, s, lam, C₁, b, h.smooth, h.ne, h.inv, h.odd, h.lap, h.half, h1, h2, h3, h4, h5, h6, h7⟩

end RH.BilliardBound
