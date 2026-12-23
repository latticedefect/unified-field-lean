import Vendor.Nov22.HeckeTouch

/-!
# Hartnoll–Yang's gauged model at any level: the photon wins by the touch gap

Hartnoll–Yang (arXiv:2612.30019, eqs. 5, 58, 128–130) build the `ℓ = 0` sector of their model from Euler factors
`1/(1 − λx + q x²)` at the Hecke eigenvalues `λ` of `T_q`, `x = q^{−s}`. Its partition function is `Z_M = ∑_α L_α(s)^M`
over the `α`-states, the common eigenvectors of the Hecke operators on the class set. At any level, the Hecke operator of the
class set at a good prime `q` is a half-step family (`YangMills.HalfStepFamily`: Ward, Eichler's balance), whose photon is
the constant vector with `λ = q + 1`.

* `hyFactor q λ x = 1/(1 − λx + q x²)`. `hyFactor_photon`: at the photon it is `1/((1 − x)(1 − qx))`.
* `hy_den_sub`: the two denominators differ by exactly `(q + 1 − λ) x`.
* `hy_den_gap`: for `|λ| ≤ 2√q` that is at least `(√q − 1)² x`, the gap of `RH.HeckeTouch` between the photon and the real
  angles.
* `hy_cusp_lt_photon`: for `q ≥ 2`, `0 < x < 1/q`, every Ramanujan state's factor is positive and below the photon's.
* `hyL S λ s = ∏_{p ∈ S} hyFactor p (λ p) (p^{−s})`, the `α`-state's `L`-function over a finite set `S` of good primes.
  - `hyL_photon`: the photon's is the product of `1/((1 − p^{−s})(1 − p^{1−s}))`, the factors of `ζ(s)ζ(s − 1)`.
  - `hyL_lt_photon`: for real `s > 1`, every Ramanujan state's is below it.
* `free_energy_limit`, `photon_ratio_limit`: for nonnegative weights dominated by one, `(1/M) log ∑ c^M` tends to the log of
  the largest, and under strict domination `∑ c^M / c₀^M → 1`.
* `hy_level_photon`, `hy_level_pages`: **at every level and for every finite set of good primes, for real `s > 1`, the free
  energy density of the `ℓ = 0` sector is the photon's, `−log L_photon(s)`, with no phase transition, and every other
  `α`-state's share of `Z_M` vanishes.** This needs the Ramanujan bound of the half-step families (`HalfStepFamily.Ramanujan`),
  and the hypothesis is used only through `RH.HeckeTouch.cusp_abs_le_vendored`.

Why it is here: it is Hartnoll–Yang's thermodynamic limit (their §5.4, `ℓ = 0`) as a theorem at every level, on the record's
half-step families. It joins their model to the touch gap of `RH.HeckeTouch`. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Filter Topology YangMills

/-! ## 1. One prime -/

/-- Hartnoll–Yang's local factor at the eigenvalue `λ` of `T_q`, at `x = q^{−s}`: `1/(1 − λx + q x²)`. -/
noncomputable def hyFactor (q : ℕ) (lam x : ℝ) : ℝ := 1 / (1 - lam * x + q * x ^ 2)

/-- **The photon's factor** is `1/((1 − x)(1 − qx))`. -/
theorem hyFactor_photon (q : ℕ) (x : ℝ) : hyFactor q ((q : ℝ) + 1) x = 1 / ((1 - x) * (1 - q * x)) := by
  unfold hyFactor
  congr 1
  ring

/-- **The denominators differ by `(q + 1 − λ) x`.** -/
theorem hy_den_sub (q : ℕ) (lam x : ℝ) :
    (1 - lam * x + q * x ^ 2) - (1 - x) * (1 - q * x) = ((q : ℝ) + 1 - lam) * x := by
  ring

/-- **The touch gap**: for `|λ| ≤ 2√q`, `x ≥ 0`, the state's denominator exceeds the photon's by at least `(√q − 1)² x`. -/
theorem hy_den_gap {q : ℕ} {lam x : ℝ} (hl : |lam| ≤ 2 * Real.sqrt q) (hx : 0 ≤ x) :
    (1 - x) * (1 - q * x) + (Real.sqrt q - 1) ^ 2 * x ≤ 1 - lam * x + q * x ^ 2 := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have h1 : lam ≤ 2 * Real.sqrt q := (abs_le.1 hl).2
  have e := hy_den_sub q lam x
  have e2 : (Real.sqrt q - 1) ^ 2 * x = ((q : ℝ) + 1) * x - 2 * Real.sqrt q * x := by
    have : (Real.sqrt q - 1) ^ 2 = (q : ℝ) + 1 - 2 * Real.sqrt q := by nlinarith [hs]
    rw [this]
    ring
  linarith [mul_le_mul_of_nonneg_right h1 hx]

/-- **The photon beats every Ramanujan state at one prime**: for `q ≥ 2`, `0 < x`, `q x < 1` and `|λ| ≤ 2√q`, the state's
factor is positive and strictly below the photon's. -/
theorem hy_cusp_lt_photon {q : ℕ} (hq : 2 ≤ q) {lam x : ℝ} (hl : |lam| ≤ 2 * Real.sqrt q) (hx0 : 0 < x)
    (hx1 : (q : ℝ) * x < 1) :
    0 < hyFactor q lam x ∧ hyFactor q lam x < hyFactor q ((q : ℝ) + 1) x := by
  have hq1 : (1 : ℝ) < Real.sqrt q := by
    have := Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < q by exact_mod_cast hq)
    rwa [Real.sqrt_one] at this
  have hgap : 0 < (Real.sqrt q - 1) ^ 2 * x := mul_pos (pow_pos (by linarith) 2) hx0
  have hq2 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hx2 : x < 1 := by nlinarith
  have hP : 0 < (1 - x) * (1 - q * x) := mul_pos (by linarith) (by linarith)
  have hden := hy_den_gap hl hx0.le
  have hpos : 0 < 1 - lam * x + q * x ^ 2 := by linarith
  refine ⟨one_div_pos.2 hpos, ?_⟩
  rw [hyFactor_photon, hyFactor]
  exact one_div_lt_one_div_of_lt hP (by linarith)

/-! ## 2. A finite set of primes -/

/-- The `α`-state's `L`-function over a finite set `S` of primes at real `s`: `∏_{p ∈ S} 1/(1 − λ_p p^{−s} + p^{1−2s})`. -/
noncomputable def hyL (S : Finset ℕ) (lam : ℕ → ℝ) (s : ℝ) : ℝ := ∏ p ∈ S, hyFactor p (lam p) ((p : ℝ) ^ (-s))

private theorem p_mul_rpow {p : ℕ} (hp : p.Prime) (s : ℝ) : (p : ℝ) * (p : ℝ) ^ (-s) = (p : ℝ) ^ (1 - s) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_one]

/-- **The photon's `L`-function** is the product of `1/((1 − p^{−s})(1 − p^{1−s}))`, the factors of `ζ(s)ζ(s − 1)`. -/
theorem hyL_photon {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (s : ℝ) :
    hyL S (fun p => (p : ℝ) + 1) s = ∏ p ∈ S, 1 / ((1 - (p : ℝ) ^ (-s)) * (1 - (p : ℝ) ^ (1 - s))) := by
  unfold hyL
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hyFactor_photon, p_mul_rpow (hS p hp)]

private theorem photon_factor_pos {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 < s) :
    0 < (1 - (p : ℝ) ^ (-s)) * (1 - (p : ℝ) ^ (1 - s)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have h2 : (p : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  exact mul_pos (by linarith) (by linarith)

theorem hyL_photon_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {s : ℝ} (hs : 1 < s) :
    0 < hyL S (fun p => (p : ℝ) + 1) s := by
  rw [hyL_photon hS]
  exact Finset.prod_pos fun p hp => one_div_pos.2 (photon_factor_pos (hS p hp) hs)

/-- **Every Ramanujan state's `L`-function is below the photon's**: for a nonempty finite set `S` of primes, real `s > 1` and
`|λ_p| ≤ 2√p` on `S`. -/
theorem hyL_lt_photon {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) {s : ℝ} (hs : 1 < s) {lam : ℕ → ℝ}
    (hl : ∀ p ∈ S, |lam p| ≤ 2 * Real.sqrt p) :
    0 < hyL S lam s ∧ hyL S lam s < hyL S (fun p => (p : ℝ) + 1) s := by
  have key : ∀ p ∈ S, 0 < hyFactor p (lam p) ((p : ℝ) ^ (-s)) ∧
      hyFactor p (lam p) ((p : ℝ) ^ (-s)) < hyFactor p ((p : ℝ) + 1) ((p : ℝ) ^ (-s)) := by
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
    refine hy_cusp_lt_photon (hS p hp).two_le (hl p hp) (Real.rpow_pos_of_pos (by linarith) _) ?_
    rw [p_mul_rpow (hS p hp)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  exact ⟨Finset.prod_pos fun p hp => (key p hp).1,
    Finset.prod_lt_prod_of_nonempty (fun p hp => (key p hp).1) (fun p hp => (key p hp).2) hne⟩

/-! ## 3. The thermodynamic limit -/

/-- **The free energy density is the largest weight's**: for weights `c ≥ 0` with `c ≤ c₀ = c a₀ > 0`,
`(1/M) log ∑ c^M → log c₀`. -/
theorem free_energy_limit {A : Type*} [Fintype A] (c : A → ℝ) (a0 : A) (h0 : 0 < c a0) (hnn : ∀ a, 0 ≤ c a)
    (hle : ∀ a, c a ≤ c a0) :
    Tendsto (fun M : ℕ => Real.log (∑ a, c a ^ M) / M) atTop (𝓝 (Real.log (c a0))) := by
  have hlo : ∀ M : ℕ, c a0 ^ M ≤ ∑ a, c a ^ M := fun M =>
    Finset.single_le_sum (f := fun a => c a ^ M) (fun a _ => pow_nonneg (hnn a) M) (Finset.mem_univ a0)
  have hhi : ∀ M : ℕ, ∑ a, c a ^ M ≤ (Fintype.card A : ℝ) * c a0 ^ M := fun M => by
    calc ∑ a, c a ^ M ≤ ∑ _a : A, c a0 ^ M := Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (hnn a) (hle a) M
      _ = (Fintype.card A : ℝ) * c a0 ^ M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a0⟩
  have hup : Tendsto (fun M : ℕ => Real.log (c a0) + Real.log (Fintype.card A) / M) atTop (𝓝 (Real.log (c a0))) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Fintype.card A))).const_add (Real.log (c a0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [le_div_iff₀ hM', mul_comm, ← Real.log_pow]
    exact Real.log_le_log (pow_pos h0 M) (hlo M)
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hc0 : (Fintype.card A : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < Fintype.card A).ne'
    rw [div_le_iff₀ hM', add_mul, div_mul_cancel₀ _ hM'.ne', mul_comm (Real.log (c a0)), ← Real.log_pow,
      ← Real.log_mul (pow_pos h0 M).ne' hc0, mul_comm]
    exact Real.log_le_log (lt_of_lt_of_le (pow_pos h0 M) (hlo M)) (hhi M)

/-- **Only the largest weight survives**: under strict domination, `∑ c^M / c₀^M → 1`. -/
theorem photon_ratio_limit {A : Type*} [Fintype A] [DecidableEq A] (c : A → ℝ) (a0 : A) (h0 : 0 < c a0)
    (hnn : ∀ a, 0 ≤ c a) (hlt : ∀ a ≠ a0, c a < c a0) :
    Tendsto (fun M : ℕ => (∑ a, c a ^ M) / c a0 ^ M) atTop (𝓝 1) := by
  have e : ∀ M : ℕ, (∑ a, c a ^ M) / c a0 ^ M = ∑ a, (c a / c a0) ^ M := fun M => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => (div_pow _ _ _).symm
  simp_rw [e]
  have h : Tendsto (fun M : ℕ => ∑ a, (c a / c a0) ^ M) atTop (𝓝 (∑ a : A, if a = a0 then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun a _ => ?_
    by_cases ha : a = a0
    · subst ha
      simp only [div_self h0.ne', if_true]
      exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun M => by simp
    · simp only [ha, if_false]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hnn a) h0.le) ((div_lt_one h0).2 (hlt a ha))
  simpa using h

/-! ## 4. At every level -/

/-- **Hartnoll–Yang's `ℓ = 0` sector at any level**: for `α`-states with Hecke eigenvalues `λ_a p` on a nonempty finite set `S`
of primes, the photon `a₀` (`λ = p + 1`) and every other state under Ramanujan's bound, at every real `s > 1` the free energy
density `(1/M) log Z_M` tends to `log L_photon(s)` and the photon's share of `Z_M` tends to `1`. -/
theorem hy_level_photon {A : Type*} [Fintype A] [DecidableEq A] {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) (lam : A → ℕ → ℝ) (a0 : A) (hph : ∀ p ∈ S, lam a0 p = p + 1)
    (hcusp : ∀ a ≠ a0, ∀ p ∈ S, |lam a p| ≤ 2 * Real.sqrt p) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun M : ℕ => Real.log (∑ a, hyL S (lam a) s ^ M) / M) atTop
        (𝓝 (Real.log (hyL S (fun p => (p : ℝ) + 1) s))) ∧
      Tendsto (fun M : ℕ => (∑ a, hyL S (lam a) s ^ M) / hyL S (fun p => (p : ℝ) + 1) s ^ M) atTop (𝓝 1) := by
  have h0 : hyL S (lam a0) s = hyL S (fun p => (p : ℝ) + 1) s :=
    Finset.prod_congr rfl fun p hp => by rw [hph p hp]
  have hpos := hyL_photon_pos hS hs
  have hcmp : ∀ a ≠ a0, 0 < hyL S (lam a) s ∧ hyL S (lam a) s < hyL S (fun p => (p : ℝ) + 1) s := fun a ha =>
    hyL_lt_photon hS hne hs (hcusp a ha)
  have hnn : ∀ a, 0 ≤ hyL S (lam a) s := fun a => by
    by_cases ha : a = a0
    · rw [ha, h0]; exact hpos.le
    · exact (hcmp a ha).1.le
  have hle : ∀ a, hyL S (lam a) s ≤ hyL S (lam a0) s := fun a => by
    by_cases ha : a = a0
    · rw [ha]
    · rw [h0]; exact (hcmp a ha).2.le
  have hlt : ∀ a ≠ a0, hyL S (lam a) s < hyL S (lam a0) s := fun a ha => by rw [h0]; exact (hcmp a ha).2
  have h0' : 0 < hyL S (lam a0) s := by rw [h0]; exact hpos
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact free_energy_limit (fun a => hyL S (lam a) s) a0 h0' hnn hle
  · rw [← h0]
    exact photon_ratio_limit (fun a => hyL S (lam a) s) a0 h0' hnn hlt

/-- **On the record's half-step families**: given, at each `p ∈ S`, a half-step family on the class set with `q = p` and
Ramanujan's bound, and `α`-states that are common eigenvectors, nonzero, the others mass-orthogonal to the photon, the
conclusion of `hy_level_photon` holds. -/
theorem hy_level_pages {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A] {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) (F : ℕ → HalfStepFamily ι) (hq : ∀ p ∈ S, (F p).q = p) (hram : ∀ p ∈ S, (F p).Ramanujan)
    (v : A → ι → ℝ) (lam : A → ℕ → ℝ) (a0 : A) (hph : ∀ p ∈ S, lam a0 p = p + 1)
    (heig : ∀ a, ∀ p ∈ S, ∀ i, ∑ j, ((F p).count i j : ℝ) * v a j = lam a p * v a i)
    (hperp : ∀ a ≠ a0, ∀ p ∈ S, ∑ i, (F p).mass i * v a i = 0) (hv : ∀ a, v a ≠ 0) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun M : ℕ => Real.log (∑ a, hyL S (lam a) s ^ M) / M) atTop
        (𝓝 (Real.log (hyL S (fun p => (p : ℝ) + 1) s))) ∧
      Tendsto (fun M : ℕ => (∑ a, hyL S (lam a) s ^ M) / hyL S (fun p => (p : ℝ) + 1) s ^ M) atTop (𝓝 1) := by
  refine hy_level_photon hS hne lam a0 hph (fun a ha p hp => ?_) hs
  have h := RH.HeckeTouch.cusp_abs_le_vendored (F p) (hram p hp) (v a) (lam a p) (heig a p hp) (hperp a ha p hp) (hv a)
  rwa [hq p hp] at h

end RH.BilliardBound
