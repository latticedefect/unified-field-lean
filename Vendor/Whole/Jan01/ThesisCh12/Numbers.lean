import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2

/-!
# Thesis chapter 12 (September text): the integers, the golden powers and the depth algebra

Every exact number of chapter 12 that is arithmetic, with the golden algebra it rests on. The physical readings (gravity at
depth `214`, thermal at `−47`, `Ω_Λ = 13/19`, `n_s = 27/28`, …) are the chapter's identifications and are **speculative**
where they are compared with measurement; what is here is exact.

* **Lucas–Binet** (`lucas_binet`, on Tom's `RH.Thesis.Framework.Substrate.lucas`): `L_n = φⁿ + ψⁿ`. Hence the odd-sector power
  sums `(1/φ)^{2n} + (−φ)^{2n} = L_{2n}` (`odd_power_sum`): `L₄ = 7 = b`, `L₈ = 47`. `L_{n+1} = F_n + F_{n+2}`
  (`lucas_fib`), so `L₉₄ = 44140595050111976643` (`lucas_94`).
* **Norms** (`norm_phi_odd`): `N(φ^{−47}) = −1`; the half depth `√(φ^{−47}) = φ^{−47/2}` (`half_depth`).
* **The depth algebra** (`depths`): `214 = 2·107 = 240 − 26`, `107 = 12·9 − 1` prime, `214 − 47 = 167`, `214 + 47 + 1 = 263 − 1`,
  the signed span `214 + 47 = 261`, `84 = 107 − 23`, `c₈ = 2·107 − 240 = −26`.
* **The corner Gram** (`corner_gram`): `det [[2,1],[1,84]] = 167` and `U = [[0,−1],[1,2]]`, `det U = 1`, takes it to
  `[[84,167],[167,334]]`.
* **`m_Pl` from `α_G`** (`planck_from_alphaG`): `(m_e/m_Pl)² = φ^{−214}·25/27` forces `m_Pl = m_e φ^{107} √(27/25)`.
* **Coordinates of time** (`gammaG_time`): `φ^{−2τ/log φ} = e^{−2τ}`.
* **Invariant subspaces** (`invariant_dims`): sums of sub-multisets of `{1, 1, 1, 12}` are `{0, 1, 2, 3, 12, 13, 14, 15}`: no
  `4`, `8`, `7` or `11`.
* **Incompressibility** (`poisson_incompressible`): `ν = (dK − 2μ)/(d(d−1)K + 2μ) → 1/(d − 1)` as `K → ∞`.
* **The collapse periods** (`flip_periods`): `log 2 < log 3 < log 5 < 2.496 < log 13`.
* **The BTV, Moore, budget, Bekenstein, fold and inflation integers** (`btv`, `counts`, `budget`, `folds`, `inflation`,
  `kerr_cft_8d`, `photon_cost`, `s_par_conformal`).
-/

set_option autoImplicit false

namespace RH.ThesisCh12.Numbers

open Real

attribute [-instance] Classical.propDecidable Classical.decEq

/-- Tom's Lucas numbers, `RH.Thesis.Framework.Substrate.lucas`. -/
local notation "Lu" => RH.Thesis.Framework.Substrate.lucas

/-! ## 1. Lucas numbers and the golden pair -/

/-- **Lucas–Binet**: `L_n = φⁿ + ψⁿ`. -/
theorem lucas_binet : ∀ n, (Lu n : ℝ) = goldenRatio ^ n + goldenConj ^ n
  | 0 => by simp [RH.Thesis.Framework.Substrate.lucas]; norm_num
  | 1 => by simp [RH.Thesis.Framework.Substrate.lucas, goldenRatio_add_goldenConj]
  | n + 2 => by
    rw [RH.Thesis.Framework.Substrate.lucas, Nat.cast_add, lucas_binet (n + 1), lucas_binet n]
    have h1 : goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
      calc goldenRatio ^ (n + 2) = goldenRatio ^ n * goldenRatio ^ 2 := by ring
        _ = goldenRatio ^ n * (goldenRatio + 1) := by rw [goldenRatio_sq]
        _ = _ := by ring
    have h2 : goldenConj ^ (n + 2) = goldenConj ^ (n + 1) + goldenConj ^ n := by
      calc goldenConj ^ (n + 2) = goldenConj ^ n * goldenConj ^ 2 := by ring
        _ = goldenConj ^ n * (goldenConj + 1) := by rw [goldenConj_sq]
        _ = _ := by ring
    rw [h1, h2]; ring

/-- **The odd-sector power sums**: `(1/φ)^{2n} + (−φ)^{2n} = L_{2n}` — the trace of `B₂(167)^{2n}` on the golden plane. -/
theorem odd_power_sum (n : ℕ) : goldenRatio⁻¹ ^ (2 * n) + (-goldenRatio) ^ (2 * n) = Lu (2 * n) := by
  rw [lucas_binet, inv_goldenRatio, Even.neg_pow ⟨n, by ring⟩, Even.neg_pow ⟨n, by ring⟩, add_comm]

/-- **`L₄ = 7` and `L₈ = 47`** as the odd-sector power sums: `b = σ₄(orbit a)`, the thermal depth. -/
theorem sigma4_and_L8 :
    goldenRatio⁻¹ ^ 4 + (-goldenRatio) ^ 4 = 7 ∧ goldenRatio⁻¹ ^ 8 + (-goldenRatio) ^ 8 = 47 := by
  have h4 := odd_power_sum 2
  have h8 := odd_power_sum 4
  simp only [Nat.reduceMul] at h4 h8
  rw [h4, h8]
  have a : Lu 4 = 7 := by decide
  rw [a, RH.Thesis.Framework.Substrate.lucas_8_eq_47]; norm_num

/-- **`L_{n+1} = F_n + F_{n+2}`.** -/
theorem lucas_fib : ∀ n, Lu (n + 1) = Nat.fib n + Nat.fib (n + 2)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [show n + 2 + 1 = (n + 1) + 2 by ring, RH.Thesis.Framework.Substrate.lucas, lucas_fib (n + 1), lucas_fib n]
    simp only [Nat.fib_add_two]
    ring

/-- **The height of rung 47**: `L₉₄ = 44140595050111976643`. -/
theorem lucas_94 : Lu 94 = 44140595050111976643 := by
  rw [show 94 = 93 + 1 from rfl, lucas_fib]
  decide

/-- **`N(φ^{−47}) = −1`**: the norm of an odd golden power. -/
theorem norm_phi_odd : goldenRatio ^ (-47 : ℤ) * goldenConj ^ (-47 : ℤ) = -1 := by
  rw [← mul_zpow, goldenRatio_mul_goldenConj]; norm_num

/-- **The half depth**: `√(φ^{−47}) = φ^{−47/2}`. -/
theorem half_depth : Real.sqrt (goldenRatio ^ (-47 : ℝ)) = goldenRatio ^ (-47 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul goldenRatio_pos.le]; norm_num

/-! ## 2. Depths -/

/-- **The depth algebra.** -/
theorem depths :
    214 = 2 * 107 ∧ 214 = 240 - 26 ∧ 107 = 12 * 9 - 1 ∧ Nat.Prime 107 ∧ 214 - 47 = 167 ∧ 214 + 47 + 1 = 263 - 1 ∧
      (214 : ℤ) - (-47) = 261 ∧ 84 = 107 - (47 - 1) / 2 ∧ 2 * 107 - 47 = 167 ∧ (2 * 107 - 240 : ℤ) = -26 ∧
      12 - 1 = 11 ∧ 12 + 6 - 1 = 17 := by
  refine ⟨rfl, rfl, rfl, by norm_num, rfl, rfl, by norm_num, rfl, rfl, by norm_num, rfl, rfl⟩

/-- **The corner Gram block**: `det [[2,1],[1,84]] = 2·107 − 47 = 167`, and the unimodular `U = [[0,−1],[1,2]]` takes it to
`[[84,167],[167,334]]`. -/
theorem corner_gram :
    (!![2, 1; 1, 84] : Matrix (Fin 2) (Fin 2) ℤ).det = 167 ∧ (!![0, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      Matrix.transpose (!![0, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) * !![2, 1; 1, 84] * !![0, -1; 1, 2] =
        !![84, 167; 167, 334] ∧
      (!![84, 167; 167, 334] : Matrix (Fin 2) (Fin 2) ℤ).det = 167 := by
  refine ⟨by rw [Matrix.det_fin_two_of]; norm_num, by rw [Matrix.det_fin_two_of]; norm_num, ?_,
    by rw [Matrix.det_fin_two_of]; norm_num⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **`m_Pl` from the coupling**: `(m_e/m_Pl)² = φ^{−214}·25/27` with both masses positive gives
`m_Pl = m_e φ^{107} √(27/25)`. -/
theorem planck_from_alphaG {me mP : ℝ} (he : 0 < me) (hP : 0 < mP)
    (h : (me / mP) ^ 2 = (goldenRatio ^ 214)⁻¹ * (25 / 27)) :
    mP = me * goldenRatio ^ 107 * Real.sqrt (27 / 25) := by
  have hg : 0 < goldenRatio ^ 107 := pow_pos goldenRatio_pos _
  have hs : Real.sqrt (27 / 25) ^ 2 = 27 / 25 := Real.sq_sqrt (by norm_num)
  have hmP : mP ^ 2 = me ^ 2 * (goldenRatio ^ 214) * (27 / 25) := by
    have hP2 : mP ^ 2 ≠ 0 := by positivity
    have hg2 : goldenRatio ^ 214 ≠ 0 := by positivity
    rw [div_pow] at h
    generalize goldenRatio ^ 214 = P at h hg2 ⊢
    rw [div_eq_iff hP2] at h
    field_simp at h ⊢
    linarith
  rw [← pow_left_inj₀ hP.le (by positivity) (two_ne_zero), hmP]
  rw [mul_pow, mul_pow, hs, ← pow_mul]

/-- **Depth as a coordinate**: `n = τ/log φ` turns `φ^{−2n}` into `e^{−2τ}`. -/
theorem gammaG_time (τ : ℝ) : goldenRatio ^ (-2 * (τ / Real.log goldenRatio)) = Real.exp (-2 * τ) := by
  have hl : Real.log goldenRatio ≠ 0 := (Real.log_pos one_lt_goldenRatio).ne'
  rw [Real.rpow_def_of_pos goldenRatio_pos]
  congr 1
  calc Real.log goldenRatio * (-2 * (τ / Real.log goldenRatio))
      = -2 * τ * (Real.log goldenRatio / Real.log goldenRatio) := by ring
    _ = -2 * τ := by rw [div_self hl, mul_one]

/-! ## 3. Invariant subspaces and elastic limits -/

/-- **The invariant dimensions** of a squarefree operator with primary components of dimensions `1, 1, 1, 12`:
`{0, 1, 2, 3, 12, 13, 14, 15}`; none of `4, 8` (carriers) or `7, 11` (kernels of quotients of dimension 8, 4). -/
theorem invariant_dims :
    (Finset.univ.powerset.image fun s : Finset (Fin 4) => ∑ i ∈ s, (![1, 1, 1, 12] : Fin 4 → ℕ) i) =
      {0, 1, 2, 3, 12, 13, 14, 15} ∧
      4 ∉ ({0, 1, 2, 3, 12, 13, 14, 15} : Finset ℕ) ∧ 8 ∉ ({0, 1, 2, 3, 12, 13, 14, 15} : Finset ℕ) ∧
      7 ∉ ({0, 1, 2, 3, 12, 13, 14, 15} : Finset ℕ) ∧ 11 ∉ ({0, 1, 2, 3, 12, 13, 14, 15} : Finset ℕ) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The incompressible limit**: `ν = (dK − 2μ)/(d(d−1)K + 2μ) → 1/(d − 1)` as the bulk modulus `K → ∞` (`d > 1`); `1/2` in
three dimensions. -/
theorem poisson_incompressible {d μ : ℝ} (hd : 1 < d) :
    Filter.Tendsto (fun K => (d * K - 2 * μ) / (d * (d - 1) * K + 2 * μ)) Filter.atTop (nhds (1 / (d - 1))) := by
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  have h0 : Filter.Tendsto (fun K : ℝ => 2 * μ / K) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hnum : Filter.Tendsto (fun K : ℝ => d - 2 * μ / K) Filter.atTop (nhds (d - 0)) := tendsto_const_nhds.sub h0
  have hden : Filter.Tendsto (fun K : ℝ => d * (d - 1) + 2 * μ / K) Filter.atTop (nhds (d * (d - 1) + 0)) :=
    tendsto_const_nhds.add h0
  have hq := hnum.div hden (by rw [add_zero]; exact mul_ne_zero hd0 hd1)
  rw [sub_zero, add_zero, show d / (d * (d - 1)) = 1 / (d - 1) by field_simp] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with K hK
  rw [Pi.div_apply]
  have hK0 : K ≠ 0 := hK.ne'
  rw [show d - 2 * μ / K = (d * K - 2 * μ) / K by field_simp,
    show d * (d - 1) + 2 * μ / K = (d * (d - 1) * K + 2 * μ) / K by field_simp, div_div_div_cancel_right₀ hK0]

/-- **The collapse periods**: `log 2 < log 3 < log 5 < 2.496 < log 13`. -/
theorem flip_periods :
    Real.log 2 < Real.log 3 ∧ Real.log 3 < Real.log 5 ∧ Real.log 5 < 2.496 ∧ (2.496 : ℝ) < Real.log 13 := by
  refine ⟨Real.log_lt_log (by norm_num) (by norm_num), Real.log_lt_log (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.496 by norm_num)
    linarith
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp 2.496 < Real.exp 2.5 := Real.exp_lt_exp.mpr (by norm_num)
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h5 : Real.exp 2.5 ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h169 : Real.exp 2.5 ^ 2 < 13 ^ 2 := by
      rw [h5]
      have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := pow_lt_pow_left₀ he he0.le (by norm_num)
      linarith [show (2.7182818286 : ℝ) ^ 5 < 169 by norm_num]
    have h25 : Real.exp 2.5 < 13 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h169
    linarith

/-! ## 4. The chapter's integers -/

/-- **BTV at `n₁ = 12`**: `n_{1/2} = 48 = σ₁Z_A`, `n₀' = 36 = n_cZ_A = Z_B²`, `β_{1/G} ∝ 48 − 48 + 36 = 36`, dof
`12 : 48 : 72 = 1 : 4 : 6`; `n_cZ_A = Z_B²` with `Z_A = σ₁n_c` only at `σ₁ = 4`; `n₁ = 14`: `56`, `42`. -/
theorem btv :
    4 * 12 = 48 ∧ 48 = 4 * 12 ∧ 3 * 12 = 36 ∧ 36 = 6 ^ 2 ∧ (48 - 4 * 12 + 36 : ℤ) = 36 ∧
      (12 * 1 = 12 ∧ 12 * 4 = 48 ∧ 12 * 6 = 72) ∧ (∀ s : ℕ, 3 * (s * 3) = 6 ^ 2 ↔ s = 4) ∧
      4 * 14 = 56 ∧ 3 * 14 = 42 ∧ 12 = 8 + 3 + 1 ∧ 8 + 4 = 12 := by
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, ⟨rfl, rfl, rfl⟩, fun s => ⟨fun h => by omega, fun h => by subst h; rfl⟩,
    rfl, rfl, rfl, rfl⟩

/-- **The 48, 144, 768 and Moore sums**: `11 + 10 + 13 + 14 = 48 = 3·16`, `144 = 12² = 4·36`, `−768 = −48·16`,
`5 + 11 + 47 = 63 = 7·9`, `3·4 + 3·5 + 4·5 = 47`, `196883 = 47·59·71`, `47 = 8² − 17`, `47 % 5 = 2`, `24/12 = 2`,
`1152 = 144·8`, `2·144 = 288`, `2·4² = 32`, `19 + 19 = 38`. -/
theorem counts :
    11 + 10 + 13 + 14 = 48 ∧ 48 = 3 * 16 ∧ 144 = 12 ^ 2 ∧ 144 = 4 * 36 ∧ (-768 : ℤ) = -48 * 16 ∧ 5 + 11 + 47 = 63 ∧
      63 = 7 * 9 ∧ 3 * 4 + 3 * 5 + 4 * 5 = 47 ∧ 196883 = 47 * 59 * 71 ∧ 8 ^ 2 - 17 = 47 ∧ 47 % 5 = 2 ∧ 24 / 12 = 2 ∧
      1152 = 144 * 8 ∧ 2 * 144 = 288 ∧ 2 * 4 ^ 2 = 32 ∧ 19 + 19 = 38 := by
  refine ⟨rfl, rfl, rfl, rfl, by norm_num, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The energy budget on `19²`**: `Ω_Λ = 13/19`, `Ω_m = (2 + 4)/19 = 6/19`, `Ω_b = (6/19)(3/19) = 18/361`,
`Ω_DM = (6/19)(16/19) = 96/361`; `247 + 96 + 18 = 361`, `247 = 13·19`, `96 = 32·3`, `18 = 17 + 1`; `Ω_DM/Ω_b = 16/3`,
`Ω_Λ/Ω_m = 13/6`; `η_B`'s prefactor `4 + 3/48 = 65/16 = 5·13/2⁴`; `k_B`'s `19/17` with `19 = 15 + 4`. -/
theorem budget :
    ((13 : ℚ) / 19 + 6 / 19 = 1) ∧ ((2 + 4 : ℚ) / 19 = 6 / 19) ∧ ((6 : ℚ) / 19 * (3 / 19) = 18 / 361) ∧
      ((6 : ℚ) / 19 * (16 / 19) = 96 / 361) ∧ (247 + 96 + 18 = 19 ^ 2) ∧ 247 = 13 * 19 ∧ 96 = 32 * 3 ∧ 18 = 17 + 1 ∧
      ((96 : ℚ) / 361 / (18 / 361) = 16 / 3) ∧ ((13 : ℚ) / 19 / (6 / 19) = 13 / 6) ∧
      ((4 : ℚ) + 3 / 48 = 65 / 16) ∧ ((65 : ℚ) / 16 = 5 * 13 / 2 ^ 4) ∧ 19 = 15 + 4 ∧ Nat.Prime 19 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, by norm_num⟩

/-- **The fold count and the Bekenstein integers**: `1 + 2 + 4 + 8 = 15 = 2⁴ − 1`, `12 = 4 + 8`, `14 = 2 + 4 + 8`,
`Z_A = σ₁·n_c`, `b = n_c + σ₁`, `σ₁ = n_c + 1`, `3x²/12 = x²/4`, the Golay radius `⌊(8 − 1)/2⌋ = 3`, the radius classes
`24 + 24 + 144 + 24 + 24 = 240`. -/
theorem folds :
    1 + 2 + 4 + 8 = 15 ∧ 15 = 2 ^ 4 - 1 ∧ 12 = 4 + 8 ∧ 14 = 2 + 4 + 8 ∧ 12 = 4 * 3 ∧ 7 = 3 + 4 ∧ 4 = 3 + 1 ∧
      (∀ x : ℝ, 3 * x ^ 2 / 12 = x ^ 2 / 4) ∧ (8 - 1) / 2 = 3 ∧ 24 + 24 + 144 + 24 + 24 = 240 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => by ring, rfl, rfl⟩

/-- **Inflation integers**: `dim SO(8) = C(8, 2) = 28 = σ₁·b`, `1 − 27/28 = 1/28`, `F₁₀ = 55`. -/
theorem inflation : Nat.choose 8 2 = 28 ∧ 4 * 7 = 28 ∧ (1 - 27 / 28 : ℚ) = 1 / 28 ∧ Nat.fib 10 = 55 := by
  refine ⟨by decide, rfl, by norm_num, by decide⟩

/-- **The 8D Kerr/CFT numbers**: `c_i = Z_AJ_i/(n_cS) = 4J_i/5`, `c_i = 12` at `J_i = 15`, `(2πT_i)² = (3√5)² = 45`, the shared
UV scale `(2√3)² = 12`, the Hashimoto `(2√7/5)² = 28/25` and `(2√2)² = 8`. -/
theorem kerr_cft_8d :
    (∀ J : ℝ, 12 * J / (3 * 5) = 4 * J / 5) ∧ (12 : ℝ) * 15 / (3 * 5) = 12 ∧ (3 * Real.sqrt 5) ^ 2 = 45 ∧
      (2 * Real.sqrt 3) ^ 2 = 12 ∧ (2 * Real.sqrt 7 / 5) ^ 2 = 28 / 25 ∧ (2 * Real.sqrt 2) ^ 2 = 8 := by
  refine ⟨fun J => by ring, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **The photon's cost per flip**: `x_q(1) = q¹ + q⁰ = q + 1`, so `u_γ = 1/(q + 1)`: `1/4, 1/8, 1/12` at `q = 3, 7, 11`;
`log₂ 4 = 2`, `log₂ 8 = 3`; the cutoff-moment ratio `(1/4)/(1/2) = 1/2 = 6/12`. -/
theorem photon_cost :
    (∀ q : ℝ, 0 < q → q ^ (1 : ℝ) + q ^ (1 - 1 : ℝ) = q + 1) ∧ ((1 : ℚ) / (3 + 1) = 1 / 4 ∧ (1 : ℚ) / (7 + 1) = 1 / 8 ∧
      (1 : ℚ) / (11 + 1) = 1 / 12) ∧ Real.logb 2 4 = 2 ∧ Real.logb 2 8 = 3 ∧ ((1 : ℚ) / 4 / (1 / 2) = 1 / 2) ∧
      ((1 : ℚ) / 2 = 6 / 12) := by
  refine ⟨fun q hq => by rw [Real.rpow_one, sub_self, Real.rpow_zero], by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  · rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num

/-- **The conformal factor of `S_∥ = [I | φI]`**: `1 + φ² = (5 + √5)/2`. -/
theorem s_par_conformal : 1 + goldenRatio ^ 2 = (5 + Real.sqrt 5) / 2 := by
  rw [goldenRatio_sq, goldenRatio]; ring

/-- **The height ratio**: the place normalisation `h₁` cancels, `h₁φ⁰/(h₁φ^{214}) = (φ^{214})⁻¹`. -/
theorem height_cancel {h : ℝ} (hh : h ≠ 0) :
    h * goldenRatio ^ 0 / (h * goldenRatio ^ 214) = (goldenRatio ^ 214)⁻¹ := by
  have : goldenRatio ^ 214 ≠ 0 := pow_ne_zero _ goldenRatio_pos.ne'
  field_simp

end RH.ThesisCh12.Numbers
