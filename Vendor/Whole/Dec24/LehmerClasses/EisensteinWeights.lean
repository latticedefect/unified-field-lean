import Vendor.Whole.Dec24.LehmerClasses.EisensteinTheta

/-!
# `E₈ = E₄²`, `E₁₀ = E₄E₆` and `1728 Δ = E₄³ − E₆²` in `ℤ[[q]]`

Weight `8` and `10` have one level-one form each, so a form there is fixed by its first two `q`-coefficients
(`RH.LeechLock.eq_zero_of_coeff_zero_one`). With Mathlib's Eisenstein expansions (`EisensteinSeries.E_qExpansion_coeff`,
`B₈ = −1/30`, `B₁₀ = 5/66` from `RH.Rank24Ladder.bernoulli_values`):

* `1 + 480 Σ σ₇(n) qⁿ = (1 + 240 Σ σ₃(n) qⁿ)²` (`e4Z_sq`), i.e. `S₇ = S₃ + 120 S₃²` (`sZ7_eq`);
* `1 − 264 Σ σ₉(n) qⁿ = (1 + 240 Σ σ₃(n) qⁿ)(1 − 504 Σ σ₅(n) qⁿ)` (`e4Z_mul_e6Z`), i.e.
  `11 S₉ = 21 S₅ − 10 S₃ + 5040 S₃S₅` (`sZ9_eq`);
* `Δ = Σ τ(n) qⁿ` over `ℤ` (`deltaZ`, the coefficients `RH.RamanujanBlock.tauZ`) has `1728 Δ = E₄³ − E₆²` (`deltaZ_spec`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerClasses

open UpperHalfPlane ModularForm
open scoped ArithmeticFunction.sigma MatrixGroups
open RH.RamanujanBlock (e4Z e6Z sZ tauZ)

/-! ## 1. `E₈` and `E₁₀` -/

/-- Mathlib's normalised Eisenstein series of weight 8. -/
abbrev E8 : ModularForm 𝒮ℒ 8 := ModularForm.E (k := 8) (by norm_num)

/-- Mathlib's normalised Eisenstein series of weight 10. -/
abbrev E10 : ModularForm 𝒮ℒ 10 := ModularForm.E (k := 10) (by norm_num)

/-- `1 + 480 Σ σ₇(n) qⁿ` over `ℤ`. -/
def e8Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else 480 * (σ 7 n : ℤ)

/-- `1 − 264 Σ σ₉(n) qⁿ` over `ℤ`. -/
def e10Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else -264 * (σ 9 n : ℤ)

theorem qExp_E8 : qExpansion 1 E8 = PowerSeries.map (Int.castRingHom ℂ) e8Z := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨4, rfl⟩ n, PowerSeries.coeff_map]
  simp only [e8Z, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · rw [RH.Rank24Ladder.bernoulli_values.2.2.2.1]
    push_cast
    norm_num

theorem qExp_E10 : qExpansion 1 E10 = PowerSeries.map (Int.castRingHom ℂ) e10Z := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨5, rfl⟩ n, PowerSeries.coeff_map]
  simp only [e10Z, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · rw [RH.Rank24Ladder.bernoulli_values.2.2.2.2.1]
    push_cast
    norm_num

/-- **`E₄² = E₈`** on `q`-expansions. -/
theorem qExp_E4_sq : qExpansion 1 E₄ * qExpansion 1 E₄ = qExpansion 1 E8 := by
  set A : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by norm_num) (E₄.mul E₄) rfl
  set g : ModularForm 𝒮ℒ 8 := A - E8
  have hq : qExpansion 1 ⇑g = qExpansion 1 E₄ * qExpansion 1 E₄ - qExpansion 1 E8 := by
    rw [show (⇑g : ℍ → ℂ) = ⇑A - ⇑E8 from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A E8,
      show (⇑A : ℍ → ℂ) = ⇑E₄ * ⇑E₄ from rfl,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₄ E₄]
  have h0 : (qExpansion 1 g).coeff 0 = 0 := by
    rw [hq, RH.RamanujanBlock.qExp_E4, qExp_E8, ← map_mul, ← map_sub, PowerSeries.coeff_map]
    simp [e4Z, e8Z]
  have h1 : (qExpansion 1 g).coeff 1 = 0 := by
    rw [hq, RH.RamanujanBlock.qExp_E4, qExp_E8, ← map_mul, ← map_sub, PowerSeries.coeff_map]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, e4Z, e8Z, ArithmeticFunction.sigma_apply]
  have hg : g = 0 := RH.LeechLock.eq_zero_of_coeff_zero_one (by norm_num) g h0 h1
  rw [hg, FunLike.coe_zero, qExpansion_zero] at hq
  exact (sub_eq_zero.1 hq.symm)

/-- **`E₄E₆ = E₁₀`** on `q`-expansions. -/
theorem qExp_E4_mul_E6 : qExpansion 1 E₄ * qExpansion 1 E₆ = qExpansion 1 E10 := by
  set A : ModularForm 𝒮ℒ 10 := ModularForm.mcast (by norm_num) (E₄.mul E₆) rfl
  set g : ModularForm 𝒮ℒ 10 := A - E10
  have hq : qExpansion 1 ⇑g = qExpansion 1 E₄ * qExpansion 1 E₆ - qExpansion 1 E10 := by
    rw [show (⇑g : ℍ → ℂ) = ⇑A - ⇑E10 from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A E10,
      show (⇑A : ℍ → ℂ) = ⇑E₄ * ⇑E₆ from rfl,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₄ E₆]
  have h0 : (qExpansion 1 g).coeff 0 = 0 := by
    rw [hq, RH.RamanujanBlock.qExp_E4, RH.RamanujanBlock.qExp_E6, qExp_E10, ← map_mul, ← map_sub,
      PowerSeries.coeff_map]
    simp [e4Z, e6Z, e10Z]
  have h1 : (qExpansion 1 g).coeff 1 = 0 := by
    rw [hq, RH.RamanujanBlock.qExp_E4, RH.RamanujanBlock.qExp_E6, qExp_E10, ← map_mul, ← map_sub,
      PowerSeries.coeff_map]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, e4Z, e6Z, e10Z, ArithmeticFunction.sigma_apply]
  have hg : g = 0 := RH.LeechLock.eq_zero_of_coeff_zero_one (by norm_num) g h0 h1
  rw [hg, FunLike.coe_zero, qExpansion_zero] at hq
  exact (sub_eq_zero.1 hq.symm)

/-- **`E₈ = E₄²` in `ℤ[[q]]`.** -/
theorem e4Z_sq : e4Z ^ 2 = e8Z := by
  apply map_intCast_injective
  rw [map_pow, sq, ← RH.RamanujanBlock.qExp_E4, ← qExp_E8, qExp_E4_sq]

/-- **`E₁₀ = E₄E₆` in `ℤ[[q]]`.** -/
theorem e4Z_mul_e6Z : e4Z * e6Z = e10Z := by
  apply map_intCast_injective
  rw [map_mul, ← RH.RamanujanBlock.qExp_E4, ← RH.RamanujanBlock.qExp_E6, ← qExp_E10, qExp_E4_mul_E6]

/-! ## 2. The divisor-sum series -/

theorem ofNat_ne_zero_ps (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : PowerSeries ℤ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  rw [← map_ofNat PowerSeries.C k, PowerSeries.coeff_C, if_pos rfl, map_zero] at this
  exact (OfNat.ofNat_ne_zero k) this

theorem cancel_ofNat (k : ℕ) [k.AtLeastTwo] {x y : PowerSeries ℤ}
    (h : (OfNat.ofNat k : PowerSeries ℤ) * x = (OfNat.ofNat k : PowerSeries ℤ) * y) : x = y :=
  mul_left_cancel₀ (ofNat_ne_zero_ps k) h

theorem e8Z_eq : e8Z = 1 + 480 * sZ 7 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e8Z, sZ]
  · rw [map_add, RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_one, if_neg hn.ne']
    simp [e8Z, sZ, hn.ne']

theorem e10Z_eq : e10Z = 1 - 264 * sZ 9 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e10Z, sZ]
  · rw [map_sub, RH.RamanujanBlock.coeff_ofNat_mul, PowerSeries.coeff_one, if_neg hn.ne']
    simp [e10Z, sZ, hn.ne']

theorem e2Z_eq' : e2Z = 1 - 24 * sZ 1 := by
  rw [e2Z_eq, map_ofNat]

theorem e4Z_eq' : e4Z = 1 + 240 * sZ 3 := by
  rw [RH.RamanujanBlock.e4Z_eq, map_ofNat]

theorem e6Z_eq' : e6Z = 1 - 504 * sZ 5 := by
  rw [RH.RamanujanBlock.e6Z_eq, map_ofNat]

/-- `S₇ = S₃ + 120 S₃²`. -/
theorem sZ7_eq : sZ 7 = sZ 3 + 120 * sZ 3 ^ 2 := by
  have h := e4Z_sq
  rw [e4Z_eq', e8Z_eq] at h
  exact cancel_ofNat 480 (by linear_combination -h)

/-- `11 S₉ = 21 S₅ − 10 S₃ + 5040 S₃S₅`. -/
theorem sZ9_eq : 11 * sZ 9 = 21 * sZ 5 - 10 * sZ 3 + 5040 * (sZ 3 * sZ 5) := by
  have h := e4Z_mul_e6Z
  rw [e4Z_eq', e6Z_eq', e10Z_eq] at h
  exact cancel_ofNat 24 (by linear_combination h)

/-! ## 3. `Δ` over `ℤ` -/

/-- `Δ = Σ τ(n) qⁿ` over `ℤ`, with the tree's integer coefficients `tauZ`. -/
def deltaZ : PowerSeries ℤ := PowerSeries.mk tauZ

/-- **`1728 Δ = E₄³ − E₆²` in `ℤ[[q]]`.** -/
theorem deltaZ_spec : 1728 * deltaZ = e4Z ^ 3 - e6Z ^ 2 := by
  ext n
  rw [RH.RamanujanBlock.coeff_ofNat_mul]
  simp only [deltaZ, PowerSeries.coeff_mk, tauZ]
  exact Int.mul_ediv_cancel' (RH.RamanujanBlock.dvd_1728 n)

theorem coeff_deltaZ (n : ℕ) : PowerSeries.coeff n deltaZ = tauZ n := by
  simp [deltaZ]

end RH.LehmerClasses
