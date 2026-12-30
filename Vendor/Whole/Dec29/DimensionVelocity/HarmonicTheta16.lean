import Vendor.Whole.Dec29.DimensionVelocity.HarmonicTheta

/-!
# The degree-14 and degree-16 harmonic moments of `E8`: `Θ_14 = 0` and `Θ_16 = (2145/2) Δ E₈`

`RH.DimensionVelocity.HarmTheta` (`HarmonicTheta.lean`) builds `thetaK k : ModularForm 𝒮ℒ (k + 4)` for every degree `k`,
with `q`-coefficients `harmCoeffK k n` (`thetaK_coeff`), zero constant term (`harmCoeffK_zero`), and the shell identity
`∑_{S_n} (y₀ + i y₁)ᵏ = 2ᵏ harmCoeffK k n` (`shell_harm`). It reads degree 12 as `−210 Δ E₄`. Here the next two degrees:

* `k = 16`: `Θ_16` is a cusp form of weight 20, `Δ` times a weight-8 form (`CuspForm.discriminantEquiv`), and weight 8 is
  one-dimensional (`RH.Doubling.finrank_weight_eight`), spanned by `E₈` (`RH.Doubling.E8`). The multiple is read at `q¹`:
  the 240 roots give `∑ (x₀ + i x₁)¹⁶ = 70287360 = 65536 · 2145/2` (`sum_roots_gauss_sixteen`, kernel computation in
  `ℤ[i]`). Hence `∑_{S_n} (y₀ + i y₁)¹⁶ = 70287360 c(n)`, `c(n)` the coefficients of `Δ E₈` (`shell_harm_sixteen`), with
  `c(n) = ∑_{i ≤ n} τ(i) e₈(n − i)` (`cDE_eq`), `c = 1, 456, 50652` at `n = 1, 2, 3`.
* `k = 14`: `Θ_14` is a cusp form of weight 18, `Δ` times a weight-6 form, a multiple of `E₆`
  (`levelOne_weight_six_rank_one`); the 240 roots give `∑ (x₀ + i x₁)¹⁴ = 0` (`sum_roots_gauss_fourteen`), so the
  multiple is `0` and `∑_{S_n} (y₀ + i y₁)¹⁴ = 0` on every shell (`shell_harm_fourteen`), although `S₁₈ = ℂ Δ E₆ ≠ 0`
  (`bDE_one`): the direction `(1, i, 0, …, 0)` is blind in degree 14.
-/

set_option autoImplicit false

namespace RH.DimensionVelocity.HarmTheta

open Complex ModularForm RH.E8Harmonic
open scoped Real MatrixGroups

/-! ## `Δ·E₈`, the cusp form of weight 20 -/

/-- `Δ E₈ ∈ S₂₀`. -/
noncomputable def deltaE8 : CuspForm 𝒮ℒ 20 := CuspForm.ofMulDiscriminant (k := 20) RH.Doubling.E8

/-- The `q`-coefficients of `Δ E₈`. -/
noncomputable def cDE (n : ℕ) : ℂ := PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑deltaE8)

/-- The `q`-coefficients of `E₈`: `e₈(0) = 1`, `e₈(m) = 480 σ₇(m)` for `m ≥ 1`. -/
noncomputable def e8c (m : ℕ) : ℂ := if m = 0 then 1 else 480 * (ArithmeticFunction.sigma 7 m : ℂ)

theorem e8c_zero : e8c 0 = 1 := by simp [e8c]

theorem e8c_of_pos {m : ℕ} (hm : 1 ≤ m) : e8c m = 480 * (ArithmeticFunction.sigma 7 m : ℂ) := by
  rw [e8c, if_neg (by omega)]

theorem coeff_E8 (m : ℕ) : PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 ⇑RH.Doubling.E8) = e8c m := by
  rw [RH.Doubling.qExpansion_E8_eq_vendored, map_add, PowerSeries.coeff_C_mul, RH.Doubling.coeff_B7_vendored,
    PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [e8c]
  · rw [if_neg hm.ne', e8c_of_pos hm, zero_add]

theorem qExpansion_deltaE8 :
    UpperHalfPlane.qExpansion 1 ⇑deltaE8 =
      UpperHalfPlane.qExpansion 1 ModularForm.discriminant * UpperHalfPlane.qExpansion 1 ⇑RH.Doubling.E8 := by
  have hD : (⇑deltaE8 : UpperHalfPlane → ℂ) = ⇑CuspForm.discriminant * ⇑RH.Doubling.E8 := by
    funext z
    rw [deltaE8, CuspForm.ofMulDiscriminant_apply, Pi.mul_apply, CuspForm.coe_discriminant]
  rw [hD, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL CuspForm.discriminant RH.Doubling.E8,
    CuspForm.coe_discriminant]

/-- **`c(n) = ∑_{i ≤ n} τ(i) e₈(n − i)`**, the coefficients of `Δ E₈`. -/
theorem cDE_eq (n : ℕ) :
    cDE n = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * e8c (n - i) := by
  rw [cDE, qExpansion_deltaE8, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_E8]
  rfl

theorem sigma7_one : ArithmeticFunction.sigma 7 1 = 1 := by decide

theorem sigma7_two : ArithmeticFunction.sigma 7 2 = 129 := by decide

theorem cDE_one : cDE 1 = 1 := by
  rw [cDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one]
  norm_num [e8c_zero]

theorem cDE_two : cDE 2 = 456 := by
  rw [cDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two]
  norm_num [e8c_zero, e8c_of_pos, sigma7_one]

theorem cDE_three : cDE 3 = 50652 := by
  rw [cDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two,
    heckeTau_three]
  norm_num [e8c_zero, e8c_of_pos, sigma7_one, sigma7_two]

/-! ## `Δ·E₆`, the cusp form of weight 18 -/

/-- `Δ E₆ ∈ S₁₈`. -/
noncomputable def deltaE6 : CuspForm 𝒮ℒ 18 := CuspForm.ofMulDiscriminant (k := 18) ModularForm.E₆

/-- The `q`-coefficients of `Δ E₆`. -/
noncomputable def bDE (n : ℕ) : ℂ := PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑deltaE6)

/-- The `q`-coefficients of `E₆`: `e₆(0) = 1`, `e₆(m) = −504 σ₅(m)` for `m ≥ 1`. -/
noncomputable def e6c (m : ℕ) : ℂ := if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℂ)

theorem e6c_zero : e6c 0 = 1 := by simp [e6c]

theorem e6c_of_pos {m : ℕ} (hm : 1 ≤ m) : e6c m = -504 * (ArithmeticFunction.sigma 5 m : ℂ) := by
  rw [e6c, if_neg (by omega)]

theorem bernoulli_six : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact RH.Doubling.bp6_vendored

theorem coeff_E6 (m : ℕ) : PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₆) = e6c m := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [e6c] using h
  · rw [if_neg hm.ne', bernoulli_six] at h
    rw [e6c_of_pos hm]
    refine h.trans ?_
    norm_num

theorem qExpansion_deltaE6 :
    UpperHalfPlane.qExpansion 1 ⇑deltaE6 =
      UpperHalfPlane.qExpansion 1 ModularForm.discriminant * UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₆ := by
  have hD : (⇑deltaE6 : UpperHalfPlane → ℂ) = ⇑CuspForm.discriminant * ⇑ModularForm.E₆ := by
    funext z
    rw [deltaE6, CuspForm.ofMulDiscriminant_apply, Pi.mul_apply, CuspForm.coe_discriminant]
  rw [hD, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL CuspForm.discriminant ModularForm.E₆,
    CuspForm.coe_discriminant]

/-- **`b(n) = ∑_{i ≤ n} τ(i) e₆(n − i)`**, the coefficients of `Δ E₆`. -/
theorem bDE_eq (n : ℕ) :
    bDE n = ∑ i ∈ Finset.range (n + 1), RH.HeckeTau.tau i * e6c (n - i) := by
  rw [bDE, qExpansion_deltaE6, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_E6]
  rfl

theorem sigma5_one : ArithmeticFunction.sigma 5 1 = 1 := by decide

theorem sigma5_two : ArithmeticFunction.sigma 5 2 = 33 := by decide

theorem bDE_one : bDE 1 = 1 := by
  rw [bDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one]
  norm_num [e6c_zero]

theorem bDE_two : bDE 2 = -528 := by
  rw [bDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two]
  norm_num [e6c_zero, e6c_of_pos, sigma5_one]

theorem bDE_three : bDE 3 = -4284 := by
  rw [bDE_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, heckeTau_zero, heckeTau_one, heckeTau_two,
    heckeTau_three]
  norm_num [e6c_zero, e6c_of_pos, sigma5_one, sigma5_two]

/-! ## The root sums in degrees 14 and 16 -/

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x₀ + ix₁)¹⁶ = 70287360` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_gauss_sixteen : ∑ x ∈ e8RootsDbl, (⟨x 0, x 1⟩ : GaussianInt) ^ 16 = ⟨70287360, 0⟩ := by
  decide +kernel

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x₀ + ix₁)¹⁴ = 0` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_gauss_fourteen : ∑ x ∈ e8RootsDbl, (⟨x 0, x 1⟩ : GaussianInt) ^ 14 = ⟨0, 0⟩ := by
  decide +kernel

/-- `∑_{v root of E8} (v₀ + iv₁)¹⁶ = 2145/2`. -/
theorem harmCoeffK_sixteen_one : harmCoeffK 16 1 = 2145 / 2 := by
  unfold harmCoeffK
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotU x / 2) ^ 16)]
  have hd : ∀ x : Fin 8 → ℤ, dotU x = GaussianInt.toComplex ⟨x 0, x 1⟩ := fun x ↦ by
    simp [dotU, GaussianInt.toComplex_def]; ring
  simp only [div_pow, ← Finset.sum_div, hd, ← map_pow, ← map_sum, sum_roots_gauss_sixteen]
  simp [GaussianInt.toComplex_def]
  norm_num

/-- `∑_{v root of E8} (v₀ + iv₁)¹⁴ = 0`. -/
theorem harmCoeffK_fourteen_one : harmCoeffK 14 1 = 0 := by
  unfold harmCoeffK
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotU x / 2) ^ 14)]
  have hd : ∀ x : Fin 8 → ℤ, dotU x = GaussianInt.toComplex ⟨x 0, x 1⟩ := fun x ↦ by
    simp [dotU, GaussianInt.toComplex_def]; ring
  simp only [div_pow, ← Finset.sum_div, hd, ← map_pow, ← map_sum, sum_roots_gauss_fourteen]
  simp [GaussianInt.toComplex_def]

/-! ## Degree 16: `Θ_16 = (2145/2) Δ E₈` -/

theorem E8_ne_zero : (RH.Doubling.E8 : ModularForm 𝒮ℒ 8) ≠ 0 := fun h ↦ by
  have h0 := coeff_E8 0
  rw [h] at h0
  simp [UpperHalfPlane.qExpansion_zero, e8c] at h0

/-- `Θ_16 = c Δ E₈` for some `c`, at the level of `q`-expansions: the cusp form `Θ_16` of weight 20 is `Δ` times a
weight-8 form, a multiple of `E₈`. -/
theorem exists_qExpansion_thetaK_sixteen :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaK 16) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE8 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaK 16)) = 0 := by
    rw [thetaK_coeff, harmCoeffK_zero (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaK 16) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaK 16) h0) with hg
  set g8 : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by norm_num) g with hg8
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E8_ne_zero).mp RH.Doubling.finrank_weight_eight g8
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑RH.Doubling.E8 := by
    have : (⇑g8 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE8, mul_smul_comm]

/-- **`Θ_16 = (2145/2) Δ E₈`**, coefficientwise: `harmCoeffK 16 n = (2145/2) c(n)`. -/
theorem harmCoeffK_sixteen (n : ℕ) : harmCoeffK 16 n = 2145 / 2 * cDE n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaK_sixteen
  have hcoef : ∀ m, harmCoeffK 16 m = c * cDE m := fun m ↦ by
    rw [← thetaK_coeff, hc, map_smul, smul_eq_mul, cDE]
  have hc1 : c = 2145 / 2 := by
    have h1 := hcoef 1
    rw [harmCoeffK_sixteen_one, cDE_one, mul_one] at h1
    exact h1.symm
  rw [hcoef, hc1]

/-- **`∑_{S_n} (y₀ + i y₁)¹⁶ = 70287360 c(n)`** on every shell of `E8`, `c(n)` the `q`-coefficients of `Δ E₈`. -/
theorem shell_harm_sixteen (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, RH.E8Harmonic.dotU x ^ 16 = 70287360 * cDE n := by
  rw [shell_harm, harmCoeffK_sixteen]
  ring

/-! ## Degree 14: `Θ_14 = 0 · Δ E₆ = 0` -/

theorem E6_ne_zero : (ModularForm.E₆ : ModularForm 𝒮ℒ 6) ≠ 0 := fun h ↦ by
  have h1 := ModularForm.E₆_qExpansion_coeff_one
  rw [h] at h1
  simp [UpperHalfPlane.qExpansion_zero] at h1

/-- `Θ_14 = c Δ E₆` for some `c`, at the level of `q`-expansions: the cusp form `Θ_14` of weight 18 is `Δ` times a
weight-6 form, a multiple of `E₆`. -/
theorem exists_qExpansion_thetaK_fourteen :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaK 14) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE6 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaK 14)) = 0 := by
    rw [thetaK_coeff, harmCoeffK_zero (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaK 14) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaK 14) h0) with hg
  set g6 : ModularForm 𝒮ℒ 6 := ModularForm.mcast (by norm_num) g with hg6
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E6_ne_zero).mp hrank g6
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑ModularForm.E₆ := by
    have : (⇑g6 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE6, mul_smul_comm]

/-- **`Θ_14 = 0`**, coefficientwise: `harmCoeffK 14 n = 0`. -/
theorem harmCoeffK_fourteen (n : ℕ) : harmCoeffK 14 n = 0 := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaK_fourteen
  have hcoef : ∀ m, harmCoeffK 14 m = c * bDE m := fun m ↦ by
    rw [← thetaK_coeff, hc, map_smul, smul_eq_mul, bDE]
  have hc1 : c = 0 := by
    have h1 := hcoef 1
    rw [harmCoeffK_fourteen_one, bDE_one, mul_one] at h1
    exact h1.symm
  rw [hcoef, hc1, zero_mul]

/-- **`∑_{S_n} (y₀ + i y₁)¹⁴ = 0`** on every shell of `E8`. -/
theorem shell_harm_fourteen (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, RH.E8Harmonic.dotU x ^ 14 = 0 := by
  rw [shell_harm, harmCoeffK_fourteen, mul_zero]

end RH.DimensionVelocity.HarmTheta

#print axioms RH.DimensionVelocity.HarmTheta.deltaE8
#print axioms RH.DimensionVelocity.HarmTheta.cDE
#print axioms RH.DimensionVelocity.HarmTheta.sum_roots_gauss_sixteen
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_sixteen_one
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_sixteen
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_sixteen
#print axioms RH.DimensionVelocity.HarmTheta.e8c
#print axioms RH.DimensionVelocity.HarmTheta.cDE_eq
#print axioms RH.DimensionVelocity.HarmTheta.cDE_one
#print axioms RH.DimensionVelocity.HarmTheta.cDE_two
#print axioms RH.DimensionVelocity.HarmTheta.cDE_three
#print axioms RH.DimensionVelocity.HarmTheta.deltaE6
#print axioms RH.DimensionVelocity.HarmTheta.bDE
#print axioms RH.DimensionVelocity.HarmTheta.e6c
#print axioms RH.DimensionVelocity.HarmTheta.bDE_eq
#print axioms RH.DimensionVelocity.HarmTheta.bDE_one
#print axioms RH.DimensionVelocity.HarmTheta.bDE_two
#print axioms RH.DimensionVelocity.HarmTheta.bDE_three
#print axioms RH.DimensionVelocity.HarmTheta.sum_roots_gauss_fourteen
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_fourteen_one
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffK_fourteen
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_fourteen
