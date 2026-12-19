import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder
import Vendor.Dec13.Cyclotomic16
import Vendor.Whole.Dec14.MassCongruence.MassCongruence

/-!
# ρ_Δ modulo 691: Ramanujan's congruence at every `n`, and the residual representation `1 ⊕ χ̄¹¹`

The Galois node of rank 16 is Deligne's `ρ_Δ` (`RH.Rank16Holonomy.DeligneDelta`). Modulo 691 it is the doubling block
`1 ⊕ χ¹¹`, and this file builds that residual representation with its Frobenius traces.

* **`τ` is an integer at every `n`** (`tauZ`, `tau_eq_tauZ`): `E₄³ − E₆² = 1728 Δ` (`e4cube_sub_e6sq`), the
  coefficients of `E₄ = 1 + 240 Σ σ₃(n) qⁿ` and `E₆ = 1 − 504 Σ σ₅(n) qⁿ` are integers, and `1728` divides every
  coefficient of `E₄³ − E₆²` because `12 ∣ 5d³ + 7d⁵` for every `d` (`twelve_dvd`).
* **Ramanujan's congruence at every `n`** (`ramanujan_691`): `E₁₂ − E₆² = (762048/691) Δ` (`e12_sub_e6sq`), so
  `65520 σ₁₁(n) − 691 (E₆²)ₙ = 762048 τ(n)`, and `65520 ≡ 762048 ≡ 566 (mod 691)` gives `691 ∣ σ₁₁(n) − τ(n)`; at a
  prime, `691 ∣ 1 + p¹¹ − τ(p)` (`ramanujan_691_prime`).
* **The residual representation** (`rhoBar`, `rhoBar_frob`): `χ̄` the cyclotomic character modulo 691 (the record's
  `ℓ`-adic `cycZl 691` reduced, `chiBar`), `ρ̄ = diag(1, χ̄¹¹) : Gal(ℚ̄/ℚ) → GL₂(𝔽₆₉₁)` is continuous and at every
  Frobenius over `p ≠ 691` has trace `τ(p) mod 691` and determinant `p¹¹`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RamanujanBlock

open Finset Complex UpperHalfPlane ModularForm
open scoped MatrixGroups ArithmeticFunction.sigma
open RH.LeechLock (tau)

/-! ## 1. The integer `q`-expansions of `E₄` and `E₆` -/

/-- `1 + 240 Σ σ₃(n) qⁿ` over `ℤ`. -/
def e4Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ)

/-- `1 − 504 Σ σ₅(n) qⁿ` over `ℤ`. -/
def e6Z : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 1 else -504 * (σ 5 n : ℤ)

/-- `Σ_{n ≥ 1} σ_k(n) qⁿ` over `ℤ`. -/
def sZ (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then 0 else (σ k n : ℤ)

theorem e4Z_eq : e4Z = 1 + PowerSeries.C 240 * sZ 3 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e4Z, sZ]
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hn.ne']
    simp [e4Z, sZ, hn.ne']

theorem e6Z_eq : e6Z = 1 - PowerSeries.C 504 * sZ 5 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e6Z, sZ]
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, if_neg hn.ne']
    simp [e6Z, sZ, hn.ne']

theorem qExp_E4 : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) e4Z := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩ n, PowerSeries.coeff_map]
  simp only [e4Z, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · rw [RH.Rank24Ladder.bernoulli_values.2.1]
    push_cast
    norm_num

theorem qExp_E6 : qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) e6Z := by
  ext n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3, rfl⟩ n, PowerSeries.coeff_map]
  simp only [e6Z, PowerSeries.coeff_mk]
  split_ifs
  · simp
  · rw [RH.Rank24Ladder.bernoulli_values.2.2.1]
    push_cast
    norm_num

theorem qExp_E12_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 RH.Rank24Ladder.E12).coeff n = 65520 / 691 * (σ 11 n : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨6, rfl⟩ n, if_neg hn,
    RH.Rank24Ladder.bernoulli_values.2.2.2.2.2.1]
  push_cast
  norm_num

/-! ## 2. Two identities of weight 12 -/

theorem delta_coeff_one : (qExpansion 1 ⇑CuspForm.discriminant).coeff 1 = 1 := RH.LeechLock.tau_one

/-- **`E₄³ − E₆² = 1728 Δ`**, as functions and as `q`-expansions. -/
theorem e4cube_sub_e6sq :
    (⇑E₄ * ⇑E₄ * ⇑E₄ - ⇑E₆ * ⇑E₆ : ℍ → ℂ) = (1728 : ℂ) • ⇑CuspForm.discriminant ∧
      qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ - qExpansion 1 E₆ * qExpansion 1 E₆ =
        (1728 : ℂ) • qExpansion 1 CuspForm.discriminant := by
  set A : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) ((E₄.mul E₄).mul E₄) rfl
  set B : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₆.mul E₆) rfl
  set D : ModularForm 𝒮ℒ 12 := ModularFormClass.modularForm CuspForm.discriminant
  set g : ModularForm 𝒮ℒ 12 := A - B - (1728 : ℂ) • D
  have hA : (⇑A : ℍ → ℂ) = ⇑E₄ * ⇑E₄ * ⇑E₄ := rfl
  have hB : (⇑B : ℍ → ℂ) = ⇑E₆ * ⇑E₆ := rfl
  have hq : qExpansion 1 ⇑g = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ -
      qExpansion 1 E₆ * qExpansion 1 E₆ - (1728 : ℂ) • qExpansion 1 CuspForm.discriminant := by
    rw [show (⇑g : ℍ → ℂ) = ⇑(A - B) - ⇑((1728 : ℂ) • D) from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (A - B) ((1728 : ℂ) • D),
      show (⇑(A - B) : ℍ → ℂ) = ⇑A - ⇑B from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A B,
      show (⇑((1728 : ℂ) • D) : ℍ → ℂ) = (1728 : ℂ) • ⇑CuspForm.discriminant from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) CuspForm.discriminant, hA, hB,
      show (⇑E₄ * ⇑E₄ * ⇑E₄ : ℍ → ℂ) = ⇑(E₄.mul E₄) * ⇑E₄ from rfl,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL (E₄.mul E₄) E₄,
      show (⇑(E₄.mul E₄) : ℍ → ℂ) = ⇑E₄ * ⇑E₄ from rfl,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₄ E₄,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₆ E₆]
  have h0 : (qExpansion 1 g).coeff 0 = 0 := by
    rw [hq, qExp_E4, qExp_E6, map_sub, map_sub, PowerSeries.coeff_smul,
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL]
    simp [PowerSeries.coeff_mul, e4Z, e6Z]
  have h1 : (qExpansion 1 g).coeff 1 = 0 := by
    rw [hq, qExp_E4, qExp_E6, map_sub, map_sub, PowerSeries.coeff_smul, delta_coeff_one]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, e4Z, e6Z, ArithmeticFunction.sigma_apply]
    norm_num
  have hg : g = 0 := RH.LeechLock.eq_zero_of_coeff_zero_one (by norm_num) g h0 h1
  have hfun : (⇑g : ℍ → ℂ) = ⇑E₄ * ⇑E₄ * ⇑E₄ - ⇑E₆ * ⇑E₆ - (1728 : ℂ) • ⇑CuspForm.discriminant := rfl
  rw [hg] at hfun hq
  refine ⟨funext fun z => ?_, ?_⟩
  · have := congrFun hfun z
    simp only [FunLike.coe_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply] at this ⊢
    linear_combination -this
  · rw [FunLike.coe_zero, qExpansion_zero] at hq
    exact sub_eq_zero.1 hq.symm

/-- **`E₁₂ − E₆² = (762048/691) Δ`**, as functions and as `q`-expansions. -/
theorem e12_sub_e6sq :
    (⇑RH.Rank24Ladder.E12 - ⇑E₆ * ⇑E₆ : ℍ → ℂ) = (762048 / 691 : ℂ) • ⇑CuspForm.discriminant ∧
      qExpansion 1 RH.Rank24Ladder.E12 - qExpansion 1 E₆ * qExpansion 1 E₆ =
        (762048 / 691 : ℂ) • qExpansion 1 CuspForm.discriminant := by
  set B : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (E₆.mul E₆) rfl
  set D : ModularForm 𝒮ℒ 12 := ModularFormClass.modularForm CuspForm.discriminant
  set g : ModularForm 𝒮ℒ 12 := RH.Rank24Ladder.E12 - B - (762048 / 691 : ℂ) • D
  have hB : (⇑B : ℍ → ℂ) = ⇑E₆ * ⇑E₆ := rfl
  have hq : qExpansion 1 ⇑g = qExpansion 1 RH.Rank24Ladder.E12 - qExpansion 1 E₆ * qExpansion 1 E₆ -
      (762048 / 691 : ℂ) • qExpansion 1 CuspForm.discriminant := by
    rw [show (⇑g : ℍ → ℂ) = ⇑(RH.Rank24Ladder.E12 - B) - ⇑((762048 / 691 : ℂ) • D) from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (RH.Rank24Ladder.E12 - B) ((762048 / 691 : ℂ) • D),
      show (⇑(RH.Rank24Ladder.E12 - B) : ℍ → ℂ) = ⇑RH.Rank24Ladder.E12 - ⇑B from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL RH.Rank24Ladder.E12 B,
      show (⇑((762048 / 691 : ℂ) • D) : ℍ → ℂ) = (762048 / 691 : ℂ) • ⇑CuspForm.discriminant from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (762048 / 691 : ℂ) CuspForm.discriminant, hB,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₆ E₆]
  have h0 : (qExpansion 1 g).coeff 0 = 0 := by
    rw [hq, qExp_E6, map_sub, map_sub, PowerSeries.coeff_smul,
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL,
      RH.Rank24Ladder.E_coeff_zero _ ⟨6, rfl⟩]
    simp [PowerSeries.coeff_mul, e6Z]
  have h1 : (qExpansion 1 g).coeff 1 = 0 := by
    rw [hq, qExp_E6, map_sub, map_sub, PowerSeries.coeff_smul, delta_coeff_one,
      RH.Rank24Ladder.E12_coeff_one]
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, e6Z, ArithmeticFunction.sigma_apply]
    norm_num
  have hg : g = 0 := RH.LeechLock.eq_zero_of_coeff_zero_one (by norm_num) g h0 h1
  have hfun : (⇑g : ℍ → ℂ) = ⇑RH.Rank24Ladder.E12 - ⇑E₆ * ⇑E₆ - (762048 / 691 : ℂ) • ⇑CuspForm.discriminant := rfl
  rw [hg] at hfun hq
  refine ⟨funext fun z => ?_, ?_⟩
  · have := congrFun hfun z
    simp only [FunLike.coe_zero, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply] at this ⊢
    linear_combination -this
  · rw [FunLike.coe_zero, qExpansion_zero] at hq
    exact sub_eq_zero.1 hq.symm


/-! ## 3. `τ` is an integer, and Ramanujan's congruence at every `n` -/

theorem twelve_dvd (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  have key : ∀ r < 12, (5 * r ^ 3 + 7 * r ^ 5) % 12 = 0 := by decide
  have h : 5 * (d % 12) ^ 3 + 7 * (d % 12) ^ 5 ≡ 5 * d ^ 3 + 7 * d ^ 5 [MOD 12] :=
    (((Nat.mod_modEq d 12).pow 3).mul_left 5).add (((Nat.mod_modEq d 12).pow 5).mul_left 7)
  rw [Nat.dvd_iff_mod_eq_zero]
  exact (show (5 * d ^ 3 + 7 * d ^ 5) % 12 = (5 * (d % 12) ^ 3 + 7 * (d % 12) ^ 5) % 12 from h.symm).trans
    (key _ (Nat.mod_lt d (by norm_num)))

theorem twelve_dvd_sigma (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  have h : 5 * σ 3 n + 7 * σ 5 n = ∑ d ∈ n.divisors, (5 * d ^ 3 + 7 * d ^ 5) := by
    rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
  have h12 : 12 ∣ 5 * σ 3 n + 7 * σ 5 n := by
    rw [h]
    exact Finset.dvd_sum fun d _ => twelve_dvd d
  exact_mod_cast h12

theorem coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat k : PowerSeries ℤ) * f) = OfNat.ofNat k * PowerSeries.coeff n f := by
  rw [← map_ofNat (PowerSeries.C (R := ℤ)) k, PowerSeries.coeff_C_mul]

/-- `E₄³ − E₆²` over `ℤ`, in the `σ`'s: `720 S₃ + 1008 S₅ + 1728 (100 S₃² + 8000 S₃³ − 147 S₅²)`. -/
theorem e4Z_cube_sub : e4Z ^ 3 - e6Z ^ 2 = 720 * sZ 3 + 1008 * sZ 5 +
    1728 * (100 * sZ 3 ^ 2 + 8000 * sZ 3 ^ 3 - 147 * sZ 5 ^ 2) := by
  rw [e4Z_eq, e6Z_eq, map_ofNat, map_ofNat]
  ring

/-- **1728 divides every coefficient of `E₄³ − E₆²`.** -/
theorem dvd_1728 (n : ℕ) : (1728 : ℤ) ∣ PowerSeries.coeff n (e4Z ^ 3 - e6Z ^ 2) := by
  rw [e4Z_cube_sub, map_add, map_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  refine dvd_add ?_ (dvd_mul_right _ _)
  simp only [sZ, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp
  · obtain ⟨t, ht⟩ := twelve_dvd_sigma n
    exact ⟨t, by linear_combination 144 * ht⟩

/-- `τ(n)` as an integer: the `n`-th coefficient of `(E₄³ − E₆²)/1728`. -/
def tauZ (n : ℕ) : ℤ := PowerSeries.coeff n (e4Z ^ 3 - e6Z ^ 2) / 1728

/-- **`τ(n)` is an integer**: Mathlib's `Δ` has `q`-coefficients `tauZ n`. -/
theorem tau_eq_tauZ (n : ℕ) : tau n = (tauZ n : ℂ) := by
  have h := congrArg (PowerSeries.coeff n) e4cube_sub_e6sq.2
  rw [qExp_E4, qExp_E6, ← map_mul, ← map_mul, ← map_mul, ← map_sub, PowerSeries.coeff_map,
    PowerSeries.coeff_smul, smul_eq_mul] at h
  have hd : PowerSeries.coeff n (e4Z * e4Z * e4Z - e6Z * e6Z) = 1728 * tauZ n := by
    rw [tauZ, show e4Z * e4Z * e4Z - e6Z * e6Z = e4Z ^ 3 - e6Z ^ 2 by ring]
    exact (Int.mul_ediv_cancel' (dvd_1728 n)).symm
  rw [hd] at h
  have h' : (1728 : ℂ) * (tauZ n : ℂ) = 1728 * (PowerSeries.coeff n) (qExpansion 1 CuspForm.discriminant) := by
    simpa using h
  exact (mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) h').symm

/-- **Ramanujan's congruence at every `n`**: `691 ∣ σ₁₁(n) − τ(n)` for `n ≥ 1`. -/
theorem ramanujan_691 {n : ℕ} (hn : n ≠ 0) : (691 : ℤ) ∣ (σ 11 n : ℤ) - tauZ n := by
  have h := congrArg (PowerSeries.coeff n) e12_sub_e6sq.2
  rw [qExp_E6, ← map_mul, map_sub, PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul,
    qExp_E12_coeff hn] at h
  have ht := tau_eq_tauZ n
  unfold tau at ht
  rw [ht] at h
  have hZ : (65520 * (σ 11 n : ℤ) - 691 * PowerSeries.coeff n (e6Z * e6Z) : ℤ) = 762048 * tauZ n := by
    have hC : ((65520 * (σ 11 n : ℤ) - 691 * PowerSeries.coeff n (e6Z * e6Z) : ℤ) : ℂ) =
        ((762048 * tauZ n : ℤ) : ℂ) := by
      push_cast
      simp only [eq_intCast] at h
      linear_combination 691 * h
    exact_mod_cast hC
  have h566 : (691 : ℤ) ∣ 566 * ((σ 11 n : ℤ) - tauZ n) :=
    ⟨PowerSeries.coeff n (e6Z * e6Z) - 94 * (σ 11 n : ℤ) + 1102 * tauZ n, by linear_combination hZ⟩
  have hcop : IsCoprime (691 : ℤ) 566 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact hcop.dvd_of_dvd_mul_left h566

/-- At a prime: `691 ∣ 1 + p¹¹ − τ(p)`. -/
theorem ramanujan_691_prime {p : ℕ} (hp : p.Prime) : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - tauZ p := by
  have h := ramanujan_691 hp.ne_zero
  rw [RH.Rank24Ladder.sigma_prime hp] at h
  exact_mod_cast h

/-! ## 4. The residual representation `ρ̄_Δ = 1 ⊕ χ̄¹¹` over `𝔽₆₉₁` -/

instance : Fact (Nat.Prime 691) := ⟨by norm_num⟩

/-- Reduction `ℤ_p → 𝔽_p` is continuous: it is constant on balls of radius 1. -/
theorem continuous_toZMod (p : ℕ) [Fact p.Prime] : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine continuous_def.2 fun s _ => Metric.isOpen_iff.2 fun x hx => ⟨1, one_pos, fun y hy => ?_⟩
  have hm : y - x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  have h0 : PadicInt.toZMod (y - x) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact hm
  rw [map_sub, sub_eq_zero] at h0
  show PadicInt.toZMod y ∈ s
  rw [h0]
  exact hx

/-- The cyclotomic character modulo 691: the record's `cycZl 691` reduced. -/
def chiBar : Field.absoluteGaloisGroup ℚ →* (ZMod 691)ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[691] →+* ZMod 691).toMonoidHom).comp (RH.Rank16Holonomy.cycZl 691)

theorem continuous_chiBar : Continuous (fun γ => (chiBar γ : ZMod 691)) :=
  (continuous_toZMod 691).comp (Units.continuous_val.comp (RH.Rank16Holonomy.continuous_cycZl_vendored 691))

theorem chiBar_frob {p : ℕ} (hp : p.Prime) (hp691 : p ≠ 691) {γ : Field.absoluteGaloisGroup ℚ}
    (hγ : RH.GluedGenus.IsFrobeniusAt γ p) : (chiBar γ : ZMod 691) = p := by
  show PadicInt.toZMod ((RH.Rank16Holonomy.cycZl 691 γ : ℤ_[691]ˣ) : ℤ_[691]) = p
  rw [RH.Rank16Holonomy.cycZl_frob_vendored 691 hp hp691 hγ, map_natCast]

/-- The diagonal unit `diag(1, u¹¹)`. -/
def diagUnits : (ZMod 691)ˣ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 691) where
  toFun u := ⟨Matrix.diagonal fun i => if i = 0 then 1 else (u : ZMod 691) ^ 11,
    Matrix.diagonal fun i => if i = 0 then 1 else ((u⁻¹ : (ZMod 691)ˣ) : ZMod 691) ^ 11,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · simp
      · rw [← mul_pow, Units.mul_inv, one_pow],
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · simp
      · rw [← mul_pow, Units.inv_mul, one_pow]⟩
  map_one' := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' u v := by
    ext i j
    simp only [Units.val_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    split_ifs
    · simp
    · rw [mul_pow]

/-- **`ρ̄_Δ`**: `diag(1, χ̄¹¹) : Gal(ℚ̄/ℚ) → GL₂(𝔽₆₉₁)`. -/
def rhoBar : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 691) :=
  diagUnits.comp chiBar

theorem rhoBar_coe (γ : Field.absoluteGaloisGroup ℚ) :
    (rhoBar γ : Matrix (Fin 2) (Fin 2) (ZMod 691)) =
      Matrix.diagonal fun i => if i = 0 then 1 else (chiBar γ : ZMod 691) ^ 11 := rfl

theorem continuous_rhoBar : Continuous (fun γ => (rhoBar γ : Matrix (Fin 2) (Fin 2) (ZMod 691))) := by
  simp only [rhoBar_coe]
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  split_ifs
  · exact continuous_const
  · exact continuous_chiBar.pow 11

/-- A continuous representation of `Gal(ℚ̄/ℚ)` on `𝔽₆₉₁²` with Frobenius traces `a p` at every prime `p ≠ 691`. -/
def ResidualRep691 (a : ℕ → ℤ) : Prop :=
  ∃ ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 691),
    Continuous (fun γ => (ρ γ : Matrix (Fin 2) (Fin 2) (ZMod 691))) ∧
    ∀ p, p.Prime → p ≠ 691 → ∀ γ, RH.GluedGenus.IsFrobeniusAt γ p →
      Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) (ZMod 691)) = (a p : ZMod 691)

/-- **`ρ̄_Δ` at a Frobenius**: trace `τ(p) mod 691`, determinant `p¹¹`. -/
theorem rhoBar_frob {p : ℕ} (hp : p.Prime) (hp691 : p ≠ 691) {γ : Field.absoluteGaloisGroup ℚ}
    (hγ : RH.GluedGenus.IsFrobeniusAt γ p) :
    Matrix.trace (rhoBar γ : Matrix (Fin 2) (Fin 2) (ZMod 691)) = (tauZ p : ZMod 691) ∧
      Matrix.det (rhoBar γ : Matrix (Fin 2) (Fin 2) (ZMod 691)) = (p : ZMod 691) ^ 11 := by
  rw [rhoBar_coe, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two,
    chiBar_frob hp hp691 hγ]
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, one_mul]
  refine ⟨?_, by simp⟩
  have h := ramanujan_691_prime hp
  have : ((1 + (p : ℤ) ^ 11 : ℤ) : ZMod 691) = (tauZ p : ZMod 691) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 691).2 (by
      have := dvd_neg.2 h
      rwa [neg_sub] at this)
  rw [← this]
  push_cast
  ring

/-- **The residual representation of `Δ` at 691 exists**: `ρ̄_Δ = 1 ⊕ χ̄¹¹`, continuous, with Frobenius traces
`τ(p) mod 691` at every prime `p ≠ 691`. -/
theorem residual_delta : ResidualRep691 tauZ :=
  ⟨rhoBar, continuous_rhoBar, fun _ hp hp691 _ hγ => (rhoBar_frob hp hp691 hγ).1⟩

/-! ## 5. The record's `τ` and `DeligneDelta` -/

/-- The record's `τ` (the coefficients of `q ∏ (1 − qᵏ)²⁴`, `RH.Rank16Holonomy.tau`) is Mathlib's `Δ` coefficient at
every `n ≥ 1`. Both are the expansion of `η²⁴`; Mathlib's `Δ` is `η²⁴` (`ModularForm.discriminant`). (At `n = 0` the
record's list gives `1` and `Δ` gives `0`.) -/
def TauLink : Prop := ∀ n, 0 < n → (RH.Rank16Holonomy.tau n : ℂ) = tau n

/-- With the link, the record's `τ` obeys Ramanujan's congruence at every prime. -/
theorem hram_of_link (hL : TauLink) {p : ℕ} (hp : p.Prime) :
    (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p := by
  have h : RH.Rank16Holonomy.tau p = tauZ p := by
    have := (hL p hp.pos).trans (tau_eq_tauZ p)
    exact_mod_cast this
  rw [h]
  exact ramanujan_691_prime hp

/-- **The record's route to `ρ_Δ` without the cited congruence**: `RH.MassCongruence.deligneDelta_of_single_character`
with `hram` discharged by `ramanujan_691` through the link. -/
theorem deligneDelta_of_single_character_link (hL : TauLink) {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous (fun γ => (ρ γ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) (t : ℕ → ℤ) (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ)
    (hW : RH.GluedGenus.WardBalanced16 nbrOdd)
    (hshape : ∀ p, p.Prime → p ∉ S → (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) =
      RH.Rank24Ladder.rank16Matter (t p) (p : ℤ))
    (hwov : ∀ p, p.Prime → p ∉ S → RH.RhoDelta.WovenAt ρ (fun q => (t q : ℚ)) p)
    (htwist : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 →
      (t p : PadicAlgCl ℓ) = χ p * (RH.Rank16Holonomy.tau p : PadicAlgCl ℓ)) :
    RH.Rank16Holonomy.DeligneDelta ℓ :=
  RH.MassCongruence.deligneDelta_of_single_character ρ S hc χ t nbrOdd hW hshape hwov htwist
    fun _ hp _ _ => hram_of_link hL hp

end RH.RamanujanBlock
