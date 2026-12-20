import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau
import OAI.NumberTheory.Transcendence.Modularity.Euler
import Vendor.Whole.Nov17.LeechLock

/-!
# `Δ` is a product of one Hecke hole per prime: the Euler product of `L(Δ, s)`

* `tauAF_eq_euler`: `τ` equals OpenAI's `euler` with Hecke data trace `τ(p)`, determinant `p¹¹`
  (`OAI.NumberTheory.Transcendence.Modularity.eq_euler_iff`), because `RH.HeckeTau.hecke_eigen` is its condition.
  Hence Mordell's multiplicativity `τ(mn) = τ(m)τ(n)` for coprime `m, n` (`tau_mul_of_coprime`). At each prime,
  `τ(pᵉ)` are the coefficients of `1/(1 − τ(p)X + p¹¹X²)` (`tau_prime_pow`).
* `hasSum_LDelta`, `summable_tau_div`: `L(Δ, w) = Σ τ(n) n^{−w}` absolutely for `Re w > 7` (Mathlib's
  `CuspForm.hasSum_L`, Hecke's `τ(n) = O(n⁶)`).
* `hasProd_LDelta_holes`: `L(Δ, w) = ∏_p (1 − τ(p) p^{−w} + p¹¹ p^{−2w})⁻¹` for `Re w > 7` (Mathlib's
  `EulerProduct.eulerProduct_hasProd`, the local factor by `eulerCoeff_tsum_mul`).
* `LDelta_ne_zero`: `L(Δ, w) ≠ 0` for `Re w > 7` (nonzero factors, summable defects,
  `tprod_one_add_ne_zero_of_summable`).
* `deltaEulerNonvanishing`: `RH.LeechLock.DeltaEulerNonvanishing`, the named input of the lock route, proved. Hence
  the unconditional forms: `lemmaA_leech_unconditional`, `riemannHypothesis_iff_leechLock_unconditional`,
  `zeta_eq_zero_iff_leechLock_unconditional`.

On the path: in the record's dictionary (`RH.HeckeHoles`) each local factor `1 − τ(p)X + p¹¹X²` is a hole with
horizons `α_p, β_p`, `α_p β_p = p¹¹`. `L(Δ, s)` is their product over the primes, and the lock route
`ζ(s) = 0 ⟺ Z_Λ(s)/L(s, Δ) = −65520/691` no longer carries a hypothesis.
-/

namespace RH.HeckeTau

open UpperHalfPlane hiding I
open ModularForm ArithmeticFunction
open scoped MatrixGroups

open OAI.NumberTheory.Transcendence.Modularity (euler eulerCoeff eq_euler_iff isMultiplicative_euler
  euler_prime_pow eulerCoeff_zero eulerCoeff_one eulerCoeff_add_two)

/-! ## `τ` is the Euler product of its Hecke data -/

theorem tau_zero : tau 0 = 0 := by
  have := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  rwa [CuspForm.coe_discriminant] at this

theorem tau_one : tau 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one

/-- `τ` as an arithmetic function. -/
noncomputable def tauAF : ArithmeticFunction ℂ := ⟨tau, tau_zero⟩

theorem tauAF_apply (n : ℕ) : tauAF n = tau n := rfl

/-- The Euler product with Hecke data trace `τ(p)`, determinant `p¹¹` (OpenAI's `euler`). -/
noncomputable def tauEuler : ArithmeticFunction ℂ :=
  euler (fun p : Nat.Primes ↦ tau p) (fun p ↦ ((p : ℕ) : ℂ) ^ 11)

/-- **`τ = euler (τ(p)) (p¹¹)`**: `hecke_eigen` is the condition of OpenAI's `eq_euler_iff`. -/
theorem tauAF_eq_euler : tauAF = tauEuler := by
  refine (eq_euler_iff _ _ tauAF).mpr ⟨tau_one, fun p n ↦ ?_⟩
  have := Fact.mk p.prop
  simp only [tauAF_apply]
  exact (hecke_eigen p.val n).symm

/-- **Mordell**: `τ` is multiplicative. -/
theorem tau_isMultiplicative : tauAF.IsMultiplicative := tauAF_eq_euler ▸ isMultiplicative_euler _ _

theorem tau_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : tau (m * n) = tau m * tau n :=
  tau_isMultiplicative.map_mul_of_coprime h

/-- **One hole per prime**: `τ(pᵉ)` are the coefficients of `1/(1 − τ(p)X + p¹¹X²)`. -/
theorem tau_prime_pow (p : Nat.Primes) (e : ℕ) :
    tau (p.val ^ e) = eulerCoeff (tau p) (((p : ℕ) : ℂ) ^ 11) e := by
  rw [← tauAF_apply, tauAF_eq_euler, tauEuler, euler_prime_pow]

/-! ## The L-series and its Euler product -/

/-- `L(Δ, w) = Σ τ(n) n^{−w}` for `Re w > 7`. -/
theorem hasSum_LDelta {w : ℂ} (hw : 7 < w.re) :
    HasSum (fun n : ℕ ↦ tau n / (n : ℂ) ^ w) (RH.LeechLock.LDelta w) := by
  have h := CuspForm.hasSum_L (Γ := 𝒮ℒ) (k := ((12 : ℕ) : ℤ)) (by norm_num)
    (CuspForm.discriminant : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) (s := w) (by norm_num; linarith)
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, CuspForm.coe_discriminant] at h
  exact h

/-- Hecke's bound `τ(n) = O(n⁶)` (Mathlib's `CuspFormClass.qExpansion_isBigO`). -/
theorem tau_isBigO : (fun n : ℕ ↦ tau n) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (6 : ℝ) := by
  have h := CuspFormClass.qExpansion_isBigO (Γ := 𝒮ℒ) (k := 12) CuspForm.discriminant
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  have e : ((12 : ℤ) : ℝ) / 2 = 6 := by norm_num
  rw [e] at h
  simpa [tau, CuspForm.coe_discriminant] using h

theorem summable_tau_div {w : ℂ} (hw : 7 < w.re) : Summable fun n : ℕ ↦ ‖tau n / (n : ℂ) ^ w‖ := by
  refine summable_of_isBigO_nat (g := fun n : ℕ ↦ (n : ℝ) ^ (6 - w.re))
    (Real.summable_nat_rpow.mpr (by linarith)) ?_
  have h2 : (fun n : ℕ ↦ ‖tau n‖ * ((n : ℝ) ^ w.re)⁻¹) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ ‖tau n / (n : ℂ) ^ w‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), div_eq_mul_inv]
  have h3 : (fun n : ℕ ↦ (n : ℝ) ^ (6 : ℝ) * ((n : ℝ) ^ w.re)⁻¹) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (6 - w.re) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_sub hn', div_eq_mul_inv]
  exact (tau_isBigO.norm_left.mul (Asymptotics.isBigO_refl _ _)).congr' h2 h3

/-- `τ(n) n^{−w}`. -/
noncomputable def termD (w : ℂ) (n : ℕ) : ℂ := tau n / (n : ℂ) ^ w

theorem termD_one (w : ℂ) : termD w 1 = 1 := by simp [termD, tau_one]

theorem termD_zero (w : ℂ) : termD w 0 = 0 := by simp [termD, tau_zero]

theorem termD_mul (w : ℂ) {m n : ℕ} (h : m.Coprime n) : termD w (m * n) = termD w m * termD w n := by
  simp only [termD, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, tau_mul_of_coprime h]
  ring

theorem natCast_pow_cpow (p e : ℕ) (w : ℂ) : (((p ^ e : ℕ) : ℂ)) ^ w = ((p : ℂ) ^ w) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem termD_prime_pow (w : ℂ) (p : Nat.Primes) (e : ℕ) :
    termD w (p.val ^ e) = eulerCoeff (tau p) (((p : ℕ) : ℂ) ^ 11) e * (((p : ℂ) ^ w)⁻¹) ^ e := by
  rw [termD, tau_prime_pow, div_eq_mul_inv, natCast_pow_cpow, inv_pow]

/-- A summed reciprocal-quadratic series times its quadratic is `1`. -/
theorem eulerCoeff_tsum_mul {t d y S : ℂ} (h : HasSum (fun e ↦ eulerCoeff t d e * y ^ e) S) :
    S * (1 - t * y + d * y ^ 2) = 1 := by
  set a : ℕ → ℂ := fun e ↦ eulerCoeff t d e * y ^ e with ha
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  have h2 := (hasSum_nat_add_iff' 2).mpr h
  have h3 : HasSum (fun e ↦ a (e + 2)) (t * y * (S - ∑ i ∈ Finset.range 1, a i) - d * y ^ 2 * S) := by
    refine ((h1.mul_left (t * y)).sub (h.mul_left (d * y ^ 2))).congr_fun fun e ↦ ?_
    simp only [ha, eulerCoeff_add_two]
    ring
  have hu := h2.unique h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha, eulerCoeff_zero, eulerCoeff_one] at hu
  linear_combination hu

/-- **The Euler product of `L(Δ, w)`**, `Re w > 7`: the product over primes of the local sums. -/
theorem hasProd_LDelta {w : ℂ} (hw : 7 < w.re) :
    HasProd (fun p : Nat.Primes ↦ ∑' e : ℕ, termD w (p.val ^ e)) (RH.LeechLock.LDelta w) := by
  have h := EulerProduct.eulerProduct_hasProd (termD_one w) (fun h ↦ termD_mul w h) (summable_tau_div hw)
    (termD_zero w)
  have e : ∑' n : ℕ, termD w n = RH.LeechLock.LDelta w := (hasSum_LDelta hw).tsum_eq
  rwa [e] at h

theorem hasSum_local {w : ℂ} (hw : 7 < w.re) (p : Nat.Primes) :
    HasSum (fun e ↦ termD w (p.val ^ e)) (∑' e : ℕ, termD w (p.val ^ e)) := by
  have hs : Summable fun n : ℕ ↦ ‖termD w n‖ := summable_tau_div hw
  exact (Summable.of_norm (hs.comp_injective (Nat.pow_right_injective p.prop.two_le))).hasSum

/-- **The local factor at `p` is the Hecke hole**: `∑ₑ τ(pᵉ) p^{−ew} = (1 − τ(p) p^{−w} + p¹¹ p^{−2w})⁻¹`. -/
theorem localFactor_eq {w : ℂ} (hw : 7 < w.re) (p : Nat.Primes) :
    ∑' e : ℕ, termD w (p.val ^ e) =
      (1 - tau p * ((p : ℂ) ^ w)⁻¹ + ((p : ℕ) : ℂ) ^ 11 * (((p : ℂ) ^ w)⁻¹) ^ 2)⁻¹ := by
  have h := (hasSum_local hw p).congr_fun fun e ↦ (termD_prime_pow w p e).symm
  exact eq_inv_of_mul_eq_one_left (eulerCoeff_tsum_mul h)

/-- **`L(Δ, w) = ∏_p (1 − τ(p) p^{−w} + p¹¹ p^{−2w})⁻¹`** for `Re w > 7`: one Hecke hole per prime. -/
theorem hasProd_LDelta_holes {w : ℂ} (hw : 7 < w.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 - tau p * ((p : ℂ) ^ w)⁻¹ + ((p : ℕ) : ℂ) ^ 11 * (((p : ℂ) ^ w)⁻¹) ^ 2)⁻¹)
      (RH.LeechLock.LDelta w) :=
  (hasProd_LDelta hw).congr_fun fun p ↦ (localFactor_eq hw p).symm

/-- **`L(Δ, w) ≠ 0` for `Re w > 7`**: a product of nonzero local factors with summable defects. -/
theorem LDelta_ne_zero {w : ℂ} (hw : 7 < w.re) : RH.LeechLock.LDelta w ≠ 0 := by
  set F : Nat.Primes → ℂ := fun p ↦ ∑' e : ℕ, termD w (p.val ^ e) with hF
  have hs : Summable fun n : ℕ ↦ ‖termD w n‖ := summable_tau_div hw
  have hF0 : ∀ p, F p ≠ 0 := fun p ↦ by
    have h := (hasSum_local hw p).congr_fun fun e ↦ (termD_prime_pow w p e).symm
    exact left_ne_zero_of_mul_eq_one (eulerCoeff_tsum_mul h)
  have hshift : ∀ p : Nat.Primes, HasSum (fun e ↦ termD w (p.val ^ (e + 1))) (F p - 1) := fun p ↦ by
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_local hw p)
    simpa [termD_one] using this
  have hinj : Function.Injective fun q : Nat.Primes × ℕ ↦ q.1.val ^ (q.2 + 1) := by
    rintro ⟨p, e⟩ ⟨q, f⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, h2⟩
  have hH : Summable fun q : Nat.Primes × ℕ ↦ ‖termD w (q.1.val ^ (q.2 + 1))‖ := hs.comp_injective hinj
  have hdef : Summable fun p : Nat.Primes ↦ ‖F p - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hH.prod
    rw [← (hshift p).tsum_eq]
    exact norm_tsum_le_tsum_norm (hH.prod_factor p)
  have hne := tprod_one_add_ne_zero_of_summable (f := fun p ↦ F p - 1) (fun p ↦ by simpa using hF0 p) hdef
  rw [← (hasProd_LDelta hw).tprod_eq]
  simpa using hne

/-! ## The lock route's input, proved -/

/-- **`RH.LeechLock.DeltaEulerNonvanishing`**: `L(w, Δ) ≠ 0` for `Re w > 11`. -/
theorem deltaEulerNonvanishing : RH.LeechLock.DeltaEulerNonvanishing := fun _ hw ↦
  LDelta_ne_zero (by linarith)

/-- Lemma A at weight 12, unconditional: `L(s, Δ) ≠ 0` on `0 < Re s < 1`. -/
theorem lemmaA_leech_unconditional {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : RH.LeechLock.LDelta s ≠ 0 :=
  RH.LeechLock.lemmaA_leech deltaEulerNonvanishing h0 h1

/-- The lock, unconditional: `RH ↔ LeechLockOnLine`. -/
theorem riemannHypothesis_iff_leechLock_unconditional :
    RiemannHypothesis ↔ RH.LeechLock.LeechLockOnLine :=
  RH.LeechLock.riemannHypothesis_iff_leechLock deltaEulerNonvanishing

/-- In the strip, `ζ(s) = 0 ⟺ Z_Λ(s)/L(s, Δ) = −65520/691`, unconditional. -/
theorem zeta_eq_zero_iff_leechLock_unconditional {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta s = 0 ↔ RH.LeechLock.ZLeech s / RH.LeechLock.LDelta s = -(65520 / 691) :=
  RH.LeechLock.zeta_eq_zero_iff_leechLock deltaEulerNonvanishing h0 h1

end RH.HeckeTau
