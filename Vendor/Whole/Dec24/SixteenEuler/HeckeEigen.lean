import Vendor.Whole.Dec18.TurokCmHartnollMp.DeltaEuler
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# A one-dimensional space of cusp forms has an Euler product, and its `L` does not vanish right of `k/2 + 1`

The weight-12 case is in the tree (`RH.HeckeTau.hecke_eigen`, `RH.HeckeTau.LDelta_ne_zero`,
`RH.HeckeTau.deltaEulerNonvanishing`). Here the same is stated for every weight `k` with `dim S_k(SL₂(ℤ)) = 1`.

What is used, by name:
* `RH.HeckeTau.heckeMF`, `heckeMF_coeff`, `heckeCoeff`: `T_p f` is a level-one form of weight `k` with coefficients
  `a(pm) + p^{k−1} a(m/p)`, stated there for every weight; `natCast_pow_cpow`, `eulerCoeff_tsum_mul`.
* `OAI.NumberTheory.Transcendence.Modularity.eq_euler_iff`, `isMultiplicative_euler`, `euler_prime_pow`: OpenAI's Euler
  product of a trace and a determinant at every prime.
* `RH.LeechLock.hasSum_Lf`: `L(f, w) = Σ a_f(n) n^{−w}` for `Re w > k/2 + 1` (Hecke's bound, in Mathlib's
  `CuspForm.hasSum_L`); `RH.LeechLock.EulerNonvanishing`, the named input of the lock route.
* `RH.ZetaLadder.cuspForm_ne_zero_of_coeff_one`; Mathlib's `EulerProduct.eulerProduct_hasProd` and
  `tprod_one_add_ne_zero_of_summable`.

What is proved:
* `hasProd_euler`, `tsum_euler_ne_zero`: for any trace `t` and determinant `d` on the primes, if `Σ euler t d n · n^{−w}`
  converges absolutely, it is `∏_p (1 − t_p p^{−w} + d_p p^{−2w})⁻¹` and is not zero.
* `IsHecke f`: `a(1) = 1` and `a(pn) + p^{k−1} a(n/p) = a(p) a(n)` for every prime `p` and every `n`.
  **`isHecke_of_rank_one`**: if `dim S_k = 1`, every cusp form of weight `k` with `a(1) = 1` has it.
* `IsHecke.eq_euler`, `coef_mul_of_coprime`, `coef_prime_pow`, `coef_prime_sq`: multiplicativity and the values at prime
  powers.
* **`IsHecke.hasProd_Lf`**, **`IsHecke.Lf_ne_zero`**: the Euler product of `L(f, w)` and `L(f, w) ≠ 0` for `Re w > k/2 + 1`.
* **`IsHecke.eulerNonvanishing`**, `eulerNonvanishing_of_rank_one`: `RH.LeechLock.EulerNonvanishing` for such `f`.
-/

set_option autoImplicit false

namespace RH.SixteenEuler

open UpperHalfPlane hiding I
open ModularForm ArithmeticFunction
open scoped MatrixGroups

open OAI.NumberTheory.Transcendence.Modularity (euler eulerCoeff eq_euler_iff isMultiplicative_euler
  euler_prime_pow euler_one eulerCoeff_add_two eulerCoeff_zero eulerCoeff_one)
open RH.HeckeTau (heckeMF heckeMF_coeff heckeCoeff natCast_pow_cpow eulerCoeff_tsum_mul)
open RH.LeechLock (Lf hasSum_Lf EulerNonvanishing)

noncomputable section

/-! ## 1. The Dirichlet series of an Euler product with any trace and determinant -/

section Euler

variable (t d : Nat.Primes → ℂ)

/-- `euler t d n · n^{−w}`. -/
def eulerTerm (w : ℂ) (n : ℕ) : ℂ := euler t d n / (n : ℂ) ^ w

theorem eulerTerm_zero (w : ℂ) : eulerTerm t d w 0 = 0 := by simp [eulerTerm]

theorem eulerTerm_one (w : ℂ) : eulerTerm t d w 1 = 1 := by simp [eulerTerm]

theorem eulerTerm_mul (w : ℂ) {m n : ℕ} (h : m.Coprime n) :
    eulerTerm t d w (m * n) = eulerTerm t d w m * eulerTerm t d w n := by
  simp only [eulerTerm, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    (isMultiplicative_euler t d).map_mul_of_coprime h]
  ring

theorem eulerTerm_prime_pow (w : ℂ) (p : Nat.Primes) (e : ℕ) :
    eulerTerm t d w (p.val ^ e) = eulerCoeff (t p) (d p) e * (((p : ℂ) ^ w)⁻¹) ^ e := by
  rw [eulerTerm, euler_prime_pow, div_eq_mul_inv, natCast_pow_cpow, inv_pow]

variable {t d} {w : ℂ} (hs : Summable fun n : ℕ ↦ ‖eulerTerm t d w n‖)
include hs

theorem hasSum_eulerTerm_local (p : Nat.Primes) :
    HasSum (fun e ↦ eulerTerm t d w (p.val ^ e)) (∑' e : ℕ, eulerTerm t d w (p.val ^ e)) :=
  (Summable.of_norm (hs.comp_injective (Nat.pow_right_injective p.prop.two_le))).hasSum

/-- The local sum times the quadratic `1 − t_p p^{−w} + d_p p^{−2w}` is `1`. -/
theorem local_mul_quadratic (p : Nat.Primes) :
    (∑' e : ℕ, eulerTerm t d w (p.val ^ e)) *
      (1 - t p * ((p : ℂ) ^ w)⁻¹ + d p * (((p : ℂ) ^ w)⁻¹) ^ 2) = 1 :=
  eulerCoeff_tsum_mul ((hasSum_eulerTerm_local hs p).congr_fun fun e ↦ (eulerTerm_prime_pow t d w p e).symm)

/-- **An absolutely convergent `Σ euler t d n · n^{−w}` is `∏_p (1 − t_p p^{−w} + d_p p^{−2w})⁻¹`.** -/
theorem hasProd_euler :
    HasProd (fun p : Nat.Primes ↦ (1 - t p * ((p : ℂ) ^ w)⁻¹ + d p * (((p : ℂ) ^ w)⁻¹) ^ 2)⁻¹)
      (∑' n : ℕ, eulerTerm t d w n) :=
  (EulerProduct.eulerProduct_hasProd (eulerTerm_one t d w) (fun h ↦ eulerTerm_mul t d w h) hs
    (eulerTerm_zero t d w)).congr_fun fun p ↦ (eq_inv_of_mul_eq_one_left (local_mul_quadratic hs p)).symm

/-- **An absolutely convergent `Σ euler t d n · n^{−w}` is not zero**: its local factors are not zero and their defects
are summable. -/
theorem tsum_euler_ne_zero : ∑' n : ℕ, eulerTerm t d w n ≠ 0 := by
  set F : Nat.Primes → ℂ := fun p ↦ ∑' e : ℕ, eulerTerm t d w (p.val ^ e) with hF
  have hF0 : ∀ p, F p ≠ 0 := fun p ↦ left_ne_zero_of_mul_eq_one (local_mul_quadratic hs p)
  have hshift : ∀ p : Nat.Primes, HasSum (fun e ↦ eulerTerm t d w (p.val ^ (e + 1))) (F p - 1) := fun p ↦ by
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_eulerTerm_local hs p)
    simpa [eulerTerm_one] using this
  have hinj : Function.Injective fun q : Nat.Primes × ℕ ↦ q.1.val ^ (q.2 + 1) := by
    rintro ⟨p, e⟩ ⟨q, f⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, h2⟩
  have hH : Summable fun q : Nat.Primes × ℕ ↦ ‖eulerTerm t d w (q.1.val ^ (q.2 + 1))‖ := hs.comp_injective hinj
  have hdef : Summable fun p : Nat.Primes ↦ ‖F p - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hH.prod
    rw [← (hshift p).tsum_eq]
    exact norm_tsum_le_tsum_norm (hH.prod_factor p)
  have hne := tprod_one_add_ne_zero_of_summable (f := fun p ↦ F p - 1) (fun p ↦ by simpa using hF0 p) hdef
  rw [← (EulerProduct.eulerProduct_hasProd (eulerTerm_one t d w) (fun h ↦ eulerTerm_mul t d w h) hs
    (eulerTerm_zero t d w)).tprod_eq]
  simpa using hne

end Euler

/-! ## 2. The Hecke relation from `dim S_k = 1` -/

variable {k : ℕ}

/-- `a_f(n)`, the `q`-coefficients of a level-one cusp form. -/
def coef (f : CuspForm 𝒮ℒ (k : ℤ)) (n : ℕ) : ℂ := (qExpansion 1 ⇑f).coeff n

theorem coef_zero (f : CuspForm 𝒮ℒ (k : ℤ)) : coef f 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL

/-- A normalised Hecke eigenform of level one, on its coefficients: `a(1) = 1` and `a(pn) + p^{k−1} a(n/p) = a(p) a(n)`
for every prime `p` and every `n` (the second term when `p ∣ n`). -/
structure IsHecke (f : CuspForm 𝒮ℒ (k : ℤ)) : Prop where
  one : coef f 1 = 1
  eigen : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
    coef f (p * n) + (p : ℂ) ^ (k - 1) * (if p ∣ n then coef f (n / p) else 0) = coef f p * coef f n

/-- If `dim S_k = 1`, every cusp form of weight `k` is a multiple of any one with `a(1) = 1`. -/
theorem exists_smul_of_rank_one (hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1) {f : CuspForm 𝒮ℒ (k : ℤ)}
    (h1 : coef f 1 = 1) (g : CuspForm 𝒮ℒ (k : ℤ)) : ∃ c : ℂ, c • f = g :=
  (finrank_eq_one_iff_of_nonzero' f (RH.ZetaLadder.cuspForm_ne_zero_of_coeff_one f h1)).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp hr) g

theorem coef_smul (c : ℂ) (f : CuspForm 𝒮ℒ (k : ℤ)) (n : ℕ) : coef (c • f) n = c * coef f n := by
  unfold coef
  rw [show (⇑(c • f) : ℍ → ℂ) = c • ⇑f from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f, PowerSeries.coeff_smul, smul_eq_mul]

/-- **`dim S_k = 1` makes the normalised cusp form a Hecke eigenform.** `T_p f` (`RH.HeckeTau.heckeMF`) is a cusp form of
weight `k`, so a multiple `c f`; the coefficient at `1` gives `c = a(p)`. -/
theorem isHecke_of_rank_one (hk : 1 ≤ k) (hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1)
    {f : CuspForm 𝒮ℒ (k : ℤ)} (h1 : coef f 1 = 1) : IsHecke f := by
  refine ⟨h1, fun p hp n ↦ ?_⟩
  have := Fact.mk hp
  set g := heckeMF (p := p) f hk
  have hgc : ∀ m, (qExpansion 1 ⇑g).coeff m =
      coef f (p * m) + (p : ℂ) ^ (k - 1) * (if p ∣ m then coef f (m / p) else 0) := fun m ↦
    heckeMF_coeff f hk m
  have h0 : (qExpansion 1 ⇑g).coeff 0 = 0 := by
    rw [hgc, mul_zero]
    simp [coef_zero]
  obtain ⟨c, hc⟩ := exists_smul_of_rank_one hr h1 (ModularForm.toCuspForm g h0)
  have hcoef : ∀ m, coef f (p * m) + (p : ℂ) ^ (k - 1) * (if p ∣ m then coef f (m / p) else 0) =
      c * coef f m := fun m ↦ by
    rw [← hgc, ← coef_smul, hc]
    rfl
  have hc1 : c = coef f p := by
    have h := hcoef 1
    rw [if_neg hp.not_dvd_one, mul_zero, add_zero, mul_one, h1, mul_one] at h
    exact h.symm
  rw [hcoef, hc1]

/-! ## 3. The Euler product of the coefficients -/

namespace IsHecke

variable {f : CuspForm 𝒮ℒ (k : ℤ)} (hf : IsHecke f)
include hf

/-- **`a_f` is OpenAI's `euler` with trace `a_f(p)` and determinant `p^{k−1}`.** -/
theorem eq_euler (n : ℕ) :
    coef f n = euler (fun p : Nat.Primes ↦ coef f p) (fun p ↦ ((p : ℕ) : ℂ) ^ (k - 1)) n := by
  have h : (⟨coef f, coef_zero f⟩ : ArithmeticFunction ℂ) =
      euler (fun p : Nat.Primes ↦ coef f p) (fun p ↦ ((p : ℕ) : ℂ) ^ (k - 1)) :=
    (eq_euler_iff _ _ _).mpr ⟨hf.one, fun p m ↦ (hf.eigen p.val p.prop m).symm⟩
  exact congrArg (fun a : ArithmeticFunction ℂ ↦ a n) h

/-- The coefficients of a normalised eigenform are multiplicative. -/
theorem coef_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : coef f (m * n) = coef f m * coef f n := by
  rw [hf.eq_euler (m * n), hf.eq_euler m, hf.eq_euler n]
  exact (isMultiplicative_euler _ _).map_mul_of_coprime h

/-- `a(pᵉ)` are the coefficients of `1/(1 − a(p)X + p^{k−1}X²)`. -/
theorem coef_prime_pow (p : Nat.Primes) (e : ℕ) :
    coef f (p.val ^ e) = eulerCoeff (coef f p) (((p : ℕ) : ℂ) ^ (k - 1)) e := by
  rw [hf.eq_euler, euler_prime_pow]

/-- Hecke's relation `a(p²) = a(p)² − p^{k−1}`. -/
theorem coef_prime_sq {p : ℕ} (hp : p.Prime) : coef f (p ^ 2) = coef f p ^ 2 - (p : ℂ) ^ (k - 1) := by
  have h := hf.eigen p hp p
  rw [if_pos (dvd_refl p), Nat.div_self hp.pos, ← sq, hf.one, mul_one] at h
  linear_combination h

/-! ## 4. The Euler product of `L(f, w)` -/

theorem hasSum_eulerTerm (hk : 3 ≤ k) {w : ℂ} (hw : (k : ℝ) / 2 + 1 < w.re) :
    HasSum (eulerTerm (fun p : Nat.Primes ↦ coef f p) (fun p ↦ ((p : ℕ) : ℂ) ^ (k - 1)) w) (Lf hk f w) :=
  (hasSum_Lf hk f hw).congr_fun fun n ↦ by
    rw [eulerTerm, ← hf.eq_euler]
    rfl

/-- **`L(f, w) = ∏_p (1 − a(p) p^{−w} + p^{k−1} p^{−2w})⁻¹` for `Re w > k/2 + 1`.** -/
theorem hasProd_Lf (hk : 3 ≤ k) {w : ℂ} (hw : (k : ℝ) / 2 + 1 < w.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 - coef f p * ((p : ℂ) ^ w)⁻¹ + ((p : ℕ) : ℂ) ^ (k - 1) * (((p : ℂ) ^ w)⁻¹) ^ 2)⁻¹) (Lf hk f w) := by
  have h := hf.hasSum_eulerTerm hk hw
  rw [← h.tsum_eq]
  exact hasProd_euler h.summable.norm

/-- **`L(f, w) ≠ 0` for `Re w > k/2 + 1`**, for every normalised Hecke eigenform of level one and weight `k`. -/
theorem Lf_ne_zero (hk : 3 ≤ k) {w : ℂ} (hw : (k : ℝ) / 2 + 1 < w.re) : Lf hk f w ≠ 0 := by
  have h := hf.hasSum_eulerTerm hk hw
  rw [← h.tsum_eq]
  exact tsum_euler_ne_zero h.summable.norm

/-- **`RH.LeechLock.EulerNonvanishing`** for every normalised Hecke eigenform of weight `k ≥ 4`: `k − 1 ≥ k/2 + 1`. -/
theorem eulerNonvanishing (hk : 3 ≤ k) (hk4 : 4 ≤ k) : EulerNonvanishing hk f := fun w hw ↦ by
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk4
  exact hf.Lf_ne_zero hk (by linarith)

end IsHecke

/-- **The lock route's input at every weight with `dim S_k = 1`**: `L(f, w) ≠ 0` for `Re w > k − 1`, for the normalised
cusp form `f` of weight `k`. -/
theorem eulerNonvanishing_of_rank_one (hk : 3 ≤ k) (hk4 : 4 ≤ k)
    (hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1) {f : CuspForm 𝒮ℒ (k : ℤ)} (h1 : coef f 1 = 1) :
    EulerNonvanishing hk f :=
  (isHecke_of_rank_one (by omega) hr h1).eulerNonvanishing hk hk4

end

end RH.SixteenEuler

#print axioms RH.SixteenEuler.hasProd_euler
#print axioms RH.SixteenEuler.tsum_euler_ne_zero
#print axioms RH.SixteenEuler.isHecke_of_rank_one
#print axioms RH.SixteenEuler.IsHecke.coef_mul_of_coprime
#print axioms RH.SixteenEuler.IsHecke.coef_prime_pow
#print axioms RH.SixteenEuler.IsHecke.coef_prime_sq
#print axioms RH.SixteenEuler.IsHecke.hasProd_Lf
#print axioms RH.SixteenEuler.IsHecke.Lf_ne_zero
#print axioms RH.SixteenEuler.eulerNonvanishing_of_rank_one
