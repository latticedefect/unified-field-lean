import Vendor.Whole.Jan01.GasCharge.Wave
import Vendor.Whole.Dec26.NFExplicit.RieszVonKoch
import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import Vendor.Whole.Dec24.PrimeErrors.PNTError
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Every number field is a gas of the primes: its value at the photon's pole is the class number formula

Tom, 2027-01-01: "Build number fields".

A number field `K` of degree `d` puts at each rational prime `p` the places `v | p`, with norms `Nv = p^{f_v}`; its Euler
factor at `p` is `L_p(s) = ∏_{v | p} (1 − Nv^{−s})^{−1}` and `ζ_K(s) = ∏_p L_p(s)` for `Re s > 1` (OpenAI's
`Artin.Dedekind.euler`, regrouped by the prime below: `localK_hasProd`). Read against the gas of `ζ`, the field carries at
`p` the charge `d₁(p) − 1`, with `d₁(p)` the number of places of degree one over `p`; the places of higher degree enter only
through `p^{−2s}`.

* **`degree_one_primes`**: `|Σ_{p ≤ x} (d₁(p) − 1) log p| ≤ C √x log² x`. The degree-one primes of `K` are counted as the
  primes are, with square-root error. It is von Koch's bound for `K` (`RH.NFExplicit.psiBoundK_all`, from OpenAI's ERH)
  against the sharp bound for `θ` (`RH.PrimeErrors.theta_sharp`), with `Λ_K(p) = d₁(p) log p` (`vonMangoldtK_prime`) and
  `Λ_K ≤ d Λ` (`vonMangoldtK_le`, from `Σ_{v | p} e_v f_v = d`).
* **`field_charge`**: the charged quotient `∏_{p ≤ x} L_p(s)(1 − p^{−s})`, with nothing taken off, tends at every
  `Re s > ½` to a function `H` analytic and nowhere zero there, with `H = ζ_K/ζ` for `Re s > 1` and
  `H(1) = 2^{r₁}(2π)^{r₂} R h/(w √|D|)`, Mathlib's `dedekindZeta_residue`.
* **`field_gas`**: the renormalised gas of `K`, `∏_{p ≤ x} L_p(s) · e^{−E_x(s)}`, tends at every `Re s > ½` to
  `bare(s)/s · H(s)`, not zero; for `Re s > 1` this is `(s − 1) ζ_K(s)/s` (`field_gas_right`), and at `s = 1` it is the
  class number formula's residue (`field_gas_at_one`). The neutral gas is the case `K = ℚ`.
* **`golden_field_gas`**: for `ℚ(√5)` the gas at `s = 1` tends to `2 log φ/√5` (`RH.GoldenResidue.residue`).

**Triviality.** `Σ_{v | p} e_v f_v = d` and `d₁(p) ≤ d` bound the charges and the places of higher degree; the content is the
square-root error of the degree-one primes, which is the Riemann hypothesis for `ζ_K` through von Koch.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace RH.GasCharge

/-- OpenAI's finite places, `HeightOneSpectrum (𝓞 K)`. -/
local notation "𝔓" => OAI.NumberTheory.Transcendence.Arith.FinPlace

variable (K : Type) [Field K] [NumberField K]

/-! ## 1. The places over a prime -/

/-- `d₁(p)`: the number of places of degree one over `p`. -/
def d1 (p : ℕ) : ℕ := ((pPlaces K p).filter fun v => v.f = 1).card

/-- The field's charge at `p`: `d₁(p) − 1`. -/
def chargeK (p : ℕ) : ℂ := (d1 K p : ℂ) - 1

/-- The Euler factor of `ζ_K` at `p`: `∏_{v | p} (1 − Nv^{−s})^{−1}`. -/
def localK (p : ℕ) (s : ℂ) : ℂ := ∏ v ∈ pPlaces K p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹

/-- A finite place has norm at least `2`. -/
theorem two_le_normV (v : 𝔓 K) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

/-- `Nv = p^{f_v}` for a place over `p`. -/
theorem absNorm_of_mem {p : ℕ} {v : 𝔓 K} (hv : v ∈ pPlaces K p) : Ideal.absNorm v.asIdeal = p ^ v.f := by
  rw [v.absNorm_eq, mem_pPlaces.1 hv]

variable {K} in
theorem norm_natCpow_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) :
    ‖(N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem norm_z_le (v : 𝔓 K) {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 3 / 4 :=
  (norm_natCpow_le (by have := two_le_normV K v; omega) hs).trans
    (RH.DRHDoors.rpow_neg_le_three_quarters (two_le_normV K v) le_rfl)

/-! ## 2. The von Mangoldt function of `K` at the primes -/

theorem vonMangoldtK_nonneg' (n : ℕ) : 0 ≤ RH.NFIdeals.vonMangoldtK K n :=
  finsum_nonneg fun _ => Real.log_natCast_nonneg _

open Classical in
/-- `Λ_K(q^m)` is a sum over the places over `q`. -/
theorem vonMangoldtK_places {q : ℕ} (hq : q.Prime) {m : ℕ} (hm : 0 < m) :
    RH.NFIdeals.vonMangoldtK K (q ^ m) = ∑ v ∈ pPlaces K q,
      if ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = q ^ m then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold RH.NFIdeals.vonMangoldtK
  rw [finsum_subtype_eq_finsum_cond (f := fun P : Ideal (𝓞 K) => Real.log (Ideal.absNorm P : ℝ)),
    finsum_cond_eq_sum_of_cond_iff _ (t := ((pPlaces K q).filter fun v : 𝔓 K =>
      ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = q ^ m).image fun v => v.asIdeal)]
  · rw [Finset.sum_image fun v _ w _ h => IsDedekindDomain.HeightOneSpectrum.ext h, Finset.sum_filter]
  · intro P _
    constructor
    · rintro ⟨hP, h0, k, hk, hn⟩
      refine Finset.mem_image.2 ⟨⟨P, hP, h0⟩, Finset.mem_filter.2 ⟨?_, k, hk, hn⟩, rfl⟩
      rw [mem_pPlaces]
      let v : 𝔓 K := ⟨P, hP, h0⟩
      have hN : Ideal.absNorm P = v.resPrime.val ^ v.f := v.absNorm_eq
      rw [hN, ← pow_mul] at hn
      exact (Nat.Prime.pow_inj' v.resPrime.prop hq (Nat.mul_ne_zero v.f_pos.ne' (by omega)) (by omega) hn).1
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨-, k, hk, hn⟩ := Finset.mem_filter.1 hv
      exact ⟨v.isPrime, v.ne_bot, k, hk, hn⟩

open Classical in
/-- **`Λ_K(p) = d₁(p) log p`**: at a prime only the places of degree one count. -/
theorem vonMangoldtK_prime {p : ℕ} (hp : p.Prime) :
    RH.NFIdeals.vonMangoldtK K p = d1 K p * Real.log p := by
  have h := vonMangoldtK_places K hp one_pos
  rw [pow_one] at h
  rw [h]
  have e : ∀ v ∈ pPlaces K p, (if ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = p then
      Real.log (Ideal.absNorm v.asIdeal) else 0) = if v.f = 1 then Real.log p else 0 := by
    intro v hv
    have hN := absNorm_of_mem K hv
    by_cases hf : v.f = 1
    · have hNp : Ideal.absNorm v.asIdeal = p := by rw [hN, hf, pow_one]
      have hex : ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = p := ⟨1, le_rfl, by rw [hNp, pow_one]⟩
      rw [if_pos hf, if_pos hex, hNp]
    · have hex : ¬ ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = p := by
        rintro ⟨k, -, hk'⟩
        rw [hN, ← pow_mul] at hk'
        exact hf (Nat.eq_one_of_mul_eq_one_right (Nat.pow_right_injective hp.two_le (hk'.trans (pow_one p).symm)))
      rw [if_neg hf, if_neg hex]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, d1]

/-- **`Λ_K ≤ d Λ`**: the places over `q` have `Σ f_v ≤ Σ e_v f_v = d`. -/
theorem vonMangoldtK_le (n : ℕ) :
    RH.NFIdeals.vonMangoldtK K n ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨q, m, hq, hm, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    rw [vonMangoldtK_places K hq hm, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hq]
    have hterm : ∀ v ∈ pPlaces K q, (if ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = q ^ m then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤ (v.f : ℝ) * Real.log q := by
      intro v hv
      have hlog : Real.log (Ideal.absNorm v.asIdeal) = v.f * Real.log q := by
        rw [absNorm_of_mem K hv, Nat.cast_pow, Real.log_pow]
      split_ifs
      · exact hlog.le
      · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hf : (∑ v ∈ pPlaces K q, (v.f : ℝ)) ≤ Module.finrank ℚ K := by
      have h := RH.OpenAIERH.Join.sum_deg_pPlaces (K := K) ⟨q, hq⟩
      have h' : ∑ v ∈ pPlaces K q, v.f ≤ ∑ v ∈ pPlaces K q, v.deg :=
        Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_left _ v.e_pos
      exact_mod_cast h'.trans h.le
    calc _ ≤ ∑ v ∈ pPlaces K q, (v.f : ℝ) * Real.log q := Finset.sum_le_sum hterm
      _ = (∑ v ∈ pPlaces K q, (v.f : ℝ)) * Real.log q := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (Real.log_natCast_nonneg _)
  · have h0 : RH.NFIdeals.vonMangoldtK K n = 0 := by
      unfold RH.NFIdeals.vonMangoldtK
      have : IsEmpty {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = n} := by
        refine ⟨fun ⟨P, hP, h0, k, hk, hn⟩ => hpp ?_⟩
        let v : 𝔓 K := ⟨P, hP, h0⟩
        have hN : Ideal.absNorm P = v.resPrime.val ^ v.f := v.absNorm_eq
        rw [hN, ← pow_mul] at hn
        exact (isPrimePow_nat_iff n).2 ⟨_, _, v.resPrime.prop, Nat.mul_pos v.f_pos hk, hn⟩
      exact finsum_of_isEmpty _
    rw [h0, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp, mul_zero]

/-! ## 3. The degree-one primes, with square-root error -/

/-- **The degree-one primes of `K` are counted as the primes are**: `|Σ_{p ≤ u} (d₁(p) − 1) log p| ≤ C √u log² u`. -/
theorem degree_one_primes : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 16 ≤ u →
    ‖thetaA (chargeK K) u‖ ≤ C * (Real.sqrt u * Real.log u ^ 2) := by
  obtain ⟨C₁, X₀, hψ⟩ := RH.NFExplicit.psiBoundK_all K
  obtain ⟨C₂, hC₂, hθ⟩ := RH.PrimeErrors.theta_sharp
  have hd0 : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  set M : ℝ := ∑ k ∈ Finset.Icc 1 ⌊X₀⌋₊, ‖primeWt (chargeK K) k‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨|C₁| + C₂ + 2 * Module.finrank ℚ K + M, by have := abs_nonneg C₁; linarith, fun u hu => ?_⟩
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hL1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hw : 1 ≤ Real.sqrt u * Real.log u ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 hu1) (one_le_pow₀ hL1)
  have hw0 : 0 ≤ Real.sqrt u * Real.log u ^ 2 := by linarith
  have hrest : 0 ≤ (|C₁| + C₂ + 2 * Module.finrank ℚ K) * (Real.sqrt u * Real.log u ^ 2) :=
    mul_nonneg (by have := abs_nonneg C₁; linarith) hw0
  by_cases hX : X₀ ≤ u
  · have hI : Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc 0 ⌊u⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    set D : ℝ := ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, if k.Prime then 0 else RH.NFIdeals.vonMangoldtK K k with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => by
      split_ifs
      exacts [le_rfl, vonMangoldtK_nonneg' K k]
    have hD1 : D ≤ Module.finrank ℚ K * (Chebyshev.psi u - Chebyshev.theta u) := by
      rw [hD, Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter, ← hI, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hp : k.Prime
      · rw [if_pos hp, if_neg (not_not.2 hp), mul_zero]
      · rw [if_neg hp, if_pos hp]
        exact vonMangoldtK_le K k
    have hD2 : D ≤ 2 * Module.finrank ℚ K * (Real.sqrt u * Real.log u ^ 2) := by
      have h := Chebyshev.psi_sub_theta_le hu1
      have hl : Real.log u ≤ Real.log u ^ 2 := by nlinarith
      have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
      calc D ≤ Module.finrank ℚ K * (Chebyshev.psi u - Chebyshev.theta u) := hD1
        _ ≤ Module.finrank ℚ K * (2 * Real.sqrt u * Real.log u) := mul_le_mul_of_nonneg_left h hd0
        _ ≤ Module.finrank ℚ K * (2 * Real.sqrt u * Real.log u ^ 2) := by gcongr
        _ = 2 * Module.finrank ℚ K * (Real.sqrt u * Real.log u ^ 2) := by ring
    have hT : thetaA (chargeK K) u = ((RH.NFIdeals.psiK K u - D - Chebyshev.theta u : ℝ) : ℂ) := by
      have hth : Chebyshev.theta u = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, if k.Prime then Real.log k else 0 := by
        rw [Chebyshev.theta, Finset.sum_filter, ← hI]
      have hψK : RH.NFIdeals.psiK K u = ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, RH.NFIdeals.vonMangoldtK K k := rfl
      rw [thetaA_eq, hth, hψK, hD, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : k.Prime
      · rw [primeWt, if_pos hp, if_pos hp, if_pos hp, vonMangoldtK_prime K hp, chargeK]
        push_cast; ring
      · rw [primeWt, if_neg hp, if_neg hp, if_neg hp]
        simp
    have h1 := abs_le.1 (hψ u hX)
    have h2 := abs_le.1 (hθ u (by linarith))
    have hc1 : C₁ * Real.sqrt u * Real.log u ^ 2 ≤ |C₁| * (Real.sqrt u * Real.log u ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hw0
    have hc1' : -(|C₁| * (Real.sqrt u * Real.log u ^ 2)) ≤ -(C₁ * Real.sqrt u * Real.log u ^ 2) := by
      have : -C₁ * (Real.sqrt u * Real.log u ^ 2) ≤ |C₁| * (Real.sqrt u * Real.log u ^ 2) :=
        mul_le_mul_of_nonneg_right (neg_le_abs C₁) hw0
      linarith [show -C₁ * (Real.sqrt u * Real.log u ^ 2) = -(C₁ * Real.sqrt u * Real.log u ^ 2) by ring]
    have e2 : C₂ * Real.sqrt u * Real.log u ^ 2 = C₂ * (Real.sqrt u * Real.log u ^ 2) := by ring
    have hMw : 0 ≤ M * (Real.sqrt u * Real.log u ^ 2) := mul_nonneg hM0 hw0
    have eK : (|C₁| + C₂ + 2 * Module.finrank ℚ K + M) * (Real.sqrt u * Real.log u ^ 2) =
        |C₁| * (Real.sqrt u * Real.log u ^ 2) + C₂ * (Real.sqrt u * Real.log u ^ 2) +
          2 * Module.finrank ℚ K * (Real.sqrt u * Real.log u ^ 2) + M * (Real.sqrt u * Real.log u ^ 2) := by ring
    rw [hT, Complex.norm_real, Real.norm_eq_abs, abs_le, eK]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
  · push Not at hX
    have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊X₀⌋₊ := Finset.Icc_subset_Icc_right (Nat.floor_le_floor hX.le)
    have h : ‖thetaA (chargeK K) u‖ ≤ M := by
      rw [thetaA_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
    have hMw : M ≤ M * (Real.sqrt u * Real.log u ^ 2) := le_mul_of_one_le_right hM0 hw
    have eK : (|C₁| + C₂ + 2 * Module.finrank ℚ K + M) * (Real.sqrt u * Real.log u ^ 2) =
        (|C₁| + C₂ + 2 * Module.finrank ℚ K) * (Real.sqrt u * Real.log u ^ 2) + M * (Real.sqrt u * Real.log u ^ 2) := by
      ring
    rw [eK]
    linarith

/-! ## 4. The field's factor at one prime -/

/-- The part of a place's factor beyond `p^{−s}`: `−log(1 − Nv^{−s})`, less `Nv^{−s}` when `v` has degree one. -/
def corrV (v : 𝔓 K) (s : ℂ) : ℂ :=
  -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) -
    if v.f = 1 then (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 0

/-- The part of the charged factor at `p` beyond `(d₁(p) − 1) p^{−s}`. -/
def corrK (n : ℕ) (s : ℂ) : ℂ :=
  if n.Prime then (∑ v ∈ pPlaces K n, corrV K v s) - corrA (fun _ => 1) n s else 0

theorem norm_corrV_le {p : ℕ} (hp : p.Prime) {v : 𝔓 K} (hv : v ∈ pPlaces K p) {s : ℂ} {σ : ℝ}
    (hσ0 : 1 / 2 ≤ σ) (hσ : σ ≤ s.re) : ‖corrV K v s‖ ≤ 3 * ((p : ℝ) ^ (-σ)) ^ 2 := by
  have hN := absNorm_of_mem K hv
  have hq0 : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq := RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le hσ0
  have hzf : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ ((p : ℝ) ^ (-σ)) ^ v.f := by
    refine (norm_natCpow_le (by have := two_le_normV K v; omega) hσ).trans (le_of_eq ?_)
    rw [hN, Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]
  have hz34 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 3 / 4 := norm_z_le K v (by linarith)
  unfold corrV
  set z := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) with hz
  have hlog := RH.DRHDoors.norm_neg_log_one_sub_sub_le hz34
  by_cases hf : v.f = 1
  · rw [if_pos hf]
    rw [hf, pow_one] at hzf
    have h2 : ‖z‖ ^ 2 ≤ ((p : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzf 2
    have h3 : 0 ≤ ((p : ℝ) ^ (-σ)) ^ 2 := by positivity
    linarith
  · rw [if_neg hf, sub_zero]
    have hf2 : 2 ≤ v.f := by have := v.f_pos; omega
    have hz2 : ‖z‖ ≤ ((p : ℝ) ^ (-σ)) ^ 2 :=
      hzf.trans (pow_le_pow_of_le_one hq0 (by linarith) hf2)
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    calc ‖-Complex.log (1 - z)‖ = ‖(-Complex.log (1 - z) - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖-Complex.log (1 - z) - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 * ((p : ℝ) ^ (-σ)) ^ 2 := by linarith

theorem norm_corrK_le (n : ℕ) {s : ℂ} {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ : σ ≤ s.re) :
    ‖corrK K n s‖ ≤ (3 * (Module.finrank ℚ K : ℝ) + 2) * ((n : ℝ) ^ (-σ)) ^ 2 := by
  unfold corrK
  split_ifs with hp
  · have : Fact n.Prime := ⟨hp⟩
    have hcard : ((pPlaces K n).card : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast card_pPlaces_le K n
    have h1 : ‖∑ v ∈ pPlaces K n, corrV K v s‖ ≤ (pPlaces K n).card * (3 * ((n : ℝ) ^ (-σ)) ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_sum fun v hv => norm_corrV_le K hp hv hσ0 hσ
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have h2 := norm_corrA_le (a := fun _ => (1 : ℂ)) (fun _ _ => by simp) n hσ0 hσ
    have hX : 0 ≤ ((n : ℝ) ^ (-σ)) ^ 2 := by positivity
    calc _ ≤ ‖∑ v ∈ pPlaces K n, corrV K v s‖ + ‖corrA (fun _ => 1) n s‖ := norm_sub_le _ _
      _ ≤ (pPlaces K n).card * (3 * ((n : ℝ) ^ (-σ)) ^ 2) + 2 * ((n : ℝ) ^ (-σ)) ^ 2 := add_le_add h1 h2
      _ ≤ Module.finrank ℚ K * (3 * ((n : ℝ) ^ (-σ)) ^ 2) + 2 * ((n : ℝ) ^ (-σ)) ^ 2 := by gcongr
      _ = (3 * (Module.finrank ℚ K : ℝ) + 2) * ((n : ℝ) ^ (-σ)) ^ 2 := by ring
  · rw [norm_zero]; positivity

theorem corrK_tendsto :
    TendstoLocallyUniformlyOn (fun (x : ℕ) (s : ℂ) => ∑ n ∈ Finset.range (x + 1), corrK K n s)
      (fun s => ∑' n, corrK K n s) atTop {s : ℂ | 1 / 2 < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact RH.DRHDoors.isOpen_re_gt_half]
  intro T hTU hT
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨s₀, hs₀T, hmin⟩ := hT.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 1 / 2 < s₀.re := hTU hs₀T
  have hsum : Summable (fun n : ℕ => (3 * (Module.finrank ℚ K : ℝ) + 2) * ((n : ℝ) ^ (-s₀.re)) ^ 2) :=
    ((RH.DRHDoors.summable_two_mul_rpow_sq hσ).mul_left ((3 * (Module.finrank ℚ K : ℝ) + 2) / 2)).congr
      fun n => by ring
  exact RH.DRHDoors.tendstoUniformlyOn_succ (tendstoUniformlyOn_tsum_nat hsum
    (fun n s hs => norm_corrK_le K n hσ.le (hmin hs)))

theorem corrV_differentiableOn (v : 𝔓 K) : DifferentiableOn ℂ (corrV K v) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  have hN0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := two_le_normV K v; omega)
  have hc : DifferentiableAt ℂ (fun s : ℂ => (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) s :=
    (differentiableAt_neg_iff.mpr differentiableAt_id).const_cpow (Or.inl hN0)
  have hl : DifferentiableAt ℂ (fun s : ℂ => -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) s :=
    (((differentiableAt_const _).sub hc).clog (one_sub_mem_slitPlane (norm_z_le K v hs'.le))).neg
  unfold corrV
  by_cases hf : v.f = 1
  · simp only [hf, if_true]
    exact (hl.sub hc).differentiableWithinAt
  · simp only [hf, if_false, sub_zero]
    exact hl.differentiableWithinAt

theorem corrK_differentiableOn (n : ℕ) : DifferentiableOn ℂ (corrK K n) {s : ℂ | 1 / 2 < s.re} := by
  by_cases hp : n.Prime
  · have e : corrK K n = fun s => (∑ v ∈ pPlaces K n, corrV K v s) - corrA (fun _ => 1) n s :=
      funext fun s => if_pos hp
    rw [e]
    exact (DifferentiableOn.fun_sum fun v _ => corrV_differentiableOn K v).sub
      (corrA_differentiableOn (fun _ _ => by simp) n)
  · have e : corrK K n = fun _ => 0 := funext fun s => if_neg hp
    rw [e]
    exact differentiableOn_const _

/-- **The field's charged factor at one prime is the exponential of its charge**:
`L_p(s)(1 − p^{−s}) = exp((d₁(p) − 1) p^{−s} + corrK(p, s))`. -/
theorem local_factor {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 < s.re) :
    localK K p s * (1 - (p : ℂ) ^ (-s)) = Complex.exp (chargeK K p * (p : ℂ) ^ (-s) + corrK K p s) := by
  have hv : ∀ v ∈ pPlaces K p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ =
      Complex.exp (corrV K v s + if v.f = 1 then (p : ℂ) ^ (-s) else 0) := by
    intro v hv
    have he : (if v.f = 1 then (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 0) =
        if v.f = 1 then (p : ℂ) ^ (-s) else 0 := by
      split_ifs with hf
      · rw [absNorm_of_mem K hv, hf, pow_one]
      · rfl
    rw [← he, corrV, sub_add_cancel, Complex.exp_neg,
      Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane (norm_z_le K v hs.le)))]
  have hp34 : ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 4 :=
    (norm_natCpow_le hp.one_lt.le hs.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters hp.two_le le_rfl)
  have h1 : 1 - (p : ℂ) ^ (-s) = Complex.exp (-(p : ℂ) ^ (-s) - corrA (fun _ => 1) p s) := by
    have e : -(p : ℂ) ^ (-s) - corrA (fun _ => 1) p s = Complex.log (1 - (p : ℂ) ^ (-s)) := by
      simp only [corrA, if_pos hp, one_mul]
      ring
    rw [e, Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hp34))]
  rw [localK, Finset.prod_congr rfl hv, ← Complex.exp_sum, h1, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, corrK, if_pos hp, chargeK, d1]
  ring

/-! ## 5. The Euler product, by the prime below -/

/-- **`ζ_K(s) = ∏_p L_p(s)`** for `Re s > 1`: OpenAI's Euler product over the places, regrouped by the prime below. -/
theorem localK_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => localK K p s) (dedekindZeta K s) := by
  have h := OAI.NumberTheory.Transcendence.Artin.Dedekind.euler K hs
  rw [← (Equiv.sigmaFiberEquiv (fun v : 𝔓 K => v.resPrime)).hasProd_iff] at h
  refine h.sigma fun p => ?_
  have hmem : ∀ v : 𝔓 K, v ∈ pPlaces K p ↔ v.resPrime = p := fun v => by
    rw [mem_pPlaces]
    exact Subtype.ext_iff.symm
  let _ : Fintype {v : 𝔓 K // v.resPrime = p} := Fintype.subtype (pPlaces K p) hmem
  rw [localK, Finset.prod_subtype (pPlaces K p) hmem]
  exact hasProd_fintype _

/-! ## 6. The charged quotient and the gas -/

/-- **The field's charged quotient, with nothing taken off.** At every `Re s > ½`, `∏_{p ≤ x} L_p(s)(1 − p^{−s})` tends to
`H(s)`, with `H` analytic and nowhere zero, `H = ζ_K/ζ` for `Re s > 1`, and `H(1)` the residue of `ζ_K` at `1`. -/
theorem field_charge : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 1 / 2 < s.re} ∧ (∀ z : ℂ, H z ≠ 0) ∧
    (∀ u : ℂ, 1 / 2 < u.re → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      localK K p u * (1 - (p : ℂ) ^ (-u))) atTop (𝓝 (H u))) ∧
    (∀ u : ℂ, 1 < u.re → H u = dedekindZeta K u / riemannZeta u) ∧
    H 1 = dedekindZeta_residue K := by
  obtain ⟨C, hC, hθ⟩ := degree_one_primes K
  obtain ⟨F, hF⟩ := seriesA_tendsto (chargeK K) hC hθ
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} with hUdef
  have hU : IsOpen U := RH.DRHDoors.isOpen_re_gt_half
  have hPd : ∀ x : ℕ, DifferentiableOn ℂ (seriesA (chargeK K) x) U := by
    intro x
    show DifferentiableOn ℂ (fun z => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      chargeK K p * (p : ℂ) ^ (-z)) U
    refine DifferentiableOn.fun_sum (fun p hp => ?_)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact ((differentiable_neg.const_cpow (Or.inl hp0)).const_mul _).differentiableOn
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn (Eventually.of_forall hPd) hU
  have hCK := corrK_tendsto K
  have hCKd : DifferentiableOn ℂ (fun z => ∑' n, corrK K n z) U :=
    hCK.differentiableOn (Eventually.of_forall fun x =>
      DifferentiableOn.fun_sum (fun n _ => corrK_differentiableOn K n)) hU
  set H : ℂ → ℂ := fun z => Complex.exp (F z + ∑' n, corrK K n z) with hH
  have hHd : DifferentiableOn ℂ H U := (hFd.add hCKd).cexp
  have hprod : ∀ z : ℂ, z ∈ U → Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1),
      localK K p z * (1 - (p : ℂ) ^ (-z))) atTop (𝓝 (H z)) := by
    intro z hz
    have hz' : 1 / 2 < z.re := hz
    have hG : ∀ x : ℕ, ∏ p ∈ Nat.primesBelow (x + 1), localK K p z * (1 - (p : ℂ) ^ (-z)) =
        Complex.exp (seriesA (chargeK K) x z + ∑ n ∈ Finset.range (x + 1), corrK K n z) := by
      intro x
      have hsC : ∑ n ∈ Finset.range (x + 1), corrK K n z = ∑ p ∈ Nat.primesBelow (x + 1), corrK K p z := by
        rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n.Prime
        · rw [if_pos hn]
        · rw [if_neg hn, corrK, if_neg hn]
      have hsS : seriesA (chargeK K) x z = ∑ p ∈ Nat.primesBelow (x + 1), chargeK K p * (p : ℂ) ^ (-z) := by
        rw [Nat.primesBelow_eq_filter_range]; rfl
      rw [hsC, hsS, ← Finset.sum_add_distrib, Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp => local_factor K (Nat.prime_of_mem_primesBelow hp) hz'
    simp_rw [hG]
    exact (Complex.continuous_exp.tendsto _).comp ((hF.tendsto_at hz).add (hCK.tendsto_at hz))
  have hval : ∀ z : ℂ, 1 < z.re → H z = dedekindZeta K z / riemannZeta z := by
    intro z hz1
    have hzU : z ∈ U := by show 1 / 2 < z.re; linarith
    have h1 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), localK K p z) atTop (𝓝 (dedekindZeta K z)) :=
      (tendsto_primesBelow (f := fun n => localK K n z) (localK_hasProd K hz1)).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun x : ℕ => ∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-z))) atTop
        (𝓝 (riemannZeta z)⁻¹) := by
      have h := ((tendsto_primesBelow (f := fun n : ℕ => (1 - (n : ℂ) ^ (-z))⁻¹)
        (riemannZeta_eulerProduct_hasProd hz1)).comp (tendsto_add_atTop_nat 1)).inv₀
          (riemannZeta_ne_zero_of_one_lt_re hz1)
      refine h.congr fun x => ?_
      simp only [Function.comp_apply, Finset.prod_inv_distrib, inv_inv]
    have h3 := (h1.mul h2).congr fun x => (Finset.prod_mul_distrib (s := Nat.primesBelow (x + 1))
      (f := fun p => localK K p z) (g := fun p => 1 - (p : ℂ) ^ (-z))).symm
    rw [div_eq_mul_inv]
    exact tendsto_nhds_unique (hprod z hzU) h3
  have h1U : (1 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num
  have hres : H 1 = dedekindZeta_residue K := by
    have hR := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
    try push_cast at hR
    have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa using this
    have hZ : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) := by
      refine riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.mpr ⟨hof, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; have := congrArg Complex.re h; simp at this; exact (ne_of_gt hs) this
    have hHt : Tendsto (fun s : ℝ => H s) (𝓝[>] 1) (𝓝 (H 1)) :=
      ((hHd.continuousOn.continuousAt (hU.mem_nhds h1U)).tendsto).comp hof
    have hq := hR.div hZ one_ne_zero
    rw [div_one] at hq
    refine tendsto_nhds_unique hHt (hq.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    have hs1 : 1 < (s : ℂ).re := by simpa using hs'
    have hs0 : (s : ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    show ((s : ℂ) - 1) * dedekindZeta K s / (((s : ℂ) - 1) * riemannZeta s) = H s
    rw [hval s hs1, mul_div_mul_left _ _ hs0]
  exact ⟨H, hHd, fun z => Complex.exp_ne_zero _, fun u hu => hprod u hu, hval, hres⟩

/-- **Every number field is a gas of the primes.** At every `Re s > ½` the renormalised gas of `K`,
`∏_{p ≤ x} L_p(s) · e^{−E_x(s)}`, tends to `bare(s)/s · H(s)`, with `H` the field's charged quotient. -/
theorem field_gas : ∃ H : ℂ → ℂ, (∀ z : ℂ, H z ≠ 0) ∧
    (∀ u : ℂ, 1 < u.re → H u = dedekindZeta K u / riemannZeta u) ∧ H 1 = dedekindZeta_residue K ∧
    ∀ u : ℂ, 1 / 2 < u.re → Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) *
      Complex.exp (-RH.DeepRH.EN (x + 1) u)) atTop (𝓝 (bare u / u * H u)) := by
  obtain ⟨H, -, hH0, hT, hval, h1⟩ := field_charge K
  refine ⟨H, hH0, hval, h1, fun u hu => ?_⟩
  have hn := (neutral_gas hu).comp (tendsto_add_atTop_nat 1)
  refine (hn.mul (hT u hu)).congr fun x => ?_
  simp only [Function.comp_apply]
  have hne : ∀ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u)) ≠ 0 := fun p hp =>
    Complex.slitPlane_ne_zero (one_sub_mem_slitPlane ((norm_natCpow_le (Nat.prime_of_mem_primesBelow hp).one_lt.le
      hu.le).trans (RH.DRHDoors.rpow_neg_le_three_quarters (Nat.prime_of_mem_primesBelow hp).two_le le_rfl)))
  have h1 : (∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u))⁻¹) *
      ∏ p ∈ Nat.primesBelow (x + 1), (1 - (p : ℂ) ^ (-u)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => inv_mul_cancel₀ (hne p hp)
  rw [Finset.prod_mul_distrib]
  linear_combination (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) * Complex.exp (-RH.DeepRH.EN (x + 1) u) * h1

/-- The limit is not zero right of the line. -/
theorem field_gas_ne_zero : ∃ H : ℂ → ℂ, ∀ u : ℂ, 1 / 2 < u.re → bare u / u * H u ≠ 0 ∧
    Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) *
      Complex.exp (-RH.DeepRH.EN (x + 1) u)) atTop (𝓝 (bare u / u * H u)) := by
  obtain ⟨H, hH0, -, -, h⟩ := field_gas K
  refine ⟨H, fun u hu => ⟨?_, h u hu⟩⟩
  have hu0 : u ≠ 0 := fun k => by rw [k, Complex.zero_re] at hu; linarith
  exact mul_ne_zero (div_ne_zero (bare_ne_zero hu) hu0) (hH0 u)

/-- **Right of the pole the gas of `K` tends to `(s − 1) ζ_K(s)/s`**, as the neutral gas tends to `(s − 1) ζ(s)/s`. -/
theorem field_gas_right {u : ℂ} (hu : 1 < u.re) : Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p u) *
    Complex.exp (-RH.DeepRH.EN (x + 1) u)) atTop (𝓝 ((u - 1) * dedekindZeta K u / u)) := by
  obtain ⟨H, -, hval, -, h⟩ := field_gas K
  have hu1 : u ≠ 1 := fun k => by rw [k, Complex.one_re] at hu; exact lt_irrefl _ hu
  have hu0 : u ≠ 0 := fun k => by rw [k, Complex.zero_re] at hu; linarith
  have hz : riemannZeta u ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hu
  have e : bare u / u * H u = (u - 1) * dedekindZeta K u / u := by
    rw [hval u hu, bare_of_ne hu1]
    field_simp
  rw [← e]
  exact h u (by linarith)

/-- **At the photon's pole the gas of `K` tends to the class number formula**: `2^{r₁}(2π)^{r₂} R h/(w √|D|)`. -/
theorem field_gas_at_one : Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK K p 1) *
    Complex.exp (-RH.DeepRH.EN (x + 1) 1)) atTop (𝓝 (dedekindZeta_residue K)) := by
  obtain ⟨H, -, -, h1, h⟩ := field_gas K
  have := h 1 (by norm_num)
  rwa [bare_one, div_one, one_mul, h1] at this

/-- **The golden field's gas at `s = 1` tends to `2 log φ/√5`.** -/
theorem golden_field_gas : Tendsto (fun x : ℕ => (∏ p ∈ Nat.primesBelow (x + 1), localK RH.GoldenResidue.K p 1) *
    Complex.exp (-RH.DeepRH.EN (x + 1) 1)) atTop
      (𝓝 ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ)) := by
  have h := field_gas_at_one RH.GoldenResidue.K
  rwa [RH.GoldenResidue.residue] at h

end RH.GasCharge
