import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.FLT.Theorems.Thm_QuadraticForm_exists_rat_ternary_pureNrd_eq_of_forall_adicCompletion_of_real
import Vendor.FLT.Theorems.Thm_QuadraticForm_exists_ternary_pureNrd_eq_adicCompletion_of_not_isSquare_neg_of_not_split
import Vendor.FLT.Theorems.Thm_QuadraticForm_forall_exists_ternary_pureNrd_eq_of_exists_ne_zero_eq_zero
import Vendor.FLT.Theorems.Thm_QuadraticForm_forall_quaternary_normForm_eq_zero_iff_forall_ternary_eq_zero
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_forall_tensorProduct_adicCompletion_isUnit_iff_forall_normForm_eq_zero
import Vendor.FLT.Theorems.Thm_Rat_exists_ternary_eq_neg_prime_of_forall_padic_isotropic

/-!
# Part D0: a quadratic field in which `p` does not split embeds in `B_{p,∞}`

For `e > 0`, `−e ≡ 0, 1 (mod 4)`, `p² ∤ e` and `(−e/p) ≠ 1`, the definite algebra ramified exactly at `p` contains a root of
`X² − tX + n`, `t ≡ e (mod 2)`, `n = (t² + e)/4` (discriminant `t² − 4n = −e`).

**Route: the FLT tree's Hasse–Minkowski for the pure norm form, joined by name; no class field theory.** A pure quaternion
`ω = x i + y j + z k` has `ω² = a x² + b y² − ab z²`, so `ω² = −e` is `−a x² − b y² + ab z² = e`: the ternary form
`⟨−a, −b, ab⟩` represents `e`. The FLT tree proves the local–global principle for exactly this
(`QuadraticForm.exists_rat_ternary_pureNrd_eq_of_forall_adicCompletion_of_real`), and the local facts at each place:
* at `∞`: `a, b < 0`, so `−a x²` alone takes every positive value;
* at `ℓ ≠ p`: `B_ℓ` is split (`IsDefiniteRamifiedExactlyAt`, `forall_tensorProduct_adicCompletion_isUnit_iff_forall_normForm_eq_zero`,
  `forall_quaternary_normForm_eq_zero_iff_forall_ternary_eq_zero`), the pure form is isotropic, so it represents everything
  (`forall_exists_ternary_pureNrd_eq_of_exists_ne_zero_eq_zero`);
* at `p`: `B_p` is division and `−e` is not a square in `ℚ_p` (`not_isSquare_neg_padic`: the `p`-adic square class, from
  `(−e/p) ≠ 1` and `p² ∤ e`), so `e` is represented (`exists_ternary_pureNrd_eq_adicCompletion_of_not_isSquare_neg_of_not_split`).
This is the route of the tree's `Rat.exists_ternary_eq_neg_prime_of_forall_padic_isotropic` (the `√−p` of Ogg's theorem),
with `p` replaced by any `e` whose field does not split at `p`. Then `α = (t + ω)/2`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace

variable {a b : ℚ}

/-- `−e` is not a square in `ℚ_p` when `p² ∤ e` and `(−e/p) ≠ 1` (stated at `ℓ = p` for transport along `ℓ = p`). -/
theorem not_isSquare_neg_padic (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) [Fact p.Prime] (hℓ : ℓ = p) (e : ℕ)
    (hpe : ¬ p ^ 2 ∣ e) (hsplit : legendreSym p (-(e : ℤ)) ≠ 1) : ¬ IsSquare (-(e : ℚ_[ℓ])) := by
  subst hℓ
  rintro ⟨s, hs⟩
  have hp0 : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have he1 : ‖(-(e : ℚ_[ℓ]))‖ ≤ 1 := by
    rw [norm_neg]
    have := Padic.norm_int_le_one (p := ℓ) (e : ℤ)
    simpa using this
  have hs1 : ‖s‖ ≤ 1 := by
    by_contra h
    push Not at h
    have h2 : 1 < ‖s * s‖ := by rw [norm_mul]; nlinarith
    rw [← hs] at h2
    linarith
  set t : ℤ_[ℓ] := ⟨s, hs1⟩ with htdef
  have ht : t * t = (((-(e : ℤ)) : ℤ) : ℤ_[ℓ]) := by
    apply Subtype.ext
    change s * s = (((-(e : ℤ)) : ℤ) : ℤ_[ℓ])
    rw [PadicInt.coe_intCast, ← hs]
    push_cast
    ring
  have hz := congrArg PadicInt.toZMod ht
  rw [map_mul, map_intCast] at hz
  by_cases h0 : (((-(e : ℤ)) : ℤ) : ZMod ℓ) = 0
  · rw [h0] at hz
    have htz : PadicInt.toZMod t = 0 := mul_self_eq_zero.mp hz
    have hmem : t ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [← PadicInt.ker_toZMod]; exact htz
    have hlt : ‖t‖ < 1 := PadicInt.mem_nonunits.mp hmem
    have hle : ‖t‖ ≤ (ℓ : ℝ) ^ (-1 : ℤ) := by
      have := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one t 0).mp (by simpa using hlt)
      simpa using this
    have hdvd : ((ℓ : ℤ) ^ 2 : ℤ) ∣ -(e : ℤ) := by
      apply PadicInt.norm_int_le_pow_iff_dvd.mp
      rw [← ht, norm_mul, show (-((2 : ℕ) : ℤ)) = -1 + -1 by norm_num, zpow_add₀ hp0.ne']
      exact mul_le_mul hle hle (norm_nonneg _) (by positivity)
    apply hpe
    rw [Int.dvd_neg] at hdvd
    exact_mod_cast hdvd
  · exact hsplit ((legendreSym.eq_one_iff (p := ℓ) h0).mpr ⟨PadicInt.toZMod t, hz.symm⟩)

/-- The local condition at every finite place: the pure norm form `⟨−a, −b, ab⟩` of `B_{p,∞}` represents `e` over `ℚ_ℓ`. -/
theorem exists_local_pureNrd_eq (p : ℕ) [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p) (e : ℕ)
    (hpe : ¬ p ^ 2 ∣ e) (hsplit : legendreSym p (-(e : ℤ)) ≠ 1) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ x y z : v.adicCompletion ℚ,
      -(algebraMap ℚ (v.adicCompletion ℚ) a) * x ^ 2 - (algebraMap ℚ (v.adicCompletion ℚ) b) * y ^ 2
        + (algebraMap ℚ (v.adicCompletion ℚ) a) * (algebraMap ℚ (v.adicCompletion ℚ) b) * z ^ 2
        = algebraMap ℚ (v.adicCompletion ℚ) (e : ℚ) := by
  have ha : a ≠ 0 := hdef.1.ne
  have hb : b ≠ 0 := hdef.2.1.ne
  have hinj : Function.Injective (algebraMap ℚ (v.adicCompletion ℚ)) := (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have : CharZero (v.adicCompletion ℚ) := charZero_of_injective_algebraMap hinj
  have haK : algebraMap ℚ (v.adicCompletion ℚ) a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha
  have hbK : algebraMap ℚ (v.adicCompletion ℚ) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  by_cases hiso : ∃ x y z : v.adicCompletion ℚ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧
      -(algebraMap ℚ (v.adicCompletion ℚ) a) * x ^ 2 - (algebraMap ℚ (v.adicCompletion ℚ) b) * y ^ 2
        + (algebraMap ℚ (v.adicCompletion ℚ) a) * (algebraMap ℚ (v.adicCompletion ℚ) b) * z ^ 2 = 0
  · exact QuadraticForm.forall_exists_ternary_pureNrd_eq_of_exists_ne_zero_eq_zero _ _ _ haK hbK hiso _
  by_cases hv : ((p : 𝓞 ℚ) ∈ v.asIdeal)
  · refine QuadraticForm.exists_ternary_pureNrd_eq_adicCompletion_of_not_isSquare_neg_of_not_split a b ha hb v ?_ _ ?_
    · rintro ⟨φ⟩
      exact hiso (P2MW.S_Rat_exists_ternary_eq_neg_prime_of_forall_padic_isotropic.Rat.SqrtNegPrimeInQuaternion.exists_pure_isotropic_of_algEquiv_matrix
        _ _ φ)
    · have hℓ : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p := by
        have hd : Rat.HeightOneSpectrum.natGenerator v ∣ p := by
          rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
          have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hv
          simpa using this
        exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) Fact.out).1 hd
      have : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
      rintro ⟨s, hs⟩
      let E := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv
      apply not_isSquare_neg_padic _ p hℓ e hpe hsplit
      refine ⟨E s, ?_⟩
      rw [← map_mul, ← hs, map_neg, E.commutes]
      simp
  · exfalso
    have hnd : ¬ ∀ x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ, x ≠ 0 → IsUnit x := fun h => hv ((hdef.2.2 v).1 h)
    have hq := QuaternionAlgebra.forall_tensorProduct_adicCompletion_isUnit_iff_forall_normForm_eq_zero a b v
    have ht := QuadraticForm.forall_quaternary_normForm_eq_zero_iff_forall_ternary_eq_zero (v.adicCompletion ℚ)
      (a : v.adicCompletion ℚ) (b : v.adicCompletion ℚ) (by exact_mod_cast ha) (by exact_mod_cast hb)
    apply hnd
    apply hq.2
    apply ht.2
    intro z x y h0
    by_contra hne
    apply hiso
    have := P2MW.S_Rat_exists_ternary_eq_neg_prime_of_forall_padic_isotropic.Rat.SqrtNegPrimeInQuaternion.exists_pure_isotropic_of_legendre
      (K := v.adicCompletion ℚ) (u := (a : v.adicCompletion ℚ)) (v := (b : v.adicCompletion ℚ))
      (by exact_mod_cast ha) (by exact_mod_cast hb) ⟨z, x, y, hne, h0⟩
    simpa only [eq_ratCast] using this

/-- `α = (T + ω)/2` with `ω² = −e` is a root of `X² − TX + N` when `4N = T² + e`. -/
theorem isQuadraticDatum_half (e : ℕ) (x y z : ℚ) (hxyz : -a * x ^ 2 - b * y ^ 2 + a * b * z ^ 2 = e)
    (T N : ℤ) (hTN : 4 * (N : ℚ) = (T : ℚ) ^ 2 + e) :
    IsQuadraticDatum T N (⟨(T : ℚ) / 2, x / 2, y / 2, z / 2⟩ : ℍ[ℚ, a, b]) := by
  unfold IsQuadraticDatum
  ext <;> simp <;> first | ring1 | linear_combination (1 / 4 : ℚ) * hTN - (1 / 4 : ℚ) * hxyz

/-- **Part D0. Existence of a global embedding.** -/
theorem exists_quadraticDatum (p : ℕ) [Fact p.Prime] (_hp : 5 ≤ p) (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (e : ℕ) (he : 0 < e) (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : legendreSym p (-(e : ℤ)) ≠ 1) :
    ∃ α : ℍ[ℚ, a, b], IsQuadraticDatum ((e % 2 : ℕ) : ℤ) ((((e % 2 : ℕ) : ℤ) + e) / 4) α := by
  have ha : a ≠ 0 := hdef.1.ne
  have hb : b ≠ 0 := hdef.2.1.ne
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨x, y, z, hxyz⟩ := QuadraticForm.exists_rat_ternary_pureNrd_eq_of_forall_adicCompletion_of_real a b ha hb
    (e : ℚ) he0 (exists_local_pureNrd_eq p hdef e hpe hsplit) (by
      have hna : (0 : ℝ) < -(a : ℝ) := by exact_mod_cast neg_pos.mpr hdef.1
      have hep : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
      refine ⟨Real.sqrt ((e : ℝ) / (-(a : ℝ))), 0, 0, ?_⟩
      simp only [eq_ratCast]
      rw [Real.sq_sqrt (div_pos hep hna).le]
      push_cast
      field_simp
      ring)
  refine ⟨_, isQuadraticDatum_half e x y z hxyz _ _ ?_⟩
  have h4 : (4 : ℤ) * ((((e % 2 : ℕ) : ℤ) + e) / 4) = (((e % 2 : ℕ) : ℤ)) ^ 2 + e := by
    rcases he4 with h | h
    · have h2 : e % 2 = 0 := by omega
      rw [h2]; push_cast; omega
    · have h2 : e % 2 = 1 := by omega
      rw [h2]; push_cast; omega
  exact_mod_cast h4

end RH.EichlerTrace
