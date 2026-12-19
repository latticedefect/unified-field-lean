import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport
import Vendor.FLT.Theorems.Thm_ModularCurve_transcendental_jqModC
import Vendor.FLT.Theorems.Thm_ModularCurve_qExpand_jqModC_eq_pow_unconditional
import Vendor.FLT.Theorems.Thm_ModularCurve_dedekindPsi_prime
import Vendor.FLT.Theorems.Thm_ModularCurve_ModularPolynomialData_evalSymm_of_prime

/-!
# Kronecker's congruence: mod `ℓ` the Hecke correspondence is the zero set of Frobenius and Verschiebung

For every prime `ℓ` and every modular polynomial `Φ_ℓ` of FLT's `ModularPolynomialData ℓ` (monic of degree `ℓ + 1`
in `X`, with `Φ_ℓ(j(q^ℓ), j(q)) = 0`), reduction mod `ℓ` gives `Φ_ℓ(X, Y) ≡ (X − Y^ℓ)(X^ℓ − Y)`
(`kroneckerCongruence`). The plane curve `Φ_ℓ = 0` is the Hecke correspondence `T_ℓ` on the `j`-line. Its reduction
mod `ℓ` is the union of two Zariski closed sets: the graph of Frobenius, `X = Y^ℓ`, and its transpose,
`Y = X^ℓ` (the Verschiebung). They meet where `j = j^{ℓ²}`.

The proof uses three facts from FLT:
- `j(q^ℓ) ≡ j(q)^ℓ mod ℓ` (`qExpand_jqModC_eq_pow_unconditional`), which puts the Frobenius graph inside `Φ_ℓ = 0`;
- the symmetry `Φ_ℓ(X, Y) = Φ_ℓ(Y, X)` (`ModularPolynomialData.evalSymm_of_prime`), which puts the transpose inside;
- `j` is transcendental over `𝔽_ℓ` (`transcendental_jqModC`), which turns these identities of `q`-series into
  identities of polynomials.

The last step is a degree count in base `ℓ`: `K[T]` is free over `K[T^ℓ]` on `1, T, …, T^{ℓ−1}` (`eq_zero_of_expand`).
-/

namespace RH.KroneckerVanishing

open Polynomial ModularCurve

/-! ## 1. The reduction of `j` mod `ℓ` -/

/-- FLT's integral `j` reduced mod `ℓ` is FLT's `j` over `𝔽_ℓ`: `jqMod ℓ = jqModC (ZMod ℓ)`. On the proof path it
lets the Frobenius identity and the transcendence of `jqModC` act on the reduction of the modular equation. -/
theorem jqMod_eq_jqModC (ℓ : ℕ) : jqMod ℓ = jqModC (ZMod ℓ) := by
  rw [jqMod, jqInt, map_mul, laurentMap_single, laurentMap_ofPowerSeries, jqModC, map_one]

/-- Frobenius on `j` mod `ℓ`: `j(q^ℓ) ≡ j(q)^ℓ`. This places the graph of Frobenius inside `Φ_ℓ = 0` mod `ℓ`. -/
theorem jqNMod_self (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] : jqNMod ℓ ℓ = jqMod ℓ ^ ℓ := by
  rw [jqNMod, jqMod_eq_jqModC]
  exact qExpand_jqModC_eq_pow_unconditional (ZMod ℓ)

/-- Evaluation of polynomials over `𝔽_ℓ` at `j` is injective, since `j` is transcendental. -/
theorem aeval_jqMod_injective (ℓ : ℕ) :
    Function.Injective (aeval (R := ZMod ℓ) (jqMod ℓ)) := by
  rw [jqMod_eq_jqModC]
  exact (transcendental_iff_injective).1 (transcendental_jqModC (ZMod ℓ))

/-! ## 2. The two relations mod `ℓ` -/

/-- An identity of integral `q`-series is the image of an identity over `ℚ`: the reduction of an evaluation of `Φ`
mod `ℓ` vanishes once the evaluation over `ℚ` does. -/
theorem eval₂_mod_eq_zero {Φ : Polynomial (Polynomial ℤ)} (ℓ : ℕ) (σ : Polynomial ℤ →+* LaurentSeries ℤ)
    (x : LaurentSeries ℤ)
    (h : Φ.eval₂ ((laurentMap (Int.castRingHom ℚ)).comp σ) (laurentMap (Int.castRingHom ℚ) x) = 0) :
    Φ.eval₂ ((laurentMap (Int.castRingHom (ZMod ℓ))).comp σ) (laurentMap (Int.castRingHom (ZMod ℓ)) x) = 0 := by
  have hZ : Φ.eval₂ σ x = 0 := by
    apply laurentMap_injective (f := Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.hom_eval₂, h, map_zero]
  rw [← Polynomial.hom_eval₂, hZ, map_zero]

/-- The reduction of a bivariate integral polynomial, evaluated through `𝔽_ℓ`, is its evaluation through the
reduction map. -/
theorem eval₂_reduceModBivar (ℓ : ℕ) (Φ : Polynomial (Polynomial ℤ))
    (τ : Polynomial (ZMod ℓ) →+* LaurentSeries (ZMod ℓ)) (x : LaurentSeries (ZMod ℓ)) :
    (reduceModBivar ℓ Φ).eval₂ τ x = Φ.eval₂ (τ.comp (mapRingHom (Int.castRingHom (ZMod ℓ)))) x := by
  rw [reduceModBivar, coe_mapRingHom, eval₂_map]

/-- Two ring maps out of `ℤ[Y]` agree when they agree on `Y`. -/
theorem ringHom_ext_int {S : Type*} [Ring S] {f g : Polynomial ℤ →+* S} (h : f X = g X) : f = g :=
  Polynomial.ringHom_ext' (Subsingleton.elim _ _) h

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]

/-- **The Frobenius graph lies on `Φ_ℓ = 0` mod `ℓ`**: `Φ̄_ℓ(j^ℓ, j) = 0` in `𝔽_ℓ((q))`. -/
theorem frobenius_root (data : ModularPolynomialData ℓ) :
    (reduceModBivar ℓ data.Φ).eval₂ (aeval (R := ZMod ℓ) (jqMod ℓ)).toRingHom (jqMod ℓ ^ ℓ) = 0 := by
  have h := eval₂_mod_eq_zero (Φ := data.Φ) ℓ evalAtJInt (jqIntN ℓ) (by
    rw [laurentMap_comp_evalAtJInt, laurentMap_jqIntN]; exact data.eval_eq_zero)
  rw [laurentMap_jqIntN_mod, jqNMod_self] at h
  rw [eval₂_reduceModBivar]
  convert h using 2
  exact ringHom_ext_int (by simp [jqMod])

/-- **The transposed graph lies on `Φ_ℓ = 0` mod `ℓ`**: `Φ̄_ℓ(j, j^ℓ) = 0` in `𝔽_ℓ((q))`, from the symmetry of
`Φ_ℓ`. -/
theorem verschiebung_root (data : ModularPolynomialData ℓ) :
    (reduceModBivar ℓ data.Φ).eval₂ (aeval (R := ZMod ℓ) (jqMod ℓ ^ ℓ)).toRingHom (jqMod ℓ) = 0 := by
  have hs := ModularPolynomialData.evalSymm_of_prime ℓ data jq (jqN ℓ)
  have h0 : data.Φ.eval₂ (aeval (R := ℤ) jq).toRingHom (jqN ℓ) = 0 := by
    rw [← evalAtJ_def]; exact data.eval_eq_zero
  let σ : Polynomial ℤ →+* LaurentSeries ℤ := (aeval (R := ℤ) (jqIntN ℓ)).toRingHom
  have h := eval₂_mod_eq_zero (Φ := data.Φ) ℓ σ jqInt (by
    rw [laurentMap_jqInt, ← h0, hs]
    congr 1
    exact ringHom_ext_int (by simp [σ, laurentMap_jqIntN]))
  rw [eval₂_reduceModBivar]
  have hx : laurentMap (Int.castRingHom (ZMod ℓ)) jqInt = jqMod ℓ := rfl
  rw [hx] at h
  convert h using 2
  refine ringHom_ext_int ?_
  simp [σ, laurentMap_jqIntN_mod, jqNMod_self]

/-! ## 3. From `q`-series to polynomials -/

/-- `Φ̄_ℓ(Y^ℓ, Y) = 0` in `𝔽_ℓ[Y]`: the outer variable evaluated at `Y^ℓ`. -/
theorem isRoot_pow (data : ModularPolynomialData ℓ) :
    (reduceModBivar ℓ data.Φ).IsRoot (X ^ ℓ) := by
  apply aeval_jqMod_injective ℓ
  rw [map_zero, eval, ← AlgHom.coe_toRingHom, hom_eval₂]
  convert frobenius_root data using 2
  · exact RingHom.ext fun _ => by simp
  · simp

/-- `Φ̄_ℓ(T, T^ℓ) = 0` in `𝔽_ℓ[T]`: the inner variable sent to `T^ℓ` by `expand`, the outer one to `T`. -/
theorem eval₂_expand_eq_zero (data : ModularPolynomialData ℓ) :
    (reduceModBivar ℓ data.Φ).eval₂ (expand (ZMod ℓ) ℓ).toRingHom X = 0 := by
  apply aeval_jqMod_injective ℓ
  rw [map_zero, ← AlgHom.coe_toRingHom, hom_eval₂]
  convert verschiebung_root data using 2
  · refine Polynomial.ringHom_ext (fun a => by simp) (by simp)
  · simp

/-! ## 4. The base-`ℓ` count -/

/-- `K[T]` is free over `K[T^ℓ]` on `1, …, T^{ℓ−1}`: a polynomial `H` over `K[Y]` of degree `< ℓ` in `X` with
`H(T, Y = T^ℓ) = 0` is zero. On the proof path it pins the second factor of `Φ̄_ℓ` as `X^ℓ − Y`. -/
theorem eq_zero_of_expand {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) {H : Polynomial (Polynomial K)}
    (hdeg : H.natDegree < n) (h : H.eval₂ (expand K n).toRingHom X = 0) : H = 0 := by
  rw [eval₂_eq_sum_range' _ hdeg] at h
  ext i k
  simp only [coeff_zero]
  by_cases hi : i < n
  · have hc := congrArg (fun p => p.coeff (n * k + i)) h
    simp only [finsetSum_coeff, coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_mul_X_pow', if_pos (by omega),
        coeff_expand hn, if_pos (by simp), Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hn] at hc
      exact hc
    · intro j hj hji
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_mul_X_pow']
      split_ifs with hle
      · rw [coeff_expand hn, if_neg]
        rintro ⟨c, hc⟩
        have hjn : j < n := Finset.mem_range.1 hj
        have e1 : (j + n * c) % n = j % n := Nat.add_mul_mod_self_left j n c
        have e2 : (i + n * k) % n = i % n := Nat.add_mul_mod_self_left i n k
        rw [Nat.mod_eq_of_lt hjn] at e1
        rw [Nat.mod_eq_of_lt hi] at e2
        have : j + n * c = i + n * k := by
          generalize n * c = A at hc ⊢
          generalize n * k = B at hc hle ⊢
          omega
        exact hji (by rw [← e1, this, e2])
      · rfl
    · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'
  · rw [coeff_eq_zero_of_natDegree_lt (p := H) (by omega), coeff_zero]

/-! ## 5. Kronecker's congruence -/

/-- **Kronecker's congruence, for every prime `ℓ`**: `Φ_ℓ(X, Y) ≡ (Y^ℓ − X)(Y − X^ℓ) mod ℓ`, FLT's
`KroneckerCongruence ℓ data`. Mod `ℓ` the Hecke correspondence `T_ℓ` is the union of the graph of Frobenius and its
transpose. On the proof path it discharges the hypothesis `hKr` of the record's Eichler–Shimura doors on points
(`RH.MixedEichlerShimura`, `RH.OggShtuka`, the Brandt and Weil doors), which pass it to `T_ℓ = Fr + Ver` on `J₀(N)`. -/
theorem kroneckerCongruence (data : ModularPolynomialData ℓ) : KroneckerCongruence ℓ data := by
  have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  set F := reduceModBivar ℓ data.Φ with hF
  have hmon : F.Monic := data.monic.map _
  have hdeg : F.natDegree = ℓ + 1 := by
    rw [hF, reduceModBivar, coe_mapRingHom, data.monic.natDegree_map, data.natDegree_eq,
      dedekindPsi_prime Fact.out]
  -- the Frobenius factor
  set a : Polynomial (ZMod ℓ) := X ^ ℓ
  have hmonA : (X - C a).Monic := monic_X_sub_C a
  set G := F /ₘ (X - C a) with hG
  have hFG : (X - C a) * G = F := mul_divByMonic_eq_iff_isRoot.2 (isRoot_pow data)
  have hGmon : G.Monic := by
    have := congrArg leadingCoeff hFG
    rw [leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff, one_mul, hmon.leadingCoeff] at this
    exact this
  have hGdeg : G.natDegree = ℓ := by
    have := congrArg natDegree hFG
    rw [natDegree_mul (monic_X_sub_C a).ne_zero hGmon.ne_zero, natDegree_X_sub_C, hdeg] at this
    omega
  -- the Verschiebung factor
  set V : Polynomial (Polynomial (ZMod ℓ)) := X ^ ℓ - C X
  have hVmon : V.Monic := monic_X_pow_sub_C _ (by omega)
  have hVdeg : V.natDegree = ℓ := natDegree_X_pow_sub_C
  have hGe : G.eval₂ (expand (ZMod ℓ) ℓ).toRingHom X = 0 := by
    have h := eval₂_expand_eq_zero data
    rw [← hF, ← hFG, eval₂_mul] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp only [eval₂_sub, eval₂_X, eval₂_C, a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, eval₂_pow, expand_X]
    intro h0
    have := congrArg (fun p => p.coeff 1) h0
    simp only [coeff_sub, coeff_X_one, ← pow_mul, coeff_X_pow, coeff_zero] at this
    rw [if_neg (by intro h; nlinarith)] at this
    simp at this
  have hH : G - V = 0 := by
    apply eq_zero_of_expand (n := ℓ) (by omega)
    · by_cases h0 : G - V = 0
      · rw [h0, natDegree_zero]; omega
      · have hlt := degree_sub_lt_left (p := G) (q := V)
          (by rw [degree_eq_natDegree hGmon.ne_zero, degree_eq_natDegree hVmon.ne_zero, hGdeg, hVdeg])
          hGmon.ne_zero (by rw [hGmon.leadingCoeff, hVmon.leadingCoeff])
        rw [degree_eq_natDegree hGmon.ne_zero, hGdeg] at hlt
        exact (natDegree_lt_iff_degree_lt h0).2 hlt
    · rw [eval₂_sub, hGe]
      simp [V, AlgHom.toRingHom_eq_coe]
  have hGV : G = V := sub_eq_zero.1 hH
  rw [KroneckerCongruence, ← hF, ← hFG, hGV]
  simp only [a, V, map_pow]
  ring

end RH.KroneckerVanishing
