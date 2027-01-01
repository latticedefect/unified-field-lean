import Vendor.P2M.Theorems.Thm_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_RationalFunctionField_finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow

/-!
# Chebotarev over `𝔽_{q²}(t)`, Bombieri's twisted form, with an explicit error

Step 2 of `dag/plans/2027-01-01_prime_tuples_every_degree.md`. Let `K` be algebraically closed of characteristic dividing `q²`,
`M / K(t)` a finite Galois extension with group `G` which is a curve of genus `g` over `K`, `φ : t ↦ t^{q²}` the geometric
Frobenius of the line and `ψ` a Frobenius endomorphism of `M` over it (`IsFrobeniusEndo (q²) ψ`, `ψ ∘ ι = ι ∘ φ`). For each
`τ ∈ G` the twisted count
`N_τ = #{W place of M : ψ^* W = τ W}`
is `q² + 1` up to `|G| (2g + 1) q`, as soon as `(g + 1)² < q` (`chebotarev_twisted`).

It is assembled from three accepted P2M theorems (the vendored Prove2Me `AlgebraicCurve` library):
* the line has `q² + 1` points over `𝔽_{q²}`
  (`AlgebraicCurve.RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow`);
* the orbit count `|G| · #Fix φ = Σ_τ N_τ`
  (`AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard`);
* the Weil (Bombieri–Stepanov) upper bound `#Fix ψ' < q² + 1 + (2g+1) q` for every Frobenius endomorphism `ψ'` of `M`
  (`AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq`).

The twist is removed by composing: `(ψ ∘ τ)^* W = τ⁻¹ (ψ^* W)`, so `ψ^* W = τ W` says `W` is a fixed point of `(ψ ∘ τ)^*`
(`fixedPoints_restrictAlong_comp_algEquiv`), and `ψ ∘ τ` is again a Frobenius endomorphism (`isFrobeniusEndo_comp_algEquiv`).
The upper bound then holds for every `N_τ`; the lower bound is the orbit count minus the upper bound for the other
`|G| − 1` classes (`lower_of_identity_of_upper`).

The five helpers below are, word for word, `algEquiv_isIntegral`, `comp_algEquiv_isIntegral`,
`fixedPoints_restrictAlong_comp_algEquiv`, `IsFrobeniusEndo.comp_algEquiv` and `lower_of_identity_of_upper` of
`P2MW.S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.AlgebraicCurve.BombieriLower`
(`Vendor/P2M/Sol/S_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places.lean`, lines 73–177, the finite-field Weil lower
bound, where the same argument runs for one Galois closure), restated here with their proofs so that the file needs only the
three theorems above.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RH.PrimeTuples

section Twist

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- A `K`-automorphism is integral (Sol `BombieriLower.algEquiv_isIntegral`). -/
theorem algEquiv_isIntegral (τ : M ≃ₐ[K] M) : (τ : M →ₐ[K] M).toRingHom.IsIntegral :=
  RingHom.isIntegral_of_surjective _ τ.surjective

/-- `ψ ∘ τ` is integral when `ψ` is (Sol `BombieriLower.comp_algEquiv_isIntegral`). -/
theorem comp_algEquiv_isIntegral (ψ : M →ₐ[K] M) (hψ : ψ.toRingHom.IsIntegral)
    (τ : M ≃ₐ[K] M) : (ψ.comp (τ : M →ₐ[K] M)).toRingHom.IsIntegral :=
  RingHom.IsIntegral.trans _ _ (algEquiv_isIntegral τ) hψ

/-- The twisted fixed set of `ψ` by `τ` is the fixed set of `ψ ∘ τ`: `(ψ ∘ τ)^* W = τ⁻¹ (ψ^* W)`
(Sol `BombieriLower.fixedPoints_restrictAlong_comp_algEquiv`). -/
theorem fixedPoints_restrictAlong_comp_algEquiv (ψ : M →ₐ[K] M) (hψ : ψ.toRingHom.IsIntegral)
    (τ : M ≃ₐ[K] M) (h : (ψ.comp (τ : M →ₐ[K] M)).toRingHom.IsIntegral) :
    Function.fixedPoints (AlgebraicCurve.Place.restrictAlong (ψ.comp (τ : M →ₐ[K] M)) h) =
      {W : AlgebraicCurve.Place K M |
        W.restrictAlong ψ hψ = AlgebraicCurve.SemilinearAut.ofAlgAut τ • W} := by
  ext W
  rw [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq]
  have key : W.restrictAlong (ψ.comp (τ : M →ₐ[K] M)) h =
      (AlgebraicCurve.SemilinearAut.ofAlgAut τ)⁻¹ • W.restrictAlong ψ hψ := by
    apply AlgebraicCurve.Place.ext
    ext y
    rw [AlgebraicCurve.SemilinearAut.smul_toValuationSubring,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
      AlgebraicCurve.SemilinearAut.ofAlgAut_smul]
    exact Iff.rfl
  rw [key, inv_smul_eq_iff]

/-- `ψ ∘ τ` is a Frobenius endomorphism when `ψ` is (Sol `BombieriLower.IsFrobeniusEndo.comp_algEquiv`). -/
theorem isFrobeniusEndo_comp_algEquiv {Q : ℕ} {ψ : M →ₐ[K] M}
    (h : AlgebraicCurve.IsFrobeniusEndo Q ψ) (τ : M ≃ₐ[K] M) :
    AlgebraicCurve.IsFrobeniusEndo Q (ψ.comp (τ : M →ₐ[K] M)) where
  pow_mem_range y := by
    obtain ⟨z, hz⟩ := h.pow_mem_range y
    exact ⟨τ.symm z, by simpa using hz⟩
  mem_range_pow y := by
    obtain ⟨z, hz⟩ := h.mem_range_pow (τ y)
    exact ⟨z, by simpa using hz⟩

end Twist

/-- The lower bound from the sum and the upper bounds: if `|ι| · A = Σ N` and every `N τ ≤ A + B`, then
`A − (|ι| − 1) B ≤ N τ₀` (Sol `BombieriLower.lower_of_identity_of_upper`). -/
theorem lower_of_identity_of_upper {ι : Type*} [Fintype ι] (N : ι → ℕ) (A B : ℝ)
    (hsum : (Fintype.card ι : ℝ) * A = ∑ τ, (N τ : ℝ)) (hub : ∀ τ, (N τ : ℝ) ≤ A + B)
    (τ₀ : ι) : A - (Fintype.card ι - 1 : ℝ) * B ≤ N τ₀ := by
  classical
  have hsplit : ∑ τ, (N τ : ℝ) = N τ₀ + ∑ τ ∈ Finset.univ.erase τ₀, (N τ : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀)]
  have hrest : ∑ τ ∈ Finset.univ.erase τ₀, (N τ : ℝ) ≤ (Fintype.card ι - 1 : ℝ) * (A + B) := by
    calc ∑ τ ∈ Finset.univ.erase τ₀, (N τ : ℝ) ≤ ∑ _τ ∈ Finset.univ.erase τ₀, (A + B) :=
          Finset.sum_le_sum fun τ _ => hub τ
      _ = (Fintype.card ι - 1 : ℝ) * (A + B) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ τ₀),
            Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨τ₀⟩), Nat.cast_one]
  nlinarith [hsplit, hrest, hsum]

/-- **Chebotarev over `𝔽_{q²}(t)`, Bombieri's twisted form.** For a Galois cover `M` of the line over the algebraically closed
`K`, with the geometric Frobenius `φ : t ↦ t^{q²}` lifted to the Frobenius endomorphism `ψ` of `M`, every twisted fixed-point
count `N_τ = #{W : ψ^* W = τ W}` is `q² + 1` up to `|G| (2g + 1) q`, once `(g + 1)² < q`. -/
theorem chebotarev_twisted (K M : Type*) [Field K] [IsAlgClosed K] [Field M]
    [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [IsGalois (RatFunc K) M] [AlgebraicCurve.IsCurveOver K M]
    (hfg : ∃ s : Finset M, IntermediateField.adjoin K (s : Set M) = ⊤)
    (q : ℕ) (hq1 : 1 < q) (hqK : ((q ^ 2 : ℕ) : K) = 0) (hgq : (AlgebraicCurve.genusFF K M + 1) ^ 2 < q)
    (φ : RatFunc K →ₐ[K] RatFunc K) (hφi : φ.toRingHom.IsIntegral) (hφ : φ RatFunc.X = RatFunc.X ^ (q ^ 2))
    (ψ : M →ₐ[K] M) (hψi : ψ.toRingHom.IsIntegral) (hψ : AlgebraicCurve.IsFrobeniusEndo (q ^ 2) ψ)
    (hcomp : ∀ x : RatFunc K, ψ (algebraMap (RatFunc K) M x) = algebraMap (RatFunc K) M (φ x))
    (τ : M ≃ₐ[RatFunc K] M) :
    |(Nat.card {W : AlgebraicCurve.Place K M | W.restrictAlong ψ hψi =
        AlgebraicCurve.SemilinearAut.ofAlgAut (τ.restrictScalars K) • W} : ℝ) - ((q : ℝ) ^ 2 + 1)| ≤
      (Module.finrank (RatFunc K) M : ℝ) * (2 * AlgebraicCurve.genusFF K M + 1) * q := by
  classical
  -- the line: `q² + 1` fixed places of `φ`
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow two_ne_zero hq1
  have hP :=
    AlgebraicCurve.RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow
      K (q ^ 2) hq2 hqK φ hφi hφ
  -- the orbit count: `|G| (q² + 1) = Σ_τ N_τ`
  have hO := AlgebraicCurve.finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard
    K (RatFunc K) M φ hφi ψ hψi hcomp hP.1
  let N : (M ≃ₐ[RatFunc K] M) → ℕ := fun σ =>
    Nat.card {W : AlgebraicCurve.Place K M | W.restrictAlong ψ hψi =
      AlgebraicCurve.SemilinearAut.ofAlgAut (σ.restrictScalars K) • W}
  set g : ℕ := AlgebraicCurve.genusFF K M with hg
  set B : ℝ := (2 * (g : ℝ) + 1) * q with hB
  -- the Weil bound for every twist: `N_σ < q² + 1 + (2g+1) q`
  have hU : ∀ σ, (N σ : ℝ) < ((q : ℝ) ^ 2 + 1) + B := by
    intro σ
    have hint := comp_algEquiv_isIntegral ψ hψi (σ.restrictScalars K)
    have hfrob := isFrobeniusEndo_comp_algEquiv hψ (σ.restrictScalars K)
    have hW := AlgebraicCurve.natCard_fixedPoints_restrictAlong_lt_of_isFrobeniusEndo_sq
      K M hfg q hgq _ hint hfrob
    rw [fixedPoints_restrictAlong_comp_algEquiv ψ hψi _ hint] at hW
    have h2 : N σ < q ^ 2 + 1 + (2 * g + 1) * q := hW.2
    rw [hB]
    exact_mod_cast h2
  have hcard : Fintype.card (M ≃ₐ[RatFunc K] M) = Module.finrank (RatFunc K) M := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hbig : (Fintype.card (M ≃ₐ[RatFunc K] M) : ℝ) * ((q : ℝ) ^ 2 + 1) = ∑ σ, (N σ : ℝ) := by
    have h2 := hO.2
    rw [hP.2, ← hcard] at h2
    exact_mod_cast h2
  -- the lower bound: `q² + 1 − (|G| − 1)(2g+1) q ≤ N_τ`
  have hL := lower_of_identity_of_upper N _ _ hbig (fun σ => (hU σ).le) τ
  rw [hcard] at hL
  have hn1 : (1 : ℝ) ≤ Module.finrank (RatFunc K) M := by
    have h0 : 0 < Module.finrank (RatFunc K) M := by
      rw [← hcard]
      exact Fintype.card_pos
    exact_mod_cast h0
  have hB0 : (0 : ℝ) ≤ B := by rw [hB]; positivity
  have hnB : B ≤ (Module.finrank (RatFunc K) M : ℝ) * B := by nlinarith
  have hrhs : (Module.finrank (RatFunc K) M : ℝ) * (2 * (g : ℝ) + 1) * q =
      (Module.finrank (RatFunc K) M : ℝ) * B := by rw [hB]; ring
  have hτ : (N τ : ℝ) < ((q : ℝ) ^ 2 + 1) + B := hU τ
  show |(N τ : ℝ) - ((q : ℝ) ^ 2 + 1)| ≤ (Module.finrank (RatFunc K) M : ℝ) * (2 * (g : ℝ) + 1) * q
  rw [hrhs, abs_le]
  constructor <;> nlinarith

end RH.PrimeTuples

#print axioms RH.PrimeTuples.chebotarev_twisted
