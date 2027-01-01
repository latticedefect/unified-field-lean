import Vendor.Whole.Jan01.EichlerTrace.PartD3u1

/-!
# Part D3u2: a split place in the existence statement

At `w ∤ p`, with FLT's splitting `φ : B_w ≅ M₂(ℚ_w)`, `Λ_w ↦ M₂(ℤ_w)`
(`IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem`), `H = φ(ω ⊗ 1)` satisfies `H² = t₀H − n`; for a test
vector `u` with `det [u | Hu] ≠ 0` (`RH.OggTheorem.colPair`), `x_w = φ⁻¹[u | Hu]` conjugates `H` to the companion matrix
`[[0, −n], [1, t₀]]` (`colPairInv_mul_mul_colPair`): integral, and `s + t·C` integral reads `s, t ∈ ℤ_w` off its first
column. When `H` is integral and `t₀² − 4n` a unit, `u` is the tree's unit test vector (`RH.OggTheorem.hasUnitColPair_of_disc`
with `trace_det_of_sq`), and `x_w ∈ Λ_w^×` (`colPair_integral`, `colPairInv_integral`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele
open RH.OggTheorem

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-- **`ω ⊗ 1` is not central** when `ω ∉ ℚ`. -/
theorem tmul_one_ne_one_tmul (K : Type*) [Field K] [Algebra ℚ K] (ω : ℍ[ℚ, a, b])
    (hω : ¬ (ω.imI = 0 ∧ ω.imJ = 0 ∧ ω.imK = 0)) (c : K) :
    ω ⊗ₜ[ℚ] (1 : K) ≠ (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c := by
  intro h
  have := congrArg (RH.CdData.toLocal K a b) h
  rw [RH.CdData.toLocal_tmul, RH.CdData.toLocal_tmul] at this
  have hi := congrArg QuaternionAlgebra.imI this
  have hj := congrArg QuaternionAlgebra.imJ this
  have hk := congrArg QuaternionAlgebra.imK this
  simp only [mul_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, map_zero,
    zero_mul] at hi hj hk
  apply hω
  exact ⟨(algebraMap ℚ K).injective (by rw [hi, map_zero]), (algebraMap ℚ K).injective (by rw [hj, map_zero]),
    (algebraMap ℚ K).injective (by rw [hk, map_zero])⟩

/-- **The companion matrix.** If `H² = tH − n` and `det [u | Hu] ≠ 0`, then `[u | Hu]⁻¹ H [u | Hu] = [[0, −n], [1, t]]`. -/
theorem colPairInv_mul_mul_colPair {F : Type*} [Field F] (H : Matrix (Fin 2) (Fin 2) F) (t n : F)
    (hH : H * H = t • H - n • (1 : Matrix (Fin 2) (Fin 2) F)) (u : Fin 2 → F) (hd : (colPair H u).det ≠ 0) :
    colPairInv H u * H * colPair H u = !![0, -n; 1, t] := by
  have hHP : H * colPair H u = colPair H u * !![0, -n; 1, t] := by
    rw [mul_colPair, Matrix.mulVec_mulVec, hH, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [colPair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [mul_assoc, hHP, ← mul_assoc, colPairInv_mul_colPair H u hd, one_mul]

/-- **A split place.** -/
theorem split_local {p : ℕ} (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ : IsMaximalOrder Λ) (w : HeightOneSpectrum (𝓞 ℚ)) (hw : (p : 𝓞 ℚ) ∉ w.asIdeal) (ω : ℍ[ℚ, a, b])
    (t₀ n : ℤ) (hsq : ω * ω = (t₀ : ℚ) • ω - (n : ℚ) • (1 : ℍ[ℚ, a, b]))
    (hns : ¬ (ω.imI = 0 ∧ ω.imJ = 0 ∧ ω.imK = 0)) :
    ∃ xw : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ,
      ((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
        Submodule.localBox Λ w ∧
      (∀ S T : w.adicCompletion ℚ, (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] S + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] T) *
          (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (xw : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈
          Submodule.localBox Λ w →
        S ∈ w.adicCompletionIntegers ℚ ∧ T ∈ w.adicCompletionIntegers ℚ) ∧
      (ω ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) ∈ Submodule.localBox Λ w →
        (w.adicCompletionIntegers ℚ).valuation
            ((t₀ : w.adicCompletion ℚ) ^ 2 - 4 * (n : w.adicCompletion ℚ)) = 1 →
        xw ∈ Submodule.localBoxUnits Λ w) := by
  classical
  set F := w.adicCompletion ℚ
  set O := w.adicCompletionIntegers ℚ
  have h1w : ((1 : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by rw [Nat.cast_one]; exact w.asIdeal.ne_top_iff_one.1 w.isPrime.ne_top
  have hE : IsEichlerOrder Λ 1 := ⟨Λ, Λ, hΛ, hΛ, inf_idem _ |>.symm, AddSubgroup.relIndex_self _⟩
  obtain ⟨φ, hφ1, hφΛ⟩ := IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem hdef hE w hw h1w
  set H := φ (ω ⊗ₜ[ℚ] (1 : F)) with hHdef
  have hsm : ∀ (q : ℚ) (z : ℍ[ℚ, a, b]),
      (q • z) ⊗ₜ[ℚ] (1 : F) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ F q)) * (z ⊗ₜ[ℚ] (1 : F)) := by
    intro q z
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  have hHH : H * H = (t₀ : F) • H - (n : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    have : (ω ⊗ₜ[ℚ] (1 : F)) * (ω ⊗ₜ[ℚ] (1 : F)) =
        ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ F (t₀ : ℚ))) * (ω ⊗ₜ[ℚ] (1 : F)) -
          ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ F (n : ℚ))) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : F)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hsq, TensorProduct.sub_tmul, hsm, hsm]
    rw [hHdef, ← map_mul, this, map_sub, map_mul, map_mul, hφ1, hφ1, hφ1, map_intCast, map_intCast, one_smul,
      mul_one, smul_mul_assoc, one_mul]
  have hns' : ∀ c : F, H ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro c h
    apply tmul_one_ne_one_tmul F ω hns c
    apply φ.injective
    rw [← hHdef, h, hφ1]
  obtain ⟨htr, hdet⟩ := trace_det_of_sq H (t₀ : F) (n : F) hHH hns'
  have hu : ∃ u : Fin 2 → F, (colPair H u).det ≠ 0 ∧
      ((∀ i j, H i j ∈ O) → O.valuation ((t₀ : F) ^ 2 - 4 * (n : F)) = 1 →
        (∀ i, u i ∈ O) ∧ O.valuation (colPair H u).det = 1) := by
    by_cases hg : (∀ i j, H i j ∈ O) ∧ O.valuation ((t₀ : F) ^ 2 - 4 * (n : F)) = 1
    · obtain ⟨u, hu, -, hδ⟩ := hasUnitColPair_of_disc O (t₀ : F) (n : F) hg.2 H hg.1 htr
        (by rw [← hdet, Matrix.det_fin_two])
      exact ⟨u, ne_zero_of_valuation_eq_one O hδ, fun _ _ => ⟨hu, hδ⟩⟩
    · have : ∃ u : Fin 2 → F, (colPair H u).det ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have e1 := hcon ![1, 0]
        have e2 := hcon ![0, 1]
        have e3 := hcon ![1, 1]
        rw [det_colPair_e1] at e1
        rw [det_colPair_e2, neg_eq_zero] at e2
        rw [det_colPair_e12, e1, e2] at e3
        have h11 : H 1 1 = H 0 0 := by linear_combination e3
        apply hns' (H 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [e1, e2, h11]
      obtain ⟨u, hu⟩ := this
      exact ⟨u, hu, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  obtain ⟨u, hud, hgood⟩ := hu
  let xw : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ :=
    { val := φ.symm (colPair H u)
      inv := φ.symm (colPairInv H u)
      val_inv := by rw [← map_mul, colPair_mul_colPairInv H u hud, map_one]
      inv_val := by rw [← map_mul, colPairInv_mul_colPair H u hud, map_one] }
  have hφM : φ (((xw⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) * (ω ⊗ₜ[ℚ] (1 : F)) *
      (xw : ℍ[ℚ, a, b] ⊗[ℚ] F)) = !![0, -(n : F); 1, (t₀ : F)] := by
    rw [map_mul, map_mul]
    show φ (φ.symm (colPairInv H u)) * H * φ (φ.symm (colPair H u)) = _
    simp only [RingEquiv.apply_symm_apply]
    exact colPairInv_mul_mul_colPair H _ _ hHH u hud
  refine ⟨xw, ?_, ?_, ?_⟩
  · rw [hφΛ, hφM]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro S T hST
    rw [hφΛ, map_add, map_mul, hφ1, hφ1, hφM] at hST
    have h00 := hST 0 0
    have h10 := hST 1 0
    simp at h00 h10
    exact ⟨h00, h10⟩
  · intro hωΛ hdisc
    have hHint : ∀ i j, H i j ∈ O := (hφΛ _).1 hωΛ
    obtain ⟨huO, hδ⟩ := hgood hHint hdisc
    refine ⟨(hφΛ _).2 ?_, (hφΛ _).2 ?_⟩
    · show ∀ i j, φ (φ.symm (colPair H u)) i j ∈ O
      simp only [RingEquiv.apply_symm_apply]
      exact colPair_integral O H hHint u huO
    · show ∀ i j, φ (φ.symm (colPairInv H u)) i j ∈ O
      simp only [RingEquiv.apply_symm_apply]
      exact colPairInv_integral O H hHint u huO hδ

end RH.EichlerTrace.D3
