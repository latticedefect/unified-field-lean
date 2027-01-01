import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Jan01.EichlerTrace.PartD0
import Vendor.Whole.Jan01.EichlerTrace.PartE
import Vendor.Whole.Jan01.EichlerTrace.PartD3s

/-!
# Part D3: Eichler's embedding theorem, with the Picard group of the order

**The deep step.** For `s² < 4m`, a conductor `f` of `N = 4m − s²` and `e = N/f²` (the order `O_e` of discriminant `−e`):
`Σ_{[x]} m(O_e, O_x; O_x^×) = (1 − {O_e/p}) · #Pic(O_e)`, where `m(O_e, O_x; O_x^×)` is FLT's `condEmbeddingCount O_x s m f`
(optimal embeddings of conductor `f` up to conjugation by `O_x^×`).

Proof (Eichler 1955; Vignéras III.5.11; Voight 30.4.7), on the tree's adelic class set:
1. if `p² ∣ e` nothing embeds optimally (`Λ_p` is the integral elements, D2a), both sides `0`; else fix a global root `α₀`
   of `X² − sX + m` (**D0**, rescaled from the `(t, n)` of discriminant `−e` by `α₀ = (s − f t)/2 + f·α`);
2. Skolem–Noether, explicit as in `RH.OggTheorem.Root.skolem`: every datum is `β α₀ β⁻¹`, `β ∈ B^×`, unique up to `K^×`,
   `K = ℚ(α₀)`; so the pairs `([x], datum of conductor f in O_x)` up to `O_x^×` are the double cosets `K^× \ X_f / Λ̂^×`,
   `X_f = {y ∈ B̂^× : K ∩ yΛ̂y⁻¹ = O_f}` (the same double-coset bookkeeping as `RH.OggTheorem.Root.ncard_stableClasses_le`,
   there as an injection, here a bijection);
3. locally `X_{f,ℓ} = K_ℓ^× y_ℓ Λ_ℓ^×` at `ℓ ≠ p` (**D1** with `exists_eq_smul_add_smul_mul_mul`, FLT's splittings
   `IsMaximalOrder.exists_pair_localBox_iff_conj_diagonal_pow_mem_adicCompletionIntegers`), and `X_{f,p} = B_p^×` with
   `1 − {O/p}` classes mod `K_p^×`, `Λ_p^×` (**D2**);
4. so `K^× \ X_f / Λ̂^× ≃ (K^× \ K̂^× / Ô_f^×) × (K_p^× \ B_p^× / Λ_p^×)`, and the first factor is the Picard group of
   `O_f` (locally principal fractional ideals mod principal: the tree's `idealAct` of `DeuringEichlerIdeal.lean`, there for
   the maximal order of `ℚ(√−p)`, generalised to every order by local principality).
New: steps 2–4 in general (~2000 lines). The tree has the injective half for `𝒪_{ℚ(√−p)}` (`ncard_stableClasses_le`,
`ncard_type1Classes_le`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace

variable {a b : ℚ}

/-- **Part D3. Eichler's embedding theorem** (with `#Pic(O_e)` as Mathlib's `ClassGroup`). -/
theorem sum_condEmbeddingCount_eq_classGroup (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hdef : IsDefiniteRamifiedExactlyAt a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (s : ℤ) (m : ℕ) (hs : s ^ 2 < 4 * (m : ℤ)) (f : ℕ) (hf : f ∈ conductorsOf (4 * (m : ℤ) - s ^ 2).toNat) :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (condEmbeddingCount (Submodule.conjByFiniteIdele Λ i.out) s (m : ℤ) f : ℚ) =
      (1 - eichlerSym p ((4 * (m : ℤ) - s ^ 2).toNat / (f * f))) *
        Nat.card (ClassGroup (quadOrder ((4 * (m : ℤ) - s ^ 2).toNat / (f * f)))) := by
  classical
  have hmem := (List.mem_filter.1 hf).2
  simp only [decide_eq_true_eq] at hmem
  obtain ⟨hf0, hdvd, h4⟩ := hmem
  have ha : a < 0 := hdef.1
  have hb : b < 0 := hdef.2.1
  have hp2 : p ≠ 2 := by omega
  have hNz : (((4 * (m : ℤ) - s ^ 2).toNat : ℕ) : ℤ) = 4 * m - s ^ 2 := Int.toNat_of_nonneg (by omega)
  generalize hNdef : (4 * (m : ℤ) - s ^ 2).toNat = N at hNz hdvd h4 ⊢
  generalize hedef : N / (f * f) = e at h4 ⊢
  have hNe : N = f * f * e := by rw [← hedef]; exact (Nat.mul_div_cancel' hdvd).symm
  have hN : 4 * (m : ℤ) - s ^ 2 = f * f * e := by rw [← hNz, hNe]; push_cast; ring
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hN; nlinarith
    · exact h
  by_cases hpe : p ^ 2 ∣ e
  · -- `p` divides the conductor: both sides vanish
    have hsym : eichlerSym p e = 1 := by simp [eichlerSym, hpe]
    rw [hsym]; push_cast; rw [sub_self, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.cast_eq_zero]
    show Nat.card (D3.condClasses _ s m f) = 0
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, d, -, hd⟩
    exact D3.not_hasEmbeddingConductor_of_sq_dvd p hp hdef Λ hΛ _ hs d.2.1 d.2.2 f e hf0 hN hpe hd
  by_cases hsp : eulerSym p (-(e : ℤ)) = 1
  · -- `p` splits: nothing embeds
    have hsym : eichlerSym p e = 1 := by simp [eichlerSym, hpe, hsp]
    rw [hsym]; push_cast; rw [sub_self, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.cast_eq_zero]
    show Nat.card (D3.condClasses _ s m f) = 0
    rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, d, -, hd⟩
    exact D3.false_of_split p hp hdef hs d.2.2 f e hf0 hN hsp
  -- the global embedding (D0), rescaled
  have hleg : legendreSym p (-(e : ℤ)) ≠ 1 := by rwa [← eulerSym_eq_legendreSym p hp2]
  obtain ⟨α, hα⟩ := exists_quadraticDatum p hp hdef e he0 h4 hpe hleg
  have he' : ((e % 2 : ℕ) : ℤ) ^ 2 - 4 * ((((e % 2 : ℕ) : ℤ) + e) / 4) = -(e : ℤ) := by
    rcases h4 with h | h
    · have h2 : e % 2 = 0 := by omega
      rw [h2]
      have : ((0 : ℕ) : ℤ) + e = 4 * (e / 4 : ℕ) := by push_cast; omega
      rw [this]; push_cast; omega
    · have h2 : e % 2 = 1 := by omega
      rw [h2]
      have : ((1 : ℕ) : ℤ) + e = 4 * ((e + 1) / 4 : ℕ) := by push_cast; omega
      rw [this]; push_cast; omega
  have hpar := D3.rescale_parity s m f e hN
  have hα₀ := D3.isQuadraticDatum_rescale hα s m f e he' hN hpar
  rw [D3.sum_condEmbeddingCount_eq_card_embQuot ha hb Λ hΛ.isOrder hs hα₀ f]
  set v := P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele.place
    p Fact.out
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal :=
    P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele.q_mem_asIdeal
      p Fact.out
  obtain ⟨E⟩ := D3.embQuot_equiv p hp hdef Λ hΛ hs hα₀ f e hf0 hN h4 hpe hsp v hpv
  rw [Nat.card_congr E, Nat.card_prod]
  have hsym1 : eichlerSym p e ≠ 1 := by simpa [eichlerSym, hpe] using hsp
  have hT : Nat.card (D3.localFactor Λ ((((s - f * ((e % 2 : ℕ) : ℤ)) / 2 : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) +
      (f : ℚ) • α) v) = (1 - eichlerSym p e).toNat := by
    have hf0' : (f : ℚ) ≠ 0 := by exact_mod_cast hf0.ne'
    have hset : {x : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ |
        (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) * ((((((s - f * ((e % 2 : ℕ) : ℤ)) / 2 : ℤ) : ℚ) •
          (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α)) ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
        ((((((s - f * ((e % 2 : ℕ) : ℤ)) / 2 : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α)) ⊗ₜ[ℚ]
          (1 : v.adicCompletion ℚ)) * x} =
        {x : (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ |
          (x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) * (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) =
            (α ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ)) * x} := by
      ext x
      exact D3.centralizer_rescale v _ _ hf0' α x
    unfold D3.localFactor
    rw [hset]
    exact card_doubleCoset_ramified p hp hdef Λ hΛ v hpv _ _ α hα e (by linarith) he0 hpe hsym1
  rw [hT]
  have hle : eichlerSym p e ≤ 1 := by
    unfold eichlerSym eulerSym
    split_ifs <;> norm_num
  have : (((1 - eichlerSym p e).toNat : ℕ) : ℤ) = 1 - eichlerSym p e := Int.toNat_of_nonneg (by linarith)
  have hq : (((1 - eichlerSym p e).toNat : ℕ) : ℚ) = ((1 - eichlerSym p e : ℤ) : ℚ) := by exact_mod_cast this
  rw [Nat.cast_mul, hq]
  push_cast
  ring


end RH.EichlerTrace
