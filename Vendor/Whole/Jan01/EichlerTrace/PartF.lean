import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Jan01.EichlerTrace.PartFd

/-!
# Part F: `Tr B(ℓ)² = Tr B(ℓ²) + ℓ h`

Gross's `B(ℓ²)` (all elements of norm `ℓ²`, the scalars `ℓ·u` included) and the Hecke relation
`B(ℓ)² = B(ℓ²) + ℓ B(1)` at a prime `ℓ ≠ p`, read on the diagonal. By `RH.BrandtCommute`'s `K1a.mul_apply_eq`,
`(B(ℓ)²)_{ii} = Σ_{t'} #{t : [x s_{t'} s_t] = [x]}` over the `ℓ + 1` representatives `s_t` of the prime Hecke set
(`G_t` at the place over `ℓ`, `1` elsewhere; all of the cosets and distinct: `Setup.exists_rep_coset`,
`Setup.rep_injective`). Part A's bijection off the diagonal (`card_incidence`) turns each count into
`#{δ ∈ B^× : s_{t'}⁻¹ x⁻¹ δ x ∈ S} / |O_x^×|`. Such a `δ` lies in `O_x` with `nrd δ = ℓ²` (`Setup.nrd_eq_of_mem`: the
determinant of the local component is `nrd δ`, `det_frame`, and is `ℓ² · unit`); conversely every `δ ∈ O_x` of norm
`ℓ²` is counted `ℓ + 1` times if `δ ∈ ℓ O_x` (the scalars `ℓ u`, `u ∈ O_x^×`) and once otherwise
(`Setup.card_filter_eq`, the local count of `PartFa`). So `(B(ℓ)²)_{ii} = #{nrd = ℓ²}/|O_x^×| + ℓ`; summing over the
classes gives the statement.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace

variable {a b : ℚ}

namespace PartF

open P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-- **The count for one class**: `Σ_t #{δ : s_t⁻¹ x⁻¹ δ x ∈ S} = #{γ ∈ O_x : nrd γ = ℓ²} + ℓ |O_x^×|`. -/
theorem Setup.sum_card_eq {Λ : Submodule ℤ ℍ[ℚ, a, b]} {ℓ : ℕ} (D : Setup Λ ℓ) (hΛ : IsOrder Λ) (hℓ : ℓ.Prime)
    (ha : a < 0) (hb : b < 0) (x : (𝔸H)ˣ) :
    ∑ t : Fin (ℓ + 1), Nat.card {d : (ℍ[ℚ, a, b])ˣ // (D.s t)⁻¹ * PartA.cj x d ∈ primeHeckeSet Λ ℓ} =
      normCount Λ x (ℓ ^ 2) + ℓ * unitCount (Submodule.conjByFiniteIdele Λ x) := by
  classical
  set O := Submodule.conjByFiniteIdele Λ x with hOdef
  have hO : IsOrder O := IsOrder.conjByFiniteIdele Λ hΛ x
  let Y := {γ : ℍ[ℚ, a, b] // γ ∈ O ∧ nrd γ = ((ℓ ^ 2 : ℕ) : ℚ)}
  have hYfin : Set.Finite {γ : ℍ[ℚ, a, b] | γ ∈ O ∧ nrd γ = ((ℓ ^ 2 : ℕ) : ℚ)} :=
    (PartA.finite_nrd_le ha hb hO.fg ((ℓ ^ 2 : ℕ) : ℚ)).subset fun γ hγ => ⟨hγ.1, hγ.2.le⟩
  have : Finite Y := hYfin.to_subtype
  let _ : Fintype Y := Fintype.ofFinite Y
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hne : ∀ γ : Y, nrd γ.1 ≠ 0 := fun γ => by
    rw [γ.2.2]; exact_mod_cast (pow_pos hℓ.pos 2).ne'
  let uY : Y → (ℍ[ℚ, a, b])ˣ := fun γ => PartA.mkUnit γ.1 (hne γ)
  let P : Fin (ℓ + 1) → (ℍ[ℚ, a, b])ˣ → Prop := fun t d => (D.s t)⁻¹ * PartA.cj x d ∈ primeHeckeSet Λ ℓ
  have hX : ∀ t, Nat.card {d : (ℍ[ℚ, a, b])ˣ // P t d} = (Finset.univ.filter fun γ : Y => P t (uY γ)).card := by
    intro t
    have e : {d : (ℍ[ℚ, a, b])ˣ // P t d} ≃ {γ : Y // P t (uY γ)} :=
      { toFun := fun d => ⟨⟨d.1, D.nrd_eq_of_mem hΛ hℓ ha hb x t d.1 d.2⟩, by
          have : uY ⟨d.1.1, D.nrd_eq_of_mem hΛ hℓ ha hb x t d.1 d.2⟩ = d.1 := Units.ext rfl
          rw [this]; exact d.2⟩
        invFun := fun γ => ⟨uY γ.1, γ.2⟩
        left_inv := fun d => Subtype.ext (Units.ext rfl)
        right_inv := fun γ => Subtype.ext (Subtype.ext rfl) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hN2 : ∀ γ : Y, (Finset.univ.filter fun t : Fin (ℓ + 1) => P t (uY γ)).card =
      if (ℓ : ℚ)⁻¹ • γ.1 ∈ O then ℓ + 1 else 1 := fun γ =>
    D.card_filter_eq hΛ hℓ ha hb x (uY γ) γ.2.1 γ.2.2
  have hswap : ∑ t : Fin (ℓ + 1), (Finset.univ.filter fun γ : Y => P t (uY γ)).card =
      ∑ γ : Y, (Finset.univ.filter fun t : Fin (ℓ + 1) => P t (uY γ)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hW : (Finset.univ.filter fun γ : Y => (ℓ : ℚ)⁻¹ • γ.1 ∈ O).card = unitCount O := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, unitCount]
    refine Nat.card_congr
      { toFun := fun γ => ⟨(ℓ : ℚ)⁻¹ • γ.1.1, ?_⟩
        invFun := fun w => ⟨⟨(ℓ : ℚ) • w.1, ?_, ?_⟩, ?_⟩
        left_inv := fun γ => ?_
        right_inv := fun w => ?_ }
    · -- `ℓ⁻¹ γ` is a unit of `O`
      have hu := γ.2
      have hn1 : nrd ((ℓ : ℚ)⁻¹ • γ.1.1) = 1 := by
        rw [RH.CdBalance.nrd_smul_rat, γ.1.2.2]; push_cast; field_simp
      refine ⟨hu, star ((ℓ : ℚ)⁻¹ • γ.1.1), PartA.star_mem_of_isOrder hO hu, ?_, ?_⟩
      · rw [RH.CdBalance.mul_star_eq_nrd, hn1, map_one]
      · rw [PartA.star_mul_nrd, hn1, map_one]
    · have e : (ℓ : ℚ) • w.1 = (ℓ : ℤ) • w.1 := by rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
      rw [e]; exact O.smul_mem _ w.2.1
    · rw [RH.CdBalance.nrd_smul_rat, PartA.nrd_eq_one_of_isUnitOf ha hb hO w.2]; push_cast; ring
    · show (ℓ : ℚ)⁻¹ • ((ℓ : ℚ) • w.1) ∈ O
      rw [smul_smul, inv_mul_cancel₀ hℓ0, one_smul]; exact w.2.1
    · apply Subtype.ext; apply Subtype.ext
      show (ℓ : ℚ) • ((ℓ : ℚ)⁻¹ • γ.1.1) = γ.1.1
      rw [smul_smul, mul_inv_cancel₀ hℓ0, one_smul]
    · apply Subtype.ext
      show (ℓ : ℚ)⁻¹ • ((ℓ : ℚ) • w.1) = w.1
      rw [smul_smul, inv_mul_cancel₀ hℓ0, one_smul]
  have hY : Fintype.card Y = normCount Λ x (ℓ ^ 2) := by
    rw [normCount, Nat.card_eq_fintype_card]
  change ∑ t : Fin (ℓ + 1), Nat.card {d : (ℍ[ℚ, a, b])ˣ // P t d} = _
  rw [Finset.sum_congr rfl fun t _ => hX t, hswap, Finset.sum_congr rfl fun γ _ => hN2 γ]
  have hsplit : ∀ γ : Y, (if (ℓ : ℚ)⁻¹ • γ.1 ∈ O then ℓ + 1 else 1) =
      1 + if (ℓ : ℚ)⁻¹ • γ.1 ∈ O then ℓ else 0 := fun γ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun γ _ => hsplit γ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, hY, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hW, mul_comm]

end PartF

open PartF P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-- **Part F.** -/
theorem trace_sq_classSetHeckeMatrix (p : ℕ) [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ) *
        classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ)).trace : ℤ) : ℚ) =
      grossTrace Λ (ℓ ^ 2) + ℓ * Fintype.card (ClassSet (Submodule.finiteIdeleStabilizer Λ)) := by
  classical
  have ha : a < 0 := hdef.1
  have hb : b < 0 := hdef.2.1
  have hΛo : IsOrder Λ := hΛ.isOrder
  -- the place `v` over `ℓ`, a frame there, the `ℓ + 1` representatives
  obtain ⟨v, hgen⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), Rat.HeightOneSpectrum.natGenerator v = ℓ :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩,
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨ℓ, hℓ⟩)⟩
  have hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := hgen ▸ natGenerator_mem v
  have hnd : ¬ ∀ x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ, x ≠ 0 → IsUnit x := by
    rw [hdef.2.2 v, ← natGenerator_dvd_iff', hgen]
    intro h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ (Fact.out : p.Prime)).mp h)
  obtain ⟨φ, hφ, h₁⟩ := exists_standard_frame ⟨ha.ne, hb.ne⟩ hΛ v hnd
  have hU := unif_at hℓ v hv
  obtain ⟨s, hsv, hsw⟩ := exists_reps (ℓ := ℓ) v φ hU.ne
  let D : Setup Λ ℓ := ⟨v, hv, φ, hφ, h₁, s, hsv, hsw⟩
  let U := Submodule.finiteIdeleStabilizer Λ
  let S := primeHeckeSet Λ ℓ
  -- the cosets of the Hecke set
  let σ : Fin (ℓ + 1) → (𝔸H)ˣ ⧸ U := fun t => ((s t : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ U)
  have hinj : Function.Injective σ := D.rep_injective hΛo hℓ
  let CS : Finset ((𝔸H)ˣ ⧸ U) := Finset.univ.image σ
  have hCS : ∀ c, c ∈ CS ↔ ∃ h ∈ S, (h : (𝔸H)ˣ ⧸ U) = c := by
    intro c
    constructor
    · intro hc
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨s t, D.mem_S_rep hΛo hℓ t, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨t, ht⟩ := D.exists_rep_coset hΛo hℓ hh
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, QuotientGroup.eq.mpr ht⟩
  let r : (𝔸H)ˣ ⧸ U → (𝔸H)ˣ := fun c => if hc : ∃ t, σ t = c then s hc.choose else 1
  have hrσ : ∀ t, r (σ t) = s t := by
    intro t
    have hc : ∃ t', σ t' = σ t := ⟨t, rfl⟩
    simp only [r, dif_pos hc]
    rw [hinj hc.choose_spec]
  have hr : ∀ c ∈ CS, r c ∈ S ∧ (r c : (𝔸H)ˣ ⧸ U) = c := by
    intro c hc
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hc
    rw [hrσ]
    exact ⟨D.mem_S_rep hΛo hℓ t, rfl⟩
  have hSl : ∀ u ∈ U, ∀ h ∈ S, u * h ∈ S := fun u hu h hh =>
    HeckeLocal.mul_mem_primeHeckeSet_of_mem_stabilizer hΛo ℓ hu hh
  -- one class
  have hclass : ∀ i : ClassSet U,
      (((classSetHeckeMatrix U S * classSetHeckeMatrix U S) i i : ℤ) : ℚ) =
        (normCount Λ i.out (ℓ ^ 2) : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out) + ℓ := by
    intro i
    set x := i.out with hx
    have hmk : ClassSet.mk U x = i := hx ▸ DoubleCoset.out_eq' _ _ i
    have hmul := K1a.mul_apply_eq U S S hSl CS CS hCS hCS r r hr hr i i
    have hcard : ∀ c' ∈ CS, ((CS.filter fun c => ClassSet.mk U (i.out * r c' * r c) = i).card : ℤ) =
        (Nat.card (HeckeIncidence U S (x * r c') i) : ℤ) := fun c' _ => by
      rw [K1a.natCard_heckeIncidence_eq_card_filter U S CS hCS r hr (x * r c') i]
    rw [Finset.sum_congr rfl hcard, Finset.sum_image fun t _ t' _ h => hinj h] at hmul
    simp only [hrσ] at hmul
    -- Part A off the diagonal, then the count
    have hinc : ∀ t, Nat.card {d : (ℍ[ℚ, a, b])ˣ // (s t)⁻¹ * PartA.cj x d ∈ S} =
        Nat.card (HeckeIncidence U S (x * s t) i) * unitCount (Submodule.conjByFiniteIdele Λ x) := by
      intro t
      rw [← hmk, unitCount, ← card_incidence Λ hΛo x (x * s t)]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)
      have e : (x * s t)⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] d * x = (s t)⁻¹ * PartA.cj x d := by
        simp only [PartA.cj]; group
      rw [e]
    have hsum : ∑ t : Fin (ℓ + 1), Nat.card {d : (ℍ[ℚ, a, b])ˣ // (s t)⁻¹ * PartA.cj x d ∈ S} =
        normCount Λ x (ℓ ^ 2) + ℓ * unitCount (Submodule.conjByFiniteIdele Λ x) :=
      D.sum_card_eq hΛo hℓ ha hb x
    rw [Finset.sum_congr rfl fun t _ => hinc t, ← Finset.sum_mul] at hsum
    have hWpos : (0 : ℚ) < unitCount (Submodule.conjByFiniteIdele Λ x) := by
      exact_mod_cast PartA.unitCount_pos' ha hb (IsOrder.conjByFiniteIdele Λ hΛo x)
    have hq : ((∑ t : Fin (ℓ + 1), Nat.card (HeckeIncidence U S (x * s t) i) : ℕ) : ℚ) *
        unitCount (Submodule.conjByFiniteIdele Λ x) =
          normCount Λ x (ℓ ^ 2) + ℓ * unitCount (Submodule.conjByFiniteIdele Λ x) := by
      exact_mod_cast hsum
    rw [hmul]
    push_cast at hq ⊢
    rw [div_add' _ _ _ hWpos.ne', eq_div_iff hWpos.ne']
    linear_combination hq
  simp only [Matrix.trace, Matrix.diag_apply, Int.cast_sum]
  rw [Finset.sum_congr rfl fun i _ => hclass i, Finset.sum_add_distrib, grossTrace, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end RH.EichlerTrace
