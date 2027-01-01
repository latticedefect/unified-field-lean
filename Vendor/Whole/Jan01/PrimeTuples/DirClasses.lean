import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.FrobeniusClasses
import Vendor.Whole.Jan01.PrimeTuples.DirMonodromy

/-!
# The twisted counts of the cover in direction `v` as Frobenius classes at `t = c`

Tom, 2027-01-01: "now do characteristic p ≤ n". Part B of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

Let `k` be a finite field with `Q` elements, `K = k̄`, `gᵢ ∈ k[X]` monic of degree `n ≥ 2`, `v ∈ k[X]` of degree `< n`, `M` the
splitting field of `∏ᵢ (gᵢ(X) + t·v(X))` over `K(t)` (`dirCover`), Galois with group `G`, with the roots enumerated as `ρ i a`,
and `ψ` a lift of `t ↦ t^Q` to `M` with `ψ(ρ) = ρ^Q`. For `C` the class of `τ ∈ G` acting as an `n`-cycle on the roots of every
factor (`dirCycleClass`), the twisted counts `N_τ = #{W : ψ^*W = τW}` summed over `C` count the prime tuples on the line:
`|G| · #{c ∈ k : every gᵢ + c·v irreducible} ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (#{c good} + #{c ∈ k : ∏ᵢ (gᵢ + c·v) inseparable} + 1)`
(`RH.PrimeTuples.dir_frobenius_class_count`). No condition on the characteristic.

Proof: `RH.PrimeTuples.frobenius_class_count`'s, with `t·v` in place of `t`.
* A place `W` with `ψ^*W = τW` lies over one of the `Q + 1` fixed points of `t ↦ t^Q` on the line: the points `t = c`, `c ∈ k`,
  and one more. Over a fixed point `P`, `Σ_{W | P} #{τ : ψ^*W = τW} = |G|` (P2M's `BombieriCount`).
* Residues (`DirClasses.dir_frob_data`). Over `t = c` the roots `ρᵢₐ` lie in `O_W` (`DirMonodromy.dir_root_mem`: they are the
  roots of the monic `∏ₐ (X − ρᵢₐ)`, whose coefficients are those of `gᵢ + t·v`), their residues `βᵢₐ ∈ κ(W)` are roots of
  `gᵢ + c·v` (`DirMonodromy.map_residue_finLift`), distinct when `gᵢ + c·v` is separable. As `κ(W) = K` and `ψ` is `K`-linear,
  `ψ^*W = τW` gives `r_W(ψ y) = r_W(τ⁻¹ y)` (`DirClasses.dir_residue_twist`); at `y = ρᵢₐ`, `βᵢ,σ⁻¹(a) = βᵢₐ^Q` where
  `τ ρᵢₐ = ρᵢ,σ(a)`: `σ⁻¹` is the Frobenius on the roots of `gᵢ + c·v`.
* `gᵢ + c·v` has degree `n` (`deg v < n`, `DirClasses.dir_natDegree`), so over `𝔽_Q` it is irreducible iff the Frobenius is one
  orbit on its roots (`FrobeniusClasses.sameCycle_of_irreducible`, `irreducible_of_sameCycle`). So a good `c` gives `|G|`, a
  separable `c` that is not good gives `0`, and the inseparable `c` and the last fixed point give at most `|G|` each.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace DirClasses

open AlgebraicCurve

variable {m n : ℕ} {g : Fin m → k[X]} {v : k[X]}

omit [Fintype k] in
/-- `y ∈ O_{τW} ↔ τ⁻¹ y ∈ O_W`. -/
theorem dir_mem_smul_iff (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (W : Place (Kbar k) (dirCover k g v)) (y : dirCover k g v) :
    y ∈ (SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W).toValuationSubring ↔
      τ.symm y ∈ W.toValuationSubring := by
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    SemilinearAut.inv_smul_def, SemilinearAut.toRingAut_ofAlgAut]
  rfl

omit [Fintype k] in
/-- `ψ^*W = τW` says `ψ y ∈ O_W ↔ τ⁻¹ y ∈ O_W`. -/
theorem dir_fix_iff (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) (W : Place (Kbar k) (dirCover k g v))
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W)
    (y : dirCover k g v) : ψ y ∈ W.toValuationSubring ↔ τ.symm y ∈ W.toValuationSubring := by
  rw [← dir_mem_smul_iff, ← hτ]
  rfl

omit [Fintype k] in
/-- **Residues under the twist.** If `ψ y ∈ O_W ↔ τ⁻¹ y ∈ O_W` for all `y` (that is `ψ^*W = τW`), then `ψ y` and `τ⁻¹ y` have
the same residue at `W`: both are `K`-linear and `κ(W) = K`. -/
theorem dir_residue_twist (W : Place (Kbar k) (dirCover k g v)) (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v)
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hfix : ∀ y, ψ y ∈ W.toValuationSubring ↔ τ.symm y ∈ W.toValuationSubring) {y : dirCover k g v}
    (h1 : ψ y ∈ W.toValuationSubring) (h2 : τ.symm y ∈ W.toValuationSubring) :
    IsLocalRing.residue W.toValuationSubring ⟨ψ y, h1⟩ =
      IsLocalRing.residue W.toValuationSubring ⟨τ.symm y, h2⟩ := by
  have hrat : W.IsRational := Place.isRational_of_isAlgClosed W
  obtain ⟨a, ha⟩ := hrat (IsLocalRing.residue W.toValuationSubring ⟨τ.symm y, h2⟩)
  set A : dirCover k g v := algebraMap (Kbar k) (dirCover k g v) a with hAdef
  have hA : A ∈ W.toValuationSubring := W.algebraMap_mem' a
  have hz : τ.symm y - A ∈ W.toValuationSubring := sub_mem h2 hA
  have hw : ψ y - A ∈ W.toValuationSubring := sub_mem h1 hA
  have hzm : (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hs : (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) =
        ⟨τ.symm y, h2⟩ - algebraMap (Kbar k) W.toValuationSubring a := rfl
    rw [hs, map_sub, ← ha, sub_eq_zero]
    rfl
  have hτA : τ A = A := by
    rw [hAdef, IsScalarTower.algebraMap_apply (Kbar k) (RatFunc (Kbar k)) (dirCover k g v), τ.commutes]
  have hwz : ψ y - A = ψ (τ (τ.symm y - A)) := by
    rw [map_sub, map_sub, τ.apply_symm_apply, hτA, hAdef, ψ.commutes]
  have hwm : (⟨ψ y - A, hw⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ := by
    by_contra hnot
    have hu : IsUnit (⟨ψ y - A, hw⟩ : W.toValuationSubring) := by
      by_contra hnu
      exact hnot hnu
    obtain ⟨hw0, hwinv⟩ := (FrobeniusClasses.isUnit_mk_iff _ hw).mp hu
    have hz0 : τ.symm y - A ≠ 0 := by
      intro h0
      apply hw0
      rw [hwz, h0, map_zero, map_zero]
    have hψinv : ψ (τ (τ.symm y - A)⁻¹) = (ψ y - A)⁻¹ := by
      rw [map_inv₀, map_inv₀, ← hwz]
    have h3 := (hfix (τ (τ.symm y - A)⁻¹)).mp (by rw [hψinv]; exact hwinv)
    rw [τ.symm_apply_apply] at h3
    have hzu : IsUnit (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) :=
      (FrobeniusClasses.isUnit_mk_iff _ hz).mpr ⟨hz0, h3⟩
    exact hzm hzu
  have hs : (⟨ψ y, h1⟩ : W.toValuationSubring) = ⟨ψ y - A, hw⟩ + algebraMap (Kbar k) W.toValuationSubring a :=
    Subtype.ext (by
      show ψ y = (ψ y - A) + A
      ring)
  rw [hs, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr hwm, zero_add, ← ha]
  rfl

omit [Fintype k] in
/-- A root of `gᵢ + t·v` in `O_W` is a root of its lift `DirMonodromy.finLift` over `O_W`. -/
theorem isRoot_finLift (W : Place (Kbar k) (dirCover k g v))
    (ht : algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X ∈ W.toValuationSubring) (i : Fin m)
    {α : dirCover k g v} (hα : aeval α (dirFactor k g v i) = 0) (hmem : α ∈ W.toValuationSubring) :
    (DirMonodromy.finLift g v W ht i).IsRoot ⟨α, hmem⟩ := by
  have h : W.toValuationSubring.subtype ((DirMonodromy.finLift g v W ht i).eval ⟨α, hmem⟩) = 0 := by
    rw [← Polynomial.eval₂_at_apply, ← eval_map, DirMonodromy.map_subtype_finLift, eval_map, ← aeval_def]
    exact hα
  exact Subtype.ext h

omit [Fintype k] in
/-- `gᵢ + c·v` has degree `n` when `gᵢ` does and `deg v < n`. -/
theorem dir_natDegree (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree < n) (c : k) (i : Fin m) :
    (g i + C c * v).natDegree = n := by
  rw [natDegree_add_eq_left_of_natDegree_lt, (hg i).2]
  calc (C c * v).natDegree ≤ v.natDegree := natDegree_C_mul_le c v
    _ < n := hv
    _ = (g i).natDegree := (hg i).2.symm

/-- **The Frobenius at a twisted fixed place over `t = c`.** For `W` over `t = c`, `c ∈ k`, with `ψ^*W = τW`, the residues
`βᵢₐ` of the roots `ρᵢₐ` (in the residue field `κ(W)`, a `k`-algebra) are roots of `gᵢ + c·v`, distinct if `gᵢ + c·v` is
separable, and `τ ρᵢₐ = ρᵢ,σ(a)` gives `βᵢ,σ⁻¹(b) = βᵢ_b^Q`. -/
theorem dir_frob_data (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (W : Place (Kbar k) (dirCover k g v))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (β : Fin m → Fin n → F),
      (∀ i b, aeval (β i b) (g i + C c * v) = 0) ∧
      (∀ i, (g i + C c * v).Separable → Function.Injective (β i)) ∧
      ∀ i (σ : Equiv.Perm (Fin n)), (∀ a, τ (ρ i a) = ρ i (σ a)) →
        ∀ b, β i (σ⁻¹ b) = β i b ^ Fintype.card k := by
  classical
  obtain ⟨ht, hc⟩ := GenusBound.residue_X_of_restrict_eq W (algebraMap k (Kbar k) c) hW
  have hroot : ∀ i b, aeval (ρ i b) (dirFactor k g v i) = 0 := fun i b => DirMonodromy.aeval_rho hρ i b
  have hmem : ∀ i b, ρ i b ∈ W.toValuationSubring := fun i b => DirMonodromy.dir_root_mem g v W ht hρ i b
  let : Algebra k W.ResidueField :=
    ((algebraMap (Kbar k) W.ResidueField).comp (algebraMap k (Kbar k))).toAlgebra
  have hmapeq : ∀ i, (g i + C c * v).map (algebraMap k W.ResidueField) =
      (DirMonodromy.finLift g v W ht i).map (IsLocalRing.residue W.toValuationSubring) := by
    intro i
    rw [DirMonodromy.map_residue_finLift g v W ht _ hc i, RingHom.algebraMap_toAlgebra, ← Polynomial.map_map,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  refine ⟨W.ResidueField, inferInstance, inferInstance,
    fun i b => IsLocalRing.residue W.toValuationSubring ⟨ρ i b, hmem i b⟩, ?_, ?_, ?_⟩
  · intro i b
    rw [aeval_def, ← eval_map, hmapeq i]
    exact (isRoot_finLift W ht i (hroot i b) (hmem i b)).map
  · intro i hsep a a' haa'
    by_contra hne
    refine GenusBound.not_separable_map_of_isRoot (IsLocalRing.residue W.toValuationSubring)
      (DirMonodromy.finLift g v W ht i) (a := ⟨ρ i a, hmem i a⟩) (b := ⟨ρ i a', hmem i a'⟩) ?_
      (isRoot_finLift W ht i (hroot i a) (hmem i a))
      (isRoot_finLift W ht i (hroot i a') (hmem i a')) haa' ?_
    · intro h
      apply hne
      have h' : ρ i a = ρ i a' := congrArg Subtype.val h
      exact congrArg Prod.snd (hρinj (a₁ := (i, a)) (a₂ := (i, a')) h')
    · rw [← hmapeq i]
      exact hsep.map
  · intro i σ hσ b
    have hfix := dir_fix_iff ψ hψi τ W hτ
    have hsb : τ.symm (ρ i b) = ρ i (σ⁻¹ b) := by
      rw [AlgEquiv.symm_apply_eq, hσ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h1 : ψ (ρ i b) ∈ W.toValuationSubring := by
      rw [hψρ]
      exact pow_mem (hmem i b) _
    have h2 : τ.symm (ρ i b) ∈ W.toValuationSubring := (hfix _).mp h1
    have key := dir_residue_twist W ψ τ hfix h1 h2
    have e1 : (⟨ρ i (σ⁻¹ b), hmem i _⟩ : W.toValuationSubring) = ⟨τ.symm (ρ i b), h2⟩ :=
      Subtype.ext hsb.symm
    have e2 : (⟨ψ (ρ i b), h1⟩ : W.toValuationSubring) = ⟨ρ i b, hmem i b⟩ ^ Fintype.card k :=
      Subtype.ext ((hψρ i b).trans
        (SubmonoidClass.coe_pow (⟨ρ i b, hmem i b⟩ : W.toValuationSubring) (Fintype.card k)).symm)
    show IsLocalRing.residue _ _ = IsLocalRing.residue _ _ ^ _
    rw [e1, ← key, e2, map_pow]

/-- Over a good `c`, every `τ` with `ψ^*W = τW` at a place `W` over `t = c` is in the cycle class. -/
theorem dir_mem_cycleClass_of_irreducible (hn : 2 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree < n) (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (hc : ∀ i, Irreducible (g i + C c * v))
    (W : Place (Kbar k) (dirCover k g v))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W) :
    τ ∈ dirCycleClass ρ := by
  obtain ⟨F, _, _, β, hroot, -, hfrob⟩ := dir_frob_data ρ hρ hρinj ψ hψi hψρ c W hW τ hτ
  intro i
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ a, τ (ρ i a) = ρ i (σ a) :=
    ⟨_, DirMonodromy.blockHom_spec hρ hρinj τ i⟩
  refine ⟨σ, hσ, FrobeniusClasses.isCycle_of_sameCycle hn fun a b => ?_⟩
  exact Equiv.Perm.sameCycle_inv.mp
    (FrobeniusClasses.sameCycle_of_irreducible (hc i) (dir_natDegree hg hv c i) (β i) σ⁻¹ (hfrob i σ hσ)
      (hroot i) a b)

/-- Over a separable `c`, a `τ` in the cycle class with `ψ^*W = τW` at a place `W` over `t = c` makes `c` good. -/
theorem dir_irreducible_of_mem_cycleClass (hn : 2 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (hv : v.natDegree < n) (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (hsep : (∏ i, (g i + C c * v)).Separable)
    (W : Place (Kbar k) (dirCover k g v))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W)
    (hC : τ ∈ dirCycleClass ρ) : ∀ i, Irreducible (g i + C c * v) := by
  obtain ⟨F, _, _, β, hroot, hinj, hfrob⟩ := dir_frob_data ρ hρ hρinj ψ hψi hψρ c W hW τ hτ
  intro i
  obtain ⟨π, hπ, hcyc⟩ := hC i
  have hsepi : (g i + C c * v).Separable := hsep.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact FrobeniusClasses.irreducible_of_sameCycle (by omega) (dir_natDegree hg hv c i) (β i) (hinj i hsepi) π⁻¹
    (hfrob i π hπ) (hroot i) fun a b => Equiv.Perm.sameCycle_inv.mpr (FrobeniusClasses.sameCycle_of_isCycle hcyc a b)

end DirClasses

open AlgebraicCurve DirClasses
open P2MW.S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.AlgebraicCurve.BombieriCount
  (galPlaceAction restrict_restrictAlong restrict_gal_smul sum_fiberOver_card_stabilizer card_filter_smul_eq)

/-- **The twisted counts over the cycle class count the prime tuples on the line in direction `v`.** With
`G = Gal(M/K(t))`, `M` the splitting field of `∏ᵢ (gᵢ + t·v)`, `C` the class of elements acting as an `n`-cycle on the roots of
every `gᵢ + t·v` and `N_τ = #{W : ψ^*W = τW}`,
`|G| · #{c ∈ k : every gᵢ + c·v irreducible} ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (#{c good} + #{c : ∏ᵢ (gᵢ + c·v) inseparable} + 1)`. -/
theorem dir_frobenius_class_count {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree < n)
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)]
    (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (hψ : ∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x) =
        algebraMap (RatFunc (Kbar k)) (dirCover k g v) (frobRat k x))
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) :
    Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) * dirGoodCount g v ≤ dirClassCount ρ ψ hψi ∧
    dirClassCount ρ ψ hψi ≤
      Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) * (dirGoodCount g v + dirBadCount g v + 1) := by
  classical
  let : MulAction (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)
      (Place (Kbar k) (dirCover k g v)) := galPlaceAction
  -- the fixed points of `t ↦ t^Q` on the line: `Q + 1` of them
  have hQ1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hQK : ((Fintype.card k : ℕ) : Kbar k) = 0 := by
    rw [← map_natCast (algebraMap k (Kbar k)), FiniteField.cast_card_eq_zero, map_zero]
  obtain ⟨hfin, hcardFix⟩ :=
    RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow (Kbar k)
      (Fintype.card k) hQ1 hQK (frobRat k) frobRat_isIntegral (frobRat_X k)
  set Fixf := hfin.toFinset with hFixf
  have hmemFix : ∀ P, P ∈ Fixf ↔ P.restrictAlong (frobRat k) frobRat_isIntegral = P := fun P => by
    rw [Set.Finite.mem_toFinset, Function.mem_fixedPoints_iff]
  -- a twisted fixed place lies over a fixed point
  have hbase : ∀ (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) (W : Place (Kbar k) (dirCover k g v)),
      W.restrictAlong ψ hψi = τ • W → W.restrict (RatFunc (Kbar k)) ∈ Fixf := by
    intro τ W h
    rw [hmemFix, ← restrict_restrictAlong (frobRat k) frobRat_isIntegral ψ hψi hψ, h, restrict_gal_smul]
  set X := Fixf.biUnion fun P => P.fiberOver (dirCover k g v) with hX
  have hmemX : ∀ W, W ∈ X ↔ W.restrict (RatFunc (Kbar k)) ∈ Fixf := by
    intro W
    simp only [hX, Finset.mem_biUnion, Place.mem_fiberOver]
    exact ⟨fun ⟨P, hP, h⟩ => h ▸ hP, fun h => ⟨_, h, rfl⟩⟩
  -- the class count, place by place
  set hC : Place (Kbar k) (dirCover k g v) → ℕ := fun W =>
    (Finset.univ.filter fun τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v =>
      τ ∈ dirCycleClass ρ ∧ W.restrictAlong ψ hψi = τ • W).card with hhC
  set eW : Place (Kbar k) (dirCover k g v) → ℕ := fun W =>
    (Finset.univ.filter fun τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v =>
      W.restrictAlong ψ hψi = τ • W).card with heW
  set f : Place (Kbar k) (RatFunc (Kbar k)) → ℕ := fun P =>
    ∑ W ∈ P.fiberOver (dirCover k g v), hC W with hf
  have hclass : dirClassCount ρ ψ hψi = ∑ P ∈ Fixf, f P := by
    unfold dirClassCount
    calc _ = ∑ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v, ∑ W ∈ X,
          (if (τ ∈ dirCycleClass ρ ∧ W.restrictAlong ψ hψi = τ • W) then 1 else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hS : {W : Place (Kbar k) (dirCover k g v) | W.restrictAlong ψ hψi =
              SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W} =
              ((X.filter fun W => W.restrictAlong ψ hψi = τ • W : Finset _) : Set _) := by
            ext W
            simp only [Set.mem_ofPred_eq, Finset.coe_filter]
            exact ⟨fun h => ⟨(hmemX W).mpr (hbase τ W h), h⟩, fun h => h.2⟩
          split_ifs with hτ
          · unfold dirTwistedCount
            rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_filter]
            refine Finset.sum_congr rfl fun W _ => ?_
            by_cases hW : W.restrictAlong ψ hψi = τ • W
            · rw [if_pos hW, if_pos ⟨hτ, hW⟩]
            · rw [if_neg hW, if_neg fun h => hW h.2]
          · refine (Finset.sum_eq_zero fun W _ => ?_).symm
            rw [if_neg fun h => hτ h.1]
      _ = ∑ W ∈ X, hC W := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [hhC]
          dsimp only
          rw [Finset.card_filter]
      _ = ∑ P ∈ Fixf, f P := by
          rw [hX, Finset.sum_biUnion]
          intro P _ P' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro W hW hW'
          exact hne (((Place.mem_fiberOver P).mp hW).symm.trans ((Place.mem_fiberOver P').mp hW'))
  -- over a fixed point, `Σ_{W | P} #{τ : ψ^*W = τW} = |G|`
  have hE : ∀ P ∈ Fixf, ∑ W ∈ P.fiberOver (dirCover k g v), eW W =
      Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) := by
    intro P hP
    rw [← Nat.card_eq_fintype_card, ← sum_fiberOver_card_stabilizer P]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWP : W.restrict (RatFunc (Kbar k)) = P := (Place.mem_fiberOver P).mp hW
    have hV : (W.restrictAlong ψ hψi).restrict (RatFunc (Kbar k)) = W.restrict (RatFunc (Kbar k)) := by
      rw [restrict_restrictAlong (frobRat k) frobRat_isIntegral ψ hψi hψ, hWP, (hmemFix P).mp hP]
    obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq W _ hV
    rw [heW]
    simp only
    rw [← hσ]
    show (Finset.univ.filter fun τ => σ • W = τ • W).card = _
    convert card_filter_smul_eq W σ
  have hle : ∀ W, hC W ≤ eW W := by
    intro W
    rw [hhC, heW]
    exact Finset.card_le_card fun τ hτ => by
      rw [Finset.mem_filter] at hτ ⊢
      exact ⟨hτ.1, hτ.2.2⟩
  have hfle : ∀ P ∈ Fixf, f P ≤ Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :=
    fun P hP => (Finset.sum_le_sum fun W _ => hle W).trans (hE P hP).le
  -- the points `t = c`, `c ∈ k`
  set Pt : k → Place (Kbar k) (RatFunc (Kbar k)) := fun c =>
    RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c) with hPt
  have hPtinj : Function.Injective Pt := fun c c' h =>
    (algebraMap k (Kbar k)).injective (RationalFunctionField.placeOfPoint_injective (Kbar k) h)
  have hPtfix : ∀ c, Pt c ∈ Fixf := by
    intro c
    rw [hmemFix, hPt]
    simp only
    rw [P2MW.S_AlgebraicCurve_RationalFunctionField_finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow.AlgebraicCurve.RatFuncFrobFix.restrictAlong_placeOfPoint
      (Fintype.card k) (frobRat k) frobRat_isIntegral (frobRat_X k) Fintype.card_pos, ← map_pow,
      FiniteField.pow_card]
  -- a good point gives `|G|`, a separable point that is not good gives `0`
  have hgood : ∀ c, (∀ i, Irreducible (g i + C c * v)) →
      f (Pt c) = Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) := by
    intro c hc
    rw [← hE _ (hPtfix c), hf]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWP := (Place.mem_fiberOver _).mp hW
    rw [hhC, heW]
    exact congrArg Finset.card (Finset.filter_congr fun τ _ =>
      ⟨fun h => h.2, fun h => ⟨dir_mem_cycleClass_of_irreducible hn hg hv ρ hρ hρinj ψ hψi hψρ c hc W hWP τ h, h⟩⟩)
  have hzero : ∀ c, (∏ i, (g i + C c * v)).Separable → ¬ (∀ i, Irreducible (g i + C c * v)) → f (Pt c) = 0 := by
    intro c hsep hng
    rw [hf]
    refine Finset.sum_eq_zero fun W hW => ?_
    have hWP := (Place.mem_fiberOver _).mp hW
    rw [hhC]
    simp only
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro τ - ⟨hτC, hτ⟩
    exact hng (dir_irreducible_of_mem_cycleClass hn hg hv ρ hρ hρinj ψ hψi hψρ c hsep W hWP τ hτ hτC)
  -- split the fixed points: the `Q` points `t = c` and one more
  have himgsub : Finset.univ.image Pt ⊆ Fixf := fun P hP => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hP
    exact hPtfix c
  have hsplit : ∑ P ∈ Fixf, f P = ∑ P ∈ Fixf \ Finset.univ.image Pt, f P + ∑ c, f (Pt c) := by
    rw [← Finset.sum_sdiff himgsub, Finset.sum_image fun c _ c' _ h => hPtinj h]
  have hrest : (Fixf \ Finset.univ.image Pt).card = 1 := by
    have hF : Fixf.card = Fintype.card k + 1 := by
      rw [← hcardFix, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hI : (Finset.univ.image Pt).card = Fintype.card k := by
      rw [Finset.card_image_of_injective _ hPtinj, Finset.card_univ]
    have h := Finset.card_sdiff_add_card_eq_card himgsub
    omega
  rw [hclass, hsplit]
  constructor
  · have h1 : Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) * dirGoodCount g v ≤
        ∑ c, f (Pt c) := by
      unfold dirGoodCount
      rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs with hc
      · rw [mul_one, hgood c hc]
      · exact Nat.zero_le _
    exact h1.trans (Nat.le_add_left _ _)
  · have h1 : ∑ P ∈ Fixf \ Finset.univ.image Pt, f P ≤
        Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) := by
      calc _ ≤ ∑ P ∈ Fixf \ Finset.univ.image Pt,
            Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :=
            Finset.sum_le_sum fun P hP => hfle P (Finset.mem_sdiff.mp hP).1
        _ = _ := by rw [Finset.sum_const, hrest, one_smul]
    have h2 : ∑ c, f (Pt c) ≤
        Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) * (dirGoodCount g v + dirBadCount g v) := by
      unfold dirGoodCount dirBadCount
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : ∀ i, Irreducible (g i + C c * v)
      · rw [if_pos hc, hgood c hc]
        exact Nat.le_mul_of_pos_right _ (by omega)
      · by_cases hs : (∏ i, (g i + C c * v)).Separable
        · rw [hzero c hs hc]
          exact Nat.zero_le _
        · rw [if_neg hc, if_pos hs, zero_add, mul_one]
          exact hfle _ (hPtfix c)
    rw [mul_add_one]
    omega

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_frobenius_class_count
