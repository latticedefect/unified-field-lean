import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.TwistedWeil
import Vendor.Whole.Jan01.PrimeTuples.DirLift

/-!
# The twisted Weil bound on the cover along a direction `v`, for every `Q`

Part C of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` (Tom, 2027-01-01: "now do characteristic p ≤ n").
Let `k` be a finite field with `Q` elements, `K = k̄`, `M = dirCover k g v` the splitting field of `∏ᵢ (gᵢ(X) + t·v(X))` over
`K(t)`, `ψ` a Frobenius lift of `t ↦ t^Q` with `ψ(ρ) = ρ^Q` on the roots, and `τ` in the Galois group. The twisted count
`N_τ = #{W : ψ^* W = τ W}` is `Q + 1` up to `2 g_M √Q` (`dir_twisted_weil`), for every `Q`.

The proof is `TwistedWeil.twisted_weil` with the family `gᵢ + t` replaced by `gᵢ + t·v`; its two general steps are used as they
are:
* `N_τ = #Fix(φ^*)` for `φ = ψ ∘ τ`, again a Frobenius endomorphism (`ChebotarevTwisted`);
* **the model** (`TwistedWeil.descent`): `μ = φ⁻¹ ∘ (·)^Q` is `τ⁻¹` on the roots, and Galois descent writes every root as a
  `K`-combination of finitely many `s` in the span of the roots with `φ s = s^Q`;
* **Weil on the model** (`TwistedWeil.weil_of_model`): `t` and `S` generate `M` over `K` (`DirLift.dirCover_induction`), and
  `S` is integral over `k⟮t⟯`.

The one change is the integrality of the roots over `k⟮t⟯`. Each `ρᵢₐ` is a root of `P = gᵢ + t·v ∈ k⟮t⟯[X]`, and `P ≠ 0`
because its image in `M[X]` is `∏ₐ (X − ρᵢₐ)`, which is monic (`dir_root_isIntegral`). No hypothesis on `gᵢ` or on the degree
of `v` enters.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace DirWeil

omit [Fintype k] in
/-- **The roots of `gᵢ + t·v` are integral over `k⟮t⟯`.** `ρᵢₐ` is a root of `gᵢ + t·v ∈ k⟮t⟯[X]`, which is nonzero: its
image in `M[X]` is the monic `∏ₐ (X − ρᵢₐ)`. -/
theorem dir_root_isIntegral {m n : ℕ} (g : Fin m → k[X]) (v : k[X]) (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (i : Fin m) (a : Fin n) :
    IsIntegral (IntermediateField.adjoin k
      ({algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X} : Set (dirCover k g v))) (ρ i a) := by
  set t : dirCover k g v := algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X with ht
  let T := IntermediateField.adjoin k ({t} : Set (dirCover k g v))
  have hkKM : ∀ c : k, algebraMap k (dirCover k g v) c =
      algebraMap (Kbar k) (dirCover k g v) (algebraMap k (Kbar k) c) := fun c => rfl
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Kbar k) (A := dirCover k g v) hkKM
  have hcomp : (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).comp (constMap k) =
      algebraMap k (dirCover k g v) := by
    ext c
    simp only [RingHom.comp_apply, constMap]
    rw [← IsScalarTower.algebraMap_apply, hkKM]
  have hkT : (algebraMap T (dirCover k g v)).comp (algebraMap k T) = algebraMap k (dirCover k g v) :=
    (IsScalarTower.algebraMap_eq k T (dirCover k g v)).symm
  let P : T[X] := (g i).map (algebraMap k T) +
    C ⟨t, IntermediateField.mem_adjoin_simple_self k t⟩ * v.map (algebraMap k T)
  have hPmap : P.map (algebraMap T (dirCover k g v)) = ∏ b, (X - C (ρ i b)) := by
    rw [← hρ i, DirLift.dirFactor_map, hcomp]
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C, hkT]
    rfl
  refine IsAlgebraic.isIntegral ⟨P, ?_, ?_⟩
  · intro hP
    have h := hPmap
    rw [hP, Polynomial.map_zero] at h
    exact (monic_prod_of_monic _ _ (fun b _ => monic_X_sub_C (ρ i b))).ne_zero h.symm
  · rw [← eval_map_algebraMap, hPmap]
    exact FrobeniusLift.eval_prod_X_sub_C_self _ a

end DirWeil

open TwistedWeil DirWeil

/-- **The twisted Weil bound on the cover along `v`, for every `Q = #k`.** For `τ` in the Galois group of `M / K(t)`,
`M = dirCover k g v`, and `ψ` a Frobenius lift of `t ↦ t^Q` with `ψ(ρ) = ρ^Q` on the roots, the twisted count
`N_τ = #{W : ψ^* W = τ W}` is `Q + 1` up to `2 g_M √Q`. -/
theorem dir_twisted_weil {m n : ℕ} (g : Fin m → k[X]) (v : k[X])
    [IsGalois (RatFunc (Kbar k)) (dirCover k g v)] [AlgebraicCurve.IsCurveOver (Kbar k) (dirCover k g v)]
    (hfg : ∃ s : Finset (dirCover k g v), IntermediateField.adjoin (Kbar k) (s : Set (dirCover k g v)) = ⊤)
    (ρ : Fin m → Fin n → dirCover k g v)
    (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
    (ψ : dirCover k g v →ₐ[Kbar k] dirCover k g v) (hψi : ψ.toRingHom.IsIntegral)
    (hψF : AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) ψ)
    (hψ : ∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (dirCover k g v) x) =
        algebraMap (RatFunc (Kbar k)) (dirCover k g v) (frobRat k x))
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k)
    (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :
    |(dirTwistedCount ψ hψi τ : ℝ) - (Fintype.card k + 1)| ≤
      2 * AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) * Real.sqrt (Fintype.card k) := by
  classical
  have hkKM : ∀ c : k, algebraMap k (dirCover k g v) c =
      algebraMap (Kbar k) (dirCover k g v) (algebraMap k (Kbar k) c) := fun c => rfl
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Kbar k) (A := dirCover k g v) hkKM
  -- the twist `φ = ψ ∘ τ`: `N_τ = #Fix(φ^*)`
  let τK : dirCover k g v ≃ₐ[Kbar k] dirCover k g v := τ.restrictScalars (Kbar k)
  let φ : dirCover k g v →ₐ[Kbar k] dirCover k g v :=
    ψ.comp (τK : dirCover k g v →ₐ[Kbar k] dirCover k g v)
  have hφi : φ.toRingHom.IsIntegral := comp_algEquiv_isIntegral ψ hψi τK
  have hφF : AlgebraicCurve.IsFrobeniusEndo (Fintype.card k) φ := isFrobeniusEndo_comp_algEquiv hψF τK
  have hcount : dirTwistedCount ψ hψi τ =
      Nat.card (Function.fixedPoints (AlgebraicCurve.Place.restrictAlong φ hφi)) := by
    unfold dirTwistedCount
    rw [fixedPoints_restrictAlong_comp_algEquiv ψ hψi τK hφi]
  -- `t`, transcendental, with `φ t = t^Q`
  set t : dirCover k g v := algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X with ht
  have htr : Transcendental (Kbar k) t :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Kbar k)) (dirCover k g v)).injective).mpr
      RatFunc.transcendental_X
  have hφt : φ t = t ^ Fintype.card k := by
    show ψ (τ (algebraMap (RatFunc (Kbar k)) (dirCover k g v) RatFunc.X)) = _
    rw [τ.commutes, hψ, frobRat_X, map_pow]
  -- the roots, permuted by the Galois group
  have hroot : ∀ i a,
      ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).eval (ρ i a) = 0 := by
    intro i a
    rw [hρ i]
    exact FrobeniusLift.eval_prod_X_sub_C_self _ a
  have hperm : ∀ (σ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) i a, ∃ b, σ (ρ i a) = ρ i b := by
    intro σ i a
    have h0 : ((dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v))).eval
        (σ (ρ i a)) = 0 := by
      rw [eval_map_algebraMap]
      have := Polynomial.aeval_algHom_apply
        (σ : dirCover k g v →ₐ[RatFunc (Kbar k)] dirCover k g v) (ρ i a) (dirFactor k g v i)
      rw [show σ (ρ i a) = (σ : dirCover k g v →ₐ[RatFunc (Kbar k)] dirCover k g v) (ρ i a) from rfl,
        this, ← eval_map_algebraMap, hroot, map_zero]
    rw [hρ i, eval_prod] at h0
    obtain ⟨b, -, hb⟩ := Finset.prod_eq_zero_iff.mp h0
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hb
    exact ⟨b, hb⟩
  let R : Finset (dirCover k g v) := Finset.univ.image (fun p : Fin m × Fin n => ρ p.1 p.2)
  have hmemR : ∀ r, r ∈ R ↔ ∃ i a, ρ i a = r := by
    intro r
    simp [R]
  have hπR : ∀ r ∈ R, τ.symm r ∈ R := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    obtain ⟨b, hb⟩ := hperm τ.symm i a
    exact (hmemR _).mpr ⟨i, b, hb.symm⟩
  have hd : 0 < orderOf τ := orderOf_pos τ
  have hπd : ∀ r ∈ R, (⇑τ.symm)^[orderOf τ] r = r := by
    intro r _
    rw [← AlgEquiv.coe_pow, ← AlgEquiv.aut_inv, inv_pow, pow_orderOf_eq_one, inv_one, AlgEquiv.one_apply]
  have hφπ : ∀ r ∈ R, φ (τ.symm r) = r ^ Fintype.card k := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    show ψ (τ (τ.symm (ρ i a))) = _
    rw [AlgEquiv.apply_symm_apply, hψρ]
  -- descent: finitely many `s` with `φ s = s^Q` span the roots
  obtain ⟨S, hSφ, hSspan, hRS⟩ := descent (F := k) (K := Kbar k) (M := dirCover k g v) φ hφF R
    (⇑τ.symm) hπR (orderOf τ) hd hπd hφπ
  -- the roots, hence `S`, are integral over `k⟮t⟯`
  have hRint : ∀ r ∈ (R : Set (dirCover k g v)),
      IsIntegral (IntermediateField.adjoin k ({t} : Set (dirCover k g v))) r := by
    intro r hr
    obtain ⟨i, a, rfl⟩ := (hmemR r).mp hr
    exact dir_root_isIntegral g v ρ hρ i a
  have hSint : ∀ s ∈ S, IsIntegral (IntermediateField.adjoin k ({t} : Set (dirCover k g v))) s :=
    fun s hs => isIntegral_of_mem_span (K := Kbar k) _ _ hRint (hSspan s hs)
  -- `t` and `S` generate `M` over `K`
  have hgen : IntermediateField.adjoin (Kbar k) (insert t (S : Set (dirCover k g v))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine DirLift.dirCover_induction g v ρ hρ
      (fun y => y ∈ IntermediateField.adjoin (Kbar k) (insert t (S : Set (dirCover k g v)))) ?_ ?_ ?_ ?_ y
    · intro x
      exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)))) (DirLift.dir_algebraMap_mem_adjoin_X g v x)
    · intro i a
      have hle : Submodule.span (Kbar k) (S : Set (dirCover k g v)) ≤
          (IntermediateField.adjoin (Kbar k) (insert t (S : Set (dirCover k g v)))).toSubalgebra.toSubmodule :=
        Submodule.span_le.mpr (fun s hs => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hs))
      exact hle (hRS _ ((hmemR _).mpr ⟨i, a, rfl⟩))
    · intro x y hx hy
      exact add_mem hx hy
    · intro x y hx hy
      exact mul_mem hx hy
  rw [hcount]
  exact weil_of_model φ hφi t htr hφt S hSφ hSint hgen

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_twisted_weil
