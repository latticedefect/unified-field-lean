import Vendor.Whole.Jan01.PrimeTuples.LineCover
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_RationalFunctionField_eq_placeOfPoint_or_eq_placeInfty
import Vendor.FLT.Theorems.Thm_AlgebraicCurve_RationalFunctionField_ord_placeOfPoint_algebraMap

/-!
# The genus of the family's cover: `2 g(M) ≤ (m²n + 1) [M : K(t)]`

For a finite field `k` of characteristic `p`, `K = k̄`, monic `gᵢ ∈ k[X]` of degree `n < p` and `M` the splitting field of
`∏ᵢ (gᵢ(X) + t)` over `K(t)` (`familyCover`), `2 g(M) ≤ (m²n + 1) [M : K(t)]` (`RH.PrimeTuples.genus_familyCover_le`).

Proof. Riemann–Hurwitz over the line (`LineCover.riemannHurwitz_line`): `2g − 2 = −2N + Σ_W (e_W − 1)`, `N = [M : K(t)]`.
* Tame: an element of `Gal(M/K(t))` of prime order `p` moves no root (its orbits on the `≤ n < p` roots of each `gᵢ + t`
  have order dividing `p`), so is `1`; by Cauchy `p ∤ N`, and `e_W ∣ N` (`not_dvd_finrank`).
* Over `t = c` with every `gᵢ + c` separable, `e_W = 1`: the roots of `gᵢ + t` lie in `O_W`; an element of the stabilizer
  of `W` keeps residues (`apply_mem_and_residue_eq`) and permutes the roots of each `gᵢ + t`; two roots with one residue
  would give a square factor of `gᵢ + c` (`not_separable_map_of_isRoot`); so it fixes every root and is `1`
  (`ramificationIndex_eq_one_of_separable`).
* `gᵢ + c` is inseparable only at `c = −gᵢ(β)`, `gᵢ'(β) = 0`, and `gᵢ' ≠ 0` (`p > n`): at most `m (n − 1)` points
  (`badSet`). Over each of them and over `∞`, `Σ_{W | v} (e_W − 1) ≤ Σ_{W | v} e_W f_W = N`.
So `2g ≤ 2 − 2N + (m(n − 1) + 1) N ≤ (m²n + 1) N`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial AlgebraicCurve
open scoped Pointwise

namespace RH.PrimeTuples.GenusBound

open LineCover

/-- Two roots `a ≠ b` of `q` over a domain with `φ a = φ b` give the square factor `(X − φ a)²` of `q.map φ`. -/
theorem not_separable_map_of_isRoot {R L : Type*} [CommRing R] [IsDomain R] [Field L] (φ : R →+* L)
    (q : R[X]) {a b : R} (hab : a ≠ b) (ha : q.IsRoot a) (hb : q.IsRoot b) (hφ : φ a = φ b) :
    ¬ (q.map φ).Separable := by
  intro hs
  have h1 : (X - C a) * (q /ₘ (X - C a)) = q := mul_divByMonic_eq_iff_isRoot.mpr ha
  have hb' : (q /ₘ (X - C a)).IsRoot b := by
    have h := hb
    rw [← h1, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  have h2 : (X - C b) * ((q /ₘ (X - C a)) /ₘ (X - C b)) = q /ₘ (X - C a) :=
    mul_divByMonic_eq_iff_isRoot.mpr hb'
  have hq : q.map φ = (X - C (φ a)) * (X - C (φ a)) * (((q /ₘ (X - C a)) /ₘ (X - C b)).map φ) := by
    conv_lhs => rw [← h1, ← h2]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, ← hφ]
    ring
  exact Polynomial.not_isUnit_X_sub_C _ (hs.squarefree _ ⟨_, hq⟩)

section Residue

variable {K M : Type*} [Field K] [Field M] [Algebra K M] (W : Place K M)

theorem mem_maximalIdeal_of_ord {y : M} (hy : y ∈ W.toValuationSubring) (h : y = 0 ∨ 0 < W.ord y) :
    (⟨y, hy⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal W.toValuationSubring := by
  by_cases hy0 : y = 0
  · subst hy0
    exact (IsLocalRing.maximalIdeal W.toValuationSubring).zero_mem
  · exact (Place.mem_maximalIdeal_iff_ord_pos W hy0 hy).mpr (h.resolve_left hy0)

/-- An automorphism fixing the place `W` keeps `O_W` and the residues at `W`. -/
theorem apply_mem_and_residue_eq (hW : W.IsRational) (σ : M ≃ₐ[K] M)
    (hσ : SemilinearAut.ofAlgAut σ • W = W) {x : M} (hx : x ∈ W.toValuationSubring) :
    ∃ hσx : σ x ∈ W.toValuationSubring,
      IsLocalRing.residue W.toValuationSubring ⟨σ x, hσx⟩ =
        IsLocalRing.residue W.toValuationSubring ⟨x, hx⟩ := by
  have hO : SemilinearAut.ofAlgAut σ • W.toValuationSubring = W.toValuationSubring := by
    rw [← SemilinearAut.smul_toValuationSubring, hσ]
  have hmem : ∀ y ∈ W.toValuationSubring, σ y ∈ W.toValuationSubring := by
    intro y hy
    have h := ValuationSubring.smul_mem_pointwise_smul (SemilinearAut.ofAlgAut σ) y
      W.toValuationSubring hy
    rw [hO, SemilinearAut.ofAlgAut_smul] at h
    exact h
  have hord : ∀ y : M, W.ord (σ y) = W.ord y := by
    intro y
    have h := SemilinearAut.ord_smul (SemilinearAut.ofAlgAut σ) W y
    rw [hσ, SemilinearAut.ofAlgAut_smul] at h
    exact h
  refine ⟨hmem x hx, ?_⟩
  obtain ⟨a, ha⟩ := hW (IsLocalRing.residue W.toValuationSubring ⟨x, hx⟩)
  have hα : algebraMap K M a ∈ W.toValuationSubring := W.algebraMap_mem' a
  have hxa : x - algebraMap K M a ∈ W.toValuationSubring := sub_mem hx hα
  have hσxa : σ x - algebraMap K M a ∈ W.toValuationSubring := sub_mem (hmem x hx) hα
  have h1 : (⟨x - algebraMap K M a, hxa⟩ : W.toValuationSubring) ∈
      IsLocalRing.maximalIdeal W.toValuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hsub : (⟨x - algebraMap K M a, hxa⟩ : W.toValuationSubring) =
        ⟨x, hx⟩ - algebraMap K W.toValuationSubring a := rfl
    rw [hsub, map_sub, ← ha, sub_eq_zero]
    rfl
  have h2 : (⟨σ x - algebraMap K M a, hσxa⟩ : W.toValuationSubring) ∈
      IsLocalRing.maximalIdeal W.toValuationSubring := by
    apply mem_maximalIdeal_of_ord
    have hsx : σ x - algebraMap K M a = σ (x - algebraMap K M a) := by
      rw [map_sub, AlgEquiv.commutes]
    rw [hsx, hord]
    rcases eq_or_ne (x - algebraMap K M a) 0 with h0 | h0
    · left
      rw [h0, map_zero]
    · right
      exact (Place.mem_maximalIdeal_iff_ord_pos W h0 hxa).mp h1
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hdiff : (⟨σ x, hmem x hx⟩ : W.toValuationSubring) - ⟨x, hx⟩ =
      ⟨σ x - algebraMap K M a, hσxa⟩ - ⟨x - algebraMap K M a, hxa⟩ := by
    apply Subtype.ext
    show σ x - x = (σ x - algebraMap K M a) - (x - algebraMap K M a)
    ring
  rw [hdiff]
  exact Ideal.sub_mem _ h2 h1

/-- Over the point `t = c` of the line, `t ∈ O_W` and its residue is `c`. -/
theorem residue_X_of_restrict_eq [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [Algebra.IsIntegral (RatFunc K) M] (c : K)
    (hW : W.restrict (RatFunc K) = RationalFunctionField.placeOfPoint K c) :
    ∃ ht : algebraMap (RatFunc K) M RatFunc.X ∈ W.toValuationSubring,
      IsLocalRing.residue W.toValuationSubring ⟨_, ht⟩ = algebraMap K W.ResidueField c := by
  set y : M := algebraMap (RatFunc K) M (algebraMap K[X] (RatFunc K) (X - C c)) with hy
  have hyx : y = algebraMap (RatFunc K) M RatFunc.X - algebraMap K M c := by
    rw [hy, map_sub, RatFunc.algebraMap_X, map_sub,
      IsScalarTower.algebraMap_apply K (RatFunc K) M c]
    congr 2
  have hq : (X - C c : K[X]) ≠ 0 := X_sub_C_ne_zero c
  have hy0 : y ≠ 0 := by
    rw [hy]
    exact (_root_.map_ne_zero _).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hq)
  have hord : 0 < W.ord y := by
    rw [hy, W.ord_restrict, hW, RationalFunctionField.ord_placeOfPoint_algebraMap c hq,
      rootMultiplicity_X_sub_C_self]
    have := W.ramificationIndex_pos (F := RatFunc K)
    push_cast
    omega
  have hymem : y ∈ W.toValuationSubring :=
    (P2M.Dup.AlgebraicCurve.Place.mem_iff_ord_nonneg W hy0).mpr hord.le
  have ht : algebraMap (RatFunc K) M RatFunc.X ∈ W.toValuationSubring := by
    have h : algebraMap (RatFunc K) M RatFunc.X = y + algebraMap K M c := by
      rw [hyx]
      ring
    rw [h]
    exact add_mem hymem (W.algebraMap_mem' c)
  refine ⟨ht, ?_⟩
  have hmax : (⟨y, hymem⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ :=
    (Place.mem_maximalIdeal_iff_ord_pos W hy0 hymem).mpr hord
  have hsplit : (⟨_, ht⟩ : W.toValuationSubring) =
      ⟨y, hymem⟩ + algebraMap K W.toValuationSubring c := by
    apply Subtype.ext
    show algebraMap (RatFunc K) M RatFunc.X = y + algebraMap K M c
    rw [hyx]
    ring
  rw [hsplit, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr hmax, zero_add]
  rfl

end Residue

section Family

variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem familyFactor_monic {n : ℕ} (hn : 1 ≤ n) (g : Fin m → k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (i : Fin m) : (familyFactor k g i).Monic := by
  unfold familyFactor
  have hm : ((g i).map (constMap k)).Monic := (hg i).1.map _
  refine hm.add_of_left ?_
  calc degree (C (RatFunc.X : RatFunc (Kbar k))) ≤ 0 := degree_C_le
    _ < degree ((g i).map (constMap k)) := by
      rw [(hg i).1.degree_map, degree_eq_natDegree (hg i).1.ne_zero, (hg i).2]
      exact_mod_cast (show 0 < n by omega)

theorem familyFactor_natDegree {n : ℕ} (g : Fin m → k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (i : Fin m) :
    (familyFactor k g i).natDegree = n := by
  unfold familyFactor
  rw [natDegree_add_C, (hg i).1.natDegree_map, (hg i).2]

/-- Every root of `∏ᵢ (gᵢ + t)` is a root of some `gᵢ + t`. -/
theorem exists_factor_root (g : Fin m → k[X]) {α : familyCover k g}
    (hα : α ∈ (familyPoly k g).rootSet (familyCover k g)) :
    ∃ i, aeval α (familyFactor k g i) = 0 := by
  rw [mem_rootSet'] at hα
  have h : aeval α (∏ i, familyFactor k g i) = 0 := hα.2
  rw [map_prod] at h
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  exact ⟨i, hi⟩

/-- An element of `Gal(M/K(t))` fixing every root of `∏ᵢ (gᵢ + t)` is `1`. -/
theorem eq_one_of_forall_root (g : Fin m → k[X])
    (σ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (h : ∀ α ∈ (familyPoly k g).rootSet (familyCover k g), σ α = α) : σ = 1 := by
  have hφ := AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet (familyPoly k g))
    (φ₁ := (σ : familyCover k g →ₐ[RatFunc (Kbar k)] familyCover k g))
    (φ₂ := AlgHom.id (RatFunc (Kbar k)) (familyCover k g)) (fun x hx => h x hx)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hφ x

open Classical in
/-- The points `c = −gᵢ(β)`, `gᵢ'(β) = 0`: where some `gᵢ + c` can be inseparable. -/
def badSet (g : Fin m → k[X]) : Finset (Kbar k) :=
  Finset.univ.biUnion fun i => (derivative ((g i).map (algebraMap k (Kbar k)))).roots.toFinset.image
    fun β => -((g i).map (algebraMap k (Kbar k))).eval β

variable (g : Fin m → k[X]) (W : Place (Kbar k) (familyCover k g))
  (ht : algebraMap (RatFunc (Kbar k)) (familyCover k g) RatFunc.X ∈ W.toValuationSubring)

/-- `gᵢ + t` with coefficients in `O_W`. -/
def liftFactor (i : Fin m) : W.toValuationSubring[X] :=
  (g i).map ((algebraMap (Kbar k) W.toValuationSubring).comp (algebraMap k (Kbar k))) +
    C ⟨_, ht⟩

theorem map_subtype_liftFactor (i : Fin m) :
    (liftFactor g W ht i).map W.toValuationSubring.subtype =
      (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) := by
  unfold liftFactor familyFactor
  have hf : W.toValuationSubring.subtype.comp
      ((algebraMap (Kbar k) W.toValuationSubring).comp (algebraMap k (Kbar k))) =
      (algebraMap (RatFunc (Kbar k)) (familyCover k g)).comp (constMap k) := by
    ext a
    show algebraMap (Kbar k) (familyCover k g) (algebraMap k (Kbar k) a) =
      algebraMap (RatFunc (Kbar k)) (familyCover k g)
        (algebraMap (Kbar k) (RatFunc (Kbar k)) (algebraMap k (Kbar k) a))
    exact IsScalarTower.algebraMap_apply _ _ _ _
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, map_C, map_C,
    hf]
  rfl

theorem map_residue_liftFactor (c : Kbar k)
    (hc : IsLocalRing.residue W.toValuationSubring ⟨_, ht⟩ = algebraMap (Kbar k) W.ResidueField c)
    (i : Fin m) :
    (liftFactor g W ht i).map (IsLocalRing.residue W.toValuationSubring) =
      ((g i).map (algebraMap k (Kbar k)) + C c).map (algebraMap (Kbar k) W.ResidueField) := by
  unfold liftFactor
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, map_C, map_C,
    hc]
  rfl

variable {n : ℕ} (hn : 1 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)

include hn hg ht in
/-- The roots of `gᵢ + t` lie in `O_W` when `t` does. -/
theorem root_mem (i : Fin m) {α : familyCover k g} (hα : aeval α (familyFactor k g i) = 0) :
    α ∈ W.toValuationSubring := by
  apply Place.mem_of_eval_monic_eq_zero W ((familyFactor_monic hn g hg i).map _)
  · intro d
    rw [← map_subtype_liftFactor g W ht i, coeff_map]
    exact (coeff (liftFactor g W ht i) d).2
  · rw [eval_map, ← aeval_def]
    exact hα

theorem isRoot_liftFactor (i : Fin m) {α : familyCover k g}
    (hα : aeval α (familyFactor k g i) = 0) (hmem : α ∈ W.toValuationSubring) :
    (liftFactor g W ht i).IsRoot ⟨α, hmem⟩ := by
  have h : W.toValuationSubring.subtype ((liftFactor g W ht i).eval ⟨α, hmem⟩) = 0 := by
    rw [← Polynomial.eval₂_at_apply, ← eval_map, map_subtype_liftFactor, eval_map, ← aeval_def]
    exact hα
  exact Subtype.ext h

attribute [local instance] placeAction

omit ht in
include hn hg in
/-- Over `t = c` with every `gᵢ + c` separable, the stabilizer of `W` is trivial. -/
theorem eq_one_of_mem_stabilizer [IsCurveOver (Kbar k) (familyCover k g)] (c : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c)
    (hsep : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c).Separable)
    (σ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (hσ : SemilinearAut.ofAlgAut (σ.restrictScalars (Kbar k)) • W = W) : σ = 1 := by
  classical
  obtain ⟨ht, hc⟩ := residue_X_of_restrict_eq W c hW
  have hrat : W.IsRational := Place.isRational_of_isAlgClosed W
  apply eq_one_of_forall_root g σ
  intro α hα
  obtain ⟨i, hi⟩ := exists_factor_root g hα
  have hmem := root_mem g W ht hn hg i hi
  have hσi : aeval (σ α) (familyFactor k g i) = 0 := by
    rw [Polynomial.aeval_algHom_apply σ α, hi, map_zero]
  obtain ⟨hσmem, hres⟩ := apply_mem_and_residue_eq W hrat (σ.restrictScalars (Kbar k)) hσ hmem
  by_contra hne
  apply not_separable_map_of_isRoot (IsLocalRing.residue W.toValuationSubring) (liftFactor g W ht i)
    (a := ⟨σ α, hσmem⟩) (b := ⟨α, hmem⟩) (fun h => hne (congrArg Subtype.val h))
    (isRoot_liftFactor g W ht i hσi hσmem) (isRoot_liftFactor g W ht i hi hmem) hres
  rw [map_residue_liftFactor g W ht c hc i]
  exact (hsep i).map

omit ht in
include hn hg in
/-- **Unramified over the good points.** Over `t = c` with every `gᵢ + c` separable, `e_W = 1`. -/
theorem ramificationIndex_eq_one_of_separable [IsGalois (RatFunc (Kbar k)) (familyCover k g)]
    [IsCurveOver (Kbar k) (familyCover k g)] (c : Kbar k)
    (hW : W.restrict (RatFunc (Kbar k)) = RationalFunctionField.placeOfPoint (Kbar k) c)
    (hsep : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c).Separable) :
    W.ramificationIndex (RatFunc (Kbar k)) = 1 := by
  rw [← card_stabilizer_eq (K := Kbar k) (E := RatFunc (Kbar k)) W
    (IsCurveOver.deg_eq_one_of_isAlgClosed W), Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  exact eq_one_of_mem_stabilizer g W hn hg c hW hsep σ (MulAction.mem_stabilizer_iff.mp hσ)

omit W ht in
include hn hg in
/-- An element of prime order `p > n` of `Gal(M/K(t))` is `1`: its orbits on the `≤ n` roots of each `gᵢ + t` are points. -/
theorem eq_one_of_orderOf_eq {p : ℕ} (hp : p.Prime) (hnp : n < p)
    (σ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) (hσ : orderOf σ = p) : σ = 1 := by
  classical
  apply eq_one_of_forall_root g σ
  intro α hα
  obtain ⟨i, hi⟩ := exists_factor_root g hα
  set Q := (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) with hQ
  have hQ0 : Q ≠ 0 := ((familyFactor_monic hn g hg i).map _).ne_zero
  have hS : Q.roots.toFinset.card ≤ n := by
    calc Q.roots.toFinset.card ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := card_roots' Q
      _ = n := by rw [hQ, (familyFactor_monic hn g hg i).natDegree_map, familyFactor_natDegree g hg i]
  have hmemS : ∀ z : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g,
      z α ∈ Q.roots.toFinset := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQ, eval_map, ← aeval_def,
      Polynomial.aeval_algHom_apply z α, hi, map_zero]
  have horb : MulAction.orbit (Subgroup.zpowers σ) α ⊆ (Q.roots.toFinset : Set (familyCover k g)) := by
    rintro _ ⟨z, rfl⟩
    exact hmemS z.1
  have hdvd : (MulAction.orbit (Subgroup.zpowers σ) α).ncard ∣ p := by
    rw [← MulAction.index_stabilizer, ← hσ, ← Nat.card_zpowers]
    exact Subgroup.index_dvd_card _
  have hle : (MulAction.orbit (Subgroup.zpowers σ) α).ncard ≤ n :=
    (Set.ncard_le_ncard horb).trans (by rw [Set.ncard_coe_finset]; exact hS)
  have h1 : (MulAction.orbit (Subgroup.zpowers σ) α).ncard = 1 := by
    rcases (Nat.dvd_prime hp).mp hdvd with h | h
    · exact h
    · omega
  obtain ⟨β, hβ⟩ := Set.ncard_eq_one.mp h1
  have hα' : α ∈ MulAction.orbit (Subgroup.zpowers σ) α := MulAction.mem_orbit_self α
  have hσα : σ α ∈ MulAction.orbit (Subgroup.zpowers σ) α :=
    ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
  rw [hβ] at hα' hσα
  exact (Set.mem_singleton_iff.mp hσα).trans (Set.mem_singleton_iff.mp hα').symm

omit W ht in
include hn hg in
/-- **Tame.** `p ∤ [M : K(t)]` for a prime `p > n` (Cauchy). -/
theorem not_dvd_finrank [IsGalois (RatFunc (Kbar k)) (familyCover k g)] {p : ℕ} (hp : p.Prime)
    (hnp : n < p) : ¬ p ∣ Module.finrank (RatFunc (Kbar k)) (familyCover k g) := by
  intro h
  haveI := Fact.mk hp
  rw [← IsGalois.card_aut_eq_finrank] at h
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p h
  have h1 := eq_one_of_orderOf_eq g hn hg hp hnp σ hσ
  rw [h1, orderOf_one] at hσ
  exact hp.one_lt.ne hσ

omit W ht in
include hn hg in
theorem derivative_ne_zero {p : ℕ} [CharP (Kbar k) p] (hnp : n < p) (i : Fin m) :
    derivative ((g i).map (algebraMap k (Kbar k))) ≠ 0 := by
  intro h0
  have hc := congrArg (fun q => coeff q (n - 1)) h0
  rw [coeff_derivative, coeff_zero, Nat.sub_add_cancel hn] at hc
  have h1 : ((g i).map (algebraMap k (Kbar k))).coeff n = 1 := by
    rw [coeff_map, ← (hg i).2, (hg i).1.coeff_natDegree, map_one]
  rw [h1, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hn, CharP.cast_eq_zero_iff (Kbar k) p] at hc
  exact absurd (Nat.le_of_dvd (by omega) hc) (by omega)

omit W ht in
include hn hg in
theorem mem_badSet_of_not_separable {p : ℕ} [CharP (Kbar k) p] (hnp : n < p) (c : Kbar k)
    (i : Fin m) (h : ¬ ((g i).map (algebraMap k (Kbar k)) + C c).Separable) : c ∈ badSet g := by
  classical
  have hG' := derivative_ne_zero g hn hg hnp i
  unfold badSet
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [Polynomial.separable_def, derivative_add, derivative_C, add_zero,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := Kbar k) (K := Kbar k)] at h
  push_neg at h
  obtain ⟨β, h1, h2⟩ := h
  simp only [coe_aeval_eq_eval, eval_add, eval_C] at h1 h2
  rw [Finset.mem_image]
  refine ⟨β, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hG', IsRoot.def]
    exact h2
  · linear_combination -h1

omit W ht hn in
include hg in
theorem card_badSet_le : (badSet g).card ≤ m * (n - 1) := by
  classical
  unfold badSet
  calc _ ≤ ∑ i : Fin m, ((derivative ((g i).map (algebraMap k (Kbar k)))).roots.toFinset.image
          fun β => -((g i).map (algebraMap k (Kbar k))).eval β).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, (n - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc _ ≤ _ := Finset.card_image_le
          _ ≤ _ := Multiset.toFinset_card_le _
          _ ≤ _ := card_roots' _
          _ ≤ _ := natDegree_derivative_le _
          _ = n - 1 := by rw [(hg i).1.natDegree_map, (hg i).2]
    _ = m * (n - 1) := by simp

end Family

end RH.PrimeTuples.GenusBound

namespace RH.PrimeTuples

open Polynomial AlgebraicCurve LineCover GenusBound

variable {k : Type} [Field k] [Fintype k]

/-- **The genus of the family's cover.** For monic `gᵢ ∈ k[X]` of degree `n`, `1 ≤ n < char k`, the splitting field `M` of
`∏ᵢ (gᵢ(X) + t)` over `k̄(t)` has `2 g(M) ≤ (m²n + 1) [M : k̄(t)]`. -/
theorem genus_familyCover_le {m n : ℕ} (hn : 1 ≤ n) (g : Fin m → k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hinj : Function.Injective g) (hp : n < ringChar k)
    [IsGalois (RatFunc (Kbar k)) (familyCover k g)] [AlgebraicCurve.IsCurveOver (Kbar k) (familyCover k g)]
    (hfg : ∃ s : Finset (familyCover k g), IntermediateField.adjoin (Kbar k) (s : Set (familyCover k g)) = ⊤) :
    2 * AlgebraicCurve.genusFF (Kbar k) (familyCover k g) ≤
      (m ^ 2 * n + 1) * Module.finrank (RatFunc (Kbar k)) (familyCover k g) := by
  classical
  set p := ringChar k with hpdef
  haveI hchark : CharP k p := ringChar.charP k
  have hpprime : p.Prime := by
    rcases CharP.char_is_prime_or_zero k p with h | h
    · exact h
    · omega
  haveI : CharP (Kbar k) p := charP_of_injective_algebraMap (algebraMap k (Kbar k)).injective p
  set N := Module.finrank (RatFunc (Kbar k)) (familyCover k g) with hN
  -- tame
  have htame : ∀ W : Place (Kbar k) (familyCover k g),
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℕ) : familyCover k g) ≠ 0 := by
    intro W h0
    have hdvd := ramificationIndex_dvd_finrank (K := Kbar k) (E := RatFunc (Kbar k)) W
      (IsCurveOver.deg_eq_one_of_isAlgClosed W)
    have hK0 : ((W.ramificationIndex (RatFunc (Kbar k)) : ℕ) : Kbar k) = 0 := by
      apply (algebraMap (Kbar k) (familyCover k g)).injective
      rw [map_natCast, map_zero]
      exact h0
    rw [CharP.cast_eq_zero_iff (Kbar k) p] at hK0
    exact not_dvd_finrank g hn hg hpprime hp (hK0.trans hdvd)
  have hRH := riemannHurwitz_line (Kbar k) (familyCover k g) htame
  rw [← hN] at hRH
  -- the ramification sits over `∞` and the bad points
  set Bad : Finset (Place (Kbar k) (RatFunc (Kbar k))) :=
    insert (RationalFunctionField.placeInfty (Kbar k))
      ((badSet g).image (RationalFunctionField.placeOfPoint (Kbar k))) with hBaddef
  have hsupp : Function.support (fun W : Place (Kbar k) (familyCover k g) =>
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ)) ⊆
      ↑(Bad.biUnion fun v => v.fiber (familyCover k g)) := by
    intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨W.restrict (RatFunc (Kbar k)), ?_, Place.restrict_mem_fiber W⟩
    rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_placeOfPoint_or_eq_placeInfty (Kbar k)
      (W.restrict (RatFunc (Kbar k))) with ⟨c, hc⟩ | hc
    · by_cases hcB : c ∈ badSet g
      · rw [hc]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcB)
      · exfalso
        apply hW
        have hsep : ∀ i, ((g i).map (algebraMap k (Kbar k)) + C c).Separable := by
          intro i
          by_contra hns
          exact hcB (mem_badSet_of_not_separable g hn hg hp c i hns)
        rw [ramificationIndex_eq_one_of_separable g W hn hg c hc hsep]
        simp
    · rw [hc]
      exact Finset.mem_insert_self _ _
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hRH
  have hdisj : (↑Bad : Set (Place (Kbar k) (RatFunc (Kbar k)))).PairwiseDisjoint
      (fun v => v.fiber (familyCover k g)) := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W hW hW'
    exact hvv' ((Place.mem_fiber.mp hW).symm.trans (Place.mem_fiber.mp hW'))
  rw [Finset.sum_biUnion hdisj] at hRH
  have hdeg : ∀ W : Place (Kbar k) (familyCover k g), W.deg = 1 :=
    IsCurveOver.deg_eq_one_of_isAlgClosed
  have hfib : ∀ v : Place (Kbar k) (RatFunc (Kbar k)),
      ∑ W ∈ v.fiber (familyCover k g),
        ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ) ≤ N := by
    intro v
    rw [hN, ← Place.sum_ramificationIndex_mul_inertiaDeg (K := Kbar k) (F := RatFunc (Kbar k))
      (F' := familyCover k g) v]
    apply Finset.sum_le_sum
    intro W _
    rw [hdeg W, inertiaDeg_eq_one_of_deg_eq_one W (hdeg W)]
    push_cast
    linarith
  have hsumle : ∑ v ∈ Bad, ∑ W ∈ v.fiber (familyCover k g),
      ((W.ramificationIndex (RatFunc (Kbar k)) : ℤ) - 1) * (W.deg : ℤ) ≤ (Bad.card : ℤ) * N := by
    calc _ ≤ ∑ _v ∈ Bad, (N : ℤ) := Finset.sum_le_sum fun v _ => hfib v
      _ = (Bad.card : ℤ) * N := by rw [Finset.sum_const, nsmul_eq_mul]
  have hBad : Bad.card ≤ m ^ 2 * n + 1 := by
    have h1 : Bad.card ≤ ((badSet g).image (RationalFunctionField.placeOfPoint (Kbar k))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 := Finset.card_image_le (s := badSet g) (f := RationalFunctionField.placeOfPoint (Kbar k))
    have h3 := card_badSet_le g hg
    have h4 : m * (n - 1) ≤ m ^ 2 * n := by
      calc m * (n - 1) ≤ m * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ m ^ 2 * n := by
          apply Nat.mul_le_mul_right
          rcases Nat.eq_zero_or_pos m with h | h
          · simp [h]
          · exact Nat.le_self_pow (by norm_num) m
    omega
  have hN1 : 1 ≤ N := Module.finrank_pos
  have hb : (Bad.card : ℤ) * N ≤ ((m ^ 2 * n + 1 : ℕ) : ℤ) * N := by
    exact_mod_cast Nat.mul_le_mul_right N hBad
  have hN1' : (1 : ℤ) ≤ N := by exact_mod_cast hN1
  have hfinal : ((2 * AlgebraicCurve.genusFF (Kbar k) (familyCover k g) : ℕ) : ℤ) ≤
      ((m ^ 2 * n + 1 : ℕ) : ℤ) * N := by
    push_cast at hb ⊢
    linarith [hRH, hsumle, hb, hN1']
  exact_mod_cast hfinal

end RH.PrimeTuples

#print axioms RH.PrimeTuples.genus_familyCover_le
