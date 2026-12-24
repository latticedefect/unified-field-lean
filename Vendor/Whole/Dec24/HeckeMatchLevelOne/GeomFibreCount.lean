import Vendor.Whole.Dec24.HeckeMatchLevelOne.LevelOnePlaces
import Vendor.Nov07.HeckeMatch
import Vendor.Whole.Dec15.CdData.HeBridge
import Vendor.Whole.Dec23.DeuringBridge.DeuringFrobenius
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet

/-!
# HeckeMatch's geometric fibre count at level one

HeckeMatch's input `GeomFibreCount` (G) says that the `ℓ`-column of the Fermat tree's supersingular Hecke matrix
`ssHeckeMatrixC` at the place of a curve `E` counts the order-`ℓ` subgroups `D` of `E` by the place of `E/D`. The Fermat
tree states the level-one column in another form: the entry `(y, x)` is the number of order-`ℓ` subgroups of `E_x` that
are kernels of a rational dual pair `E_x → E_y` (`ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`).

* `DualPairCount`: the Fermat tree's level-one column count, as a statement.
* `exists_dualPair_of_j_eq`, `j_eq_of_dualPair_ker_eq`: a dual pair `E → V` of degree `ℓ` can be moved to any `E'` with
  `j(E') = j(V)`, and two dual pairs of degree `ℓ` out of `E` with one kernel have targets with one `j`.
* `geomFibreCount_one_of_dualPairCount`: (G) at level one from the Fermat tree's count.
* `sum_ssHeckeMatrixC_one_col_of_geomFibreCount`, `sum_ssHeckeMatrixC_one_col_of_dualPairCount`: from (G) at level one,
  or from the Fermat tree's count, every column of the level-one supersingular `ℓ`-Hecke matrix sums to `ℓ + 1`.
* `ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount`: HeckeMatch's `ℓ ≠ q'` matrix match from
  (G) alone, with the coset input (L4) supplied.
* `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount`, `..._of_dualPairCount`: the `ℓ`-part of the
  Fermat tree's level-one Čerednik–Drinfeld matching, for every matching `Φ` with its curve clause, from (G) at level
  one or from the Fermat tree's count.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve HeckeMatch

namespace RH.HeckeMatchLevelOne

section Curves

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

omit [IsAlgClosed κ] [DecidableEq κ] in
/-- Equal curves have equal `j`, whatever the instances. -/
theorem j_congr {W₁ W₂ : WeierstrassCurve κ} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h
  rfl

/-- **A map with kernel of prime order `ℓ ≠ char κ` is not zero.** If `ψ = 0`, the kernel is all of `E`, which then has
`ℓ` points and one subgroup of order `ℓ`, against the `ℓ + 1` of `natCard_addSubgroup_eq_prime_vendored`. -/
theorem ne_zero_of_natCard_ker (E : WeierstrassCurve κ) [E.IsElliptic] {E' : WeierstrassCurve κ} (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓκ : (ℓ : κ) ≠ 0) (ψ : E.toAffine.Point →+ E'.toAffine.Point) (hker : Nat.card ψ.ker = ℓ) :
    ψ ≠ 0 := by
  rintro rfl
  have htop : (0 : E.toAffine.Point →+ E'.toAffine.Point).ker = ⊤ := by
    ext P
    simp
  rw [htop, AddSubgroup.card_top] at hker
  have hfin : Finite E.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [hker]; exact hℓ.ne_zero)
  have h1 := natCard_addSubgroup_eq_prime_vendored E ℓ hℓ hℓκ
  have hS : Finite {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} :=
    Nat.finite_of_card_ne_zero (by rw [h1]; omega)
  have hsub : Subsingleton {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} :=
    ⟨fun D₁ D₂ => Subtype.ext ((AddSubgroup.eq_top_of_card_eq D₁.1 (D₁.2.trans hker.symm)).trans
      (AddSubgroup.eq_top_of_card_eq D₂.1 (D₂.2.trans hker.symm)).symm)⟩
  have h2 := Finite.card_le_one_iff_subsingleton.2 hsub
  have := hℓ.two_le
  omega

/-- **A dual pair moves to a curve with the target's `j`.** If `φ : E → V`, `φ' : V → E` are rational with
`φ' ∘ φ = n`, `φ ∘ φ' = n`, and `j(E') = j(V)`, then there is a rational dual pair `E → E'` of degree `n` with the
kernel of `φ`. On the proof path: an order-`ℓ` subgroup counted by HeckeMatch's (G) is counted by the Fermat tree's
dual-pair count. -/
theorem exists_dualPair_of_j_eq {E V : WeierstrassCurve κ} [E.IsElliptic] [V.IsElliptic] (E' : WeierstrassCurve κ)
    [E'.IsElliptic] (n : ℕ) (φ : E.toAffine.Point →+ V.toAffine.Point)
    (hφ : φ ∈ WeierstrassCurve.rationalHomSet κ E V) (φ' : V.toAffine.Point →+ E.toAffine.Point)
    (hφ' : φ' ∈ WeierstrassCurve.rationalHomSet κ V E) (h1 : φ'.comp φ = n • AddMonoidHom.id _)
    (h2 : φ.comp φ' = n • AddMonoidHom.id _) (hj : V.j = E'.j) :
    ∃ ψ : E.toAffine.Point →+ E'.toAffine.Point, ψ ∈ WeierstrassCurve.rationalHomSet κ E E' ∧
      ∃ ψ' : E'.toAffine.Point →+ E.toAffine.Point, ψ' ∈ WeierstrassCurve.rationalHomSet κ E' E ∧
        ψ.ker = φ.ker ∧ ψ'.comp ψ = n • AddMonoidHom.id _ ∧ ψ.comp ψ' = n • AddMonoidHom.id _ := by
  obtain ⟨e, he, he'⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq V E' hj
  refine ⟨e.toAddMonoidHom.comp φ, WeierstrassCurve.comp_mem_rationalHomSet κ E V E' hφ he,
    φ'.comp e.symm.toAddMonoidHom, WeierstrassCurve.comp_mem_rationalHomSet κ E' V E he' hφ', ?_, ?_, ?_⟩
  · ext P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    show e (φ P) = 0 ↔ φ P = 0
    exact ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩
  · ext P
    have h := DFunLike.congr_fun h1 P
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_smul, Pi.smul_apply,
      AddMonoidHom.id_apply] at h
    show φ' (e.symm (e (φ P))) = n • P
    rw [AddEquiv.symm_apply_apply, h]
  · ext P
    have h := DFunLike.congr_fun h2 (e.symm P)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_smul, Pi.smul_apply,
      AddMonoidHom.id_apply] at h
    show e (φ (φ' (e.symm P))) = n • P
    rw [h, map_nsmul, AddEquiv.apply_symm_apply]

/-- **Two dual pairs of degree `ℓ` out of `E` with one kernel have targets with one `j`.** If `ψ : E → E'` and
`φ : E → V` are rational dual pairs of prime degree `ℓ ≠ char κ` with `ker ψ = ker φ`, each factors through the other
(`exists_comp_eq_of_dualPair_vendored`); the factors are inverse (`ψ`, `φ` are onto), so `V` is a change of variables
of `E'` (the Fermat tree's `exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet`) and `j(V) = j(E')`. On the proof
path: a subgroup counted by the Fermat tree's dual-pair count lies in the fibre of HeckeMatch's (G). -/
theorem j_eq_of_dualPair_ker_eq (q' : ℕ) [Fact q'.Prime] [CharP κ q'] {E E' V : WeierstrassCurve κ} [E.IsElliptic]
    [E'.IsElliptic] [V.IsElliptic] (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓq' : ℓ ≠ q')
    (ψ : E.toAffine.Point →+ E'.toAffine.Point) (hψ : ψ ∈ WeierstrassCurve.rationalHomSet κ E E')
    (ψ' : E'.toAffine.Point →+ E.toAffine.Point) (hψ' : ψ' ∈ WeierstrassCurve.rationalHomSet κ E' E)
    (h1 : ψ'.comp ψ = ℓ • AddMonoidHom.id _) (h2 : ψ.comp ψ' = ℓ • AddMonoidHom.id _)
    (φ : E.toAffine.Point →+ V.toAffine.Point) (hφ : φ ∈ WeierstrassCurve.rationalHomSet κ E V)
    (φ' : V.toAffine.Point →+ E.toAffine.Point) (hφ' : φ' ∈ WeierstrassCurve.rationalHomSet κ V E)
    (h1' : φ'.comp φ = ℓ • AddMonoidHom.id _) (h2' : φ.comp φ' = ℓ • AddMonoidHom.id _)
    (hker : ψ.ker = φ.ker) (hcard : Nat.card ψ.ker = ℓ) : V.j = E'.j := by
  have hq'ℓ : ¬ q' ∣ ℓ := fun h => hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ).mp h).symm
  have hℓκ : (ℓ : κ) ≠ 0 := fun h => hq'ℓ ((CharP.cast_eq_zero_iff κ q' ℓ).mp h)
  obtain ⟨ρ, hρ, hρeq⟩ := exists_comp_eq_of_dualPair_vendored q' ψ hψ ψ' hψ' ℓ hq'ℓ h1 h2 φ hφ
    (fun P hP => AddMonoidHom.mem_ker.mp (by rw [← hker]; exact hP))
  obtain ⟨ρ', hρ', hρ'eq⟩ := exists_comp_eq_of_dualPair_vendored q' φ hφ φ' hφ' ℓ hq'ℓ h1' h2' ψ hψ
    (fun P hP => AddMonoidHom.mem_ker.mp (by rw [hker]; exact hP))
  have hψ0 : ψ ≠ 0 := ne_zero_of_natCard_ker E ℓ hℓ hℓκ ψ hcard
  have hφ0 : φ ≠ 0 := ne_zero_of_natCard_ker E ℓ hℓ hℓκ φ (by rw [← hker]; exact hcard)
  have hψs := WeierstrassCurve.surjective_of_mem_rationalHomSet κ hψ hψ0
  have hφs := WeierstrassCurve.surjective_of_mem_rationalHomSet κ hφ hφ0
  have hid1 : ρ'.comp ρ = AddMonoidHom.id _ := by
    ext P
    obtain ⟨P₀, rfl⟩ := hψs P
    show ρ' (ρ (ψ P₀)) = ψ P₀
    have e1 : ρ (ψ P₀) = φ P₀ := (DFunLike.congr_fun hρeq P₀).symm
    have e2 : ρ' (φ P₀) = ψ P₀ := (DFunLike.congr_fun hρ'eq P₀).symm
    rw [e1, e2]
  have hid2 : ρ.comp ρ' = AddMonoidHom.id _ := by
    ext P
    obtain ⟨P₀, rfl⟩ := hφs P
    show ρ (ρ' (φ P₀)) = φ P₀
    have e1 : ρ' (φ P₀) = ψ P₀ := (DFunLike.congr_fun hρ'eq P₀).symm
    have e2 : ρ (ψ P₀) = φ P₀ := (DFunLike.congr_fun hρeq P₀).symm
    rw [e1, e2]
  obtain ⟨γ, hγ⟩ := WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet κ E' V ρ hρ ρ' hρ'
    hid1 hid2
  rw [← j_congr hγ, WeierstrassCurve.variableChange_j]

end Curves

section LevelOne

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **The Fermat tree's level-one column count, as a statement.** For level-one supersingular places `x`, `y` and curves
`E_x`, `E_y` with those `j`-values, the entry `(y, x)` of `ssHeckeMatrixC q' κ 1 ℓ` is the number of order-`ℓ` subgroups
of `E_x` that are the kernel of a rational dual pair `E_x → E_y` of degree `ℓ`. It is the conclusion of the Fermat tree's
`ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair` at fixed `q'`, `κ`, `ℓ`. -/
def DualPairCount (q' : ℕ) (κ : Type) [Field κ] [DecidableEq κ] (ℓ : ℕ) [NeZero ℓ]
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) : Prop :=
  ∀ (x y : ↥(ssPlaces q' 1 κ)) (E_x E_y : WeierstrassCurve κ) [E_x.IsElliptic] [E_y.IsElliptic],
    E_x.j = (x.1).evalAt (jGeomGen κ 1) → E_y.j = (y.1).evalAt (jGeomGen κ 1) →
    ssHeckeMatrixC q' κ 1 ℓ hα hβ y x =
      (Nat.card {C : AddSubgroup (E_x.baseChange κ).toAffine.Point //
        Nat.card C = ℓ ∧ ∃ ψ ∈ WeierstrassCurve.rationalHomSet κ E_x E_y,
          ∃ ψ' ∈ WeierstrassCurve.rationalHomSet κ E_y E_x,
            ψ.ker = C ∧ ψ'.comp ψ = ℓ • AddMonoidHom.id _ ∧ ψ.comp ψ' = ℓ • AddMonoidHom.id _} : ℤ)

/-- **HeckeMatch's geometric fibre count (G) at level one, from the Fermat tree's level-one count.** If the column of
`ssHeckeMatrixC q' κ 1 ℓ` counts dual-pair kernels (`DualPairCount`), then it counts the order-`ℓ` subgroups `D` of `E`
by the place of `E/D` (`GeomFibreCount q' κ 1 ℓ`): the two sets of subgroups are equal, by `exists_dualPair_of_j_eq` one
way and `j_eq_of_dualPair_ker_eq` the other. On the proof path: it joins HeckeMatch's (G), the input `hG` of its
`ℓ ≠ q'` match and of the glued genus doors, to the Fermat tree's
`ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`, which gives `DualPairCount` when `κ` is
algebraic over `𝔽_{q'}`. -/
theorem geomFibreCount_one_of_dualPairCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] (ℓ : ℕ) [Fact ℓ.Prime]
    [NeZero ℓ] (hℓq' : ℓ ≠ q') (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral) (hcount : DualPairCount q' κ ℓ hα hβ) :
    GeomFibreCount q' κ 1 ℓ hα hβ := by
  classical
  intro E _ C _ hCN x hx Q g hg y
  have hℓ : ℓ.Prime := Fact.out
  have hxj : x.1.evalAt (jGeomGen κ 1) = E.j := evalAt_jGeomGen_of_eq_comap_moduliPlace_one E C hCN x.1 hx
  have hmap1 : ∀ D, Nat.card (C.map (Q D).φ) = 1 := fun D => by
    rw [AddSubgroup.eq_bot_of_card_eq C hCN, AddSubgroup.map_bot, AddSubgroup.card_bot]
  have hgj : ∀ D, haveI := (Q D).ell; (g D).1.evalAt (jGeomGen κ 1) = (Q D).V.j := fun D => by
    have := (Q D).ell
    exact evalAt_jGeomGen_of_eq_comap_moduliPlace_one (Q D).V (C.map (Q D).φ) (hmap1 D) (g D).1 (hg D)
  obtain ⟨E_y, hEyell, hEy⟩ : ∃ (E_y : WeierstrassCurve κ) (_ : E_y.IsElliptic),
      E_y.j = y.1.evalAt (jGeomGen κ 1) :=
    ⟨WeierstrassCurve.ofJ _, inferInstance, WeierstrassCurve.ofJ_j _⟩
  have := hEyell
  have fwd : ∀ D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ}, g D = y →
      ∃ ψ : E.toAffine.Point →+ E_y.toAffine.Point, ψ ∈ WeierstrassCurve.rationalHomSet κ E E_y ∧
        ∃ ψ' : E_y.toAffine.Point →+ E.toAffine.Point, ψ' ∈ WeierstrassCurve.rationalHomSet κ E_y E ∧
          ψ.ker = D.1 ∧ ψ'.comp ψ = ℓ • AddMonoidHom.id _ ∧ ψ.comp ψ' = ℓ • AddMonoidHom.id _ := by
    intro D hD
    have := (Q D).ell
    have hj : (Q D).V.j = E_y.j := by rw [← hgj D, hD, hEy]
    obtain ⟨ψ, hψ, ψ', hψ', hker, h1, h2⟩ := exists_dualPair_of_j_eq E_y ℓ (Q D).φ (Q D).mem (Q D).φ' (Q D).mem'
      (Q D).comp_left (Q D).comp_right hj
    exact ⟨ψ, hψ, ψ', hψ', hker.trans (Q D).ker_eq, h1, h2⟩
  have bwd : ∀ (C' : AddSubgroup E.toAffine.Point) (hC' : Nat.card C' = ℓ),
      (∃ ψ : E.toAffine.Point →+ E_y.toAffine.Point, ψ ∈ WeierstrassCurve.rationalHomSet κ E E_y ∧
        ∃ ψ' : E_y.toAffine.Point →+ E.toAffine.Point, ψ' ∈ WeierstrassCurve.rationalHomSet κ E_y E ∧
          ψ.ker = C' ∧ ψ'.comp ψ = ℓ • AddMonoidHom.id _ ∧ ψ.comp ψ' = ℓ • AddMonoidHom.id _) →
      g ⟨C', hC'⟩ = y := by
    rintro C' hC' ⟨ψ, hψ, ψ', hψ', hker, h1, h2⟩
    have := (Q ⟨C', hC'⟩).ell
    have hj : (Q ⟨C', hC'⟩).V.j = E_y.j :=
      j_eq_of_dualPair_ker_eq q' ℓ hℓ hℓq' ψ hψ ψ' hψ' h1 h2 (Q ⟨C', hC'⟩).φ (Q ⟨C', hC'⟩).mem
        (Q ⟨C', hC'⟩).φ' (Q ⟨C', hC'⟩).mem' (Q ⟨C', hC'⟩).comp_left (Q ⟨C', hC'⟩).comp_right
        (hker.trans (Q ⟨C', hC'⟩).ker_eq.symm) (by rw [hker]; exact hC')
    exact Subtype.ext (ssPlace_eq_of_evalAt_jGeomGen_eq q' (g ⟨C', hC'⟩).2 y.2 (by rw [hgj, hj, hEy]))
  rw [hcount x y E E_y hxj.symm hEy]
  congr 1
  refine Nat.card_congr
    { toFun := fun C' => ⟨⟨C'.1, C'.2.1⟩, bwd C'.1 C'.2.1 C'.2.2⟩
      invFun := fun D => ⟨D.1.1, D.1.2, fwd D.1 D.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The columns of the level-one supersingular `ℓ`-Hecke matrix sum to `ℓ + 1`, from (G).** With HeckeMatch's
geometric fibre count at level one, the column of `ssHeckeMatrixC q' κ 1 ℓ` at every supersingular place `x` sums to
`ℓ + 1`: take `E` with `j(E) = x(j)`, the Fermat tree's quotients `E → E/D` for the `ℓ + 1` subgroups `D` of order `ℓ`
(`WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq`), and the supersingular place of each `E/D`; the
fibres of `D ↦ place of E/D` partition the subgroups. On the proof path: it is the row-sum leg of the Brandt facts
(`RH.FLTRamanujan.Levels.ssHeckeMatrixC_col_sum`) from the moduli count in place of the toric part of `J₀(p)`. -/
theorem sum_ssHeckeMatrixC_one_col_of_geomFibreCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] [Fintype ↥(ssPlaces q' 1 κ)] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (hℓq' : ℓ ≠ q') (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (hG : GeomFibreCount q' κ 1 ℓ hα hβ) (x : ↥(ssPlaces q' 1 κ)) :
    ∑ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = (ℓ : ℤ) + 1 := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hq'ℓ : ¬ q' ∣ ℓ := fun h => hℓq' ((Nat.prime_dvd_prime_iff_eq (Fact.out : q'.Prime) hℓ).mp h).symm
  have hℓκ : (ℓ : κ) ≠ 0 := fun h => hq'ℓ ((CharP.cast_eq_zero_iff κ q' ℓ).mp h)
  obtain ⟨E, hEell, hEj⟩ : ∃ (E : WeierstrassCurve κ) (_ : E.IsElliptic), E.j = x.1.evalAt (jGeomGen κ 1) :=
    ⟨WeierstrassCurve.ofJ _, inferInstance, WeierstrassCurve.ofJ_j _⟩
  have := hEell
  have hssE : ∀ P : E.toAffine.Point, q' • P = 0 → P = 0 := (mem_ssJSet_iff.mp x.2.2.2) E hEj
  have hx := eq_comap_moduliPlace_one_of_j_eq q' x.2 E hEj ⊥ (AddSubgroup.card_bot)
  have hfinD : ∀ D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ},
      (D.1 : Set E.toAffine.Point).Finite := by
    intro D
    have : Finite D.1 := Nat.finite_of_card_ne_zero (by rw [D.2]; exact hℓ.ne_zero)
    exact Set.toFinite _
  have hQex := fun D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} =>
    WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq q' E E hssE (AddMonoidHom.id _) D.1 (hfinD D)
  choose V hVE φ hφ φ' hφ' hker hUP hc1 hc2 hKI using hQex
  let Q : (D : {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ}) → IsogQuot E D.1 ℓ := fun D =>
    { V := V D, ell := hVE D, φ := φ D, mem := hφ D, φ' := φ' D, mem' := hφ' D, ker_eq := hker D,
      comp_left := (hc1 D).trans (congrArg (· • AddMonoidHom.id _) D.2)
      comp_right := (hc2 D).trans (congrArg (· • AddMonoidHom.id _) D.2) }
  have hgex : ∀ D, ∃ z : ↥(ssPlaces q' 1 κ), z.1.toValuationSubring =
      resVS κ 1 (Q D).V ((⊥ : AddSubgroup E.toAffine.Point).map (Q D).φ) := by
    intro D
    have := (Q D).ell
    have hφ0 : (Q D).φ ≠ 0 := ne_zero_of_natCard_ker E ℓ hℓ hℓκ (Q D).φ (by rw [(Q D).ker_eq]; exact D.2)
    have hssV : (Q D).V.j ∈ ssJSet q' κ :=
      RH.CdData.mem_ssJSet_of_isogeny q' E (Q D).V hssE (Q D).φ (Q D).mem hφ0
    obtain ⟨z, hz, hzval, -⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one q' (Q D).V hssV
      ((⊥ : AddSubgroup E.toAffine.Point).map (Q D).φ) (by rw [AddSubgroup.map_bot, AddSubgroup.card_bot])
    exact ⟨⟨z, hz⟩, hzval⟩
  choose g hg using hgex
  have hcol : ∀ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = (Nat.card {D // g D = y} : ℤ) :=
    fun y => hG E ⊥ inferInstance AddSubgroup.card_bot x hx Q g hg y
  have h1 := natCard_addSubgroup_eq_prime_vendored E ℓ hℓ hℓκ
  have : Finite {D : AddSubgroup E.toAffine.Point // Nat.card D = ℓ} :=
    Nat.finite_of_card_ne_zero (by rw [h1]; omega)
  have hsum : ∑ y, Nat.card {D // g D = y} = ℓ + 1 := by
    rw [← h1, ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Finset.sum_congr rfl fun y _ => hcol y, ← Nat.cast_sum, hsum, Nat.cast_add, Nat.cast_one]

/-- **The column sums `ℓ + 1` from the Fermat tree's level-one count.** `sum_ssHeckeMatrixC_one_col_of_geomFibreCount`
with (G) from `geomFibreCount_one_of_dualPairCount`. On the proof path: the row-sum leg of the Brandt facts rests on the
Fermat tree's `ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair` in place of the toric part of `J₀(p)`. -/
theorem sum_ssHeckeMatrixC_one_col_of_dualPairCount (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ]
    [Algebra.IsAlgebraic (ZMod q') κ] [Fintype ↥(ssPlaces q' 1 κ)] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ]
    (hℓq' : ℓ ≠ q') (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (hcount : DualPairCount q' κ ℓ hα hβ) (x : ↥(ssPlaces q' 1 κ)) :
    ∑ y, ssHeckeMatrixC q' κ 1 ℓ hα hβ y x = (ℓ : ℤ) + 1 :=
  sum_ssHeckeMatrixC_one_col_of_geomFibreCount q' ℓ hℓq' hα hβ
    (geomFibreCount_one_of_dualPairCount q' ℓ hℓq' hα hβ hcount) x

end LevelOne

section Match

/-- **HeckeMatch's `ℓ ≠ q'` match from (G) alone.** The statement
`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`, with the geometric fibre count `hG` as its one
hypothesis beyond its binders: the coset input (L4) is `exists_primeHeckeSet_injective_cosets_vendored`. On the proof
path: the matrix statement follows from (G), with (L4) supplied. -/
theorem ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (N : ℕ) [NeZero N] (hq'N : ¬ q' ∣ N)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = N)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' N κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic] (χ : X₁.toAffine.Point →+ W.toAffine.Point),
        χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (N : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (N : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = N →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ N W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ N)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N)
    (hα : (heckeAlphaC κ N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ N ℓ).toRingHom.IsIntegral)
    (hG : GeomFibreCount q' κ N ℓ hα hβ)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ N ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom_vendored q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁
    hθ₁ hθ₁Λ N hq'N m hm₁ hmN hm R hR hRN e he ℓ hℓq' hℓN hα hβ
    (exists_primeHeckeSet_injective_cosets_vendored q' hdef Λ₁ hΛ₁ N m hm₁ hmN R hR ℓ Fact.out hℓq' hℓN) hG i j

/-- **The `ℓ`-part of the Fermat tree's level-one Čerednik–Drinfeld matching, from its curve clause and (G).** For a
matching `Φ : ClassSet ≃ ssPlaces q' 1 κ` with the curve clause of the Fermat tree's statement
`CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring` (every `W` with
`j(W) = Φ(x)(j)` receives an isogeny from `X₁` with kernel ideal in the class `x`), and HeckeMatch's (G) at level one,
the supersingular `ℓ`-Hecke matrix re-indexed by `Φ` is the class-set Hecke matrix of `primeHeckeSet Λ₁ ℓ`. The
curve clause gives HeckeMatch's `he` at `m = 1`, `R = Λ₁` (`RH.CdData.he_of_matching`, with
`RH.CdBalance.conjByFiniteIdele_one`). On the proof path: the second
conjunct of the Fermat tree's matching statement follows from its first and (G), for every such `Φ`. -/
theorem ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (Φ : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 κ))
    (hΦ : ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic], W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
        ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W, χ ≠ 0 ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' (WeierstrassCurve.kernelIdealSet κ X₁ W χ) =
            star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (hG : GeomFibreCount q' κ 1 ℓ hα hβ)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer Λ₁)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (Φ i) (Φ j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ₁) (primeHeckeSet Λ₁ ℓ) i j := by
  have hΛo : IsOrder Λ₁ := hΛ₁.isOrder
  have hconj : Submodule.conjByFiniteIdele Λ₁ 1 = Λ₁ := RH.CdBalance.conjByFiniteIdele_one Λ₁ hΛo.fg hΛo.spanTop
  have hm₁ := RH.CdBalance.one_mem_finiteAdeleBox hΛo
  have hmN : ((1 : ℕ) : ℚ) • (((1 : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)⁻¹ :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁ := by
    rw [inv_one, Nat.cast_one, one_smul]
    exact hm₁
  have hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ 1) := by rw [hconj]; exact hΛ₁
  have hR : Λ₁ = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ 1 := by rw [hconj, inf_idem]
  have hRN : Λ₁.toAddSubgroup.relIndex Λ₁.toAddSubgroup = 1 := AddSubgroup.relIndex_self _
  have hq'1 : ¬ q' ∣ 1 := (Fact.out : q'.Prime).not_dvd_one
  have hℓ1 : ¬ ℓ ∣ 1 := (Fact.out : ℓ.Prime).not_dvd_one
  refine ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁
    hθ₁ hθ₁Λ 1 hq'1 1 hm₁ hmN hm Λ₁ hR hRN Φ ?_ ℓ hℓq' hℓ1 hα hβ hG i j
  intro x W _ χ hχ hχ0 d hd W' _ ψ hψ ψ' hψ' h1 h2 hd' hcyc hcard
  rw [mul_one] at hd'
  exact RH.CdData.he_of_matching q' X₁ hss Λ₁ hΛ₁ θ₁ Φ hΦ x W χ hχ hχ0 d hd W' ψ hψ ψ' hψ' h1 h2 hd' hcyc hcard

/-- **The `ℓ`-part of the level-one Čerednik–Drinfeld matching from its curve clause and the Fermat tree's level-one
count.** `ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount` with (G) from
`geomFibreCount_one_of_dualPairCount`. On the proof path: the Hecke half of the Fermat tree's matching statement follows
from its class-set half and `ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`. -/
theorem ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_dualPairCount
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (Φ : ClassSet (Submodule.finiteIdeleStabilizer Λ₁) ≃ ↥(ssPlaces q' 1 κ))
    (hΦ : ∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic], W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
        ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W, χ ≠ 0 ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' (WeierstrassCurve.kernelIdealSet κ X₁ W χ) =
            star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (hcount : DualPairCount q' κ ℓ hα hβ)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer Λ₁)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (Φ i) (Φ j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ₁) (primeHeckeSet Λ₁ ℓ) i j :=
  ssHeckeMatrixC_matching_eq_classSetHeckeMatrix_of_geomFibreCount q' X₁ hss a b hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ Φ hΦ ℓ
    hℓq' hα hβ (geomFibreCount_one_of_dualPairCount q' ℓ hℓq' hα hβ hcount) i j

end Match

end RH.HeckeMatchLevelOne
