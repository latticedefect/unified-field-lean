import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.BrandtSteps
import Vendor.Whole.Dec24.PlaneJoins.GenusSteps
import Vendor.Whole.Dec24.PlaneJoins.IsogenyBoost
import Vendor.Whole.Dec24.HeckeMatchLevelOne.DegeneracyLegs
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_classSet_mk_eq_iff_nonempty_variableChange_of_kernelIdealSet
import Definitions.Def_RH_Thesis_Bridge167

/-!
# Brandt matrices at every prime: the supersingular locus, column sums, and three pictures of one count

Tom, 2026-12-24: "yeah I wouldn't just focus on 167 and brandt".

Everything here is stated for every prime `q`, every definite quaternion algebra `ℍ[ℚ, a, b]` ramified exactly at `q`
(and `∞`), and every maximal order `O` of it; `Lam1 41` at `q = 167` is a one-line corollary.

* **`classSet_ssPlaces`**: the class set of `O` is the set of level-one supersingular places of every algebraically closed
  `κ` algebraic over `𝔽_q`, with FLT's `ℓ`-Hecke matrix equal to the supersingular `ℓ`-Hecke matrix `ssHeckeMatrixC` for
  every prime `ℓ ≠ q`, and every class carried by a curve with an isogeny from Deuring's curve whose kernel ideal is the
  class's ideal (Deuring's `exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, then Čerednik–Drinfeld's
  `exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`). `lam1_41_classSet_ssPlaces'`: `q = 167`.
* **`classSetHecke_col_sum`**: every column of FLT's `ℓ`-Hecke matrix of `O` sums to `ℓ + 1`: each class has `ℓ + 1`
  sub-ideals at `ℓ` (through `classSet_ssPlaces` and `RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_dualPairCount`
  with FLT's level-one count; the integrality inputs are `RH.HeckeMatchLevelOne.heckeAlphaC_heckeBetaC_isIntegral`).
* **`three_counts`**: at every `q`, every maximal `O`, every prime `ℓ ≠ q`, for classes carried by curves `W`, `W'`: the
  Hecke entry of the class set is the number of sub-ideals `I_{xh}` in the class of `I_y` (`brandt_counts_ideals`), which
  is the number of order-`ℓ` subgroups of `W` that are kernels of a dual pair `W → W'`
  (`CerednikDrinfeld.natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet`); every nonzero
  isogeny of the count has a dual with heights adjoint (`curve_isog_adjoint`); classes are equal exactly when the curves
  are isomorphic (`CerednikDrinfeld.classSet_mk_eq_iff_nonempty_variableChange_of_kernelIdealSet`); and the degree change
  of one step of the common quotient at `ℓ` is `−log ℓ`, the rapidity of the boost (`step_degChange_boost`).
* **`not_bridge167`**: the tree's `RH.Thesis.Bridge167.Bridge167 S` has no instance for any `S`. Its field `hT2` asks
  FLT's 2-Hecke matrix to be `brandt167`; FLT's matrix has every column summing to `3` (`classSetHecke_col_sum`), while
  column `0` of `brandt167` sums to `2` (`brandt167` counts by rows: row `i` lists the `2`-neighbours of `ssJ i`). The
  correct statement has `brandt167 j i`.
* **`step_tables`**: one reading for the step tables of the tree, each at every prime: the rank-16 genus table counts
  Kneser steps (`nbr_eq_card_steps`); the Hurwitz order's one class has `p + 1` ideals of norm `p` per unit and `(p + 1)²`
  steps (`hurwitz_brandt`); and for every definite `ℍ[ℚ, a, b]` ramified at `q` and every maximal order, the Brandt
  entry counts sub-ideals and each column sums to `ℓ + 1`.

Not here: the split of a Kneser step of a general order maximal at `p` into a left and a right ideal of norm `p` (the
tree has `O/pO ≅ M₂(𝔽_p)` for no order but the Hurwitz order through `D₄`); the classes of an Eichler order of level
`N > 1` as supersingular places of level `N` (FLT's Čerednik–Drinfeld matching is stated at level one); and the
geometric fibre count `GeomFibreCount` at level `N > 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve

/-! ## 1. The class set of every maximal order is the supersingular locus -/

section Locus

variable (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (q : ℕ) [Fact q.Prime] [CharP κ q]
  [Algebra (ZMod q) κ] [Algebra.IsAlgebraic (ZMod q) κ]

/-- **The class set of a maximal order is the level-one supersingular locus**, at every prime `q`. -/
theorem classSet_ssPlaces {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b q) (O : Submodule ℤ ℍ[ℚ, a, b])
    (hO : IsMaximalOrder O) :
    ∃ (X₀ : WeierstrassCurve κ) (_ : X₀.IsElliptic) (θ : ↥(WeierstrassCurve.rationalEndSubring κ X₀) →+* ℍ[ℚ, a, b])
      (Φ : ClassSet (Submodule.finiteIdeleStabilizer O) ≃ ↥(ssPlaces q 1 κ)),
      (∀ P : X₀.toAffine.Point, q • P = 0 → P = 0) ∧ Function.Injective θ ∧ Set.range θ = (O : Set ℍ[ℚ, a, b]) ∧
      (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ) [W.IsElliptic],
          W.j = ((Φ (ClassSet.mk _ x)).1).evalAt (jGeomGen κ 1) →
          ∃ χ ∈ WeierstrassCurve.rationalHomSet κ X₀ W, χ ≠ 0 ∧
            ∃ d : (ℍ[ℚ, a, b])ˣ, θ '' (WeierstrassCurve.kernelIdealSet κ X₀ W χ) =
              star '' ((d • Submodule.ofFiniteIdele O x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b])) ∧
      ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → ℓ ≠ q →
        ∀ (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
          (i j : ClassSet (Submodule.finiteIdeleStabilizer O)),
          ssHeckeMatrixC q κ 1 ℓ hα hβ (Φ i) (Φ j) =
            classSetHeckeMatrix (Submodule.finiteIdeleStabilizer O) (primeHeckeSet O ℓ) i j := by
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := κ) q a b hdef O hO
  letI : Fintype (ClassSet (Submodule.finiteIdeleStabilizer O)) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder hdef.neg_left hdef.neg_right O hO.isOrder)
  letI : Fintype ↥(ssPlaces q 1 κ) := (ModularCurve.ssPlaces_finite q 1 κ).fintype
  obtain ⟨Φ, hcurve, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    q X₀ hss a b hdef O hO θ hθ hθΛ
  exact ⟨X₀, hX₀, θ, Φ, hss, hθ, hθΛ, fun x W _ hW => (hcurve x W hW).1, hΦ⟩

open RH.Thesis.Ricci.CMOrders in
/-- `q = 167`, `O = Lam1 41`. -/
theorem lam1_41_classSet_ssPlaces' [Fact (Nat.Prime 167)] [CharP κ 167] [Algebra (ZMod 167) κ]
    [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ Φ : ClassSet (Submodule.finiteIdeleStabilizer (Lam1 41)) ≃ ↥(ssPlaces 167 1 κ),
      ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → ℓ ≠ 167 →
        ∀ (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
          (i j : ClassSet (Submodule.finiteIdeleStabilizer (Lam1 41))),
          ssHeckeMatrixC 167 κ 1 ℓ hα hβ (Φ i) (Φ j) =
            classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 41)) (primeHeckeSet (Lam1 41) ℓ) i j := by
  obtain ⟨-, -, -, Φ, -, -, -, -, h⟩ := classSet_ssPlaces κ 167 hdef_lam1_41 (Lam1 41) RH.Order167.isMaximalOrder_Lam1_41
  exact ⟨Φ, h⟩

end Locus

/-- **Every column of the `ℓ`-Hecke matrix of a maximal order sums to `ℓ + 1`**, at every prime `q`. -/
theorem classSetHecke_col_sum (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (q : ℕ) [Fact q.Prime]
    [CharP κ q] [Algebra (ZMod q) κ] [Algebra.IsAlgebraic (ZMod q) κ] {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b q) (O : Submodule ℤ ℍ[ℚ, a, b])
    (hO : IsMaximalOrder O) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer O))] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓq : ℓ ≠ q) (j : ClassSet (Submodule.finiteIdeleStabilizer O)) :
    ∑ i, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer O) (primeHeckeSet O ℓ) i j = (ℓ : ℤ) + 1 := by
  have hℓ : ℓ.Prime := Fact.out
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨X₀, hX₀, θ, Φ, -, -, -, -, hΦ⟩ := classSet_ssPlaces κ q hdef O hO
  obtain ⟨hα, hβ⟩ := RH.HeckeMatchLevelOne.heckeAlphaC_heckeBetaC_isIntegral κ 1 ℓ
  letI : Fintype ↥(ssPlaces q 1 κ) := (ModularCurve.ssPlaces_finite q 1 κ).fintype
  have hcol := RH.HeckeMatchLevelOne.sum_ssHeckeMatrixC_one_col_of_dualPairCount (κ := κ) q ℓ hℓq hα hβ
    (fun x y Ex Ey _ _ hx hy =>
      ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair q ℓ hℓ hℓq hα hβ x y Ex Ey hx hy) (Φ j)
  rw [← hcol, ← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hΦ ℓ hℓ hℓq hα hβ i j]

/-! ## 2. Three pictures of one count -/

section Three

/-- **The Hecke entry, the sub-ideals, the isogenies.** At every prime `q`, for every maximal order `O`, every prime
`ℓ ≠ q`, and classes `mk x`, `mk y` carried by curves `W`, `W'` (isogenies from Deuring's curve `X₀` whose kernel ideals
are `d • I_x`, `d' • I_y`): the Hecke entry is the number of sub-ideals of `I_x` at `ℓ` in the class of `I_y`, which is
the number of order-`ℓ` subgroups of `W` that are kernels of dual pairs `W → W'`; every nonzero isogeny `W → W'` has a
dual (an `IsDualPair` of some degree `n > 0`); and one step of the common quotient at `ℓ` changes the degree by
`−log ℓ`. -/
theorem three_counts {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q : ℕ) [Fact q.Prime] [CharP κ q] [Algebra (ZMod q) κ] [Algebra.IsAlgebraic (ZMod q) κ]
    (X₀ : WeierstrassCurve κ) [X₀.IsElliptic] (hss : ∀ P : X₀.toAffine.Point, q • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q)
    (O : Submodule ℤ ℍ[ℚ, a, b]) (hO : IsMaximalOrder O)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ X₀) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθO : Set.range θ = (O : Set ℍ[ℚ, a, b]))
    (x y : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (W : WeierstrassCurve κ) [W.IsElliptic] (χ : X₀.toAffine.Point →+ W.toAffine.Point)
    (hχ : χ ∈ WeierstrassCurve.rationalHomSet κ X₀ W) (hχ0 : χ ≠ 0) (d : (ℍ[ℚ, a, b])ˣ)
    (hχK : θ '' (WeierstrassCurve.kernelIdealSet κ X₀ W χ) =
      star '' ((d • Submodule.ofFiniteIdele O x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (W' : WeierstrassCurve κ) [W'.IsElliptic] (χ' : X₀.toAffine.Point →+ W'.toAffine.Point)
    (hχ' : χ' ∈ WeierstrassCurve.rationalHomSet κ X₀ W') (hχ'0 : χ' ≠ 0) (d' : (ℍ[ℚ, a, b])ˣ)
    (hχ'K : θ '' (WeierstrassCurve.kernelIdealSet κ X₀ W' χ') =
      star '' ((d' • Submodule.ofFiniteIdele O y : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]))
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q) :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer O) (primeHeckeSet O ℓ)
        (ClassSet.mk (Submodule.finiteIdeleStabilizer O) y) (ClassSet.mk (Submodule.finiteIdeleStabilizer O) x) =
      Nat.card {J : Submodule ℤ ℍ[ℚ, a, b] //
        (∃ h ∈ primeHeckeSet O ℓ, J = Submodule.ofFiniteIdele O (x * h)) ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, J = d • Submodule.ofFiniteIdele O y} ∧
    Nat.card {J : Submodule ℤ ℍ[ℚ, a, b] //
        (∃ h ∈ primeHeckeSet O ℓ, J = Submodule.ofFiniteIdele O (x * h)) ∧
          ∃ e : (ℍ[ℚ, a, b])ˣ, J = e • Submodule.ofFiniteIdele O y} =
      Nat.card {C : AddSubgroup (W.baseChange κ).toAffine.Point //
        Nat.card C = ℓ ∧ ∃ ψ ∈ WeierstrassCurve.rationalHomSet κ W W', ∃ ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W,
          ψ.ker = C ∧ ψ'.comp ψ = ℓ • AddMonoidHom.id _ ∧ ψ.comp ψ' = ℓ • AddMonoidHom.id _} ∧
    (∀ ρ ∈ WeierstrassCurve.rationalHomSet κ W W', ρ ≠ 0 →
      ∃ σ ∈ WeierstrassCurve.rationalHomSet κ W' W, ∃ n : ℤ, 0 < n ∧ AddMonoidHom.IsDualPair ρ σ n) ∧
    (RH.BsdRank.commonQuotientMod hℓ 1).degChange = -Real.log ℓ := by
  refine ⟨brandt_counts_ideals hO.isOrder ℓ x y,
    natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet q X₀ hss a b hdef O hO θ hθ hθO
      x y W χ hχ hχ0 d hχK W' χ' hχ' hχ'0 d' hχ'K ℓ hℓ hℓq, fun ρ hρ hρ0 => ?_, ?_⟩
  · obtain ⟨σ, hσ, n, hn, hd, -⟩ := curve_isog_adjoint κ W W' hρ hρ0
    exact ⟨σ, hσ, n, hn, hd⟩
  · rw [(step_degChange_boost hℓ 1).1]
    push_cast
    ring

end Three

/-! ## 3. The tree's bridge at `167` has the transpose convention -/

section Bridge

open RH.Thesis.Ramanujan167

theorem brandt167_col_zero : ∑ i, brandt167 i 0 = 2 := by decide

/-- **No `Bridge167` exists.** For any order `S` with a `Bridge167 S`, `S` is maximal (Eichler of level one), so every
column of FLT's 2-Hecke matrix sums to `3`; the field `hT2` would make column `0` of `brandt167` sum to `3`, and it
sums to `2`. -/
theorem not_bridge167 {a b : ℚ} (S : Submodule ℤ ℍ[ℚ, a, b]) : IsEmpty (RH.Thesis.Bridge167.Bridge167 S) := by
  refine ⟨fun br => ?_⟩
  obtain ⟨Λ₁, Λ₂, h₁, -, hS, hN⟩ := br.hS
  have hle : S ≤ Λ₁ := by rw [hS]; exact inf_le_left
  have hge : Λ₁.toAddSubgroup ≤ S.toAddSubgroup := AddSubgroup.relIndex_eq_one.mp hN
  have hSΛ : S = Λ₁ := le_antisymm hle fun z hz => hge hz
  have hmax : IsMaximalOrder S := by rw [hSΛ]; exact h₁
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  letI := Classical.decEq (AlgebraicClosure (ZMod 167))
  letI : Fintype (ClassSet (Submodule.finiteIdeleStabilizer S)) := Fintype.ofEquiv _ br.e.symm
  have hcol := classSetHecke_col_sum (AlgebraicClosure (ZMod 167)) 167 br.hdef S hmax 2 (by norm_num)
    (br.e.symm 0)
  rw [← Equiv.sum_comp br.e.symm] at hcol
  simp only [br.hT2] at hcol
  rw [brandt167_col_zero] at hcol
  norm_num at hcol

end Bridge

/-! ## 4. The step tables of the tree, at every prime -/

section Tables

open Quaternion RH.QuaternionRung

/-- **The step tables of the tree, each at every prime.** The rank-16 genus table counts Kneser steps; the Hurwitz
order's one class has `p + 1` ideals of norm `p` per unit and its steps are the `(p + 1)²` isotropic lines; and for every
definite quaternion algebra ramified at a prime `q` and every maximal order, the Brandt entry counts sub-ideals and
every column sums to `ℓ + 1`. -/
theorem step_tables :
    (∀ {p : ℕ}, p.Prime → ∀ i j : Fin 2, (RH.GluedGenus.rank16 RH.D16Rung.genusNbr).nbr p i j =
      Nat.card {A' | A' ∈ StepNbrs p (RH.D16Rung.latA (RH.D16Rung.classGen i)) ∧ cls16 A' = j}) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = p} =
        Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} * (p + 1) ∧
      RH.ShtukaFamily.photonCount 4 p = (p + 1) * (p + 1)) ∧
    (∀ (q : ℕ) [Fact q.Prime] {a b : ℚ}, IsDefiniteRamifiedExactlyAt a b q → ∀ (O : Submodule ℤ ℍ[ℚ, a, b]),
      IsMaximalOrder O → ∀ [Fintype (ClassSet (Submodule.finiteIdeleStabilizer O))] (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q →
        (∀ x y, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer O) (primeHeckeSet O ℓ)
            (ClassSet.mk (Submodule.finiteIdeleStabilizer O) y) (ClassSet.mk (Submodule.finiteIdeleStabilizer O) x) =
          Nat.card {J : Submodule ℤ ℍ[ℚ, a, b] //
            (∃ h ∈ primeHeckeSet O ℓ, J = Submodule.ofFiniteIdele O (x * h)) ∧
              ∃ d : (ℍ[ℚ, a, b])ˣ, J = d • Submodule.ofFiniteIdele O y}) ∧
        ∀ j, ∑ i, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer O) (primeHeckeSet O ℓ) i j = (ℓ : ℤ) + 1) := by
  refine ⟨fun hp i j => nbr_eq_card_steps hp i j, fun p _ hp2 => ?_, fun q _ a b hdef O hO _ ℓ _ hℓq => ?_⟩
  · obtain ⟨-, h1, -, -, -, h2⟩ := hurwitz_brandt p hp2
    exact ⟨h1, h2⟩
  · letI := Classical.decEq (AlgebraicClosure (ZMod q))
    exact ⟨fun x y => brandt_counts_ideals hO.isOrder ℓ x y,
      classSetHecke_col_sum (AlgebraicClosure (ZMod q)) q hdef O hO ℓ hℓq⟩

end Tables

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.classSet_ssPlaces
#print axioms RH.PlaneJoins.lam1_41_classSet_ssPlaces'
#print axioms RH.PlaneJoins.classSetHecke_col_sum
#print axioms RH.PlaneJoins.three_counts
#print axioms RH.PlaneJoins.brandt167_col_zero
#print axioms RH.PlaneJoins.not_bridge167
#print axioms RH.PlaneJoins.step_tables
