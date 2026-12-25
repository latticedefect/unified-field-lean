import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.OrderSteps
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_heckeKernel_primeHeckeSet_mk_mk_eq_natCard
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.FLT.Theorems.Thm_ModularCurve_ssPlaces_finite
import Vendor.FLT.Theorems.Thm_ModularCurve_ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair
import Vendor.Whole.Dec24.HeckeMatchLevelOne.GeomFibreCount
import Vendor.Whole.Dec15.CdData.FamilyDoors
import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec14.CdBalance.CdClassOne

/-!
# Brandt matrices count ideal steps; the bridge at `167` from the supersingular side

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree".

FLT's Brandt matrix `classSetHeckeMatrix (finiteIdeleStabilizer R) (primeHeckeSet R ℓ)` is, by FLT's
`QuaternionAlgebra.IsOrder.heckeKernel_primeHeckeSet_mk_mk_eq_natCard`, a count of sub-ideals: the entry `(y, x)` is
the number of lattices `J = I_{x h}` (`h` in the Hecke set, `I_z = Submodule.ofFiniteIdele R z`) that are `d • I_y` for a
unit `d`. Left multiplication by `d` is a similitude of the trace form `trdForm` with factor `nrd d`
(`trdForm_mul_left`), right multiplication by `α` one with factor `nrd α` (`trdForm_mul_right`): the class map
`x ↦ (I_x, trdForm / nrd)` sends the Brandt count to a count of ideal lattices up to similitude.

* `trd_mul_comm`, **`trdForm_mul_left`**, **`trdForm_mul_right`**: `trd(xy) = trd(yx)`;
  `trdForm(dx, dy) = nrd d · trdForm(x, y)`, `trdForm(xα, yα) = nrd α · trdForm(x, y)`.
* `idealLattice`, **`brandt_counts_ideals`**: the class `x` gives the lattice `I_x`; the Brandt entry `(mk y, mk x)` is
  the number of sub-ideals `I_{x h}`, `h ∈ primeHeckeSet R ℓ`, in the class of `I_y`; **`ideal_class_similitude`**:
  being in the class of `I_y` means being `d • I_y`, the image of `I_y` under a similitude of factor `nrd d`.
* **`rightIdeal_step`**: for `α` in an order `O` with `nrd α = p`, `x ↦ x α` carries `O` into `O` and scales `trdForm`
  by `p`: `(O α, trdForm / p)` is `(O, trdForm)`.
* **`hurwitz_brandt`**: the Hurwitz order has one class (`RH.CdBalance.classNumberOne_two`); at every odd prime `p` the
  Hurwitz quaternions of norm `p` are `24 (p + 1)`, the units `24` times `p + 1` (`RH.QuaternionRung.ncard_norm_prime_units`);
  every Kneser step at `p` has both sandwich factors among them (`hurwitz_step_count`); and the steps are the
  `(p + 1)²` isotropic lines of `D₄ / p D₄` (`RH.HurwitzShtuka.d4_isotropic_count`), `(p + 1)` left ideals of norm `p`
  times `(p + 1)` right ones.
* **`ssHecke_eq_classSetHecke_levelOne`**: `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet`
  (stated `by sorry` in `Theorems/`) at level `N = 1`, proved with no further hypothesis: (G) at level one is
  `RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount` of FLT's
  `ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair`.
* **`lam1_41_classSet_ssPlaces`**: for every algebraically closed `κ` algebraic over `𝔽₁₆₇`, the class set of the maximal
  order `Lam1 41` of `ℍ[ℚ, −1, −167]` is the set of level-one supersingular places of `κ`, with FLT's `ℓ`-Hecke matrix
  equal to the supersingular `ℓ`-Hecke matrix for every prime `ℓ ≠ 167` (Deuring's
  `WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder`, then Čerednik–Drinfeld's
  `CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`).
Not here: the general form of `lam1_41_classSet_ssPlaces`, the column sums and the three counts are in `BrandtSteps2`
(which also shows that the tree's `Bridge167` cannot exist: its `hT2` has the transpose of FLT's convention). The Kneser `p`-neighbours of a
rank-4 ideal lattice are pairs (left ideal, right ideal) of norm `p`, so they number `(p + 1)²` where the Brandt entry
sums to `p + 1`: a Brandt entry counts the left half of a step, as `hurwitz_brandt` states for the Hurwitz order.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneJoins

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra RH.D16Rung RH.AbsoluteShtuka

/-! ## 1. Ideals as lattices of the trace form; the Brandt entry as a count of ideals -/

section Ideals

variable {a b : ℚ}

theorem trd_mul_comm (x y : ℍ[ℚ, a, b]) : trd (x * y) = trd (y * x) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [mk_mul_mk, trd_mk]
  ring

/-- **Left multiplication is a similitude of the trace form**, factor `nrd d`. -/
theorem trdForm_mul_left (d x y : ℍ[ℚ, a, b]) : trdForm a b (d * x) (d * y) = nrd d * trdForm a b x y := by
  obtain ⟨d0, d1, d2, d3⟩ := d
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [trdForm_apply, mk_mul_mk, nrd_mk]
  ring

/-- **Right multiplication is a similitude of the trace form**, factor `nrd α`. -/
theorem trdForm_mul_right (α x y : ℍ[ℚ, a, b]) : trdForm a b (x * α) (y * α) = nrd α * trdForm a b x y := by
  obtain ⟨d0, d1, d2, d3⟩ := α
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [trdForm_apply, mk_mul_mk, nrd_mk]
  ring

/-- The lattice of a class: the left ideal `I_x = Submodule.ofFiniteIdele R x`, with the trace form. -/
def idealLattice (R : Submodule ℤ ℍ[ℚ, a, b]) (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    AddSubgroup ℍ[ℚ, a, b] :=
  (Submodule.ofFiniteIdele R x).toAddSubgroup

/-- **The Brandt entry counts sub-ideals.** For an order `R` and a prime `ℓ`, the entry `(mk y, mk x)` of FLT's Brandt
matrix is the number of lattices `J = I_{x h}`, `h ∈ primeHeckeSet R ℓ`, in the class of `I_y`. -/
theorem brandt_counts_ideals {R : Submodule ℤ ℍ[ℚ, a, b]} (hR : IsOrder R) (ℓ : ℕ)
    (x y : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ)
        (ClassSet.mk (Submodule.finiteIdeleStabilizer R) y) (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x) =
      Nat.card {J : Submodule ℤ ℍ[ℚ, a, b] //
        (∃ h ∈ primeHeckeSet R ℓ, J = Submodule.ofFiniteIdele R (x * h)) ∧
          ∃ d : (ℍ[ℚ, a, b])ˣ, J = d • Submodule.ofFiniteIdele R y} :=
  hR.heckeKernel_primeHeckeSet_mk_mk_eq_natCard ℓ x y

/-- **Being in the class of `I_y` is being similar to it.** `d • I_y` is the image of `I_y` under `u ↦ d u`, a
similitude of `trdForm` of factor `nrd d`. -/
theorem ideal_class_similitude (R : Submodule ℤ ℍ[ℚ, a, b])
    (y : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (d : (ℍ[ℚ, a, b])ˣ) :
    (∀ z, z ∈ d • Submodule.ofFiniteIdele R y ↔ ∃ u ∈ Submodule.ofFiniteIdele R y, (d : ℍ[ℚ, a, b]) * u = z) ∧
      ∀ u v : ℍ[ℚ, a, b], trdForm a b ((d : ℍ[ℚ, a, b]) * u) ((d : ℍ[ℚ, a, b]) * v) =
        nrd (d : ℍ[ℚ, a, b]) * trdForm a b u v := by
  refine ⟨fun z => ?_, fun u v => trdForm_mul_left _ u v⟩
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- **The principal left ideal `O α` with `trdForm / nrd α` is `O`.** For `α` in an order with `nrd α = p`, `x ↦ x α`
carries `O` into `O` and scales the trace form by `p`. -/
theorem rightIdeal_step {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {α : ℍ[ℚ, a, b]} (hα : α ∈ O) {p : ℚ}
    (hp : nrd α = p) :
    (∀ x ∈ O, x * α ∈ O) ∧ ∀ x y : ℍ[ℚ, a, b], trdForm a b (x * α) (y * α) = p * trdForm a b x y :=
  ⟨fun x hx => hO.mul_mem hx hα, fun x y => by rw [trdForm_mul_right, hp]⟩

end Ideals

/-! ## 2. The Hurwitz order: one class, `p + 1` ideals, `(p + 1)²` steps -/

section Hurwitz

open Quaternion RH.QuaternionRung

/-- **The Brandt matrix of the Hurwitz order and its steps, at every odd prime.** One class; `24 (p + 1)` quaternions of
norm `p`, the units times `p + 1`; every Kneser step at `p` has its two sandwich factors among them; and the steps are the
`(p + 1)²` isotropic lines of `D₄ / p D₄`. -/
theorem hurwitz_brandt (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Subsingleton (ClassSet (Submodule.finiteIdeleStabilizer RH.CdBalance.hurwitzOrder)) ∧
      Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = p} =
        Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} * (p + 1) ∧
      Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} = 24 ∧
      (∀ K : KneserData RH.BilliardBound.hurTr, K.L = RH.DLadder.Four.Hur.toAddSubgroup → K.p = p →
        ∃ E F : ℍ[ℚ], E ∈ {x : ℍ[ℚ] | x ∈ hurwitzQ ∧ normSq x = p} ∧
          F ∈ {x : ℍ[ℚ] | x ∈ hurwitzQ ∧ normSq x = p} ∧
          K.L' = RH.DLadder.Four.Hur.toAddSubgroup.map
            (RH.BilliardBound.hurSandwich E F (p : ℚ)⁻¹).toAddMonoidHom) ∧
      ((((Finset.univ : Finset (Fin 4 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
        ((p : ℤ) - 1) * (RH.ShtukaFamily.photonCount 4 p : ℤ) ∧
      RH.ShtukaFamily.photonCount 4 p = (p + 1) * (p + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hiso, hph⟩ := RH.HurwitzShtuka.d4_isotropic_count (p := p) hp2
  refine ⟨RH.CdBalance.classNumberOne_two, ncard_norm_prime_units hp hp2, ncard_norm_one, ?_, by convert hiso, by
    rw [hph]; ring⟩
  intro K hL hKp
  obtain ⟨E, F, hE, hF, hK, -, -⟩ := hurwitz_step_count K hL
  rw [hKp] at hE hF hK
  exact ⟨E, F, hE, hF, hK⟩

end Hurwitz

/-! ## 3. HeckeMatch's `ℓ ≠ q'` match at level one, with no hypothesis -/

section LevelOne

open CerednikDrinfeld ModularCurve AlgebraicCurve

/-- **`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet` at level `1`.** The statement in
`Theorems/` is `by sorry`; at `N = 1` its one missing input, the geometric fibre count (G), is FLT's level-one count
`ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair` through
`RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount`. -/
theorem ssHecke_eq_classSetHecke_levelOne
    {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (q' : ℕ) [Fact q'.Prime] [CharP κ q'] [Algebra (ZMod q') κ] [Algebra.IsAlgebraic (ZMod q') κ]
    (X₁ : WeierstrassCurve κ) [X₁.IsElliptic] (hss : ∀ P : X₁.toAffine.Point, q' • P = 0 → P = 0)
    (a b : ℚ) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁)
    (θ₁ : ↥(WeierstrassCurve.rationalEndSubring κ X₁) →+* ℍ[ℚ, a, b])
    (hθ₁ : Function.Injective θ₁) (hθ₁Λ : Set.range θ₁ = (Λ₁ : Set ℍ[ℚ, a, b]))
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((1 : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hm : IsMaximalOrder (Submodule.conjByFiniteIdele Λ₁ m))
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (hRN : R.toAddSubgroup.relIndex Λ₁.toAddSubgroup = 1)
    (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces q' 1 κ))
    (he : (∀ (x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (W : WeierstrassCurve κ)
        [W.IsElliptic] (χ : X₁.toAffine.Point →+ W.toAffine.Point),
        χ ∈ WeierstrassCurve.rationalHomSet κ X₁ W → χ ≠ 0 →
        ∀ d : (ℍ[ℚ, a, b])ˣ, θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W χ =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ x : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        ∀ (W' : WeierstrassCurve κ) [W'.IsElliptic] (ψ : W.toAffine.Point →+ W'.toAffine.Point),
          ψ ∈ WeierstrassCurve.rationalHomSet κ W W' →
        ∀ (ψ' : W'.toAffine.Point →+ W.toAffine.Point), ψ' ∈ WeierstrassCurve.rationalHomSet κ W' W →
          ψ'.comp ψ = (1 : ℕ) • AddMonoidHom.id _ → ψ.comp ψ' = (1 : ℕ) • AddMonoidHom.id _ →
        θ₁ '' WeierstrassCurve.kernelIdealSet κ X₁ W' (ψ.comp χ) =
          star '' ((d • Submodule.ofFiniteIdele Λ₁ (x * m) : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) →
        IsAddCyclic ψ.ker → Nat.card ψ.ker = 1 →
        (e (ClassSet.mk (Submodule.finiteIdeleStabilizer R) x)).1.toValuationSubring =
          (moduliPlace κ 1 W ψ.ker).toValuationSubring.comap
            (IntermediateField.inclusion (modularFunctionFieldC_le_full κ 1)).toRingHom))
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero ℓ] (hℓq' : ℓ ≠ q')
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    ssHeckeMatrixC q' κ 1 ℓ hα hβ (e i) (e j) =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R ℓ) i j :=
  RH.HeckeMatchLevelOne.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_geomFibreCount q' X₁ hss a b
    hdef Λ₁ hΛ₁ θ₁ hθ₁ hθ₁Λ 1 (Fact.out : q'.Prime).not_dvd_one m hm₁ hmN hm R hR hRN e he ℓ hℓq'
    (Fact.out : ℓ.Prime).not_dvd_one hα hβ
    (RH.HeckeMatchLevelOne.geomFibreCount_one_of_dualPairCount q' ℓ hℓq' hα hβ
      (fun x y Ex Ey _ _ hx hy =>
        ModularCurve.ssHeckeMatrixC_one_apply_eq_natCard_subgroup_dualPair q' ℓ Fact.out hℓq' hα hβ x y Ex Ey hx hy))
    i j

end LevelOne

/-! ## 4. The order of level `167`: its class set is the supersingular locus -/

section At167

open CerednikDrinfeld ModularCurve RH.Thesis.Ricci.CMOrders RH.Thesis.Ramanujan167

theorem hdef_lam1_41 : IsDefiniteRamifiedExactlyAt (-1 : ℚ) (-(4 * ((41 : ℤ) : ℚ) + 3)) 167 := by
  have e : (-(4 * ((41 : ℤ) : ℚ) + 3)) = -167 := by norm_num
  rw [e]
  exact RH.CdData.isDefiniteRamifiedExactlyAt_167

/-- **The class set of `Lam1 41` is the level-one supersingular locus of `κ`**, with FLT's `ℓ`-Hecke matrix equal to the
supersingular `ℓ`-Hecke matrix at every prime `ℓ ≠ 167`. Deuring gives a supersingular curve with endomorphism ring
`Lam1 41`; Čerednik–Drinfeld gives the matching. -/
theorem lam1_41_classSet_ssPlaces (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)]
    [CharP κ 167] [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ Φ : ClassSet (Submodule.finiteIdeleStabilizer (Lam1 41)) ≃ ↥(ssPlaces 167 1 κ),
      ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → ℓ ≠ 167 →
        ∀ (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
          (i j : ClassSet (Submodule.finiteIdeleStabilizer (Lam1 41))),
          ssHeckeMatrixC 167 κ 1 ℓ hα hβ (Φ i) (Φ j) =
            classSetHeckeMatrix (Submodule.finiteIdeleStabilizer (Lam1 41)) (primeHeckeSet (Lam1 41) ℓ) i j := by
  have hmax : IsMaximalOrder (Lam1 41) := RH.Order167.isMaximalOrder_Lam1_41
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := κ) 167 (-1)
      (-(4 * ((41 : ℤ) : ℚ) + 3)) hdef_lam1_41 (Lam1 41) hmax
  letI : Fintype (ClassSet (Submodule.finiteIdeleStabilizer (Lam1 41))) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder (by norm_num) (by norm_num) (Lam1 41) hmax.isOrder)
  letI : Fintype ↥(ssPlaces 167 1 κ) := (ModularCurve.ssPlaces_finite 167 1 κ).fintype
  obtain ⟨Φ, -, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    167 X₀ hss (-1) (-(4 * ((41 : ℤ) : ℚ) + 3)) hdef_lam1_41 (Lam1 41) hmax θ hθ hθΛ
  exact ⟨Φ, hΦ⟩

end At167

end RH.PlaneJoins

end

#print axioms RH.PlaneJoins.trdForm_mul_left
#print axioms RH.PlaneJoins.trdForm_mul_right
#print axioms RH.PlaneJoins.brandt_counts_ideals
#print axioms RH.PlaneJoins.ideal_class_similitude
#print axioms RH.PlaneJoins.rightIdeal_step
#print axioms RH.PlaneJoins.hurwitz_brandt
#print axioms RH.PlaneJoins.ssHecke_eq_classSetHecke_levelOne
#print axioms RH.PlaneJoins.lam1_41_classSet_ssPlaces
