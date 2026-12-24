import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# Translations and axis permutations of the 4D Wilson measure

* `wilsonAction_configShift`, `measurePreserving_configShift`, `wilsonExpectation_configShift`: the torus translation
  `configShift z` keeps `wilsonAction`, `latticeHaar` and every `wilsonExpectation`.
* `sitePerm σ`: the permutation `x ↦ x ∘ σ⁻¹` of the coordinates of a site; `permConfig σ U x μ = U (sitePerm σ x) (σ μ)`.
* `plaquetteHolonomy_permConfig`, `localWilsonDensity_permConfig`, `wilsonAction_permConfig`: the plaquette of the permuted
  configuration at `(x, μ, ν)` is the plaquette at `(sitePerm σ x, σ μ, σ ν)`, so the action is unchanged.
* `measurePreserving_permConfig`, `wilsonExpectation_perm`: `permConfig σ` keeps `latticeHaar` and every
  `wilsonExpectation`.

Why it is here: these are the translation and hypercubic covariance of the 4D Wilson measure (`latticeHaar` weighted
by `wilsonAction`), the lattice form of the field `os1_iso4_covariance` of `EuclideanOSPackage`, for expectations and
not only for the partition function (`RH.OneBox.siteZ_congr`). Moving a slice observable to time `0` uses them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OSFields

open MeasureTheory StatementsV3 RH.OneBox RH.TransferOperator

/-! ## Translations -/

theorem wilsonAction_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L) (U : LatticeConfig N L) :
    wilsonAction N L β (configShift z U) = wilsonAction N L β U := by
  have h : ∑ x : LatticeSite L, localWilsonDensity N L (configShift z U) x =
      ∑ x : LatticeSite L, localWilsonDensity N L U x := by
    simp only [← localWilsonDensity_configShift]
    exact Equiv.sum_comp (Equiv.addRight z) (fun x => localWilsonDensity N L U x)
  unfold wilsonAction
  rw [h]

/-- `configShift z` as a measurable equivalence. -/
def shiftEquiv (N L : ℕ) (z : LatticeSite L) : LatticeConfig N L ≃ᵐ LatticeConfig N L :=
  (MeasurableEquiv.piCongrLeft (fun _ : LatticeSite L => Fin 4 → SUN N) (Equiv.addRight z)).symm

theorem shiftEquiv_apply (N L : ℕ) (z : LatticeSite L) (U : LatticeConfig N L) :
    shiftEquiv N L z U = configShift z U := rfl

theorem measurePreserving_configShift (N L : ℕ) [NeZero L] (z : LatticeSite L) :
    MeasurePreserving (configShift (N := N) z) (latticeHaar N L) (latticeHaar N L) :=
  (measurePreserving_piCongrLeft (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar N)
    (Equiv.addRight z)).symm _

theorem wilsonExpectation_configShift (N L : ℕ) [NeZero L] (β : ℝ) (z : LatticeSite L)
    (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (configShift z U)) = wilsonExpectation N L β F := by
  unfold wilsonExpectation
  congr 1
  have key := (measurePreserving_configShift N L z).integral_comp' (f := shiftEquiv N L z)
    (fun V => F V * Real.exp (-wilsonAction N L β V))
  simp only [shiftEquiv_apply, wilsonAction_configShift] at key
  exact key

/-! ## Axis permutations -/

/-- The permutation `x ↦ x ∘ σ⁻¹` of the four coordinates of a site. -/
def sitePerm {L : ℕ} (σ : Equiv.Perm (Fin 4)) : LatticeSite L ≃ LatticeSite L :=
  Equiv.arrowCongr σ (Equiv.refl _)

theorem sitePerm_apply {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) :
    sitePerm σ x = fun ν => x (σ.symm ν) := rfl

/-- The configuration with the axes permuted by `σ`. -/
def permConfig {N L : ℕ} (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L) : LatticeConfig N L :=
  fun x μ => U (sitePerm σ x) (σ μ)

theorem sitePerm_latticeShift {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (μ : Fin 4) :
    sitePerm σ (latticeShift x μ) = latticeShift (sitePerm σ x) (σ μ) := by
  funext ν
  simp only [sitePerm_apply, latticeShift, Pi.add_apply, Pi.single_apply, Equiv.symm_apply_eq]

theorem plaquetteHolonomy_permConfig {N L : ℕ} (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L)
    (x : LatticeSite L) (μ ν : Fin 4) :
    plaquetteHolonomy (permConfig σ U) x μ ν = plaquetteHolonomy U (sitePerm σ x) (σ μ) (σ ν) := by
  simp only [plaquetteHolonomy, permConfig, sitePerm_latticeShift]

theorem plaq_plaquetteHolonomy_swap {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) (μ ν : Fin 4) :
    plaq N (plaquetteHolonomy U x μ ν) = plaq N (plaquetteHolonomy U x ν μ) := by
  rw [← plaq_inv]
  congr 1
  unfold plaquetteHolonomy
  group

theorem localWilsonDensity_permConfig (N L : ℕ) (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L)
    (x : LatticeSite L) :
    localWilsonDensity N L (permConfig σ U) x = localWilsonDensity N L U (sitePerm σ x) := by
  change ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaq N (plaquetteHolonomy (permConfig σ U) x μ ν) =
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (plaquetteHolonomy U (sitePerm σ x) μ ν)
  simp only [plaquetteHolonomy_permConfig]
  exact planes_perm (fun μ ν => plaq N (plaquetteHolonomy U (sitePerm σ x) μ ν))
    (fun μ ν => plaq_plaquetteHolonomy_swap U _ μ ν) σ

theorem wilsonAction_permConfig (N L : ℕ) [NeZero L] (β : ℝ) (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L) :
    wilsonAction N L β (permConfig σ U) = wilsonAction N L β U := by
  have h : ∑ x : LatticeSite L, localWilsonDensity N L (permConfig σ U) x =
      ∑ x : LatticeSite L, localWilsonDensity N L U x := by
    simp only [localWilsonDensity_permConfig]
    exact Equiv.sum_comp (sitePerm σ) (fun x => localWilsonDensity N L U x)
  unfold wilsonAction
  rw [h]

/-- `permConfig σ` as a measurable equivalence. -/
def permEquiv (N L : ℕ) (σ : Equiv.Perm (Fin 4)) : LatticeConfig N L ≃ᵐ LatticeConfig N L :=
  (MeasurableEquiv.piCongrLeft (fun _ : LatticeSite L => Fin 4 → SUN N) (sitePerm σ)).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : LatticeSite L =>
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm)

theorem permEquiv_apply (N L : ℕ) (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L) :
    permEquiv N L σ U = permConfig σ U := rfl

theorem measurePreserving_permConfig (N L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (permConfig (N := N) σ) (latticeHaar N L) (latticeHaar N L) := by
  have m1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : LatticeSite L => Fin 4 → SUN N) (sitePerm σ)).symm
      (latticeHaar N L) (latticeHaar N L) :=
    (measurePreserving_piCongrLeft (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar N)
      (sitePerm σ)).symm _
  have m2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : LatticeSite L =>
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm)
      (latticeHaar N L) (latticeHaar N L) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar N) σ).symm _
  exact m2.comp m1

/-- **Axis permutations keep every Wilson expectation.** -/
theorem wilsonExpectation_perm (N L : ℕ) [NeZero L] (β : ℝ) (σ : Equiv.Perm (Fin 4))
    (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (fun x μ => U (fun ν => x (σ.symm ν)) (σ μ))) =
      wilsonExpectation N L β F := by
  unfold wilsonExpectation
  congr 1
  have key := (measurePreserving_permConfig N L σ).integral_comp' (f := permEquiv N L σ)
    (fun V => F V * Real.exp (-wilsonAction N L β V))
  simp only [permEquiv_apply, wilsonAction_permConfig] at key
  exact key

end RH.OSFields
