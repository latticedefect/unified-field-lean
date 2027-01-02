import Vendor.Whole.Jan02.ClassComparison.TraceFormula
import Vendor.Whole.Jan02.ClassComparison.TwistedForm
import Weil.AlgebraicGeometry.NagataCompactification.AffineFiniteTypeCompactifiable

/-!
# (I), part 4c on the cover: `S_a(1)` is the alternating trace of Frobenius on `Hⁱ_c(Y_a)`

Tom, 2027-01-02: "Go on to I.4c".

`Y_a = Spec F[c]/J_a` is the twisted form of the ordered-root cover (`TwistedForm.lean`, `#Y_a(F) = S_a(1)`). It is affine of finite type
over `F`, so it has a compactification (Nagata, `AlgebraicGeometry.hasCompactification_of_isAffine_of_field`), and the trace formula for
the constant sheaf (`pointCount_eq_alternating_trace`) gives, for every prime `ℓ ≠ p`,

  `S_a(1) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Y_a ⊗ F̄, ℚ_ℓ))`   (**`progSum_eq_alternating_trace`**),

the left side of Lichtman's twisted trace formula in Prop. 1, as the untwisted trace formula on `Y_a`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology Polynomial

namespace RH.ClassComparison

attribute [local instance] HasDerivedCategory.standard Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {L : Type} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- The structure morphism of `Y_a`. -/
abbrev twStruct {N : ℕ} (b : Module.Basis (Fin N) F L) (g a : F[X]) :
    Spec (.of (twRing b g a)) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F (twRing b g a)))

instance twStruct_locallyOfFiniteType {N : ℕ} (b : Module.Basis (Fin N) F L) (g a : F[X]) :
    LocallyOfFiniteType (twStruct b g a) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- **`#Y_a(F) = S_a(1)`, as the port counts points.** -/
theorem natCard_twPoints (n : ℕ) (b : Module.Basis (Fin (n + 1)) F L) {g : F[X]} (hg : g.Monic) (a : F[X]) :
    Nat.card (fieldValuedPoints (twStruct b g a) F) = RH.TwinEveryDegree.progSum F (n + 1) g a := by
  classical
  rw [← card_twPoints n b g a, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (twPointsEquiv b hg a)

/-- **`S_a(1) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(Y_a ⊗ F̄, ℚ_ℓ))`**, for every prime `ℓ ≠ p`, on any big étale site `B` containing `Y_a` (with the port's
standard site hypotheses, the ones of `Stacks.EtaleCohomology.LAdicSheaf.traceFormula`) and a compactification given by Nagata. -/
theorem progSum_eq_alternating_trace (n : ℕ) (b : Module.Basis (Fin (n + 1)) F L) {g : F[X]} (hg : g.Monic) (a : F[X])
    (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of (twRing b g a)))) (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B (Spec (.of (twRing b g a))) hB) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    (p q : ℕ) [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ q) (hℓp : ℓ ≠ p) :
    ∃ j : CompactificationOf (Over.mk (twStruct b g a)),
      ((RH.TwinEveryDegree.progSum F (n + 1) g a : ℕ) : ℚ_[ℓ]) =
        ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
          LinearMap.trace ℚ_[ℓ]
            (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B ⟨_, hB⟩ ℓ (twStruct b g a) j (AlgebraicClosure F)
              (LAdicSheaf.constantSystem B ⟨_, hB⟩ ℓ) i)
            (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B ⟨_, hB⟩ ℓ (twStruct b g a) j (AlgebraicClosure F) p q hcard
              (LAdicSheaf.constantSystem B ⟨_, hB⟩ ℓ) i).hom := by
  have hc : HasCompactification (twStruct b g a) := hasCompactification_of_isAffine_of_field (twStruct b g a)
  refine ⟨hc.choose, ?_⟩
  rw [← natCard_twPoints n b hg a]
  exact pointCount_eq_alternating_trace B ⟨_, hB⟩ ℓ (twStruct b g a) hc.choose (AlgebraicClosure F) p q hcard hℓp

end RH.ClassComparison

#print axioms RH.ClassComparison.natCard_twPoints
#print axioms RH.ClassComparison.progSum_eq_alternating_trace
