import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
import Weil.AlgebraicGeometry.EtaleCohomology.Trace.ConstantSystemLocalFactor

/-!
# (I), part 4c: the point count is the alternating trace of Frobenius on `Hⁱ_c`

Tom, 2027-01-02: "Go on to I.4c".

For a separated scheme `X` of finite type over a finite field `k` with a compactification, `ℓ ≠ p` and the constant `ℓ`-adic sheaf:

  `#X(k) = Σᵢ (−1)ⁱ Tr(Fr | Hⁱ_c(X_k̄, ℚ_ℓ))`   (**`pointCount_eq_alternating_trace`**).

This is the AxiomWeil port's trace formula (`Stacks.EtaleCohomology.LAdicSheaf.traceFormula`, Stacks 03V2) for the constant sheaf: the
geometric Frobenius acts as the identity on each rank-one stalk (`Weil.rationalStalkEnd_constantSystem`,
`Weil.constantSystemRationalStalkBasis`), so the left side counts the closed points of degree one, which are the `k`-points
(`Stacks.EtaleCohomology.natCard_fieldValuedPoints` at `K = k`).

With `RH.ClassComparison.card_twPoints` (the twisted form `Y_a` of the ordered-root cover has `#Y_a(F) = S_a(1)`), this is the twisted
trace formula of Lichtman's Prop. 1 for `S_a(1)`, on the variety `Y_a`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology

universe u

namespace RH.ClassComparison

attribute [local instance] HasDerivedCategory.standard Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [IsNoetherian X.1] [QuasiSeparatedSpace X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- The geometric Frobenius at a point acts on the stalk of the constant `ℓ`-adic sheaf with trace `1`. -/
theorem trace_stalkFrobenius_constantSystem (x : X.1) (hx : Finite (X.1.residueField x)) :
    LinearMap.trace ℚ_[ℓ] _ (LAdicSheaf.rationalStalkFrobenius B X ℓ (LAdicSheaf.constantSystem B X ℓ) x hx) = 1 := by
  have : LAdicSheaf.rationalStalkFrobenius B X ℓ (LAdicSheaf.constantSystem B X ℓ) x hx = LinearMap.id :=
    Weil.rationalStalkEnd_constantSystem B X ℓ _
  rw [this, LinearMap.trace_id, Module.finrank_eq_card_basis (Weil.constantSystemRationalStalkBasis B X ℓ _),
    Fintype.card_fin, Nat.cast_one]

/-- **The `k`-points of `X` number the alternating trace of Frobenius on `Hⁱ_c(X_k̄, ℚ_ℓ)`.** -/
theorem pointCount_eq_alternating_trace (hℓp : ℓ ≠ p) :
    ((Nat.card (fieldValuedPoints f k) : ℕ) : ℚ_[ℓ]) =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ]
          (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar (LAdicSheaf.constantSystem B X ℓ) i)
          (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
            (LAdicSheaf.constantSystem B X ℓ) i).hom := by
  classical
  obtain ⟨-, -, h⟩ := LAdicSheaf.traceFormula B X ℓ f j kbar p q hcard hℓp (LAdicSheaf.constantSystem B X ℓ)
  rw [← h]
  simp only [trace_stalkFrobenius_constantSystem, finsum_eq_if]
  set S := closedPointsDegreeLE f 1 with hS
  have hsupp : (Function.support fun x : closedPoints X.1 => if residueDegree f x.1 = 1 then (1 : ℚ_[ℓ]) else 0) ⊆ ↑S := by
    intro x hx
    have h1 : residueDegree f x.1 = 1 := by
      by_contra hne; exact hx (by simp [hne])
    simp only [hS, closedPointsDegreeLE, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hK := natCard_fieldValuedPoints (K := k) f
  rw [Module.finrank_self] at hK
  rw [hK]
  push_cast
  rw [← hS]
  have : ∀ x ∈ S.filter (fun x => residueDegree f x.1 ∣ 1), (residueDegree f x.1 : ℚ_[ℓ]) = 1 := by
    intro x hx
    rw [Nat.dvd_one.1 (Finset.mem_filter.1 hx).2, Nat.cast_one]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  exact Finset.filter_congr fun x _ => Nat.dvd_one

end RH.ClassComparison

#print axioms RH.ClassComparison.trace_stalkFrobenius_constantSystem
#print axioms RH.ClassComparison.pointCount_eq_alternating_trace
