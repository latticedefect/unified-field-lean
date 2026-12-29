import Vendor.Whole.Dec28.WeilDischarge.TauWeil
import Vendor.Whole.Dec29.WeilShtuka.SheafTower
import Vendor.Whole.Dec29.WeilShtuka.EichlerHalfStep
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily

/-!
# The Weil conjectures on the shtuka: the port side

Tom, 2026-12-29: "go do all of it". AxiomMath's Weil conjectures, every dimension (`RH.WeilDischarge.weilConjectures`), feed
the shtuka in two places.

**`τ` and rank 16.** `RH.WeilDischarge.deligneBound_of_occurs` reduces `DeligneBound` to Deligne's occurrence
`Sym10Occurs p` (the `Sym¹⁰` eigenvalues inside the weight-11 cohomology of a smooth proper variety over `𝔽_p`) and the
tower identity `TowerLefschetz p`, the Weil conjectures discharged. The shtuka files take `SheafTowerAt p` instead
(`SheafTower.lean`, `WeilShtuka.lean`), since they reach grh-compact and cannot import the port; here:
* `OccursTowerAt p`, `sheafTowerAt_of_occursTowerAt`, `sheafTower_of_occursTower`: the occurrence gives the shtuka files'
  hypothesis prime by prime, through `sym10SheafW_of_occurs` (the Weil conjectures) and `sym10Sheaf_of_weights`;
* with the occurrence in place of `DeligneBound`, on the consumers that do not reach grh-compact: the gap at `p`
  (`gap16_of_occursTowerAt`, `RH.ShtukaFamily.gap16_ge_touch`), the rank-16 mass gap (`massGap_rank16_of_occursTower`),
  `Δ`'s touch at `p` (`delta_touch_of_occursTowerAt`) and `Δ`'s phases (`delta_phases_of_occursTower`).

**Every half-step family.** `RH.WeilDischarge.eichlerCorrespondence_of_pointCount` and `…_of_tate_lefschetz` are
`WireWeil`'s Eichler doors with the Weil conjectures discharged. Opened onto a half-step family at its prime `q`
(`EichlerHalfStep.lean`):
* `FamilyPointCount F`: a smooth proper geometrically irreducible curve over a field with `q` elements, Frobenius pairs
  `(α j, β j)` with `#X(𝔽_{qⁿ}) = 1 + qⁿ − Σ (α jⁿ + β jⁿ)`, and every photon-free eigenvalue of the counts some
  `α j + β j` (Eichler–Shimura for the curve whose Jacobian carries the family's Hecke module);
* `ramanujan_of_familyPointCount`: **`F.Ramanujan`**, with no Weil hypothesis;
* `cusp_on_spin_circle_of_familyPointCount`, `contracts_of_familyPointCount`: the cusp roots on the spin circle of rung
  `q + 1` at `Re s = ½`, and the walk's contraction `4q/(q + 1)²`;
* `FamilyTateLefschetz F`, `ramanujan_of_familyTateLefschetz`: the same through the Tate-module door.

`FamilyEichler F` alone is the family's Ramanujan bound (`familyEichler_iff_ramanujan`); `FamilyPointCount F` is not a
restatement of it: it speaks of the points of a curve over `𝔽_q` and of eigenvalues equal to sums `α j + β j`, and the
size `|α j|, |β j| ≤ √q` is the Weil conjectures' contribution.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix YangMills
open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf RH.WeilDischarge RH.PhaseIndependence

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace RH.WeilShtuka

/-! ## `τ`: the occurrence gives the shtuka files' hypothesis -/

/-- **Deligne's occurrence and the tower identity at `p`** (`p ≥ 5`; nothing at `p = 2, 3`). -/
def OccursTowerAt (p : ℕ) : Prop :=
  ∀ hp : p.Prime, 5 ≤ p → @Sym10Occurs p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩

/-- **The occurrence gives the shtuka files' input at `p`**, the Weil conjectures discharged (`sym10SheafW_of_occurs`). -/
theorem sheafTowerAt_of_occursTowerAt {p : ℕ} (h : OccursTowerAt p) : SheafTowerAt p := fun hp h5 =>
  ⟨@sym10Sheaf_of_weights p ⟨hp⟩ (@sym10SheafW_of_occurs p ⟨hp⟩ (h hp h5).1), (h hp h5).2⟩

/-- The occurrence at every prime gives `SheafTower`, the hypothesis of `WeilShtuka.lean`'s shtuka pictures. -/
theorem sheafTower_of_occursTower (h : ∀ p, OccursTowerAt p) : SheafTower := fun p =>
  sheafTowerAt_of_occursTowerAt (h p)

/-- **Deligne's bound at `p` from the occurrence at `p`.** -/
theorem deligneAt_of_occursTowerAt {p : ℕ} (hp : p.Prime) (h : OccursTowerAt p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  deligneAt_of_sheafTowerAt hp (sheafTowerAt_of_occursTowerAt h)

/-- **The rank-16 gap at `p` from the occurrence at `p`** (`RH.ShtukaFamily.gap16_ge_touch`): at least
`(1 + p + p² + p³)(√(p¹¹) − 1)² > 0`. -/
theorem gap16_of_occursTowerAt {p : ℕ} (hp : p.Prime) (h : OccursTowerAt p) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  RH.ShtukaFamily.gap16_ge_touch p hp.two_le (by rw [sqrt_pow_eleven]; exact deligneAt_of_occursTowerAt hp h)

/-- **The mass gap of the rank-16 gluing walk** (`massGap_rank16`) from the occurrence at every prime. -/
theorem massGap_rank16_of_occursTower (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd)
    (h : ∀ p, OccursTowerAt p) (p : ℕ) (hp : p.Prime) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
    gap16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) ∧
    (∃ k : ℤ, gap16 p = 691 * k) ∧ 0 < gap16 p :=
  massGap_rank16 nbrOdd hCL (deligneBound_of_sheafTower (sheafTower_of_occursTower h)) p hp

/-- **`Δ`'s matter touches at `p`**, from the occurrence at `p`: `τ(p) = 2√(p¹¹) cos θ_p`, `e^{iθ_p}` algebraic. -/
theorem delta_touch_of_occursTowerAt {p : ℕ} (hp : p.Prime) (h : OccursTowerAt p) :
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ ℚ̄ :=
  heckeAngle_spec (pow_pos hp.pos 11) (tau_sq_le_of_deligne (deligneAt_of_occursTowerAt hp h))

/-- **`Δ`'s phases are independent with `π`**, from the occurrence at every prime and Lehmer. -/
theorem delta_phases_of_occursTower (h : ∀ p, OccursTowerAt p) (hL : LehmerTau) {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi (fun j => deltaAngle (p j))) :=
  delta_phases_of_deligne_lehmer (deligneBound_of_sheafTower (sheafTower_of_occursTower h)) hL p hp hinj

/-! ## Every half-step family: Ramanujan from the point counts of a curve -/

section Family

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The point-count datum of a half-step family at its prime `q`**: a smooth proper geometrically irreducible curve `X`
over a field with `q` elements, complex `α j, β j` with `#X(E) = 1 + qⁿ − Σ_j (α jⁿ + β jⁿ)` over an extension `E` of each
degree `n ≥ 1`, and every eigenvalue of the counts on a nonzero mass-orthogonal vector equal to some `α j + β j`. -/
def FamilyPointCount (F : HalfStepFamily ι) : Prop :=
  ∃ (K : Type) (_ : Finite K) (_ : Field K) (_ : Nat.card K = F.q)
      (X : Over (Spec (.of K))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
      (_ : SmoothOfRelativeDimension 1 X.hom) (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
    (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E),
      Module.finrank K E = n ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap K E) ⟶ X) : ℂ) =
        1 + (F.q : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
    ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → F.mass ⬝ᵥ v = 0 → countMatrix F *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j

/-- **Eichler's correspondence for the family from the point counts**, the Weil conjectures discharged
(`RH.WeilDischarge.eichlerCorrespondence_of_pointCount`). -/
theorem familyEichler_of_pointCount (F : HalfStepFamily ι) (h : FamilyPointCount F) : FamilyEichler F :=
  eichlerCorrespondence_of_pointCount fun ℓ hℓ => by
    rw [Set.mem_singleton_iff.1 hℓ]
    exact h

/-- **Ramanujan for a half-step family from the point counts of a curve**, with no Weil hypothesis:
`Σ mᵢ (Σⱼ count i j · uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the mass-zero vectors. -/
theorem ramanujan_of_familyPointCount (F : HalfStepFamily ι) (hq : 0 < F.q) (h : FamilyPointCount F) :
    F.Ramanujan :=
  ramanujan_of_familyEichler F hq (familyEichler_of_pointCount F h)

/-- **The cusp roots on the spin circle of rung `q + 1`, from the point counts of a curve**: a photon-free eigenvalue `λ`
has Hecke polynomial `X² − λX + q = (X − α)(X − ᾱ)`, `|α|` twice the rung's spin, `ᾱ = q/α`, `α = q^s` with `Re s = ½`. -/
theorem cusp_on_spin_circle_of_familyPointCount (F : HalfStepFamily ι) (hq : 1 < F.q) (h : FamilyPointCount F)
    (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0)
    (hne : v ≠ 0) :
    ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + F.q = (x - α) * (x - (starRingEnd ℂ) α)) ∧
      ‖α‖ = 2 * RH.OpenAIERH.Tensor.rungSpin ((F.q : ℝ) + 1) ∧ (starRingEnd ℂ) α = F.q / α ∧
      ∃ s : ℂ, s.re = 1 / 2 ∧ α = (F.q : ℂ) ^ s :=
  cusp_on_spin_circle_of_familyEichler F hq (familyEichler_of_pointCount F h) v lam hv hperp hne

/-- **The family's walk contracts by `4q/(q + 1)²`, from the point counts of a curve.** -/
theorem contracts_of_familyPointCount (F : HalfStepFamily ι) (hq : 0 < F.q) (h : FamilyPointCount F) :
    F.walk.Contracts F.kappa :=
  contracts_of_familyEichler F hq (familyEichler_of_pointCount F h)

section Tate

open RH.EsTower AlgebraicCurve ModularCurve

/-- **The Tate-module datum of a half-step family at its prime `q`** (`WireWeil`'s second door): a modular curve over an
algebraically closed field of characteristic `q` with its Frobenius `FrE` acting on `V` through `ρ`, the Lefschetz count
of a smooth proper curve over `𝔽_q` by the roots of `FrE`'s characteristic polynomial, those roots stable under
`z ↦ q/z`, and a Hecke-equivariant injection `φ` of the family's photon-free part into `V`. -/
def FamilyTateLefschetz (F : HalfStepFamily ι) : Prop :=
  ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
    (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact F.q.Prime) (_ : CharP K F.q)
    (data : ModularPolynomialData F.q) (hKr : KroneckerCongruence F.q data)
    (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
    (φ : (ι → ℂ) →ₗ[ℂ] V) (G : Type) (_ : Finite G) (_ : Field G) (_ : Nat.card G = F.q)
    (X : Over (Spec (.of G))) (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom)
    (_ : SmoothOfRelativeDimension 1 X.hom),
    (∀ n : ℕ, 0 < n → ∃ (E : Type) (_ : Field E) (_ : Algebra G E) (_ : FiniteDimensional G E),
      Module.finrank G E = n ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap G E) ⟶ X) : ℂ) =
        1 + (F.q : ℂ) ^ n -
          (((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (· ^ n)).sum) ∧
    ((LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots).map (fun z => (F.q : ℂ) / z) =
      (LinearMap.charpoly (ρ (RHIntake.FLTLink.FrE K N data hKr))).roots ∧
    (∀ v : ι → ℝ, F.mass ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
    (∀ w : ι → ℂ, φ ((countMatrix F).map (Complex.ofRealHom) *ᵥ w) =
      ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))

/-- **Ramanujan for a half-step family from the Tate module and the Lefschetz count**, with no Weil hypothesis
(`RH.WeilDischarge.eichlerCorrespondence_of_tate_lefschetz`). -/
theorem ramanujan_of_familyTateLefschetz (F : HalfStepFamily ι) (hq : 0 < F.q) (h : FamilyTateLefschetz F) :
    F.Ramanujan :=
  ramanujan_of_familyEichler F hq (eichlerCorrespondence_of_tate_lefschetz fun ℓ hℓ => by
    rw [Set.mem_singleton_iff.1 hℓ]
    exact h)

end Tate

end Family

end RH.WeilShtuka
