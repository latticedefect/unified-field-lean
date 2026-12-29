import Vendor.Nov02.EsTower
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaRungs
import Theorems.Thm_YangMills_HalfStepFamily_contracts
import Theorems.Thm_RH_HeckeTouch_cusp_abs_le
import Vendor.Whole.Nov07.EichlerFromRamanujan

/-!
# Eichler's correspondence gives Ramanujan for every half-step family

Tom, 2026-12-29: "go do all of it". `RH.ShtukaRungs.cusp_on_spin_circle` (the cusp roots of a half-step family on the spin
circle of rung `q + 1`, at `Re s = ½`), the walk's contraction `YangMills.HalfStepFamily.contracts` and the other consumers
of `YangMills.HalfStepFamily.Ramanujan` take the quadratic bound
`Σ mᵢ (Σⱼ count i j · uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the mass-zero vectors as a hypothesis. On the supersingular genus at level 1 it
is a theorem (`RH.FltInputs.ramanujan_every_level`, through FLT's Eichler–Shimura and Weil for `X_H`). For any other family
(any level, the icosian orders, the glued genera at other ranks) the tree's door is `RH.EsTower`'s Eichler correspondence:
each photon-free Brandt eigenvalue is a Hecke eigenvalue on an Eichler–Shimura–Weil datum. Here that door is opened onto
the family:

* `countMatrix F`, `FamilyEichler F`: the family's counts as a real matrix, and `RH.EsTower.EichlerCorrespondence` for its
  masses and counts at its own prime `q`;
* `abs_le_of_familyEichler`: every photon-free eigenvalue has `|λ| ≤ 2√q`
  (`RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound_vendored`);
* `ramanujan_of_familyEichler`: **`F.Ramanujan`**, through the tree's spectral passage from eigenvalues to the quadratic
  form for a mass-balanced matrix (`RH.EsTower.pencil_bound_vendored`);
* `cusp_on_spin_circle_of_familyEichler`, `contracts_of_familyEichler`: the two consumers;
* `familyEichler_of_ramanujan`, `familyEichler_iff_ramanujan`: the converse (`RH.HeckeTouch.cusp_abs_le` and
  `RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan`), so for `q > 0` the family's Eichler correspondence is its
  Ramanujan bound, neither weaker nor stronger.

The Weil conjectures enter on the port side (`WeilShtukaPort.lean`): `RH.WeilDischarge.eichlerCorrespondence_of_pointCount`
gives `FamilyEichler F` from the point counts of a curve over `𝔽_q` whose Frobenius pairs carry the eigenvalues, with no
Weil hypothesis left. `RH.EsTower.EichlerCorrespondence` by itself is a per-eigenvalue form of the bound (an
Eichler–Shimura–Weil datum with `T`-eigenvalue `λ` exists exactly when `λ² ≤ 4q`, `RHIntake.EichlerRam.exists_datum`), and
`familyEichler_iff_ramanujan` says so; what this file adds is the passage to the quadratic form that the family's consumers
read, and the content arrives with the point counts on the port side.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix YangMills

namespace RH.WeilShtuka

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The counts of a half-step family as a real matrix: `(countMatrix F) i j = count i j`. -/
def countMatrix (F : HalfStepFamily ι) : Matrix ι ι ℝ := Matrix.of fun i j => (F.count i j : ℝ)

/-- **Eichler's correspondence for a half-step family** (`RH.EsTower.EichlerCorrespondence` for its masses and counts at its
own prime `q`): every eigenvalue of the counts on a nonzero mass-orthogonal vector is a Hecke eigenvalue on an
Eichler–Shimura–Weil datum `ESWeilDatum q`. -/
def FamilyEichler (F : HalfStepFamily ι) : Prop :=
  RH.EsTower.EichlerCorrespondence F.mass (fun _ => countMatrix F) {F.q}

theorem countMatrix_mulVec (F : HalfStepFamily ι) (u : ι → ℝ) (i : ι) :
    (countMatrix F *ᵥ u) i = ∑ j, (F.count i j : ℝ) * u j := by
  simp [countMatrix, mulVec, dotProduct]

/-- **Every photon-free eigenvalue of the counts has `|λ| ≤ 2√q`**, from Eichler's correspondence. -/
theorem abs_le_of_familyEichler (F : HalfStepFamily ι) (hq : 0 < F.q) (hE : FamilyEichler F) (v : ι → ℝ) (lam : ℝ)
    (hv : v ≠ 0) (hperp : F.mass ⬝ᵥ v = 0) (hev : countMatrix F *ᵥ v = lam • v) : |lam| ≤ 2 * Real.sqrt F.q := by
  obtain ⟨D, hD⟩ := hE F.q rfl v lam hv hperp hev
  simpa using (D.hecke_eigenvalue_bound_vendored hq _ hD).2

/-- **Ramanujan for a half-step family from Eichler's correspondence**: `Σ mᵢ (Σⱼ count i j · uⱼ)² ≤ 4q Σ mᵢ uᵢ²` on the
mass-zero vectors. The tree's pencil bound for a mass-balanced matrix with row sums `q + 1` turns the eigenvalue bound
`2√q` into the quadratic bound `(2√q)² = 4q`. -/
theorem ramanujan_of_familyEichler (F : HalfStepFamily ι) (hq : 0 < F.q) (hE : FamilyEichler F) : F.Ramanujan := by
  intro u hu
  have hrow : ∀ i, ∑ j, countMatrix F i j = (F.q : ℝ) + 1 := fun i => by
    simp only [countMatrix, Matrix.of_apply]
    exact_mod_cast F.ward i
  have hsa : ∀ i j, F.mass i * countMatrix F i j = F.mass j * countMatrix F j i := fun i j => by
    simp only [countMatrix, Matrix.of_apply]
    exact F.balance i j
  have hu' : F.mass ⬝ᵥ u = 0 := by simpa [dotProduct] using hu
  have h := RH.EsTower.pencil_bound_vendored F.mass F.mass_pos (countMatrix F) ((F.q : ℝ) + 1) hrow hsa
    (2 * Real.sqrt F.q) (fun v lam h1 h2 h3 => abs_le_of_familyEichler F hq hE v lam h1 h2 h3) u hu'
  have e : (2 * Real.sqrt (F.q : ℝ)) ^ 2 = 4 * F.q := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  simp only [countMatrix_mulVec, e] at h
  exact h

/-- **The cusp roots on the spin circle, from Eichler's correspondence** (`RH.ShtukaRungs.cusp_on_spin_circle`): for
`q > 1`, a photon-free eigenvalue `λ` has Hecke polynomial `X² − λX + q = (X − α)(X − ᾱ)` with `|α|` twice the spin of
rung `q + 1`, `ᾱ = q/α`, and `α = q^s` with `Re s = ½`. -/
theorem cusp_on_spin_circle_of_familyEichler (F : HalfStepFamily ι) (hq : 1 < F.q) (hE : FamilyEichler F)
    (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0)
    (hne : v ≠ 0) :
    ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + F.q = (x - α) * (x - (starRingEnd ℂ) α)) ∧
      ‖α‖ = 2 * RH.OpenAIERH.Tensor.rungSpin ((F.q : ℝ) + 1) ∧ (starRingEnd ℂ) α = F.q / α ∧
      ∃ s : ℂ, s.re = 1 / 2 ∧ α = (F.q : ℂ) ^ s :=
  RH.ShtukaRungs.cusp_on_spin_circle F hq (ramanujan_of_familyEichler F (by omega) hE) v lam hv hperp hne

/-- **The family's walk contracts by `4q/(q + 1)²`, from Eichler's correspondence** (`HalfStepFamily.contracts`). -/
theorem contracts_of_familyEichler (F : HalfStepFamily ι) (hq : 0 < F.q) (hE : FamilyEichler F) :
    F.walk.Contracts F.kappa :=
  HalfStepFamily.contracts F (ramanujan_of_familyEichler F hq hE)

/-- **Conversely, Ramanujan gives Eichler's correspondence** for the family: a photon-free eigenvalue has `|λ| ≤ 2√q`
(`RH.HeckeTouch.cusp_abs_le`), and an Eichler–Shimura–Weil datum with that eigenvalue exists
(`RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan`). -/
theorem familyEichler_of_ramanujan (F : HalfStepFamily ι) (hram : F.Ramanujan) : FamilyEichler F :=
  RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => by
    rw [Set.mem_singleton_iff.1 hℓ]
    refine RH.HeckeTouch.cusp_abs_le F hram v lam (fun i => ?_) (by simpa [dotProduct] using hperp) hv
    have := congrFun hev i
    simpa [countMatrix_mulVec] using this

/-- **For `q > 0` the family's Eichler correspondence is its Ramanujan bound.** -/
theorem familyEichler_iff_ramanujan (F : HalfStepFamily ι) (hq : 0 < F.q) : FamilyEichler F ↔ F.Ramanujan :=
  ⟨ramanujan_of_familyEichler F hq, familyEichler_of_ramanujan F⟩

end RH.WeilShtuka
