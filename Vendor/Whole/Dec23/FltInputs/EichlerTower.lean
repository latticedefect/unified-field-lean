import Vendor.Whole.Dec23.FltInputs.Applied
import Vendor.Nov02.EsTower
import Vendor.Nov01.Ruelle.Ising167
import Vendor.Whole.Nov07.EichlerFromRamanujan

open Matrix

namespace RH.FltInputs

/-- For `ℓ > 0` and a real `λ` with `|λ| ≤ 2√ℓ` there is an Eichler–Shimura–Weil datum `D : RH.EsTower.ESWeilDatum ℓ`
whose Hecke operator `D.T = D.Fr + D.Ver` has `λ` as an eigenvalue. The datum is `RHIntake.EichlerRam.exists_datum`'s:
`Fr = diag(α, ᾱ)` and `Ver = diag(ᾱ, α)` on `ℂ²` with the Satake parameter `α = (λ + i√(4ℓ − λ²))/2`, so that
`Fr Ver = Ver Fr = ℓ`, `T = λ` and both eigenvalues of `Fr` have norm `√ℓ`; the bound `|λ| ≤ 2√ℓ` is `λ² ≤ 4ℓ`. On the
proof path: the datum the Eichler correspondence of `RH.EsTower` asks for, at a Hecke eigenvalue that meets the
Ramanujan bound. -/
theorem esWeilDatum_of_bound (ℓ : ℕ) (hℓ : 0 < ℓ) (lam : ℝ) (h : |lam| ≤ 2 * Real.sqrt ℓ) :
    ∃ D : RH.EsTower.ESWeilDatum ℓ, Module.End.HasEigenvalue D.T (lam : ℂ) := by
  have h1 : |lam| ^ 2 ≤ (2 * Real.sqrt ℓ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  norm_num at h1
  exact RHIntake.EichlerRam.exists_datum h1

/-- The Eichler correspondence of `RH.EsTower` for the supersingular family at every odd prime level. For an odd prime
`p` and a valuation ring `A` of `ℚ̄` over `p`, with masses `1 / placeWidthChar` on the supersingular places of level 1
mod `p` and the one Hecke prime `2` with matrix `fltB` (the transposed real supersingular Hecke matrix `B(2)`): every
eigenvalue `λ` of `fltB` on a nonzero mass-orthogonal eigenvector is an eigenvalue of `T` on an Eichler–Shimura–Weil
datum `ESWeilDatum 2`. The masses, matrix and prime set are those of `RH.FltInputs.Levels.fltBrandtFacts`. It is
`RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan` fed the bound `|λ| ≤ 2√2`, which is
`RH.FltInputs.Levels.flt_site_sq_le_four` (`(λ/√2)² ≤ 4`, with no FLT hypothesis) turned into `λ² ≤ 8` by
`RH.ConnectRuelle.ramanujan_iff_site_vendored`. On the proof path: the hypothesis `hE` of the Eichler tower of
`RH.EsTower` (`ramanujan_of_eichler_vendored`, `pencil_of_eichler_vendored`, `lap_gap_of_eichler_vendored`) at every odd
prime level. -/
theorem eichlerCorrespondence_ss (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    RH.EsTower.EichlerCorrespondence
      (fun i : ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)) =>
        1 / (ModularCurve.placeWidthChar p 1 i.1 : ℝ))
      (fun _ => RH.FLTRamanujan.Levels.fltB RH.FltInputs.fltLevelInputs p A) {2} := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan ?_
  intro ℓ hℓ v lam hv hperp hev
  rw [Set.mem_singleton_iff.mp hℓ]
  have hsite := Levels.flt_site_sq_le_four p hp hp2 A hA v lam
    (fun a => by
      have h := congrFun hev a
      simpa [Matrix.mulVec, dotProduct, RH.FLTRamanujan.Levels.fltB, Matrix.transpose_apply,
        Matrix.map_apply] using h)
    (by
      calc ∑ a, v a / (ModularCurve.placeWidthChar p 1 a.1 : ℝ)
          = ∑ a, 1 / (ModularCurve.placeWidthChar p 1 a.1 : ℝ) * v a :=
            Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := hperp)
    hv
  have h8 : lam ^ 2 ≤ 8 := (RH.ConnectRuelle.ramanujan_iff_site_vendored lam).2 hsite
  have hs : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [Nat.cast_ofNat, ← hs]
  exact Real.abs_le_sqrt h8

/-- `RH.EsTower.ramanujan_of_eichler_vendored` for the supersingular family at an odd prime level `p`, with its Brandt
facts `RH.FltInputs.Levels.fltBrandtFacts` and its Eichler correspondence `eichlerCorrespondence_ss` supplied: for the
Hecke prime `ℓ ∈ {2}`, every eigenvalue `λ` of `fltB` on a nonzero mass-orthogonal eigenvector has `|λ| ≤ 2√ℓ`. Its
statement is the original's with `hF` and `hE` removed. On the proof path: the Ramanujan step of the Eichler tower of
`RH.EsTower` at every odd prime level. -/
theorem EsTower.ramanujan_of_eichler (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    type_of% (RH.EsTower.ramanujan_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
      (eichlerCorrespondence_ss p hp hp2 A hA)) :=
  RH.EsTower.ramanujan_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
    (eichlerCorrespondence_ss p hp hp2 A hA)

/-- `RH.EsTower.pencil_of_eichler_vendored` for the supersingular family at an odd prime level `p`, with its Brandt
facts `RH.FltInputs.Levels.fltBrandtFacts` and its Eichler correspondence `eichlerCorrespondence_ss` supplied: for the
Hecke prime `ℓ ∈ {2}` and every mass-orthogonal `v`, `∑ᵢ mᵢ (fltB v)ᵢ² ≤ 4ℓ ∑ᵢ mᵢ vᵢ²` with `mᵢ = 1 / placeWidthChar`.
Its statement is the original's with `hF` and `hE` removed. On the proof path: the pencil step of the Eichler tower of
`RH.EsTower` at every odd prime level. -/
theorem EsTower.pencil_of_eichler (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    type_of% (RH.EsTower.pencil_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
      (eichlerCorrespondence_ss p hp hp2 A hA)) :=
  RH.EsTower.pencil_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
    (eichlerCorrespondence_ss p hp hp2 A hA)

/-- `RH.EsTower.lap_gap_of_eichler_vendored` for the supersingular family at an odd prime level `p`, with its Brandt
facts `RH.FltInputs.Levels.fltBrandtFacts` and its Eichler correspondence `eichlerCorrespondence_ss` supplied: for the
Hecke prime `ℓ ∈ {2}` and every `x` with `∑ᵢ xᵢ = 0`, the weighted Laplacian `lap m (ℓ + 1) fltB` of the supersingular
`2`-isogeny graph satisfies `(ℓ + 1 − 2√ℓ) ∑ᵢ xᵢ² / mᵢ ≤ x ⬝ᵥ (lap m (ℓ + 1) fltB *ᵥ x)` with `mᵢ = 1 / placeWidthChar`.
Its statement is the original's with `hF` and `hE` removed. On the proof path: the spectral-gap step of the Eichler
tower of `RH.EsTower` at every odd prime level. -/
theorem EsTower.lap_gap_of_eichler (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    type_of% (RH.EsTower.lap_gap_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
      (eichlerCorrespondence_ss p hp hp2 A hA)) :=
  RH.EsTower.lap_gap_of_eichler_vendored (Levels.fltBrandtFacts p hp hp2 A hA)
    (eichlerCorrespondence_ss p hp hp2 A hA)

end RH.FltInputs
