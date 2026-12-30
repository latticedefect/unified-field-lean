import Vendor.Whole.Dec30.BrandtCommute.EigenformEveryLevel
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# Local RH at every prime level, read off the lattice space

Tom, 2026-12-30: "and it pulls in the lattice space hilbert polya", then "Local RH, every level".

The Brandt module is a space of functions on a finite set of lattices (the ideal classes of a maximal order of the definite
quaternion algebra ramified at `p`; on the curve side, the supersingular `j`). On it the `B(ℓ)` commute at every level
(`ss_hecke_comm_every_level`), one cusp vector is an eigenvector of all of them (`common_cusp_eigenvector`), and its eigenvalues
`c ℓ` are real with `(c ℓ)² ≤ 4ℓ` (`eigenform_every_level`, from the Weil roots of `X₀(p)` mod `ℓ`). A commuting family on a
lattice space with real spectrum in the Ramanujan band: Hilbert–Pólya, one prime at a time.

**`local_rh_every_level`**: at every prime level of genus at least one, the common eigenform's Euler factor at every good prime,
`1 − c ℓ · ℓ^{−s} + ℓ · ℓ^{−2s}`, vanishes only on `Re s = ½`.

Used by name: `RH.ChemicalPotential.pole_line` (at an imaginary potential every pole of `1 − 2√q cosh(iθ) q^{−s} + q q^{−2s}` is
on `Re s = ½`), with `c ℓ = 2√ℓ cos θ`, `θ = arccos(c ℓ / 2√ℓ)` (`eq_two_sqrt_cos`).

**What it teaches.** The lattice space carries the local half of Hilbert–Pólya at every level: the spectrum of the commuting
Hecke family is real and inside the band, and that puts every zero of every local factor of the eigenform on the critical line.
The global half, one operator whose spectrum is the zeros of the whole `L`-function, is not built from the lattice spaces here.

**Triviality check.** `pole_line` is a norm computation; the content is that one eigenvector of the lattice operators carries
the Ramanujan bound at every good prime, which is today's every-level commutation joined to the tree's Weil roots.
-/

set_option autoImplicit false

open Matrix Polynomial ModularCurve
open scoped ComplexConjugate

namespace RH.BrandtCommute

/-- A real number in the Ramanujan band is `2√q cos θ` for some real `θ`. -/
theorem eq_two_sqrt_cos {q c : ℝ} (hq : 0 < q) (hc : c ^ 2 ≤ 4 * q) :
    ∃ θ : ℝ, c = 2 * √q * Real.cos θ := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hs2 : √q ^ 2 = q := Real.sq_sqrt hq.le
  have hb : |c| ≤ 2 * √q := by
    rw [← Real.sqrt_sq_eq_abs]
    calc √(c ^ 2) ≤ √(4 * q) := Real.sqrt_le_sqrt hc
      _ = 2 * √q := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : |c / (2 * √q)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √q), div_le_one (by positivity)]
    exact hb
  refine ⟨Real.arccos (c / (2 * √q)), ?_⟩
  rw [Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2]
  field_simp

/-- **Local RH at every prime level.** When `X₀(p)` has genus at least one, the common eigenform of the lattice space has, at
every good prime `ℓ`, an Euler factor `1 − c ℓ · ℓ^{−s} + ℓ · ℓ^{−2s}` whose zeros all lie on `Re s = ½`; its eigenvalues are
algebraic integers in one number field. -/
theorem local_rh_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (h2 : 1 < Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    letI := ZMod.algebra (IsLocalRing.ResidueField A) p
    haveI := ValuationSubring.isAlgClosed_residueField A
    haveI := residue_isAlgebraic p A hA
    ∃ v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      ∃ c : Good p → ℂ,
        (∀ ℓ, ((B (IsLocalRing.ResidueField A) p ℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = c ℓ • v) ∧
        (∀ ℓ, IsIntegral ℤ (c ℓ)) ∧
        (∃ K : Subalgebra ℚ ℂ, FiniteDimensional ℚ K ∧ IsField K ∧ ∀ ℓ, c ℓ ∈ K) ∧
        ∀ (ℓ : Good p) (s : ℂ), 1 - c ℓ * ((ℓ.1 : ℝ) : ℂ) ^ (-s) + (ℓ.1 : ℝ) * (((ℓ.1 : ℝ) : ℂ) ^ (-s)) ^ 2 = 0 →
          s.re = 1 / 2 := by
  obtain ⟨v, hv0, hsum, c, hc, hint, hK, -, hram⟩ := eigenform_every_level p hp A hA h2
  refine ⟨v, hv0, hsum, c, hc, hint, hK, fun ℓ s hs => ?_⟩
  have hq : (1 : ℝ) < ℓ.1 := by exact_mod_cast ℓ.2.1.one_lt
  obtain ⟨him, hre⟩ := hram ℓ
  obtain ⟨θ, hθ⟩ := eq_two_sqrt_cos (q := (ℓ.1 : ℝ)) (by linarith) hre
  have hcθ : c ℓ = 2 * (√(ℓ.1 : ℝ) : ℂ) * Complex.cosh (θ * Complex.I) := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
    have e : 2 * (√(ℓ.1 : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) = ((2 * √(ℓ.1 : ℝ) * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    apply Complex.ext
    · rw [Complex.ofReal_re, hθ]
    · rw [Complex.ofReal_im, him]
  rw [hcθ] at hs
  exact (RH.ChemicalPotential.pole_line hq).1 θ s hs

end RH.BrandtCommute
