import Vendor.Whole.Dec25.SymSqEntire.Shimura.LocalBessel
import Vendor.Whole.Dec25.SymSqEntire.Shimura.LocalSquares
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real

/-!
# Piece 4 of Shimura's integral: `LocalFactors`

`localFactors : LocalFactors`, the Prop of `Interface.lean` as stated, with nothing assumed.

**Used by name.** `archInt_eq` (`LocalBessel.lean`), `sqArg_eq_symSqL` (`LocalSquares.lean`), and
`RH.Shot.riemannZeta_ne_zero_of_real` (`Theorems/Thm_RH_Shot_riemannZeta_ne_zero_of_real.lean`): `ζ` has no zero in the real
interval `(0, 1)`, proved from the sign of the theta integral (`ζ(σ) < 0` there), not from the Riemann hypothesis, which would
not exclude `½`.

**New.** `completedRiemannZeta_ne_zero_of_real` (`ξ(σ) ≠ 0` for `0 < σ < 1`) and the assembly.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex

/-- `ξ(σ) ≠ 0` for real `0 < σ < 1`. -/
theorem completedRiemannZeta_ne_zero_of_real {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    completedRiemannZeta (σ : ℂ) ≠ 0 := by
  intro h
  refine RH.Shot.riemannZeta_ne_zero_of_real σ h0 h1 ?_
  rw [riemannZeta_def_of_ne_zero (Complex.ofReal_ne_zero.2 h0.ne'), h, zero_div]

/-- `ξ(½) ≠ 0`. -/
theorem completedRiemannZeta_half_ne_zero : completedRiemannZeta (1 / 2) ≠ 0 := by
  have h := completedRiemannZeta_ne_zero_of_real (σ := 1 / 2) (by norm_num) (by norm_num)
  push_cast at h
  exact h

/-- **Piece 4 of Shimura's integral.** The archimedean integral, the Euler product of `∑ b(k²) k^{−w}`, and `ξ(½) ≠ 0`. -/
theorem localFactors : LocalFactors :=
  ⟨fun ν u hν hu => archInt_eq ν u (by rwa [hν, abs_zero]),
    fun _ hb hb0 hbn _ hw => sqArg_eq_symSqL hb hb0 hbn (by linarith),
    completedRiemannZeta_half_ne_zero⟩

end RH.GravityLaw.SymSqEntireProof.Shimura

end

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.completedRiemannZeta_ne_zero_of_real
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.completedRiemannZeta_half_ne_zero
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.localFactors
