import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Spectrum
import Vendor.Whole.Dec30.OpenEnd.Ray

/-!
# Wave system, Track J2: Serre's ray alone carries no resonance

## Hits used

* `OpenEnd/Ray.lean`: **`RH.OpenEnd.ray_echo`** (`S (1 − qz²) = q − z²` for every wave of Serre's ray), and the reading of
  `ray_zeta`: this echo is `rayPhi q s = ξ_q(2s − 1)/ξ_q(2s)` at `z = q^{1/2 − s}`.
* Module 4: **`modelSpectrum`**, `model`.

## This module

* **`ray_model_echo`**: the ray's echo is `A/B` with `A = q − X²`, `B = 1 − qX²`.
* **`ray_no_eigen`**: the compressed wave operator of the ray alone has no eigenvalue: the zeros `±√q` of the echo lie outside the
  disc. The zeta function of `𝔽_q(t)` has no zeros and the cusp of the tree carries no resonance; the echo's two poles `±1/√q` in
  the disc (the constant and the alternating bound state of the ray) are constraints on the incoming data
  (`constraint_of_pole`), as the constant mode is on the modular surface.

This module is a leaf: an import of `OpenEnd/Ray.lean` makes `DecidableEq (Fin 15)` resolve to `Classical.decEq`, which would
not match the instances in the statements of `OpenEnd/At167.lean` and `Resonances167.lean`, so nothing of the 167 network
imports it.

What is not here: the ray's own Hilbert space (the tree's radial sector, `RH.TreeTrapping`) with its unitary wave group.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Polynomial
open scoped ComplexConjugate

/-! ## Serre's ray alone -/

/-- **The ray's echo is `A/B` with `A = q − X²`, `B = 1 − qX²`** (`RH.OpenEnd.ray_echo`). -/
theorem ray_model_echo {q t z S : ℂ} {ψ : Unit → ℂ} (ht : t ≠ 0) (hz : z ≠ 0)
    (h : RH.OpenEnd.Wave (0 : Matrix Unit Unit ℂ) () ((q + 1) * t) (t * (z + z⁻¹)) z 1 S ψ) :
    S * eval z (1 - C q * X ^ 2) = eval z (C q - X ^ 2) := by
  simpa using RH.OpenEnd.ray_echo ht hz h

/-- **The cusp of the tree carries no resonance**: the compressed wave operator of Serre's ray alone has no eigenvalue (the
zeros `±√q` of its echo lie outside the disc; `ζ` of `𝔽_q(t)` has no zeros). -/
theorem ray_no_eigen {q : ℝ} (hq : 1 < q) (lam : ℂ) :
    ¬ (model (C (q : ℂ) - X ^ 2) (1 - C (q : ℂ) * X ^ 2)).IsEigenZ lam := by
  have hA : C (q : ℂ) - X ^ 2 ≠ 0 := fun h0 => by
    have := congrArg (eval 0) h0
    simp at this
    linarith
  have hB : (1 : ℂ[X]) - C (q : ℂ) * X ^ 2 ≠ 0 := fun h0 => by
    have := congrArg (eval 0) h0
    simp at this
  rw [modelSpectrum hA hB]
  rintro ⟨h, hlt⟩
  have hroot := (rootMultiplicity_pos hA).1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
  simp only [IsRoot, eval_sub, eval_C, eval_pow, eval_X] at hroot
  have h2 : (starRingEnd ℂ) lam ^ 2 = (q : ℂ) := by linear_combination -hroot
  have hn := congrArg norm h2
  rw [norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
  nlinarith [norm_nonneg lam]

end RH.WaveSystem.TrackJ2
