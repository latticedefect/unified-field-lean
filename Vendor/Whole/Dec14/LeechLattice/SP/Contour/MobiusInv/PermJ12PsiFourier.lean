-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Contour/MobiusInv/PermJ12PsiFourier.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Vendor.Whole.Dec14.LeechLattice.SP.Contour.MobiusInv.Basic  -- PORT: was `public import SpherePacking.Contour.MobiusInv.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Shared algebraic lemma for the Möbius-change step in the `perm_J12` contour arguments.

This is dimension-agnostic: the dimension-specific input is the exponent `q` in the modular
transformation law for `ψ` under `z ↦ -1/z`.
-/

namespace SpherePacking.Contour

/--
Algebraic identity used in the Mobius-change step of the `perm_J12` contour argument.

This rewrites the Fourier-side factor `ψ z * ((I / z)^(q+2))` as a `-(deriv mobiusInv z)` term,
using the modular transformation law for `ψ`.
-/
lemma permJ12_Ψ₁_fourier_eq_neg_deriv_mul  -- PORT: dropped `public`
    {ψ : ℂ → ℂ} (A : ℂ) (q : ℕ) (r : ℝ) (z : ℂ) (hz : 0 < z.im)
    (hψ : ψ (mobiusInv z) = -(ψ z) / z ^ q)
    (hI : (Complex.I : ℂ) ^ (q + 2) = (1 : ℂ)) :
    ψ z * (((Complex.I : ℂ) / z) ^ (q + 2)) * Complex.exp (A * (r : ℂ) * ((-1 : ℂ) / z)) =
      -(deriv mobiusInv z) * (ψ (mobiusInv z) * Complex.exp (A * (r : ℂ) * mobiusInv z)) := by
  have hz0 : z ≠ 0 := by
    intro hz0
    exact (ne_of_gt hz) (by simp [hz0])
  have hmob : mobiusInv z = (-1 : ℂ) / z := by simp [mobiusInv, div_eq_mul_inv]
  by_cases hψz : ψ z = 0
  · have hψm : ψ (mobiusInv z) = 0 := by simpa [hψz] using hψ
    simp [hψz, hψm, mul_assoc]
  · have hψ' : ψ ((-1 : ℂ) / z) = -(ψ z) / z ^ q := by simpa [hmob] using hψ
    simp [hmob, deriv_mobiusInv, hψ', div_pow, hI, mul_assoc, mul_comm, mul_left_comm]
    field_simp [hz0, hψz]
    ring_nf

end SpherePacking.Contour

end SPPort  -- PORT: see the namespace line
