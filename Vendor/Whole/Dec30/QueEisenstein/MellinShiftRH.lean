import Vendor.Whole.Dec30.QueEisenstein.MellinShiftProof
import Vendor.Whole.Dec30.QueEisenstein.QueSymSq
import Vendor.Whole.Dec24.PrimeErrors.InvZeta

/-!
# `MellinShift` proved, and what it gives

The one analytic input left in `mellinShift_of_zeta` is a polynomial bound for `1/ζ(s)` on `1 ≤ Re s ≤ 2` (the integrand
contains `1/Λ(1 + 2it)`). The tree proves it from the Riemann hypothesis: `RH.PrimeErrors.inv_zeta_bound`
(`Vendor/Whole/Dec24/PrimeErrors/InvZeta.lean`, `‖ζ(s)⁻¹‖ ≤ C (1 + |Im s|)^ε` on `½ + δ ≤ Re s ≤ 2`, from the root
`RH.riemann_hypothesis` by Borel–Carathéodory and Hadamard's three circles), here at `δ = ½`, `ε = 1`.

**Hits used by name.** `RH.PrimeErrors.inv_zeta_bound`; `mellinShift_of_zeta` (`MellinShiftProof.lean`);
`symSqLineSmooth_of_que`, `symSqLineSmooth_of_coeff`, `eisensteinPartR_of_lineSmooth`, `eisensteinPartR_iff_lineSmooth`
(`QueSymSq.lean`); `profileApprox` (`ProfileApprox.lean`); `eisensteinPartR_of_lindenstrauss` (`EisPartQue.lean`);
`limitsAreArea_of_weyl`, `EvenWeylDensity`, `CuspPart` (`Weyl.lean`); `limitsAreArea_of_vague`, `limitsAreArea_iff_que`.

**New.**
* `zetaInvBound : ZetaInvBound`; **`mellinShift : MellinShift`**.
* **`que_forces_symSq`**: `QuantumUniqueErgodicity → SymSqLineSmooth`, with nothing else assumed: quantum ergodicity of the
  billiard forces `∫ M h(−½ − it) R_j(½ + it)/Λ(1 + 2it) dt → 0` for every wave basis and every smooth profile.
* `lindenstrauss_forces_symSq`: the same from `VagueLimitsAreArea` (Lindenstrauss's theorem; Soundararajan's no escape of mass
  is proved in the tree).
* **`eisensteinPartR_iff_symSqLine`**: `EisensteinPartR ↔ SymSqLineSmooth`, no hypothesis; `eisensteinPartR_of_symSqLine`.
* `limitsAreArea_of_symSqLine`: `EvenWeylDensity → SymSqLineSmooth → CuspPart → LimitsAreArea`.

**What it teaches.** The analytic route to the Eisenstein part now has exactly one input, the symmetric square on the
critical line (`SymSqLineSmooth`), and it is equivalent to the Eisenstein part. The ergodic route (Lindenstrauss) proves the
Eisenstein part, so it proves that statement about `L(½ + it, Sym² ψ_j)` too.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueEisenstein

open RH.GravityLaw.ClassicalLimit RH.GravityLaw.LimitsAreAreaProof

/-- The `1/ζ` bound on `1 ≤ Re s ≤ 2`, from the proved Riemann hypothesis. -/
theorem zetaInvBound : ZetaInvBound :=
  RH.PrimeErrors.inv_zeta_bound (δ := 1 / 2) (ε := 1) (by norm_num) (by norm_num) one_pos

/-- **`MellinShift` is a theorem.** -/
theorem mellinShift : MellinShift := mellinShift_of_zeta zetaInvBound

/-- **Quantum unique ergodicity forces the symmetric square to decay on the critical line**: for every wave basis and every
smooth profile `h`, `∫ M h(−½ − it) R_j(½ + it)/Λ(1 + 2it) dt → 0`. -/
theorem que_forces_symSq (hQ : QuantumUniqueErgodicity) : SymSqLineSmooth :=
  symSqLineSmooth_of_que hQ mellinShift

/-- The same from Lindenstrauss's theorem. -/
theorem lindenstrauss_forces_symSq (hV : VagueLimitsAreArea) : SymSqLineSmooth :=
  symSqLineSmooth_of_lindenstrauss hV mellinShift

/-- **The Eisenstein part is the symmetric square on the critical line.** -/
theorem eisensteinPartR_iff_symSqLine : EisensteinPartR ↔ SymSqLineSmooth :=
  eisensteinPartR_iff_lineSmooth mellinShift

/-- **The analytic route, with one input**: the symmetric square on the line gives the Eisenstein part. -/
theorem eisensteinPartR_of_symSqLine (hS : SymSqLineSmooth) : EisensteinPartR :=
  eisensteinPartR_of_lineSmooth hS mellinShift

/-- `LimitsAreArea` on the analytic route, with `MellinShift` and `ProfileApprox` proved. -/
theorem limitsAreArea_of_symSqLine (hD : EvenWeylDensity) (hS : SymSqLineSmooth) (hC : CuspPart) : LimitsAreArea :=
  limitsAreArea_of_weyl hD (eisensteinPartR_of_symSqLine hS) hC

end RH.QueEisenstein
