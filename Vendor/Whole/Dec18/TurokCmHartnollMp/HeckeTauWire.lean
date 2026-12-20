import Mathlib
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeTau
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder

/-!
# Hecke's relation applied: the rank-24 gap and the jitterbug on `E8`

* `leech_tau_eq`, `leech_tau_sq`: the tree's `RH.LeechLock.tau` is `RH.HeckeTau.tau`, so it satisfies
  `τ(p²) = τ(p)² − p¹¹`.
* `gap24_sigma_unconditional`, `gap24_leech_unconditional`: `RH.Rank24Ladder.gap24_sigma` and `gap24_leech` with
  their hypothesis discharged: `N₂₄(p) − λ₂₄(p) = σ₁₁(p²) − τ(p²) = (691/65520) r_Λ(p²)` at every prime `p`.
* `jitter_eq_sym2`: the jitterbug on `E8` with the harmonic weight `(w·u)⁸`, per isotropic line, is
  `p⁵ + p⁴ + p² + p + τ(p)²/p⁸` (times `30720 (p − 1)` over all lines), the `Sym² Δ ⊕ [5]` shape.

On the path: Ramanujan at `p` for `Δ` is `τ(p)²/p⁸ ≤ 4p³` in `jitter_eq_sym2`, the hole part of the jitterbug.
-/

namespace RH.HeckeTau

open UpperHalfPlane ModularForm
open scoped MatrixGroups ArithmeticFunction.sigma

theorem leech_tau_eq (n : ℕ) : RH.LeechLock.tau n = tau n := by
  simp [RH.LeechLock.tau, tau, CuspForm.coe_discriminant]

theorem leech_tau_sq (p : ℕ) [Fact p.Prime] :
    RH.LeechLock.tau (p ^ 2) = RH.LeechLock.tau p ^ 2 - (p : ℂ) ^ 11 := by
  rw [leech_tau_eq, leech_tau_eq, tau_sq]

/-- **The rank-24 degree-one gap is `σ₁₁(p²) − τ(p²)` at every prime**, Hecke's relation proved. -/
theorem gap24_sigma_unconditional {p : ℕ} (hp : p.Prime) :
    RH.ShtukaFamily.photonPoly 24 (p : ℂ) - RH.Rank24Ladder.sym2Mode (RH.LeechLock.tau p) (p : ℂ) =
      (σ 11 (p ^ 2) : ℂ) - RH.LeechLock.tau (p ^ 2) :=
  haveI := Fact.mk hp
  RH.Rank24Ladder.gap24_sigma hp (leech_tau_sq p)

/-- **Rank 24: the Leech lattice counts the gap at every prime**, `(691/65520) r_Λ(p²)`. -/
theorem gap24_leech_unconditional {p : ℕ} (hp : p.Prime) :
    RH.ShtukaFamily.photonPoly 24 (p : ℂ) - RH.Rank24Ladder.sym2Mode (RH.LeechLock.tau p) (p : ℂ) =
      691 / 65520 * (qExpansion 1 RH.LeechLock.ThetaLeech).coeff (p ^ 2) :=
  haveI := Fact.mk hp
  RH.Rank24Ladder.gap24_leech hp (leech_tau_sq p)

/-- **The jitterbug on `E8` in `Sym² Δ` form**: `jitter p = 30720 (p − 1)(p⁵ + p⁴ + p² + p + τ(p)²/p⁸)`. -/
theorem jitter_eq_sym2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    RH.E8Jitterbug.jitter p = 30720 * ((p : ℂ) - 1) *
      ((p : ℂ) ^ 5 + (p : ℂ) ^ 4 + (p : ℂ) ^ 2 + p + tau p ^ 2 / (p : ℂ) ^ 8) := by
  have hp0 := p_ne_zero p
  rw [RH.E8Jitterbug.jitter_eq hp2]
  rw [show PowerSeries.coeff (p ^ 2) (qExpansion 1 ModularForm.discriminant) = tau (p ^ 2) from rfl, tau_sq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

end RH.HeckeTau
