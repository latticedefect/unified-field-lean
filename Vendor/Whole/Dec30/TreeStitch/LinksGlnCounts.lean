import Vendor.Whole.Dec30.TreeStitch.LinksGlnShtuka
import Vendor.Whole.Dec24.SpectralShtuka.SpectralWitt
import Vendor.Whole.Dec24.LehmerClasses.ClassesKolberg

/-!
# The shtuka picture of the rank-16 lattices from their neighbour counts

Tom, 2026-12-30: "if you have a list of everything you connceted they may be impactful or close open gas".

On constantterm/gln's theorems (`LinksGlnShtuka.shtuka_picture_of_gln`) the shtuka picture of `E₈ ⊕ E₈` and `D₁₆⁺` asks two
things: the lattices' neighbour count at odd primes, `CountCL genusNbr`, and Lehmer at the primes, `τ(p) ≠ 0`. Under the first,
Lehmer at an odd prime is a statement about the same counts: `τ(p) ≠ 0` exactly when `691 · cuspT(p)` is off the window's
centre `(1 + p + p² + p³)(1 + p¹¹)` (`RH.SpectralShtuka.lehmer_at_iff_genus_count`); and Lehmer is proved at every prime
below `396156469247999` (`RH.LehmerClasses.lehmer_lt_396156469247999`) and at every prime off three residue classes modulo
`151653648384000` (`lehmerTau_iff_residual16384`).

* `lehmerTau_of_counts`: Lehmer at every prime, from `CountCL genusNbr` and the counts off the centre at the primes
  `p ≥ 396156469247999` in the three classes.
* `shtuka_picture_of_counts`: **the whole shtuka picture of the rank-16 lattices from their neighbour counts alone**, on gln's
  theorems: `CountCL genusNbr`, and `691 · cuspT(p) ≠ (1 + p + p² + p³)(1 + p¹¹)` at those primes.
-/

set_option autoImplicit false

namespace RH.TreeStitch.LinksGlnCounts

open RH.GLnGalois RH.GluedGenus RH.PhaseIndependence

/-- **Lehmer at every prime from the rank-16 neighbour counts**: under `CountCL genusNbr`, at the primes `p ≥ 396156469247999`
in the three residue classes modulo `151653648384000`, the cusp count off the window's centre. -/
theorem lehmerTau_of_counts (hC : CountCL RH.D16Rung.genusNbr)
    (hN : ∀ p : ℕ, p.Prime → 396156469247999 ≤ p → RH.LehmerClasses.InResidualClasses16384 p →
      691 * (cuspT RH.D16Rung.genusNbr p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11)) :
    LehmerTau :=
  RH.LehmerClasses.lehmerTau_iff_residual16384.2 fun p hp hc => by
    rcases lt_or_ge p 396156469247999 with hlt | hge
    · exact RH.LehmerClasses.lehmer_lt_396156469247999 hp hlt
    · exact (RH.SpectralShtuka.lehmer_at_iff_genus_count hC hp (by omega)).2 (hN p hp hge hc)

/-- **The shtuka picture of the rank-16 lattices from their neighbour counts**, every field, on constantterm/gln's theorems. -/
theorem shtuka_picture_of_counts (hG : LanglandsGroup) (hR : EigenformRepresentation) (hT : RepresentationRamanujan)
    (hC : CountCL RH.D16Rung.genusNbr)
    (hN : ∀ p : ℕ, p.Prime → 396156469247999 ≤ p → RH.LehmerClasses.InResidualClasses16384 p →
      691 * (cuspT RH.D16Rung.genusNbr p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11)) :
    RH.PhaseIndependence.Shtuka.ShtukaPicture RH.D16Rung.genusNbr :=
  RH.TreeStitch.LinksGlnShtuka.shtuka_picture_of_gln hG hR hT hC (lehmerTau_of_counts hC hN)

end RH.TreeStitch.LinksGlnCounts

#print axioms RH.TreeStitch.LinksGlnCounts.lehmerTau_of_counts
#print axioms RH.TreeStitch.LinksGlnCounts.shtuka_picture_of_counts
