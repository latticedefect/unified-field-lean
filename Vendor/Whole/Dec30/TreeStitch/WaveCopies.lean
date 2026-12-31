import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.QueLimits
import Vendor.Whole.Dec25.NoEscape.Join
import Vendor.Whole.Dec25.KroneckerSupplied.KroneckerSupplied
import Vendor.Whole.Dec24.OggTheorem.OggJoins
import Vendor.Whole.Dec24.OggTheorem.OggApplied

/-!
# WaveCopies

The classical limit of the billiard's waves: `RH.GravityLaw.ClassicalLimit`'s tightness of the wave measures and
quantum unique ergodicity from Lindenstrauss's statement, which take Soundararajan's no escape of mass as a hypothesis, tied to
its proof `RH.GravityLaw.NoEscapeProof.noEscape`; and Ogg's theorem and `OggRings` supplied to the Kronecker-supplied flip
statements of `RH.KroneckerSupplied`.

Each `supply` line is checked by the kernel; the hypotheses not proved anywhere stay as their source states them.
-/

namespace RH.TreeStitch.WaveCopies

supply RH.GravityLaw.ClassicalLimit.isTight_waveP using RH.GravityLaw.NoEscapeProof.noEscape RH.OggTheorem.ogg RH.OggTheorem.Applied.AppliedInner.oggRings_of_curves RH.FltInputs.modularCurve_ssPlaces_finite RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring as isTight_waveP
supply RH.GravityLaw.ClassicalLimit.que_of_limits_noEscape using RH.GravityLaw.NoEscapeProof.noEscape RH.OggTheorem.ogg RH.OggTheorem.Applied.AppliedInner.oggRings_of_curves RH.FltInputs.modularCurve_ssPlaces_finite RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring as que_of_limits_noEscape
supply RH.KroneckerSupplied.HeckeMatchLevelOne.flipTrivial_iff_rings_of_curves using RH.GravityLaw.NoEscapeProof.noEscape RH.OggTheorem.ogg RH.OggTheorem.Applied.AppliedInner.oggRings_of_curves RH.FltInputs.modularCurve_ssPlaces_finite RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring as flipTrivial_iff_rings_of_curves
supply RH.KroneckerSupplied.OggShtuka.flipTrivial_iff_rings using RH.GravityLaw.NoEscapeProof.noEscape RH.OggTheorem.ogg RH.OggTheorem.Applied.AppliedInner.oggRings_of_curves RH.FltInputs.modularCurve_ssPlaces_finite RH.FltInputs.cerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring as flipTrivial_iff_rings

end RH.TreeStitch.WaveCopies

#print axioms RH.TreeStitch.WaveCopies.isTight_waveP
#print axioms RH.TreeStitch.WaveCopies.que_of_limits_noEscape
#print axioms RH.TreeStitch.WaveCopies.flipTrivial_iff_rings_of_curves
#print axioms RH.TreeStitch.WaveCopies.flipTrivial_iff_rings
