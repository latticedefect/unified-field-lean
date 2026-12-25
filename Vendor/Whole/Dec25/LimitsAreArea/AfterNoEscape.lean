import Vendor.Whole.Dec25.LimitsAreArea.LimitsAreArea
import Vendor.Whole.Dec25.NoEscape.Join

/-!
# `LimitsAreArea` after `NoEscape`: the equivalent forms, with nothing assumed

`NoEscape` is a theorem (`RH.GravityLaw.NoEscapeProof.noEscape`, `Vendor/Whole/Dec25/NoEscape/Join.lean`), so every
statement of this folder that took it as a hypothesis now holds without it, and `LimitsAreArea` (Root I's input for the
classical limit, `Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`) is equivalent to each of the other forms.

Used by name:
* `noEscape`, `que_of_limitsAreArea`, `waveLimits_of_limitsAreArea` (`Vendor/Whole/Dec25/NoEscape/Join.lean`);
* `LimitsOnTest`, `limitsAreArea_iff_test`, `VagueLimitsAreArea`, `limitsAreArea_of_vague`, `vague_of_que`,
  `limitsAreArea_of_que`, `que_of_vague_noEscape` (`VagueLimits.lean`, this folder);
* `EvenWeylDensity`, `EisensteinPartR`, `CuspPart`, `limitsAreArea_of_weyl` (`Weyl.lean`); `EisensteinPart`,
  `EisensteinCoeff`, `eisensteinPart_iff_coeff` (`EisensteinPart.lean`); `limits_are_area_joins` (`LimitsAreArea.lean`);
* `LimitsAreArea`, `QuantumUniqueErgodicity`, `WaveLimitsExist`, `que_iff_limits`
  (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/QueLimits.lean`, `ClassicalLimit.lean`).

New:
* `limitsAreArea_iff_vague`, `limitsAreArea_iff_que`, `limitsAreArea_iff_waveLimits`, and the four together,
  `limitsAreArea_equivalents`: **`LimitsAreArea ↔ VagueLimitsAreArea ↔ QuantumUniqueErgodicity ↔ LimitsOnTest ↔
  WaveLimitsExist`**, no hypothesis.
* `que_of_vague`, `que_of_weyl`: the two theorems of the folder that took `NoEscape`, restated without it.
* `limits_are_area_joins_after`: `limits_are_area_joins` with every `NoEscape` hypothesis removed.

What the equivalences say. Lindenstrauss's theorem as the Annals states it (vague limits, mass may escape) is the same
statement as the tree's (weak limits of probability measures), and the same as quantum unique ergodicity: the gap between
them was exactly Soundararajan's no-escape, now proved. With `que_iff_limits` (the trace formula fixes the value of any
limit), `LimitsAreArea` is also the bare statement that `∫ f |ψ_j|²` converges for every `f`: the existence of the classical
limit, with no value named, already forces it to be the area.

Triviality: these are joins of proved implications. The content of `limitsAreArea_iff_vague` and `limitsAreArea_iff_que`
is `noEscape` with Prokhorov's theorem (`que_of_lindenstrauss_soundararajan`); the content of `limitsAreArea_iff_waveLimits`
is `que_iff_limits`. None is the same expression twice: `VagueLimitsAreArea` quantifies over finite measures and vague
convergence, `LimitsAreArea` over probability measures and weak convergence, `QuantumUniqueErgodicity` over sequences of
numbers, `WaveLimitsExist` names no value. `LimitsAreArea` itself is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.LimitsAreAreaProof

open RH.GravityLaw.ClassicalLimit RH.GravityLaw.NoEscapeProof

/-- **Lindenstrauss's vague form is the tree's `LimitsAreArea`.** -/
theorem limitsAreArea_iff_vague : LimitsAreArea ↔ VagueLimitsAreArea :=
  ⟨fun hL => vague_of_que (que_of_limitsAreArea hL), limitsAreArea_of_vague⟩

/-- **`LimitsAreArea` is quantum unique ergodicity.** -/
theorem limitsAreArea_iff_que : LimitsAreArea ↔ QuantumUniqueErgodicity :=
  ⟨que_of_limitsAreArea, limitsAreArea_of_que⟩

/-- **`LimitsAreArea` is the existence of the limits of `∫ f |ψ_j|²`.** -/
theorem limitsAreArea_iff_waveLimits : LimitsAreArea ↔ WaveLimitsExist :=
  limitsAreArea_iff_que.trans que_iff_limits

/-- **The equivalent forms of `LimitsAreArea`, nothing assumed.** -/
theorem limitsAreArea_equivalents :
    (LimitsAreArea ↔ VagueLimitsAreArea) ∧ (LimitsAreArea ↔ QuantumUniqueErgodicity) ∧
    (LimitsAreArea ↔ LimitsOnTest) ∧ (LimitsAreArea ↔ WaveLimitsExist) :=
  ⟨limitsAreArea_iff_vague, limitsAreArea_iff_que, limitsAreArea_iff_test, limitsAreArea_iff_waveLimits⟩

/-- `que_of_vague_noEscape` without `NoEscape`. -/
theorem que_of_vague (hV : VagueLimitsAreArea) : QuantumUniqueErgodicity :=
  que_of_vague_noEscape hV noEscape

/-- The Weyl route to quantum unique ergodicity without `NoEscape`. -/
theorem que_of_weyl (hD : EvenWeylDensity) (hE : EisensteinPartR) (hC : CuspPart) : QuantumUniqueErgodicity :=
  que_of_limitsAreArea (limitsAreArea_of_weyl hD hE hC)

/-- **`limits_are_area_joins` with `NoEscape` discharged.** -/
theorem limits_are_area_joins_after :
    (LimitsAreArea ↔ LimitsOnTest) ∧
    (LimitsAreArea ↔ VagueLimitsAreArea) ∧
    (LimitsAreArea ↔ QuantumUniqueErgodicity) ∧
    (LimitsAreArea ↔ WaveLimitsExist) ∧
    (EvenWeylDensity → EisensteinPartR → CuspPart → LimitsAreArea) ∧
    (EvenWeylDensity → EisensteinPartR → CuspPart → QuantumUniqueErgodicity) ∧
    (VagueLimitsAreArea → QuantumUniqueErgodicity) ∧
    (EisensteinPart ↔ EisensteinCoeff) :=
  ⟨limitsAreArea_iff_test, limitsAreArea_iff_vague, limitsAreArea_iff_que, limitsAreArea_iff_waveLimits,
    limitsAreArea_of_weyl, que_of_weyl, que_of_vague, eisensteinPart_iff_coeff⟩

end RH.GravityLaw.LimitsAreAreaProof

#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_iff_vague
#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_iff_que
#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_iff_waveLimits
#print axioms RH.GravityLaw.LimitsAreAreaProof.limitsAreArea_equivalents
#print axioms RH.GravityLaw.LimitsAreAreaProof.que_of_vague
#print axioms RH.GravityLaw.LimitsAreAreaProof.que_of_weyl
#print axioms RH.GravityLaw.LimitsAreAreaProof.limits_are_area_joins_after
