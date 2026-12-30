import Vendor.Whole.Dec30.TwinLink.IcosianChain
import Vendor.Whole.Dec30.TwinLink.CoxeterTwelve

/-!
# All twenty-four steps of shell 55 are E8's Coxeter steps, in twelve simple systems

Tom, 2026-12-30: "wire the other eleven fifth units as Coxeter elements".

`CoxeterTwelve.lean` makes every one of the twelve fifth units `z` the left factor of E8's Coxeter element, `x ↦ z x w`, in a simple system
of its own (`fifth_is_coxeter`). Shell 55's lists are `stepA = {2 + z}` and `stepB = {2 + z²}` over the same twelve `z`. So every pentagon
step of shell 55 is the one lattice map `2 + C⁶` of `E₈` read in one of twelve simple systems, and every pentagram step is `2 + C¹²`.

**What was there**, used by name: `fifths_coxeter`, `twelve_coxeter_hold` (`CoxeterTwelve.lean`); `icosian_twin_chain`'s pieces
`wave_twin_link`, `coxeter_steps_hold`, `shell_is_twin_square`, `steps_are_vacuum` (joins 436, 472); `steps_are_turns` (join 431);
`RH.SeedShell.stepA`, `stepB`, `fifths_twelve` (Dec27).

* **`steps_coxeter`**: every `s ∈ stepA` is `2 + C⁶` in some simple system of `E₈`, every `s ∈ stepB` is `2 + C¹²` in some simple system.
* **`twelve_twin_chain`**: for every table wave: the twin link at `K² − 1`; every fifth unit is the Coxeter element's left factor in some
  simple system (`TwelveCoxeterHold`), with join 472's reading in the first (`CoxeterStepsHold`); every pentagon and pentagram step of shell
  55 is a Coxeter step; there are `12 = 11 + 1` fifth units, `11 + 1` steps of each kind, and `120 · (11 · 13 + 1)` icosians of squared
  length 11.

**What it teaches.** The twelve that the twin chain finds at `p = 11`, the vacuum `p + 1`, is the number of simple systems in which `E₈`'s one
Coxeter element shows a different fifth unit on its left: the twelve conjugates of the fifth turn under the 120 unit icosians (each fixed by
a cyclic group of order 10, `12 = 120 / 10`, a reading not proved here). The twin square `12² = 11 · 13 + 1` counts a choice of simple system
for the pentagon step and one for the pentagram step; with the 120 units on top it is shell 55. So the twin chain's count at `(11, 13)` is a
count of Coxeter frames of `E₈`.

**Triviality check.** `steps_coxeter` is list membership and `steps_are_turns` applied to `fifths_coxeter`; `twelve_twin_chain` assembles.
The content is in `CoxeterTwelve.lean`: conjugation by a unit moves the Coxeter reading to another simple system (`transfer`), and the twelve
conjugations are checked by the kernel. Not here: the orbit count `12 = 120/10` as a theorem; that the points `(2 + z)(2 + ξ²) u` with
`z ≠ ξ` mix two simple systems in one product; why 13 is prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **Every step of shell 55 is a Coxeter step of `E₈`**: each pentagon step is `2 + C⁶` and each pentagram step `2 + C¹²`, in some simple
system. -/
theorem steps_coxeter : (∀ s ∈ stepA, PentagonCoxeter (R φ s)) ∧ (∀ s ∈ stepB, PentagramCoxeter (R φ s)) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
    rw [(steps_are_turns hz).1]
    exact (fifths_coxeter z hz).2.1
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
    rw [(steps_are_turns hz).2.2.1]
    exact (fifths_coxeter z hz).2.2

/-- **The twin chain's twelve are Coxeter frames.** For every table wave: the twin link at `K² − 1`; every fifth unit is the left factor of
`E₈`'s Coxeter element in some simple system, with join 472's reading in the first; every step of shell 55 is `2 + C⁶` or `2 + C¹²` in some
simple system; `11 + 1` fifth units and steps of each kind; and `120 · (11 · 13 + 1)` icosians of squared length 11. -/
theorem twelve_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    TwelveCoxeterHold ∧ CoxeterStepsHold ∧
    (∀ s ∈ stepA, PentagonCoxeter (R φ s)) ∧ (∀ s ∈ stepB, PentagramCoxeter (R φ s)) ∧
    fifths.length = 11 + 1 ∧ stepA.length = 11 + 1 ∧ stepB.length = 11 + 1 ∧ 11 * 13 + 1 = (11 + 1) ^ 2 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) :=
  ⟨wave_twin_link hw, twelve_coxeter_hold, coxeter_steps_hold, steps_coxeter.1, steps_coxeter.2, fifths_twelve.1,
    steps_are_vacuum.1, steps_are_vacuum.2.1, by norm_num, shell_is_twin_square.1⟩

end RH.TwinLink
