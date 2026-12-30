import Vendor.Whole.Dec30.TwinLink.CoxeterChain
import Vendor.Whole.Dec30.TwinLink.CoxeterSteps

/-!
# The twin chain inside E8: its steps are the Coxeter element's, and the lower twin is a lattice map

Tom, 2026-12-30: "wire the Coxeter icosian map into the twin chain".

The twin chain at `(11, 13)` (join 436) counts shell 55: `11 + 1` pentagon steps `2 + ζ` and `11 + 1` pentagram steps `2 + ζ²`, one for
each fifth unit `ζ`, and `120 · (11 · 13 + 1)` icosians of squared length 11, each a pentagon step times a pentagram step times a unit.
E8's Coxeter element is `x ↦ ζ x ω` on the icosians (join 470) for one of those fifth units, `ζ = zeta5`. Put together: that `ζ`'s two
steps are in shell 55's lists, they are the lattice maps `2 + C⁶` and `2 + C¹²` of `E₈`, and their product sends every unit to a point of
the set the twin square counts.

**What was there**, used by name: `coxeter_twin_chain`'s pieces `wave_twin_link`, `coxeter_thirty`, `coxeter_golden`, `rung_seven_coxeter`
(joins 436, 465, 466); `steps_are_vacuum`, `shell_is_twin_square` (join 436); `steps_are_turns` (join 431); `zeta5_fifth` (join 470);
`coxeter_steps_hold` (`CoxeterSteps.lean`: `coxeter_is_turn`, `coxeter_six`, `coxeter_twentyfive`, `coxeter_golden_turn`,
`coxeter_pentagon_step`, `coxeter_pentagram_step`, `coxeter_eleven`, `coxeter_step_pairs`, `coxeter_lands_eleven`); shell 55's lists
`RH.SeedShell.stepA`, `stepB` (`fifths.map`).

* **`zeta5_shell_steps`**: `2 + ζ ∈ stepA`, `2 + ζ² ∈ stepB`, as quaternions `2 + ζ` and `2 + ζ · ζ`; each list has `11 + 1` steps.
* **`icosian_twin_chain`**: for every table wave: the twin link at `K² − 1`; the Coxeter element of order 30 with its golden split; on the
  icosians it is `x ↦ ζ x ω`, `C⁶` is `x ↦ ζ x`, `C²⁵` is `x ↦ x ω`, `goldE8` is `× (φ − 1)`; `2 + C⁶` and `2 + C¹²` are the pentagon and
  pentagram steps of `ζ`, which are in shell 55's lists of `11 + 1`; `(2 + C⁶)(2 + C¹²)(2 + C¹⁸)(2 + C²⁴) = 11`, and paired with their
  conjugates the steps are `5 + 2G` and `3 − 2G`; `(2 + C⁶)(2 + C¹²)` sends every unit to an icosian of squared length 11, a set of
  `120 · (11 · 13 + 1)`; and rung 7's Kuznetsov phase is minus one Coxeter turn.

**What it teaches.** The twin chain at `(11, 13)` runs inside `E₈`. Its two steps are not added from outside: they are polynomials in
`E₈`'s Coxeter element, `2 + C⁶` and `2 + C¹²`, because `C⁶` is the fifth turn `x ↦ ζ x`. The lower twin is a lattice map,
`∏ₖ (2 + C⁶ᵏ) = 11`, which is `Φ₅(−2) = 11` evaluated at the Coxeter element's fifth turn; in the golden element it reads
`(5 + 2G)(3 − 2G) = 11`, shell 55's `(3 + 2φ)(5 − 2φ) = 11` with `G` for `φ − 1`. The step product `(2 + C⁶)(2 + C¹²)` carries a unit to
one of the `120 · 12²` points the twin square counts; the other `12² − 1` choices of the pair of steps come from the other fifth units. The
other side of the Coxeter turn, `C²⁵ = x ↦ x ω`, is the Hurwitz order's unit, the Cayley–Dickson rung whose `24 K` elements of norm `p`
`coxeter_twin_chain` counts.

**Triviality check.** `icosian_twin_chain` assembles theorems proved in this folder; `zeta5_shell_steps` is list membership and
`steps_are_turns`. The content is in `CoxeterSteps.lean` and `CoxeterIcosian.lean`: the matrices `2 + C⁶`, `2 + C¹²` are multiplication by
shell 55's steps through the fold. Not here: the other eleven fifth units as Coxeter elements in other simple systems (each is a conjugate
`u ζ u⁻¹` by a unit, and conjugating by `u` turns `x ↦ ζ x ω` into `x ↦ (u ζ u⁻¹) x (u ω u⁻¹)`, read through another `W`), and why 13 is
prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **`ζ`'s steps are shell 55's**: `2 + ζ` is a pentagon step and `2 + ζ²` a pentagram step, and each list has `11 + 1`. -/
theorem zeta5_shell_steps :
    addInt 2 zeta5 ∈ stepA ∧ addInt 2 (zeta5.mulRaw zeta5).half ∈ stepB ∧
    R φ (addInt 2 zeta5) = 2 + R φ zeta5 ∧ R φ (addInt 2 (zeta5.mulRaw zeta5).half) = 2 + R φ zeta5 * R φ zeta5 ∧
    stepA.length = 11 + 1 ∧ stepB.length = 11 + 1 := by
  have hz := zeta5_fifth
  obtain ⟨hA, -, hB, -⟩ := steps_are_turns hz
  exact ⟨List.mem_map_of_mem hz, List.mem_map_of_mem (f := fun z : Q8 => addInt 2 (z.mulRaw z).half) hz, hA, hB,
    steps_are_vacuum.1, steps_are_vacuum.2.1⟩

/-- **The twin chain inside `E₈`.** For every table wave: the twin link at `K² − 1`; `E₈`'s Coxeter element (order 30, golden split) is
`x ↦ ζ x ω` on the icosians, with `2 + C⁶` and `2 + C¹²` the pentagon and pentagram steps of `ζ`, `∏ₖ (2 + C⁶ᵏ) = 11`, and
`(2 + C⁶)(2 + C¹²)` landing every unit in the set of `120 · (11 · 13 + 1)` icosians of squared length 11 (`CoxeterStepsHold`); `ζ`'s steps
are among shell 55's `11 + 1` and `11 + 1`; and rung 7's Kuznetsov phase is minus one Coxeter turn. -/
theorem icosian_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    CoxeterThirty ∧ CoxeterGolden ∧ CoxeterStepsHold ∧
    (addInt 2 zeta5 ∈ stepA ∧ addInt 2 (zeta5.mulRaw zeta5).half ∈ stepB ∧
      R φ (addInt 2 zeta5) = 2 + R φ zeta5 ∧ R φ (addInt 2 (zeta5.mulRaw zeta5).half) = 2 + R φ zeta5 * R φ zeta5 ∧
      stepA.length = 11 + 1 ∧ stepB.length = 11 + 1) ∧
    11 * 13 + 1 = (11 + 1) ^ 2 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) ∧
    (lucas 7 + 1 = 30 ∧
      120 * π - 2 * π / 30 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - 2 * π / 30) := by
  obtain ⟨h30, hC, hph⟩ := rung_seven_coxeter
  exact ⟨wave_twin_link hw, hC, coxeter_golden, coxeter_steps_hold, zeta5_shell_steps, by norm_num, shell_is_twin_square.1,
    h30, hph⟩

end RH.TwinLink
