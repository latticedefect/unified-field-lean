import Vendor.Whole.Dec30.TwinLink.TwelveChain
import Vendor.Whole.Dec30.TwinLink.FifthOrbit

/-!
# The vacuum at 11 is 120 / 10: the twin chain's twelve is the orbit of the fifth turn

Tom, 2026-12-30: "Prove 12 = 120/10. Show ζ's centraliser among the 120 unit icosians has 10 elements, giving 12 frames".

`FifthOrbit.lean` splits the 120 unit icosians at the fifth unit `ζ`: ten commute with it (the powers of `−ζ`), its conjugates are the twelve
fifth units, `120 = 12 · 10`. The twin chain at `(11, 13)` counts `11 + 1` steps of each kind, the vacuum's value at the lower twin
(join 436). Here the two twelves are one: the vacuum at 11 is the index of the fifth turn's centraliser in the unit icosians, and each of the
twelve conjugates is a Coxeter frame of `E₈` (join 476).

**What was there**, used by name: `orbit_stabiliser`, `centraliser_cyclic`, `orbit_eq`, `twelve_frames` (`FifthOrbit.lean`);
`steps_coxeter` (join 476); `wave_twin_link`, `steps_are_vacuum`, `shell_is_twin_square` (join 436).

* **`orbit_twin_chain`**: for every table wave: the twin link at `K² − 1`; the 120 unit icosians; `ζ`'s centraliser, ten elements, the powers
  of `−ζ`; its orbit, the twelve fifth units; `120 = 12 · 10`; the orbit has `11 + 1` elements, the vacuum's value at 11; every conjugate
  is a Coxeter frame with its two steps; every step of shell 55 is a Coxeter step; and `120 · (11 · 13 + 1)` icosians of squared length 11.

**What it teaches.** `p + 1 = 12` at `p = 11` is the number of fifth units, and that number is `120/10`: the unit icosians, divided by the
turns that fix one pentagon axis (five turns about it, and `−1`). So the vacuum value the twin link sits one below, at the lower twin 11, is
the index of a stabiliser in the binary icosahedral group, and the twin square `12² = 11 · 13 + 1` is the number of pairs of Coxeter
frames. That `11 + 1` equals `120/10` is a coincidence of the prime 11 with the icosahedron (`11 ≡ 1 mod 5`, and `12` vertices); at other
twins the vacuum `p + 1` and the icosahedron's twelve differ, and the chain keeps the vacuum, not the twelve.

**Triviality check.** `orbit_twin_chain` assembles; the content is in `FifthOrbit.lean` (the orbit–stabiliser counts over the 120 units,
checked by the kernel and read at `φ`). Not here: why 13 is prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

local notation "φ" => goldenRatio

/-- **The vacuum at 11 is `120 / 10`.** For every table wave: the twin link; the 120 unit icosians split at `ζ` into a centraliser of ten (the
powers of `−ζ`) and an orbit of twelve (the fifth units), `120 = 12 · 10`; the twelve is `11 + 1`, the vacuum's value at the lower twin;
every conjugate of `ζ` is a Coxeter frame of `E₈` with its two steps; every step of shell 55 is a Coxeter step; and shell 55 holds
`120 · (11 · 13 + 1)` icosians of squared length 11. -/
theorem orbit_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    (Uset φ).ncard = 120 ∧ centZ.ncard = 10 ∧ centZ = {x | ∃ n < 10, (-R φ zeta5) ^ n = x} ∧
    orbitZ = R φ '' {z | z ∈ fifths} ∧ orbitZ.ncard = 12 ∧ (Uset φ).ncard = orbitZ.ncard * centZ.ncard ∧
    orbitZ.ncard = 11 + 1 ∧ (11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ) = ((11 + 1 : ℕ) : ℝ) ∧
    (∀ y ∈ orbitZ, (∃ w : Q8, w ∈ units ∧ w.x0 = hf ∧ TurnCoxeter y (R φ w)) ∧ PentagonCoxeter (2 + y) ∧
      PentagramCoxeter (2 + y * y)) ∧
    (∀ s ∈ stepA, PentagonCoxeter (R φ s)) ∧ (∀ s ∈ stepB, PentagramCoxeter (R φ s)) ∧
    11 * 13 + 1 = (11 + 1) ^ 2 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) := by
  obtain ⟨hmul, h120, h12, h10⟩ := orbit_stabiliser
  exact ⟨wave_twin_link hw, h120, h10, centraliser_cyclic, orbit_eq, h12, hmul, h12, steps_are_vacuum.2.2,
    twelve_frames.1, steps_coxeter.1, steps_coxeter.2, by norm_num, shell_is_twin_square.1⟩

end RH.TwinLink
