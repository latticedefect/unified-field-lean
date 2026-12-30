import Vendor.Whole.Dec30.TwinLink.OrbitChain
import Vendor.Whole.Dec30.TwinLink.FrameDecagons
import Vendor.Whole.Dec27.SeedShell.Seed
import Vendor.Whole.Dec30.TwinPrime.TwinPrime

/-!
# The twelve frames in the twin chain and the seed: decagons, icosahedron vertices, contacts, spin `11/2`, and the 144 by angle

Tom, 2026-12-30: "wire the twelve frames into the twin chain and other stuff".

The twelve Coxeter frames of `E₈` (joins 476, 479) are the conjugates of the fifth unit `ζ`. The tree counts twelve in several other places;
here they are put in one statement with the frames.

**What was there**, used by name.
- The frames: `orbit_stabiliser`, `twelve_frames`, `orbit_eq` (join 479); `steps_coxeter` (join 476); `twelve_decagons`,
  `rhomb_turns_on_decagon` (`FrameDecagons.lean`).
- The twin chain: `wave_twin_link`, `shell_is_twin_square` (join 436).
- The seed (Dec27, `SeedShell`): `axes_golden` (the axes of the twelve fifth units are the golden stage `P(φ)` of the jitterbug, the
  icosahedron), `vertex_contact` (each axis sits at exactly one contact of the close packing, stretched), `shell_contacts` (shell 55 is
  `120 · (number of contacts)²`), `seed_angles` (the 144 ordered pairs of fifth units by angle: 12, 60, 60, 12), `RH.TwelveRound.ringing_seven`
  (twelve contacts), `RH.FoldOrbits.spinAxis` (Tom's spin `(N − 1)/2`).
- The twin prime folder (Dec30): `RH.TwinPrime.six_dvd_succ_of_twin` (every twin pair past `(3, 5)` sits around a multiple of 6).

* **`frames_twin_chain`**: for every table wave: the twin link; `120 = 12 · 10`; the twelve frames, each a Coxeter frame with its two steps;
  every step of shell 55 a Coxeter step; the 600-cell's vertices in twelve great decagons, one per frame; the rhomb turns on the decagon
  through 1; each frame's axis a vertex of the golden icosahedron at exactly one contact; as many contacts as frames; the frames' spin
  `(12 − 1)/2 = 11/2`; the 144 pairs of frames by angle `12 + 60 + 60 + 12`; shell 55 as `120 · (contacts)²`; the twelve as `11 + 1`; the twin
  square; and every twin middle past `(3, 5)` a multiple of 6.

**What it teaches.** One twelve runs through the tree: the fifth units, the Coxeter frames of `E₈`, the great decagons of the 600-cell, the
vertices of the icosahedron, the contacts of the close packing, the states of a spin `11/2`, and, at the twin pair `(11, 13)`, the vacuum
`p + 1`. The frames make the identifications maps, not equal counts: frame `z` is the decagon of units carrying `ζ` to `z`, and the vertex
`axisOf z` of the icosahedron, and the contact over it. The twin square `144 = 11 · 13 + 1` is then the ordered pairs of frames, and the 120
units sort them by the angle between their axes into `12 + 60 + 60 + 12`: a frame with itself, with its five neighbours, with their five
opposites, and with its antipode. The spin of the frames' multiplet is `(12 − 1)/2 = 11/2`, half the lower twin.

**Triviality check.** `frames_twin_chain` assembles theorems proved here and in `SeedShell`, `TwinPrime`; the new statements are in
`FrameDecagons.lean` and `FifthOrbit.lean`. The identification of the frames with the spin states is a count only (`Seed.lean`'s own
"not here" stands: the contacts and the states agree in number and split, not kind by kind). Not here: why 13 is prime; why the twin middle
and the frames' right factor `ω` both carry 6 (the middle's 6 is the elementary `6 ∣ p + 1`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)
open scoped Matrix

local notation "φ" => goldenRatio

/-- **The twelve frames, start to finish.** For every table wave: the twin link; the 120 unit icosians split `12 · 10` at `ζ`; every frame
is a Coxeter frame of `E₈` with its two steps, and every step of shell 55 is a Coxeter step; the 600-cell's vertices lie in twelve great
decagons, one per frame; the rhomb turns lie on the decagon through 1; each frame's axis is a vertex of the golden icosahedron at exactly one
contact, and there are as many contacts as frames; the frames' spin is `11/2`; the 144 ordered pairs of fifth units split by angle
`12 + 60 + 60 + 12`; shell 55 is `120 · (contacts)²`; the twelve is `11 + 1`; and every twin middle past `(3, 5)` is a multiple of 6. -/
theorem frames_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- the split and the frames
    (Uset φ).ncard = orbitZ.ncard * centZ.ncard ∧ orbitZ.ncard = 12 ∧ centZ.ncard = 10 ∧
    (∀ y ∈ orbitZ, (∃ w : Q8, w ∈ units ∧ w.x0 = hf ∧ TurnCoxeter y (R φ w)) ∧ PentagonCoxeter (2 + y) ∧
      PentagramCoxeter (2 + y * y)) ∧
    (∀ s ∈ stepA, PentagonCoxeter (R φ s)) ∧ (∀ s ∈ stepB, PentagramCoxeter (R φ s)) ∧
    -- the twelve great decagons of the 600-cell
    (∀ x ∈ Uset φ, ∃! z, z ∈ fifths ∧ x ∈ fiberZ z) ∧
    (∀ z ∈ fifths, (fiberZ z).ncard = 10 ∧ ∃ u ∈ units, fiberZ z = {x | ∃ n < 10, R φ u * (-R φ zeta5) ^ n = x} ∧
      ∀ x ∈ fiberZ z, Quaternion.normSq x = 1 ∧ ∃ a b : ℝ, x = a • R φ u + b • (R φ u * R φ zeta5)) ∧
    (R φ zeta5 = (-R φ zeta5) ^ 6 ∧ R φ zeta5 * R φ zeta5 = (-R φ zeta5) ^ 2) ∧
    -- icosahedron vertices and contacts
    (∀ z ∈ fifths, axisOf z ∈ Jitterbug.P φ ∧ ∃! c, c ∈ RH.TwelveRound.contacts 2 ∧ stretch φ c = axisOf z) ∧
    (RH.TwelveRound.contacts 2).card = orbitZ.ncard ∧
    -- spin 11/2
    RH.FoldOrbits.spinAxis (orbitZ.ncard : ℝ) = 11 / 2 ∧
    -- the 144 pairs by angle
    (fifths.flatMap fun z => fifths.map fun w => GoldenIcosian.cm z.x1 w.x1 + GoldenIcosian.cm z.x2 w.x2 + GoldenIcosian.cm z.x3 w.x3).Perm
      (List.replicate 12 (2, 1) ++ List.replicate 60 (0, 1) ++ List.replicate 60 (0, -1) ++ List.replicate 12 (-2, -1)) ∧
    -- shell 55 by contacts, the twelve as the vacuum at 11, the twin square
    {v : Fin 8 → ℤ | v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) = 2 * 55 ∧ across v < φ⁻¹}.ncard = 120 * (RH.TwelveRound.contacts 2).card ^ 2 ∧
    orbitZ.ncard = 11 + 1 ∧ 11 * 13 + 1 = (11 + 1) ^ 2 ∧
    {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) ∧
    -- every twin middle past (3, 5) is a multiple of 6
    (∀ p : ℕ, 5 ≤ p → p.Prime → (p + 2).Prime → 6 ∣ p + 1) := by
  obtain ⟨hmul, -, h12, h10⟩ := orbit_stabiliser
  obtain ⟨hdA, hdB, -⟩ := twelve_decagons
  obtain ⟨h6, h2, -, -⟩ := rhomb_turns_on_decagon
  refine ⟨wave_twin_link hw, hmul, h12, h10, twelve_frames.1, steps_coxeter.1, steps_coxeter.2, hdA, hdB, ⟨h6, h2⟩,
    fun z hz => ⟨(axes_golden _).1 ⟨z, hz, rfl⟩, vertex_contact z hz⟩, by rw [h12, RH.TwelveRound.ringing_seven.1], ?_,
    seed_angles, shell_contacts, h12, by norm_num, shell_is_twin_square.1,
    fun p h5 hp hq => RH.TwinPrime.six_dvd_succ_of_twin h5 hp hq⟩
  rw [h12]; unfold RH.FoldOrbits.spinAxis; norm_num

end RH.TwinLink
