import Vendor.Whole.Dec30.TwinLink.ThirteenChain
import Vendor.Whole.Dec30.TwinLink.TetTurns

/-!
# 143, 144, 147 in the twin chain: one representation, one singlet less and three still sites more

Tom, 2026-12-30: "144 is inbewtnr 143 and 147", "wire 143 144 147 into the twin chain".

* **143** `= 11 · 13 = 12² − 1`: where the twin link reads the wave, `b(11) b(13) = b(143)`. As harmonics it is degrees `1, …, 11`,
  `3 + 5 + ⋯ + 23 = 143`: the pairs of spin-`11/2` states without the singlet (`harmonics_143`).
* **144** `= 12²`: the pairs of frames, the pairs of contacts, the harmonics of degree `0, …, 11` (`pair_character`), the twin square.
* **147** `= 144 + 3`: the sites within three steps of the close packing, which every turn of the cube moves as the 144 pairs of contacts
  plus three still sites (`RH.DrumWalls.nodes_are_pairs`).

Under the jitterbug's tetrahedral symmetry (the 24 Hurwitz units on the quaternion side, the twelve tetrahedral turns on the cube's side)
the frames and the contacts are free orbits, so 144 is twelve copies of the regular representation, and the characters differ by
constants: `χ₁₄₃ = χ₁₄₄ − 1`, `χ₁₄₇ = χ₁₄₄ + 3`. The three agree in every nontrivial kind and differ only in the trivial one, whose counts
are `11, 12, 15` (`hurwitz_143_sum`, `hurwitz_144_sum`, `tet_sums`).

**What was there**, used by name: `wave_twin_link` (join 436); `spin_frames_kind_by_kind`, `fixed_frames_hurwitz`, `hurwitz` (join 490);
`YMCentre.Toy2D.chiK_zero`; `tet`, `tet_card`, `tet_free`, `tet_rot`, `tet_sums`, `hurwitz_sums` (`TetTurns.lean`);
`RH.DrumWalls.nodes_are_pairs`, `shells_count` (Dec29); `RH.TwelveRound.ringing_seven`; `orbit_stabiliser` (join 479).

* `harmonics_143`, `harmonics_143_int`, `harmonics_144_int`: at every Hurwitz unit, the harmonics of degree `1, …, 11` have character
  `(frames fixed)² − 1` (`143` at `±1`, `−1` elsewhere), those of degree `0, …, 11` have `(frames fixed)²`.
* `hurwitz_143_sum`, `hurwitz_144_sum`: summed over the 24 Hurwitz units, `24 · 11` and `24 · 12`.
* **`between_twin_chain`**: for every table wave: the twin link at 143; `143 = 11 · 13`, `143 + 1 = 12²`, `12² + 3 = 147` with 147 the
  sites within three steps and 144 the pairs of contacts and of frames; the dimensions `143` and `144`; the Hurwitz-side characters; the
  tetrahedral turns' free action on the contacts and `147 = (fixed contacts)² + 3` at each; and the trivial-kind sums `11, 12, 15`.

**What it teaches.** The three numbers around the twin square are one object counted three ways. 144 is the pairs of the twelve (frames,
contacts, spin states); 143 removes the singlet, the one pattern of the pairs that every turn keeps for free, the degree-0 harmonic; and 147
adds three still patterns (every turn keeps, among the 147 sites, the pairs of contacts it keeps and three more). Under the jitterbug's tetrahedral symmetry all three are
twelve copies of the regular representation, plus `−1`, `0`, `+3` trivial patterns: in every kind that moves they are the same. On the
wave side the twin link reads the table wave at the twin product 143, one singlet below the square.

**Triviality check.** `harmonics_143` is `pair_character` with the degree-0 term taken out (`χ₀ = 1`); the cube side is `nodes_are_pairs`
and the kernel's counts. That the characters differ by constants is the content: it holds for the tetrahedral turns, not for the cube's
mirrors (the move through the centre keeps one site and no pair) nor for the 120 icosian units (join 490).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell StatementsV3 RH.TwistedTorus
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **143 is the harmonics of degree 1 to 11**: at every Hurwitz unit their character is `(frames fixed)² − 1`. -/
theorem harmonics_143 {h : Q8} (hh : h ∈ hurwitz) :
    ∑ l ∈ Finset.range 11, YMCentre.Toy2D.chiK (2 * (l + 1)) (rt (R φ h)) = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 - 1 := by
  have e := (spin_frames_kind_by_kind hh).2.2
  rw [show (12 : ℕ) = 11 + 1 from rfl, Finset.sum_range_succ', mul_zero, YMCentre.Toy2D.chiK_zero] at e
  linarith

theorem harmonics_143_int {h : Q8} (hh : h ∈ hurwitz) :
    ∑ l ∈ Finset.range 11, YMCentre.Toy2D.chiK (2 * (l + 1)) (rt (R φ h)) =
      (((if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then (143 : ℤ) else -1 : ℤ)) : ℝ) := by
  rw [harmonics_143 hh, fixed_frames_hurwitz hh]
  split_ifs <;> norm_num

theorem harmonics_144_int {h : Q8} (hh : h ∈ hurwitz) :
    ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h)) =
      (((if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then (144 : ℤ) else 0 : ℤ)) : ℝ) := by
  rw [(spin_frames_kind_by_kind hh).2.2, fixed_frames_hurwitz hh]
  split_ifs <;> norm_num

theorem list_sum_cast (L : List Q8) (f : Q8 → ℤ) : (L.map fun h => ((f h : ℤ) : ℝ)).sum = (((L.map f).sum : ℤ) : ℝ) := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

/-- **The harmonics of degree 1 to 11 hold eleven invariant patterns of the Hurwitz units.** -/
theorem hurwitz_143_sum :
    (hurwitz.map fun h => ∑ l ∈ Finset.range 11, YMCentre.Toy2D.chiK (2 * (l + 1)) (rt (R φ h))).sum = 24 * 11 := by
  rw [List.map_congr_left (fun h hh => harmonics_143_int hh), list_sum_cast, hurwitz_sums.1]
  norm_num

/-- **Those of degree 0 to 11 hold twelve.** -/
theorem hurwitz_144_sum :
    (hurwitz.map fun h => ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h))).sum = 24 * 12 := by
  rw [List.map_congr_left (fun h hh => harmonics_144_int hh), list_sum_cast, hurwitz_sums.2]
  norm_num

/-- **143, 144, 147 in the twin chain.** -/
theorem between_twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    -- the twin link reads the wave at 143
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ b 11 * b 13 = b 143) ∧
    -- the three numbers
    11 * 13 = 143 ∧ 143 + 1 = 12 ^ 2 ∧ 12 ^ 2 + 3 = 147 ∧ (RH.DrumWalls.ballF 3).card = 147 ∧
    (RH.TwelveRound.contacts 2).card ^ 2 = 144 ∧ orbitZ.ncard ^ 2 = 144 ∧
    ∑ l ∈ Finset.range 11, (2 * (l + 1) + 1) = 143 ∧ ∑ l ∈ Finset.range 12, (2 * l + 1) = 144 ∧
    -- the Hurwitz units: 143 is the pairs of frames less the singlet
    (∀ h ∈ hurwitz,
      ∑ l ∈ Finset.range 11, YMCentre.Toy2D.chiK (2 * (l + 1)) (rt (R φ h)) = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 - 1 ∧
      ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h)) = ((fixedFrames (R φ h)).ncard : ℝ) ^ 2 ∧
      (fixedFrames (R φ h)).ncard = if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then 12 else 0) ∧
    -- the tetrahedral turns: 147 is the pairs of contacts plus three
    (Finset.univ.filter tet).card = 12 ∧
    (∀ g : RH.TwelveRound.Move, tet g →
      ((RH.TwelveRound.contacts 2).filter fun v => RH.TwelveRound.move g v = v).card = (if g = RH.DrumWalls.one then 12 else 0) ∧
      ((RH.DrumWalls.ballF 3).filter fun v => RH.TwelveRound.move g v = v).card =
        ((RH.TwelveRound.contacts 2).filter fun v => RH.TwelveRound.move g v = v).card ^ 2 + 3) ∧
    -- the trivial kind: 11, 12, 15
    (hurwitz.map fun h => ∑ l ∈ Finset.range 11, YMCentre.Toy2D.chiK (2 * (l + 1)) (rt (R φ h))).sum = 24 * 11 ∧
    (hurwitz.map fun h => ∑ l ∈ Finset.range 12, YMCentre.Toy2D.chiK (2 * l) (rt (R φ h))).sum = 24 * 12 ∧
    ∑ g ∈ Finset.univ.filter tet, ((RH.DrumWalls.ballF 3).filter fun v => RH.TwelveRound.move g v = v).card = 12 * 15 ∧
    ∑ g ∈ Finset.univ.filter tet, ((RH.TwelveRound.contacts 2).filter fun v => RH.TwelveRound.move g v = v).card ^ 2 = 12 * 12 := by
  obtain ⟨b, hb, hbl, hlink⟩ := wave_twin_link hw
  have h143 : b 11 * b 13 = b 143 := by
    have := hlink 11 (by norm_num) (by norm_num)
    norm_num at this
    exact this
  obtain ⟨-, h12, -⟩ := orbit_stabiliser.2
  obtain ⟨-, -, -, -, -, -, hb3, -⟩ := RH.DrumWalls.shells_count
  refine ⟨⟨b, hb, hbl, h143⟩, by norm_num, by norm_num, by norm_num, hb3, by rw [RH.TwelveRound.ringing_seven.1]; norm_num,
    by rw [h12]; norm_num, by decide, by decide, fun h hh => ⟨harmonics_143 hh, (spin_frames_kind_by_kind hh).2.2,
    fixed_frames_hurwitz hh⟩, tet_card, fun g hg => ⟨tet_free g hg, RH.DrumWalls.nodes_are_pairs.1 g (tet_rot g hg)⟩,
    hurwitz_143_sum, hurwitz_144_sum, tet_sums.1, tet_sums.2⟩

end RH.TwinLink
