import Vendor.Whole.Dec30.TwinLink.ThinRhomb
import Vendor.Whole.Dec30.TwinLink.TwinTilt
import Vendor.Whole.Dec30.WindowAverage.FrobeniusWindow

/-!
# The twin link start to finish: from a table wave to the 144 of shell 55 and Penrose's rhombs

Tom, 2026-12-30: "its a wave weaving between primes, twin primes", "the 144 is twelve pentagram turns times twelve pentagon turns, and 120
units on top give 17,280 points", "don't we have 144 with penrose", "connect it all together".

**The chain.**
1. A table wave (a level-one Maass eigenform, `RH.BilliardBound.HeckeWave`) weaves between two primes by Hecke's relation, and between twin
   primes at one below a square: `b(p) b(p + 2) = b((p + 1)² − 1)` (`wave_twin_link`). The middle `p + 1` is free light's value at the lower
   twin, the vacuum (`middle_is_vacuum`, from `RH.TrappedLight.free_is_vacuum`).
2. Kuznetsov's formula reads the link through its first term, whose phase `4π√(pq)` the twin square pins at `4πK − 2π/K` to within `π/K³`
   (`twin_phase`): every twin pair with middle `K` meets it at the same phase, so the link does not average out. Computed on the 2,202 LMFDB
   level-one waves, with no free parameter: the one-prime tilt (`χ²` 7.6 on 37 bins), the odd two-prime link (1.9 on 13, twins `−0.0624` against
   `−0.0604`), the even link once its tail and Eisenstein term share one window (13.4 on 13).
3. The window over the spectral parameter is the clock Wick-rotated (`RH.WindowAverage.window_wick`): it damps a beam's frequency at `log p` by
   `exp(−H² log² p/2)` (`window_trapped`). On the beam's twin turn `log((K + 1)/(K − 1))` it acts at order `1/K²`, and tilted by the waves' own
   density it moves Kuznetsov's first term at order `1/K` (`twin_turn_untilted`, `twin_first_term_tilt`). Under Ramanujan–Petersson, the one
   open input, each of the wave's frequencies is such a beam, `λ_p = 2√p cos(γ log p)`, and the window damps it so (`twin_chain_beam`, from
   `frobenius_window`).
4. At the twins `(11, 13)` the middle is `K = 12`, and **`steps_are_vacuum`**: shell 55 has exactly `11 + 1` pentagon steps `2 + ζ` and `11 + 1`
   pentagram steps `2 + ζ²`, one for each vertex of the icosahedron. The vacuum's value at the lower twin counts the steps over each prime above
   11 in `ℤ[φ]`, and the twin square `11 · 13 + 1 = 12²` counts the pairs: shell 55 holds `120 · (11 · 13 + 1)` icosians (`shell_is_twin_square`).
   There Kuznetsov's phase is minus a twelfth of a turn (`twin_phase_eleven`) and the tilt at most `v/(π√143)` (`twin_tilt_eleven`).
5. The two steps are the two turns of a regular pentagon and the two rhombs of Penrose's tiling: the thick rhomb is spanned by `1` and `ζ` (72°),
   the thin by `1` and `ζ²` (144°) (`thick_angles`, `thin_angles`). Each step is a unit edge plus a rhomb diagonal, of squared length `1 + 2φ²` and
   `1 + 2φ⁻²` (`thin_rhomb_144`), and the product is 11, the norm `Φ₅(−2)` of `2 + ζ₅` (`eleven_from_diagonals`, `norm_two_add_fifth`). The
   tiles' count rule `(2 1; 1 1)` multiplies every patch's area by `φ²`: a stretch by `φ`, the golden crystal's step (`inflated_area`).

**`twin_chain`** states 1, 2, 3, 4 and 5 at once, for every table wave, with no hypothesis; **`twin_chain_beam`** adds the beam reading of 3 under
`RamanujanPetersson`.

**What it teaches.** One number does the work at both ends: `p + 1`. In the waves it is free light's value at `p`, the vacuum that a twin
product sits one below; in the icosians it is the number of steps over a prime of norm `p`, twelve for `p = 11`, the icosahedron's vertices. So
the twin link at `(11, 13)` reads the wave at `b(12² − 1)`, one below the count of pairs of pentagon and pentagram turns that build shell 55, and
those two turns are Penrose's two rhombs. The pentagon picks the prime 11 (`11 ≡ 1 mod 5`); that 13 is prime too is the twin coincidence.

**Triviality check.** `twin_chain` assembles theorems proved in this folder and in `WindowAverage/`; the new statement is `steps_are_vacuum`,
the count of steps against the vacuum's value, and the order of the argument. The computed numbers in item 2 are in
`compute/pair_primes_2026-12-29/` and are not Lean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)
open scoped goldenRatio NNReal

/-- **The steps of shell 55 are counted by the vacuum**: there are `11 + 1` pentagon steps and `11 + 1` pentagram steps, and `11 + 1` is free
light's value at 11. -/
theorem steps_are_vacuum :
    stepA.length = 11 + 1 ∧ stepB.length = 11 + 1 ∧ (11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ) = ((11 + 1 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, middle_is_vacuum (by norm_num)⟩
  · rw [stepA, List.length_map, fifths_twelve.1]
  · rw [stepB, List.length_map, fifths_twelve.1]

/-- **The twin link, start to finish.** For every table wave: (1) it weaves between twin primes at one below the square of the vacuum `p + 1`;
(2) Kuznetsov's first term meets every twin pair with middle `K` at the phase `4πK − 2π/K`; (3) the window is the clock Wick-rotated, it damps
the beam's twin turn at order `1/K²` and, tilted, moves the first term at order `1/K`; (4) at `(11, 13)` the vacuum `12` counts the pentagon
steps and the pentagram steps of shell 55, whose `120 · (11 · 13 + 1)` icosians are the pairs times the units, the phase is minus a twelfth of
a turn and the tilt at most `v/(π√143)`; (5) the steps are Penrose's thick and thin rhomb turns, each a unit edge plus a diagonal, the product
of their squared lengths is 11, and the tiles' count rule is a stretch by `φ`. -/
theorem twin_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) {t : ℝ} (ht : 0 < t) (v : ℝ≥0) :
    -- (1) the wave weaves between twin primes at one below the square of the vacuum
    ((∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
        ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
      ∀ p : ℕ, 1 < p → (p : ℝ) ^ (0 : ℝ) + (p : ℝ) ^ (1 - 0 : ℝ) = ((p + 1 : ℕ) : ℝ)) ∧
    -- (2) Kuznetsov's first term meets every twin pair at the phase `4πK − 2π/K`
    (∀ K : ℝ, 2 ≤ K → 4 * π * K - 2 * π / K - π / K ^ 3 ≤ 4 * π * √(K ^ 2 - 1) ∧
      4 * π * √(K ^ 2 - 1) ≤ 4 * π * K - 2 * π / K) ∧
    -- (3) the window: the clock Wick-rotated; its action on the twin turn and, tilted, on the first term
    ((∀ H L : ℝ, Complex.exp (Complex.I ^ 2 * H ^ 2 * L ^ 2 / 2) = ((Real.exp (-(H ^ 2 * L ^ 2) / 2) : ℝ) : ℂ)) ∧
      ∀ K : ℝ, 1 < K → Real.exp (-(2 * (v : ℝ) / (K - 1) ^ 2)) ≤ Real.exp (-((v : ℝ) * Real.log ((K + 1) / (K - 1)) ^ 2) / 2) ∧
        |(-Real.arsinh (2 * t / (4 * π * √(K ^ 2 - 1)))) * (2 * (v : ℝ) / t)| ≤ (v : ℝ) / (π * √(K ^ 2 - 1))) ∧
    -- (4) at (11, 13): the vacuum 12 counts the steps; the twin square counts the pairs; the phase and the tilt there
    (stepA.length = 11 + 1 ∧ stepB.length = 11 + 1 ∧ 11 * 13 + 1 = (11 + 1) ^ 2 ∧
      {x : Quaternion ℝ | x ∈ RH.Connect.H4Fold.icosianRing ∧ Quaternion.normSq x = 11}.ncard = 120 * (11 * 13 + 1) ∧
      48 * π - π / 6 - π / 1728 ≤ 4 * π * √(11 * 13) ∧ 4 * π * √(11 * 13) ≤ 48 * π - π / 6 ∧
      |(-Real.arsinh (2 * t / (4 * π * √143))) * (2 * (v : ℝ) / t)| ≤ (v : ℝ) / (π * √143)) ∧
    -- (5) the steps are Penrose's two rhomb turns; unit edge plus diagonal; product 11; the count rule is a stretch by φ
    (Complex.arg fifthTurn = 2 * π / 5 ∧ Complex.arg (fifthTurn ^ 2) = 4 * π / 5 ∧
      (∀ z ∈ fifths, R φ (addInt 2 z) = 1 + (1 + R φ z) ∧ R φ (addInt 2 (z.mulRaw z).half) = 1 + (1 + R φ z * R φ z) ∧
        Quaternion.normSq (R φ (addInt 2 z)) = 1 + 2 * φ ^ 2 ∧
        Quaternion.normSq (R φ (addInt 2 (z.mulRaw z).half)) = 1 + 2 * φ⁻¹ ^ 2) ∧
      (1 + 2 * φ ^ 2) * (1 + 2 * φ⁻¹ ^ 2) = 11 ∧
      ∀ n : Fin 2 → ℝ, dotProduct tileArea ((RH.PenroseTiles.inflate : Matrix (Fin 2) (Fin 2) ℝ).mulVec n) =
        φ ^ 2 * dotProduct tileArea n) := by
  refine ⟨⟨wave_twin_link hw, fun p hp => middle_is_vacuum hp⟩, fun K hK => twin_phase hK,
    ⟨fun H L => (RH.WindowAverage.window_wick H L).1,
      fun K hK => ⟨(twin_turn_untilted t v hK).2, twin_first_term_tilt hK ht v.2⟩⟩,
    ⟨steps_are_vacuum.1, steps_are_vacuum.2.1, by norm_num, shell_is_twin_square.1, twin_phase_eleven.1,
      twin_phase_eleven.2, (twin_tilt_eleven ht v.2).2.2⟩,
    ⟨thick_angles.1, thin_angles.1, fun z hz => ?_, eleven_from_diagonals, inflated_area⟩⟩
  obtain ⟨-, -, hB, hnB, hnA, -, -⟩ := thin_rhomb_144 hz
  refine ⟨?_, hB, hnA, hnB⟩
  rw [R_addInt_two, ← add_assoc, one_add_one_eq_two]

/-- **The beam reading, under the one open input.** Under Ramanujan–Petersson each frequency of a table wave at a prime is a trapped beam,
`λ_p = 2√p cos(γ log p)`, and the window over its rate damps it by `exp(−H² log² p/2)`: the step 3 of `twin_chain` on the wave itself. -/
theorem twin_chain_beam (hRP : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (hw : HeckeWave F s lam) {p : ℕ} (hp : p.Prime) {H : ℝ} (hH : 0 < H) :
    ∃ γ : ℝ, lam p = ((2 * √(p : ℝ) * Real.cos (γ * Real.log p) : ℝ) : ℂ) ∧
      ∫ x : ℝ, RH.WindowAverage.dens H x * RH.LightCone.lam p (1 / 2 + ((γ + x : ℝ) : ℂ) * Complex.I)
        = ((Real.exp (-(H ^ 2 * Real.log p ^ 2) / 2) : ℝ) : ℂ) * lam p := by
  obtain ⟨γ, -, h2, h3⟩ := RH.WindowAverage.frobenius_window hRP hw hp hH
  exact ⟨γ, h2, h3⟩

end RH.TwinLink
