# READ_BILLIARD: what the billiard and cosmology Lean states (2026-12-24)

A reading, not a proof. The question put to it: what must still be shown to have a theorem about quantum gravity in this
tree. This file says what the Lean of the billiard (Hartnoll–Yang's Wheeler–DeWitt problem on a hyperbolic triangle) and of
the cosmology modules states, read from the Lean. Docstrings, headers and notes are quoted as such. Code blocks are copied
from the source by script, statement only, proofs cut. Nothing was built or run in Lean for this reading.

Path prefixes: `BB` = `Vendor/Whole/Dec21/BilliardBound`, `HA` = `Vendor/Whole/Dec22/HartnollAdelic`,
`FDS` = `Vendor/Whole/Dec21/FrontierDeSitter`, `QR` = `Vendor/Whole/Dec22/QuaternionRung`,
`TH` = `Vendor/Whole/Dec18/TurokCmHartnollMp`.

## In short

1. **Defined, not derived.** No Lean statement in these folders starts from Einstein's equations, a metric, an action or a
   Hamiltonian constraint. The table, the walls, the Kasner exponents, the epoch map, the Gauss map, the Friedmann polynomial
   and the de Sitter potential are each a `def`, and the paper is cited in a docstring.
2. **The quantum statement** is about the spatial eigenvalue problem `−y²Δψ = s(1 − s)ψ` on the table with `ψ = 0` on the
   walls. Proved with no hypothesis: infinitely many pairwise orthogonal smooth solutions that are also Hecke eigenfunctions,
   each with `Re s = ½` and `(Im s)² ≥ 4π² − ¼`. Not stated: completeness, Weyl's law, time evolution, unitarity, a
   probability interpretation.
3. **The `L`-function** of every such wave: Euler product on `Re w > 1`, entire completed function, functional equation. Proved
   with no hypothesis. The Ramanujan–Petersson bound enters only as a hypothesis.
4. **Classical side**: the Gauss measure is proved invariant under the Gauss map. Ergodicity, mixing and Mayer's determinant
   identity are not stated.
5. **Quantum to classical**: no theorem in these folders joins them. The Selberg trace formula is a `Prop` that theorems take as a hypothesis.
6. **One point of space**: no module of these folders has more than one point of space. The `ℍ³` and `ℍ⁵` modules have groups and Hecke
   operators, and no Laplacian, table, wave or eigenvalue.

## 0. What was read

"By statement" means: the signature of every theorem and definition was extracted by script and read, with long signatures
cut at 260 to 1300 characters; proofs were not read. "Filtered" means only some of the extracted signatures were looked at.
"+ header" means the module docstring was also read. No Lean file was read in full, proofs included.

| File | Lines | How read |
|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/Compact.lean` | 346 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/EnergyBound.lean` | 166 | by statement + header |
| `Vendor/Whole/Dec21/BilliardBound/Existence.lean` | 284 | by statement + header |
| `Vendor/Whole/Dec21/BilliardBound/Fold.lean` | 278 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Gradient.lean` | 85 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Green.lean` | 267 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Hecke.lean` | 275 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeCoset.lean` | 319 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeCount.lean` | 214 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeOperator.lean` | 201 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeReindex.lean` | 168 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeSymm.lean` | 216 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean` | 187 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | 171 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/KernelCalculus.lean` | 199 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Laplace.lean` | 157 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | 341 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Parts.lean` | 219 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean` | 363 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Slice.lean` | 130 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean` | 240 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | 209 | by statement |
| `Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean` | 144 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean` | 173 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/BesselUnique.lean` | 268 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/BianchiHecke.lean` | 286 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean` | 381 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/CycleDilation.lean` | 66 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/DirichletHecke.lean` | 495 | filtered |
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` | 541 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/EpochErgo.lean` | 75 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/FluxCornerSupersingular.lean` | 221 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean` | 367 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/HYLevel.lean` | 218 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/HalfColdRung.lean` | 82 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/HeckeCoeff.lean` | 294 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/HeckeDirichlet.lean` | 542 | filtered |
| `Vendor/Whole/Dec22/HartnollAdelic/HurwitzCount.lean` | 105 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/LevyDilation.lean` | 203 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/OneCharacter.lean` | 56 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/RankinAverage.lean` | 302 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/RankinPole.lean` | 937 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean` | 737 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/SO3Torus.lean` | 115 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/ScatteringJoin.lean` | 44 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/SchwarzschildSupersingular.lean` | 160 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean` | 266 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraMellin.lean` | 542 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/ShtukaOneClass.lean` | 620 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/Slices.lean` | 373 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean` | 263 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean` | 182 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/SymSqJoin.lean` | 112 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/SymSquare.lean` | 189 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean` | 197 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/TouchStrip.lean` | 106 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/TowerBound.lean` | 427 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/UnterbergerTower.lean` | 564 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean` | 222 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean` | 435 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveCount.lean` | 389 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveEuler.lean` | 476 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveGlue.lean` | 98 | by statement + header |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveL.lean` | 207 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveLOne.lean` | 222 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean` | 319 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveMellin.lean` | 268 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveNoGlue.lean` | 299 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveNoTwist.lean` | 373 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveSymSq.lean` | 302 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/WaveSymSqJoin.lean` | 64 | by statement |
| `Vendor/Whole/Dec22/HartnollAdelic/Whittaker.lean` | 471 | by statement |
| `Vendor/Whole/Dec21/FrontierDeSitter/FluxQuantumNumbers.lean` | 106 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/FluxQuaternion.lean` | 580 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean` | 259 | by statement + header |
| `Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean` | 477 | by statement + header |
| `Vendor/Whole/Dec21/FrontierDeSitter/MomentValues1.lean` | 59 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/MomentValues2.lean` | 55 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/PizerOrder.lean` | 638 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/RamifiedFrobenius.lean` | 789 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceCasimir.lean` | 423 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceCentre.lean` | 304 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceChart.lean` | 532 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceForm.lean` | 304 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceGain.lean` | 275 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceJet.lean` | 294 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceLattice.lean` | 106 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceMinimum.lean` | 467 | by statement |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferenceMoments.lean` | 113 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/ReferencePotential.lean` | 150 | by statement + header |
| `Vendor/Whole/Dec21/FrontierDeSitter/VacuumUniverse.lean` | 85 | by statement + header |
| `Vendor/Whole/Dec21/FrontierDeSitter/WallFlux.lean` | 553 | filtered |
| `Vendor/Whole/Dec21/FrontierDeSitter/WallLattice.lean` | 244 | filtered + header |
| `Vendor/Whole/Dec21/FrontierDeSitter/WindingTail.lean` | 327 | filtered |
| `Vendor/Whole/Dec22/QuaternionRung/Cosets.lean` | 249 | by statement |
| `Vendor/Whole/Dec22/QuaternionRung/HalfSpace.lean` | 376 | by statement |
| `Vendor/Whole/Dec22/QuaternionRung/HeckeOperator.lean` | 250 | by statement + header |
| `Vendor/Whole/Dec22/QuaternionRung/Hurwitz.lean` | 171 | by statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean` | 300 | by statement + header |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean` | 368 | by statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean` | 241 | by statement + header |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean` | 187 | by statement + header |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean` | 280 | by statement + header |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/SpinHalf.lean` | 263 | by statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralSeat.lean` | 230 | by statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean` | 197 | definitions and wall theorems only |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/Glue.lean` | 424 | five statements only |
| `Vendor/Whole/Nov16/TurokLetter/TurokLetter167.lean` | 101 | by statement |
| `Vendor/Whole/Nov17/ScratchGhostParity/WeakGhost.lean` | 92 | by statement + header |
| `intake/raw/plans_2026-12-21/billiard_bound/NOTES.md` | 133 | in full |
| `intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md` | 490 | in full |
| `intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md` | 275 | in full |
| `intake/raw/plans_2026-12-22/quaternion_rung/NOTES.md` | 67 | in full |
| `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md` | 102 | in full |
| `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/TUROK_READING.md` | 95 | in full |
| `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/NOTES.md` | 1014 | lines 800–870 and 986–1014, and a keyword grep |
| `intake/raw/plans_2026-12-22/hartnoll_adelic/MISSING.md` | 132 | lines 44–132 |
| `intake/raw/plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md` | 266 | lines 228–266, and a keyword grep |
| `intake/raw/plans_2026-11-03/horn/Horn.lean` | 766 | lines 355–470 |

## 1. From Einstein's equations?

**No.** Each object is defined directly.

### 1.1 The table and the wave equation

`Vendor/Whole/Dec21/BilliardBound/Table.lean:26`
```lean
def table : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2}
```
`Vendor/Whole/Dec21/BilliardBound/Table.lean:29`
```lean
def Walls (ψ : ℂ → ℂ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 < y → 1 ≤ x ^ 2 + y ^ 2 → (x = 0 ∨ x = 1 / 2 ∨ x ^ 2 + y ^ 2 = 1) →
    ψ (x + y * Complex.I) = 0
```
`Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean:88`
```lean
def tile : Set ℍ := {z | 0 < z.re ∧ z.re < 1 / 2 ∧ 1 < Complex.normSq z}
```

The operator (`RH.Paths.Scattering.hypLap`) and the eigenvalue:

`Definitions/Def_RH_Triangle_Scattering.lean:141`
```lean
def hypLap (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((z.im : ℂ) ^ 2) * (deriv (fun x : ℝ => deriv (fun x' : ℝ => F (x' + z.im * I)) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => F (z.re + y' * I)) y) z.im)
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean:46`
```lean
def lap (D : ℝ) (s : ℂ) : ℂ := s * (((D - 1 : ℝ) : ℂ) - s)
```

The Wheeler–DeWitt equation is not a definition or a theorem anywhere in these folders. The word occurs in docstrings only. The
header of `BB/EnergyBound.lean:7` says "near a spacelike singularity Einstein's equations at one point of space are a particle
on the table"; no Lean statement says this. The time variable `τ` of the full equation is not in the Lean either: the wave
theorems are about functions of `x + iy` alone.
Two theorem names contain `wdw` (`turok_eq6_wdw`, `wdw_isotropic`, `TH/HartnollTurok.lean:159, 235`); both are algebra on `s(1 − s)`
(section 6.2).

### 1.2 The Kasner exponents, the epoch map, the Gauss map

`Vendor/Whole/Dec22/HartnollAdelic/VeiledBilliard.lean:125`
```lean
noncomputable def kasner (u : ℝ) : Fin 3 → ℝ := ![-u / (1 + u + u ^ 2), (1 + u) / (1 + u + u ^ 2),
  u * (1 + u) / (1 + u + u ^ 2)]
```
`Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean:43`
```lean
noncomputable def bkl (u : ℝ) : ℝ := if 2 ≤ u then u - 1 else (u - 1)⁻¹
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:121`
```lean
noncomputable def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹
```

What is proved about them is algebra on the definitions: `∑ pᵢ = 1` and `∑ pᵢ² = 1` (`kasner_sum`, `kasner_sum_sq`), and that
`bkl u` has the exponents of `u − 1`, permuted:

`Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean:51`
```lean
theorem bkl_kasner {u : ℝ} (hu : 1 < u) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, kasner (bkl u) i = kasner (u - 1) (σ i)
```

The bounce law itself (epoch `u` is followed by epoch `u − 1`) is not derived. `hz_bounce` (`HA/VeiledBilliard.lean:162`)
rewrites the two printed triples of exponents as `kasner u` and `kasner (u − 1)`.

### 1.3 The Friedmann polynomial

`Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:58`
```lean
def turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean:42`
```lean
noncomputable def pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)
```

The docstring of `turning` names it "Turok's Friedmann turning-point polynomial in `A = a²` (his eq. 3)". No scale factor
`a(η)`, no derivative `ȧ` and no differential equation occurs in a statement. `TUROK_READING.md` says the same: eq. (1), the FRW
line element, is "not used", and eq. (2), Friedmann, is "not used (enters through (3))".

### 1.4 The de Sitter potential

`Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean:44`
```lean
def pot (n : ℕ) (A B C x : ℝ) : ℝ := x ^ n * (A - B * x + C * x ^ 2)
```
`Vendor/Whole/Dec21/FrontierDeSitter/ReferencePotential.lean:46`
```lean
noncomputable def refEnergy (p : Fin 11 → ℝ) : ℝ :=
  let a := 4 * p 4 / (p 0 * p 1)
  let l := 8 * fluxUnit / (p 2 * p 3 * p 4 * p 6)
  1 / 4 * (a - l) ^ 2 + 1 / 4 * l ^ 2 * (p 7 ^ 2 + p 8 ^ 2 + p 9 ^ 2)
    + 1 / 4 * (fluxUnit * (2 / 3) / (p 0 * p 3 * p 5 * p 6) - l * p 9 * p 7) ^ 2
    + 1 / 4 * (fluxUnit * (2 / 3) / (p 1 * p 2 * p 5 * p 6) + l * p 9 * p 8) ^ 2
    + 1 / 4 * (fluxUnit * (79966 + 16 * p 10 ^ 2) / (p 0 * p 1 * p 4 * p 6) - l * p 7 * p 8) ^ 2
    + 2 * fluxUnit / p 6 * (1 / (3 * (p 0 * p 2) ^ 2) + 16 * p 10 ^ 2 / (p 0 * p 1) ^ 2)
    - casimirD (p 2) (p 3) (p 4) (p 5) (p 6) (p 9)
```
`Vendor/Whole/Dec21/FrontierDeSitter/ReferencePotential.lean:60`
```lean
noncomputable def potential (p : Fin 11 → ℝ) : ℝ := kappaSq * refEnergy p / volume7 p
```

Both are typed in from arXiv:2612.30255 (its eqs. 4.6, 4.7, 4.15, 4.16, 4.19). The notes list the inputs taken from the paper
(section 8.3).

### 1.5 The nearest things to a derivation

These start from the scale-factor exponents `β₁, β₂, β₃` of Hartnoll–Yang's eq. 3, which are also definitions:

`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:83`
```lean
noncomputable def β₁ (s x y : ℝ) : ℝ := s * x / y
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:86`
```lean
noncomputable def β₂ (s x y : ℝ) : ℝ := s * (1 - x) / y
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:89`
```lean
noncomputable def β₃ (s x y : ℝ) : ℝ := s * (x * (x - 1) + y ^ 2) / y
```
`Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:46`
```lean
def wall3 : Fin 3 → Fin 3 → ℚ := ![![2, 0, 0], ![-1, 1, 0], ![0, -1, 1]]
```
`Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:34`
```lean
def pairD (d : ℕ) (a b : Fin d → ℚ) : ℚ := ∑ i, a i * b i - (∑ i, a i) * (∑ i, b i) / ((d : ℚ) - 1)
```

Proved from them: the walls of the exponents are the walls of the table, and the reflections in the walls (for the pairing
`pairD 3`) are the reflections of the table.

`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:116`
```lean
theorem β₁_eq_zero_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₁ s x y = 0 ↔ x = 0
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:92`
```lean
theorem β₁_eq_β₂_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₁ s x y = β₂ s x y ↔ x = 1 / 2
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/Vesica.lean:104`
```lean
theorem β₂_eq_β₃_iff {s x y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) : β₂ s x y = β₃ s x y ↔ x ^ 2 + y ^ 2 = 1
```
`Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:166`
```lean
theorem ae3_walls :
    pair = pairD 10 ∧ (∀ i j, pairD 3 (wall3 i) (wall3 j) = cartanAE3 i j) ∧
      (∀ s x y : ℝ, reflect3 (wall3 0) (betaVec s x y) = betaVec s (-x) y ∧
        reflect3 (wall3 1) (betaVec s x y) = betaVec s (1 - x) y ∧
        (y ≠ 0 → reflect3 (wall3 2) (betaVec s x y) = betaVec s (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2))))
```
`Vendor/Whole/Dec22/HartnollAdelic/AE3Walls.lean:137`
```lean
theorem turok_chamber {lam κ r s : ℝ} (hs : 0 < s) (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    (∀ i, 0 ≤ on3 (wall3 i) (betaVec s (pt lam κ r).re (pt lam κ r).im)) ↔ 0 ≤ 3 * κ ∧ 3 * κ ≤ lam ∧ lam ≤ r
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/TurokRecent.lean:136`
```lean
theorem beta_dewitt {s x y : ℝ} (hy : y ≠ 0) :
    β₁ s x y * β₂ s x y + β₂ s x y * β₃ s x y + β₃ s x y * β₁ s x y = s ^ 2
```

So the step "ordered exponents to triangle" is in Lean. The step "Einstein's equations to these exponents, these walls and
this kinetic form" is not. `FDS/WallLattice.lean:64` (`energies_are_walls`) does the matching bookkeeping in ten dimensions: each
printed energy term is `exp(−2⟨w, β⟩)`. That those terms come from eleven-dimensional supergravity is cited in the header.

### 1.6 Searches

- In the five folders above plus `Nov16/TurokLetter` and `Nov17/ScratchGhostParity`:
  `Kasner|kasner|Bianchi|mixmaster|constraint|WheelerDeWitt|[Ww]heeler|Friedmann|friedmann|scaleFactor|scale factor|lapse|superspace|Einstein|Hamiltonian|WdW|Ricci`.
  Matches in statements: `kasner*`, `bkl_kasner`, `friedmann_billiard`, `einstein_static_*`, `bianchi_generators`, namespace names.
  `Wheeler`, `superspace`, `lapse`, `constraint`, `Hamiltonian`, `mixmaster`: docstrings only or no match.
- Whole repository, every `*.lean` outside `.lake`:
  `Einstein.?s? (field )?equation|Hamiltonian constraint|Wheeler.?DeWitt|Bianchi IX|minisuperspace|superspace|Einstein.?Hilbert|mixmaster|Friedmann equation|EinsteinEq|ricciTensor|FLRW|momentum constraint|constraint equation`.
  Outside the five folders it matched two comment lines in `intake/raw/thesis_lean_framework/` (one of them "Boyle spatial = DCHY
  superspace at Stage 4", `Framework/Cascade/BianchiDimensionalLadder.lean:67`, over the arithmetic fact `8 + 2 = 10`).
- **General relativity that does exist in the repository, not joined to the billiard**: `intake/raw/openai_knp/CKSBondiPenrose.lean`
  defines Ricci and scalar curvature of a metric jet (lines 180, 184), an initial-data energy and momentum
  (`spatialEnergy` 874, `coordinateMomentumNorm` 1389) and `ConstraintChart` (1406 onward). It is not built. It has two theorems
  proved by `sorry` (lines 3353 and 3593). Its `README.md` calls them the only two statements.
- `intake/raw/ym_gap_wick_2026-12-14/YMGap/RicciFlow.lean:93` says "The group is Einstein"; it is about the metric of a gauge group,
  not of a spacetime (header lines seen only).
- Kerr and Schwarzschild elsewhere in the tree are horizon polynomials (`kerrDelta`, `Vendor/Nov17/KerrOrbits.lean`), found by
  name and not read here.

## 2. The quantum state

### 2.1 The space

`Vendor/Whole/Dec21/BilliardBound/Operator.lean:26`
```lean
abbrev H : Type := Lp ℂ 2 ((volume : Measure ℍ).restrict tile)
```
`Vendor/Whole/Dec21/BilliardBound/Gradient.lean:38`
```lean
theorem lintegral_tile {G : ℂ → ℝ≥0∞} (hG : Measurable fun z : ℍ => G z) :
    ∫⁻ z : ℍ in tile, G z = ∫⁻ p in table, ENNReal.ofReal (p.2 ^ 2)⁻¹ * G (p.1 + p.2 * Complex.I)
```

`H` is `L²` of the open tile with the hyperbolic area `dx dy/y²`, complex-valued. The inner product is Mathlib's:
`inner ℂ f g = ∫ z in tile, G z * conj (F z)` (`inner_eq`, `BB/Operator.lean:324`). The norm in the wave theorems is
`normT ψ = ∫ p in table, ‖ψ‖² / p.2 ^ 2` (`BB/WaveDoor.lean:46`), and the energy is
`energy ψ p = ‖px ψ p‖ ^ 2 + ‖py ψ p‖ ^ 2` (`BB/EnergyBound.lean:113`).

### 2.2 The bound and the half line

`Vendor/Whole/Dec21/BilliardBound/EnergyBound.lean:86`
```lean
theorem energy_bound (h : ContDiffOn ℝ 1 ψ upper) (hw : Walls ψ) :
    ∫⁻ p in table, ENNReal.ofReal (4 * π ^ 2 * (‖ψ (p.1 + p.2 * Complex.I)‖ ^ 2 / p.2 ^ 2)) ≤
      ∫⁻ p in table, ENNReal.ofReal (‖px ψ p‖ ^ 2)
```
`Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean:90`
```lean
theorem eigenvalue_ge (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table)
    (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {lam : ℂ}
    (hlam : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lam * ψ (p.1 + p.2 * Complex.I)) :
    lam.im = 0 ∧ 4 * π ^ 2 ≤ lam.re
```
`Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean:108`
```lean
theorem wave_on_half_line (h : ContDiffOn ℝ 2 ψ upper) (hw : Walls ψ) (hE : IntegrableOn (energy ψ) table)
    (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {s : ℂ}
    (hs : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lap 2 s * ψ (p.1 + p.2 * Complex.I)) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 4 * π ^ 2 - 1 / 4 ≤ s.im ^ 2
```
`Vendor/Whole/Dec21/BilliardBound/WaveDoor.lean:137`
```lean
theorem odd_wave_on_half_line (h : ContDiffOn ℝ 2 ψ upper) (hT : ∀ z, ψ (z + 1) = ψ z)
    (hS : ∀ z, z ≠ 0 → ψ (-1 / z) = ψ z) (hodd : ∀ z, ψ (-(starRingEnd ℂ) z) = -ψ z)
    (hE : IntegrableOn (energy ψ) table) (hne : ∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) {s : ℂ}
    (hs : ∀ p ∈ table, hypLap ψ (p.1 + p.2 * Complex.I) = lap 2 s * ψ (p.1 + p.2 * Complex.I)) :
    s.re = 1 / 2 ∧ s.im ≠ 0 ∧ 4 * π ^ 2 - 1 / 4 ≤ s.im ^ 2
```

The hypotheses are regularity, the walls, finite energy, not identically zero, and the eigenvalue equation. None is an open input.

### 2.3 Existence

`Vendor/Whole/Dec21/BilliardBound/Existence.lean:274`
```lean
theorem exists_wave : ∃ (ψ : ℂ → ℂ) (s : ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ Walls ψ ∧ IntegrableOn (energy ψ) table ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) ∧ (∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2
```
`Vendor/Whole/Dec21/BilliardBound/HeckeWave.lean:154`
```lean
theorem exists_hecke_wave : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ n : ℕ, ContDiffOn ℝ n ψ upper) ∧ Walls ψ ∧ IntegrableOn (energy ψ) table ∧
    (∃ p ∈ table, ψ (p.1 + p.2 * Complex.I) ≠ 0) ∧
    (∀ (γ : SL(2, ℤ)) (z : ℍ), ψ (γ • z : ℍ) = ψ z) ∧ (∀ z : ℍ, ψ (-conj (z : ℂ)) = -ψ z) ∧
    (∀ z : ℍ, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧
    s.re = 1 / 2 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : ℍ, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ z : ℍ,
      ψ (p * q * z) + ∑ b ∈ Finset.range p, ψ ((q * z + b) / p) + ∑ b ∈ Finset.range q, ψ ((p * z + b) / q) +
        ∑ b ∈ Finset.range (p * q), ψ ((z + b) / (p * q)) = lam p * lam q * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0)
```

The same properties as a structure, used as the hypothesis of every later wave theorem:

`Vendor/Whole/Dec22/HartnollAdelic/WaveCoeff.lean:210`
```lean
structure HeckeWave (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffOn ℝ n ψ upper
  finite_energy : IntegrableOn (energy ψ) table
  ne : ∃ p ∈ table, ψ (p.1 + p.2 * I) ≠ 0
  inv : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), ψ (γ • z : UpperHalfPlane) = ψ z
  odd : ∀ z : UpperHalfPlane, ψ (-(starRingEnd ℂ) (z : ℂ)) = -ψ z
  lap : ∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z
  hecke : ∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z
```
`Vendor/Whole/Dec22/HartnollAdelic/WaveCount.lean:372`
```lean
theorem exists_heckeWave_seq : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    ∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0
```
`Vendor/Whole/Dec22/HartnollAdelic/WaveCount.lean:236`
```lean
theorem eigenvalues_infinite :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue (Pop : Module.End ℂ H) μ}.Infinite
```

**How many: infinitely many are proved.** `billiard_bound/NOTES.md` ("One is proved. That there are infinitely many … [is] not") is
out of date on this point since `HA/WaveCount.lean`.

What `exists_heckeWave_seq` does not say: that the eigenvalues `s j` differ from each other or go to infinity, that the list is
all of the waves, or that it spans `H`. `eigenvalues_infinite` is about `Pop`, the square of the smoothing operator, not about the
Laplacian. The header of `WaveCount.lean` says "these theorems show that spectrum is infinite"; the statement gives infinitely
many orthogonal eigenfunctions of the Laplacian and is silent on distinct Laplace eigenvalues.

### 2.4 The Hecke operators

`Vendor/Whole/Dec21/BilliardBound/Hecke.lean:91`
```lean
noncomputable def heckeOp (F : ℍ → ℂ) (z : ℍ) : ℂ := F (up p z) + ∑ j ∈ Finset.range p, F (down p j z)
```
`Vendor/Whole/Dec21/BilliardBound/HeckeSymm.lean:115`
```lean
theorem heckeOp_symm {F G : ℍ → ℂ} (hF : Odd F) (hG : Odd G) (hFm : Measurable F) (hGm : Measurable G)
    (hF2 : ∫⁻ z in tile, ‖F z‖ₑ ^ 2 ≠ ⊤) (hG2 : ∫⁻ z in tile, ‖G z‖ₑ ^ 2 ≠ ⊤) :
    ∫ z in tile, heckeOp p F z * conj (G z) = ∫ z in tile, F z * conj (heckeOp p G z)
```
`Vendor/Whole/Dec21/BilliardBound/HeckeSymm.lean:214`
```lean
theorem Hop_isSymmetric : (Hop p : H →ₗ[ℂ] H).IsSymmetric
```
`Vendor/Whole/Dec22/HartnollAdelic/TowerBound.lean:217`
```lean
theorem norm_Hop_le (f : H) : ‖Hop p f‖ ≤ (p + 1) * ‖f‖
```

### 2.5 What is not stated

Searched in the seven folders by the patterns shown; what matched was read.

| Item | Pattern | Result |
|---|---|---|
| self-adjointness of the Laplacian as an operator on `H` | `IsSelfAdjoint\|SelfAdjoint` | no match. Symmetry is stated for the bounded operators `Kop`, `Pop`, `Hop p`. For the Laplacian there is Green's identity (`BB/Green.lean:235`) and `eigenvalue_mul_norm` (`BB/WaveDoor.lean:65`). `Lop` (`BB/Existence.lean:125`) is the Laplacian after smoothing |
| time evolution, a Schrödinger or Wheeler–DeWitt flow | `schrodinger\|timeEvol\|evolution` | no match. `sheet_time_iff` and `sheet_decay` (`TH/SelbergHalf.lean:142, 160`) are about the scalar `exp(−τ s)` |
| unitarity | `unitary\|Unitary\|unitar` | only unitary groups over number fields (`TH/UnitaryBridge.lean`) |
| probability | `probabilit\|IsProbabilityMeasure` | only the Gauss measure (classical side) |
| complete basis | `HilbertBasis\|Orthonormal\|OrthonormalBasis\|topologicalClosure` | no match |
| Weyl's law | `Weyl.?s? (law\|count)\|weylLaw` | no match in these folders; the NOTES list it as not built |
| even waves | read | not covered. `HeckeWave.odd` is a field, and `Walls` is the Dirichlet condition |

### 2.6 The continuous spectrum

- For the Dirichlet problem on the tile the squared smoothing operator is compact: `Pop_compact : IsCompactOperator Pop`
  (`BB/Compact.lean:333`). No statement splits a spectrum into discrete and continuous parts.
- The Eisenstein series is defined for the full modular surface (`eisensteinE`, `Definitions/Def_RH_Triangle_Scattering.lean:169`) and
  its completion is continued in `s`:

`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean:451`
```lean
theorem eisStar_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    eisStar z s = completedRiemannZeta (2 * s) * eisensteinE s z
```
`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean:460`
```lean
theorem differentiableAt_eisStar (z : ℍ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (eisStar z) s
```
`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean:466`
```lean
theorem eisStar_one_sub (z : ℍ) (s : ℂ) : eisStar z (1 - s) = eisStar z s
```

- The scattering coefficient `phi s = Λ(2s − 1)/Λ(2s)` is a definition, and it is the coefficient in the constant term:
  `∫ x in 0..1, eisensteinE s (x + y * I) = y ^ s + phi s * y ^ (1 - s)` for `1 < s.re`
  (`Theorems/Thm_RH_Paths_Scattering_eisensteinE_constantTerm.lean:31`).
- That `E(z, s)` is an eigenfunction of `hypLap` is not in the built tree. The generated header of
  `Def_RH_Triangle_Scattering.lean` says `hypLap_eisensteinE` and `laxPhillips_modular_exists` are "the two open declarations, … cut";
  in `intake/raw/plans_2026-11-01/scattering/Scattering.lean:1046` it is stated and its proof is `sorry`.
- A spectral decomposition of `L²` with the Eisenstein series as the continuous part is not stated.

## 3. The `L`-function of the wave

No definition is named as the wave's `L`-function. It appears inside the theorems as `∑' n, b n * n ^ (-w)`, with `b` the normalized
Fourier coefficients. All theorems in this section take `HeckeWave ψ s lam` and nothing else, unless it is said; `HeckeWave` has
instances (section 2.3).

| Module | What is proved | Extra hypothesis |
|---|---|---|
| `Whittaker` | the Fourier series on each horizontal line; the coefficients solve the Whittaker equation (`wave_fourier` 195, `wave_whittaker` 447) | none |
| `BesselUnique`, `WaveL` | a square-integrable solution is a multiple of `√y K_ν(cy)` (`whitSol_unique` 133, `coeff_eq_prof` 121) | none |
| `WaveCoeff` | `coeff_numbers` (340): numbers `C n` with the Hecke recursion | none |
| `WaveEuler` | `HeckeWave.euler` (339): Euler product for `4 < Re w` | none |
| `WaveLOne` | `HeckeWave.euler_one` (141): Euler product for `1 < Re w` | none |
| `WaveMellin`, `WaveLambda` | the completed function is entire, with its formula (`lambda` 131), functional equation (`fe` 289), zero at the centre (`lambda_one` 293) | none |
| `WaveSymSq`, `WaveSymSqJoin`, `SymSqCompleted` | `symSqL` defined by its Euler product; `∑ ‖b n‖² n^{-w} = ζ(w) symSqL b w/ζ(2w)`; a completed function with `w ↔ 1 − w` | none |
| `RankinPole`, `RankinTheta` | simple pole at `σ = 1` with a positive residue; the Rankin–Selberg integral continued | none |
| `WaveNoGlue`, `WaveNoTwist`, `HeckeDirichlet` | the `λ_p` are not those of an Eisenstein series, a Dirichlet twist or a finite-order Hecke character of `ℚ` | none |
| `WaveGlue.wave_adelic` | a phase at `∞` and a finite set `S` of primes | `(lam p).re ^ 2 < 4 * p` for `p ∈ S` |
| `SymSquare`, `SymPowerDoor`, `UnterbergerTower` | equivalences between Ramanujan at `p` and other bounds | `SymTrivial`, `Unterberger84`, `BoostDecay` |

`Vendor/Whole/Dec22/HartnollAdelic/WaveLOne.lean:141`
```lean
theorem HeckeWave.euler_one {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ w : ℂ, 1 < w.re → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-w.re)) ∧
      (∀ w : ℂ, 1 < w.re →
        HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
          (∑' n : ℕ, b n * (n : ℂ) ^ (-w))) ∧
      ∀ w : ℂ, 3 / 2 < w.re →
        mellin (gx ψ) w = 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
          ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2))
```
`Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean:289`
```lean
theorem fe (w : ℂ) : mellin (gx ψ) w = -mellin (gx ψ) (2 - w)
```
`Vendor/Whole/Dec22/HartnollAdelic/WaveLambda.lean:131`
```lean
theorem lambda : ∃ (C₁ : ℂ) (b : ℕ → ℂ),
    C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
    (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
    (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, 0 < n → ‖b n‖ ≤ (n : ℝ) ^ 3) ∧
    (∀ w : ℂ, 4 < w.re →
      ∏' p : Nat.Primes, (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹ = ∑' n : ℕ, b n * (n : ℂ) ^ (-w)) ∧
    (∀ w : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) w) ∧
    ∀ w : ℂ, 9 / 2 < w.re →
      mellin (gx ψ) w = 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(w + 1 / 2)) * besselMellin (s - 1 / 2) (w + 1 / 2) *
        ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2))
```

(`fe` and `lambda` are in `namespace HeckeWave` with `h : HeckeWave ψ s lam` as a section variable. `gx ψ y` is `∂_x ψ` at `iy`.)

`Vendor/Whole/Dec22/HartnollAdelic/RankinPole.lean:827`
```lean
theorem HeckeWave.rankin_pole {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ b 0 = 0 ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
        coeffLine ψ n y = C₁ * b n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
      0 < 6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2) ∧
      Tendsto (fun σ : ℝ => (σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) (𝓝[>] 1)
        (𝓝 (6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2)))
```
`Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean:142`
```lean
theorem HeckeWave.symSq_completed {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧
      (∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → coeffLine ψ n y = C₁ * b n * prof (s - 1 / 2) (freq n) y) ∧
      (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧ (∀ n : ℕ, (b n).im = 0) ∧
      (∀ σ : ℝ, 1 < σ → h.symSqΛ C₁ σ = gammaSym (s - 1 / 2) σ * symSqL b σ) ∧
      (∀ w : ℂ, h.symSqΛ C₁ (1 - w) = h.symSqΛ C₁ w) ∧
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → completedRiemannZeta w ≠ 0 → DifferentiableAt ℂ (h.symSqΛ C₁) w) ∧
      Tendsto (h.symSqΛ C₁) (𝓝[≠] 1) (𝓝 ((rsM ψ : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)))
```

`symSq_completed` gives differentiability only where `completedRiemannZeta w ≠ 0`. That the function is entire is listed as not built.

### 3.1 The hypotheses

- **Ramanujan–Petersson.** Proved without it: `‖lam p‖ ≤ p + 1` (`HeckeWave.lam_le`, `HA/WaveCoeff.lean:295`), and
  `∑_{n ≤ N} |C n|² ≤ A N^σ` for each `σ > 1` (`HeckeWave.rankin_average`, `HA/RankinAverage.lean:237`). Taken as a hypothesis:

`Vendor/Whole/Dec22/HartnollAdelic/WaveGlue.lean:71`
```lean
theorem wave_adelic : ∃ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ),
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = RH.SelbergHalf.lap 2 s * ψ z) ∧ s.re = 1 / 2 ∧
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane, ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, (lam p).re ^ 2 < 4 * p) →
      ∃ θ : ℕ → ℝ, (∀ p ∈ S, (lam p).re = 2 * √(p : ℝ) * Real.cos (θ p)) ∧
        ∀ w : ℂ, w.re = 1 / 2 →
          ‖gammaR (1 + s.im * I) w / gammaR (conj (1 + (s.im : ℂ) * I)) (1 - w) * ∏ p ∈ S, gammaP (θ p) p w‖ = 1
```
`Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean:78`
```lean
def SymTrivial (p : ℕ) (α β : ℂ) (k : ℕ) : Prop := ∀ j ≤ k, ‖α ^ (k - j) * β ^ j‖ ≤ √(p : ℝ)
```
`Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean:144`
```lean
theorem ramanujan_iff_symTrivial (p : ℕ) [Fact p.Prime] {lam : ℝ} {α β : ℂ}
    (hs : α + β = ((lam / √(p : ℝ) : ℝ) : ℂ)) (hm : α * β = 1) :
    lam ^ 2 ≤ 4 * p ↔ ∀ k, SymTrivial p α β k
```
`Vendor/Whole/Dec22/HartnollAdelic/UnterbergerTower.lean:267`
```lean
def Unterberger84 (F : ℍ → ℂ) (z₀ : ℍ) : Prop :=
  ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, ∀ j i : ℕ, ‖(boostOp p ^ j * lowerOp p ^ i) F z₀‖ ≤ C * δ ^ (j + i)
```
`Vendor/Whole/Dec22/HartnollAdelic/UnterbergerTower.lean:457`
```lean
theorem unterberger84_iff {F : ℍ → ℂ} (hF : Per F) {lam : ℝ} (hT : ∀ z, heckeOp p F z = lam * F z) {z₀ : ℍ}
    (h0 : F z₀ ≠ 0) (hD : BoostDecay p F z₀) : Unterberger84 p F z₀ ↔ lam ^ 2 ≤ 4 * p
```

  `SymTrivial` at `k = 1` is proved on the wave (`symTrivial_one`, `wave_sym_door`). The header of `SymPowerDoor.lean` cites
  Jacquet–Shalika, Gelbart–Jacquet, Kim–Shahidi and Kim for `k ≤ 4`; none of these is a Lean statement.
- **Multiplicity one.** Not stated and not used. Uniqueness is proved for solutions of the Whittaker equation only.
- **Zeros.** Nothing is stated about the zeros of the wave's `L`-function in the critical strip, except `lambda_one`.

## 4. The classical side

`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:137`
```lean
noncomputable def gaussMeasure : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity fun x => ENNReal.ofReal (gaussDensity x)
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:308`
```lean
theorem gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:350`
```lean
theorem bkl_era_gauss {u : ℝ} (hu : 1 < u) (hfr : Int.fract u ≠ 0) :
    Int.fract (bkl^[⌊u⌋₊] u) = gaussMap (Int.fract u)
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:38`
```lean
noncomputable def mayer (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (z + (n + 1)) ^ (-(2 * s)) * f (z + (n + 1))⁻¹
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:42`
```lean
theorem mayer_const_zero {s : ℂ} (hs : 1 / 2 < s.re) : mayer s (fun _ => 1) 0 = riemannZeta (2 * s)
```
`Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean:59`
```lean
theorem mayer_one_gauss {z : ℂ} (hz : 0 ≤ z.re) : mayer 1 (fun w => 1 / (1 + w)) z = 1 / (1 + z)
```
`Vendor/Whole/Dec22/HartnollAdelic/LevyDilation.lean:179`
```lean
theorem levy_mean : ∫ x, -2 * Real.log x ∂gaussMeasure = Real.pi ^ 2 / (6 * Real.log 2)
```
`Vendor/Whole/Dec22/HartnollAdelic/LevyDilation.lean:198`
```lean
theorem levy_mean_zeta : ((∫ x, -2 * Real.log x ∂gaussMeasure : ℝ) : ℂ) = riemannZeta 2 / (Real.log 2 : ℂ)
```
`Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean:87`
```lean
theorem bkl_cycle {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) : bkl^[a + 1] x = x
```
`Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean:128`
```lean
theorem cycleMatrix_eigen {a : ℕ} {x : ℝ} (h : x ^ 2 = a * x + a) :
    ((cycleMatrix a).map (Int.cast : ℤ → ℝ)).mulVec ![x, 1] = (x + 1) • ![x, 1] ∧
      (x + 1) ^ 2 - (a + 2) * (x + 1) + 1 = 0
```
`Vendor/Whole/Dec22/HartnollAdelic/CycleDilation.lean:28`
```lean
theorem cycle_conj_diagMat {a : ℕ} {x : ℝ} (hx : 0 < x) (h : x ^ 2 = a * x + a) :
    (!![x, a - x; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
      (cycleMatrix a).map (Int.cast : ℤ → ℝ) * !![x, a - x; 1, 1] =
        !![x, a - x; 1, 1] * ((diagMat (2 * Real.log (x + 1)) : Matrix (Fin 2) (Fin 2) ℝ))
```
`Vendor/Whole/Dec22/HartnollAdelic/CycleDilation.lean:52`
```lean
theorem cycle_dilation {x : ℝ} (hx : 0 < x) (y : ℝ) (hy : 0 < y) :
    diagMat (2 * Real.log (x + 1)) • iy y hy = iy ((x + 1) ^ 2 * y) (by positivity) ∧
      dist (iy y hy) (diagMat (2 * Real.log (x + 1)) • iy y hy) = 2 * Real.log (x + 1)
```

- **Invariance only.** `\b(Ergodic|PreErgodic|QuasiErgodic|IsMixing)\b` over every `*.lean` in the repository (outside `.lake` and two
  vendored packages, `axiommath_weil` and the BSD port's upstream) matched imports of a Mathlib file in the sphere-packing code
  and one unrelated comment. Neither ergodicity nor mixing of the Gauss map or of the billiard is stated.
- `levy_mean` is an integral against the Gauss measure. That it is the almost-sure growth rate along an orbit would need
  ergodicity; it is not stated.
- **Mayer's determinant identity is absent.** `mayer` is a pointwise sum on functions `ℂ → ℂ`. There is no Banach space, no
  nuclearity, no determinant (`det.*mayer|Fredholm`: no match in the folders). The numerical test is
  `intake/raw/plans_2026-12-22/hartnoll_adelic/scratch/bkl_mayer_zeros.out`, a quick test, not opened here.
- `CycleDilation.lean` says in its header "The cycle is a closed geodesic of length `2 log μ`". The statements are a matrix
  conjugacy and a distance along the imaginary axis. No curve on the quotient is defined.
- The billiard flow itself is not defined: no trajectory in the table and no reflection law for a moving point. `bkl` is a map on
  the parameter `u`.
- `SchwarzschildSupersingular`, `EpochErgo` and `FluxCornerSupersingular` are about the elliptic curves `y² = x³ − x`, the Legendre
  curves and `y² = x³ + 1` over finite fields. "Schwarzschild", "epoch" and "ergoregion" are names for `u = 1`, for the parameter
  `−u`, and for Hasse's bound rewritten.

## 5. The quantum to classical link

**No theorem in these folders relates a wave to a billiard orbit.**

- `quantum ?ergodic|QUE|semiclassical|closed geodesic|geodesic flow`: the matches in the repository are Berry–Keating counting
  formulas (`Theorems/Thm_RH_BerryKeating_bk_count.lean:28`, about `(E/2π)(log(E/2π) − 1) + 1`), a dilation read as a geodesic
  translation (`BKModular`), and comments.
- `TouchStrip.bounce_strip` (`HA/TouchStrip.lean:90`) puts the Gauss density, the waves and the zeros of `ζ` in one conjunction. It is
  three separate facts at three values of `(σ − ½) log N`; no part is derived from another.

`Vendor/Whole/Dec22/HartnollAdelic/TouchStrip.lean:90`
```lean
theorem bounce_strip {N : ℝ} (hN : 1 < N) :
    (stripAngle N 1 = touch (N + 1) ∧
      ∀ z : ℂ, 0 ≤ z.re → mayer 1 (fun w => 1 / (1 + w)) z = 1 / (1 + z)) ∧
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → stripAngle N s.re = 0) ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2 * (n + 1)) → ρ ≠ 1 →
      stripAngle N (ρ / 2).re = -(touch (N + 1) / 2))
```

### 5.1 The trace formula

It is a structure of unspecified functionals and a `Prop`:

`intake/raw/plans_2026-11-03/horn/Horn.lean` (built as `Definitions/Def_RH_Triangle_Horn.lean`, `Vendor/Nov03/Horn.lean`)
```lean
structure TraceData where
  K : ℝ → ℝ
  disc : (ℝ → ℝ) → ℝ
  cont : (ℝ → ℝ) → ℝ
  hyp : (ℝ → ℝ) → ℝ
  par : (ℝ → ℝ) → ℝ

def TraceData.Trace (adm : (ℝ → ℝ) → Prop) (D : TraceData) : Prop :=
  ∀ h, adm h → D.disc h + D.cont h = (∫ r, h r * D.K r) + D.hyp h + D.par h
```

The source says: "Nothing here is claimed to hold: `Trace` (the trace formula), `IsCompact`, `IsSpectrum` are Props." Every theorem found
that uses it takes it as a hypothesis, for example:

`intake/raw/plans_2026-11-03/horn/Horn.lean:435`
```lean
theorem hornLimit_iff_hypConverges {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → TraceData} {Dc : TraceData}
    (hc : ∀ n, (Dn n).IsCompact) (htn : ∀ n, (Dn n).Trace adm) (htc : Dc.Trace adm)
    (hI : GeomIntegrable adm Dn Dc) :
    HornLimit adm Dn Dc ↔ HypConverges adm Dn Dc
```

`HornLimit` and `HypConverges` are also named `Prop`s. The second version is `TraceFormula` in
`Definitions/Def_RH_Triangle_TriangleFamily.lean:457`; the header of `Vendor/Nov03/TriangleFamily.lean:26` says "no proof of the trace formula".
`BKL_ARITHMETIC.md` says: "The tree has no Selberg trace formula for `PSL₂(ℤ)`; the horn files take the trace formulas as hypotheses
(`TraceData`)." No `TraceData` is built from `HeckeWave` or from `bkl` (searched by name: no file of the five folders contains `TraceData`).
The Eichler–Selberg formula found by the same search is for holomorphic forms (`TH/LefschetzTau.lean:79`, at primes `5 ≤ p ≤ 19`).

## 6. The cosmology modules

### 6.1 `FriedmannBilliard`, `SheetSwap`

Object: the polynomial `turning λ κ r A = λA² − 3κA + r` and its upper root `pt` (section 1.3). Proved: the root is on the table
exactly under three inequalities, and the reflections of the table are symmetries of `(λ, κ, r)`.

`Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean:138`
```lean
theorem billiard_pt {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 ≤ 4 * lam * r) :
    (0 ≤ (pt lam κ r).re ∧ (pt lam κ r).re ≤ 1 / 2 ∧ 1 ≤ (pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2) ↔
      (0 ≤ κ ∧ 3 * κ ≤ lam ∧ lam ≤ r)
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/FriedmannBilliard.lean:290`
```lean
theorem friedmann_billiard {lam κ r : ℝ} (s : ℝ) (hl : 0 < lam) (hr : 0 < r) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    turning (lam : ℂ) (κ : ℂ) (r : ℂ) (pt lam κ r) = 0 ∧ 0 < (pt lam κ r).im ∧
      (β₁ s (pt lam κ r).re (pt lam κ r).im = s * (3 * κ) / (2 * lam * (pt lam κ r).im) ∧
        β₂ s (pt lam κ r).re (pt lam κ r).im = s * (2 * lam - 3 * κ) / (2 * lam * (pt lam κ r).im) ∧
        β₃ s (pt lam κ r).re (pt lam κ r).im = s * (2 * r - 3 * κ) / (2 * lam * (pt lam κ r).im)) ∧
      pt r κ lam = σUnit (pt lam κ r) ∧ normSq (pt lam κ r) = r / lam ∧
      turokX (pt lam κ r / (starRingEnd ℂ) (pt lam κ r)) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ)
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:88`
```lean
theorem duality {lam κ r A : K} (hA : A ≠ 0) : turning lam κ r A = A ^ 2 * turning r κ lam (1 / A)
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/SheetSwap.lean:144`
```lean
theorem close_to_flat_iff {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) :
    (3 * κ) ^ 2 < 4 * lam * r ↔
      ∀ ρ : ℝ, RH.HeckeHoles.kerrDelta ((3 * κ / lam) / 4) (√(r / lam) / 2) ρ ≠ 0
```

`λ`, `κ`, `r` are real numbers called dark energy, curvature and radiation in the docstrings. Nothing in the statements ties them to
a metric. The statement on `m` and `1/m` (`turok_hecke`), and the level-167 Brandt statements (`frob_commutes`, `odd_iff_golden`), are
arithmetic. The notes list as "Identified, not proved: that Turok's two sheets are the two Frobenius-swapped cells, and that his odd
scale factor is the golden plane" (`TUROK_READING.md`).

### 6.2 `HartnollTurok`

`Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:159`
```lean
theorem turok_eq6_wdw {lam κ r : ℝ} (hl : 0 < lam) (hr : 0 < r) (hκ : κ ≠ 0) {s : ℂ}
    (hs : lap 2 s = ((lam * r / (3 * κ) ^ 2 : ℝ) : ℂ)) :
    turokX (cay s) = (((3 * κ) ^ 2 / (lam * r) : ℝ) : ℂ) ∧
      ((3 * κ) ^ 2 < 4 * lam * r ↔ s.re = 1 / 2 ∧ s.im ≠ 0) ∧
      (4 * lam * r < (3 * κ) ^ 2 ↔ s.im = 0 ∧ s.re ≠ 1 / 2)
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean:263`
```lean
theorem odd_automorphic_walls (Ψ : ℂ → ℂ) (hT : ∀ z, Ψ (z + 1) = Ψ z) (hS : ∀ z, z ≠ 0 → Ψ (-1 / z) = Ψ z)
    (hodd : ∀ z, Ψ (-(starRingEnd ℂ) z) = -Ψ z) (z : ℂ) :
    (z.re = 0 → Ψ z = 0) ∧ (z.re = 1 / 2 → Ψ z = 0) ∧ (‖z‖ = 1 → Ψ z = 0)
```

**The docstring says more than the statement**: "Turok's eq. 6 is the Wheeler–DeWitt equation." The statement takes a complex number `s`
with `s(1 − s) = λr/(3κ)²` as a hypothesis (`hs`) and concludes facts about that quadratic. No wave function occurs in it. Other theorems
of this file (`btv_fixed_ray`, `odd_centre`) are linear algebra over `ℚ` and values of cusp-form `L`-functions.

### 6.3 `TurokRecent`, `SelbergHalf`, `SpinHalf`, `GeneralSeat`

- `TurokRecent`: identities behind numbered equations of six papers (discriminants, partial fractions, a perfect square). Two concern
  the singularity: `power_law_free` (99), a limit of `α t^(3α − 1)`, and `kasner_not_free` (116), which for `p₁ + p₂ + p₃ = 1` says
  `p/t · t^(p₁+p₂+p₃) = p` and that some `pᵢ ≠ 0`. `ghost_pole` (83) is a partial fraction. No field, propagator or action is defined.
- `SelbergHalf`: algebra of `s(D − 1 − s)`; `hilbertPolya_half` (172) is conditional on a symmetric operator bounded below, given as
  hypotheses. `billiard_bound/NOTES.md` says `wave_on_half_line` does not go through it.
- `SpinHalf`: algebra of `(k − 1)/2`.
- `GeneralSeat`: `Seat s ↔ s.re = 1/2` and its application to zeros of zeta and `L`-functions. No gravity object.

### 6.4 `HeckeWell`

`Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean:258`
```lean
theorem vacuum_regime {n : ℕ} (hn : 1 ≤ n) {A B C x : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 0 < x)
    (h : IsLocalMin (pot n A B C) x) :
    (0 < pot n A B C x ↔ ∀ r : ℝ, kerrDelta (B / 4) (√(A * C) / 2) r ≠ 0) ∧
      (pot n A B C x = 0 ↔ ∃ r₀ : ℝ, ∀ r, kerrDelta (B / 4) (√(A * C) / 2) r = (r - r₀) ^ 2) ∧
      (pot n A B C x < 0 ↔
        ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (B / 4) (√(A * C) / 2) r₁ = 0 ∧ kerrDelta (B / 4) (√(A * C) / 2) r₂ = 0)
```
`Vendor/Whole/Dec21/FrontierDeSitter/HeckeWell.lean:301`
```lean
theorem paper_window {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (∃ x > 0, IsLocalMin (pot 6 A B C) x ∧ 0 < pot 6 A B C x) ↔
      1 / 4 < A * C / B ^ 2 ∧ A * C / B ^ 2 < 49 / 192
```

"Vacuum energy" here is the value of the real function `xⁿ(A − Bx + Cx²)` at a local minimum. **It is a property of a polynomial.**
`kerrDelta` is a second quadratic. The notes: "The join of §1 is an identity of quadratics."

### 6.5 `ReferencePotential`, `ReferenceMinimum`

`Vendor/Whole/Dec21/FrontierDeSitter/ReferenceMinimum.lean:330`
```lean
theorem exists_deSitter_minimum : ∃ p : Fin 11 → ℝ, IsLocalMin potential p ∧
    (6.96 : ℝ) / 10 ^ 35 < potential p ∧ potential p < 7.04 / 10 ^ 35 ∧
    (∀ i : Fin 7, |p (i.castLE (by norm_num)) / printed i - 1| ≤ 1 / 100) ∧
    |p 7| < 1 / 1000 ∧ |p 8| < 1 / 1000 ∧ |p 9 + 6.04 / 10 ^ 4| ≤ 1 / 10 ^ 4 ∧ p 10 = 0
```

This is a certified local minimum, with a positive value, of the explicit function `potential : (Fin 11 → ℝ) → ℝ` of section 1.4. **It is a
property of that function.** No de Sitter metric, no four-dimensional effective action and no solution of field equations is stated.

### 6.6 `VacuumUniverse`, `HartnollTurokVacuum`

`Vendor/Whole/Dec21/FrontierDeSitter/VacuumUniverse.lean:69`
```lean
theorem vacuum_universe : ∃ p : Fin 11 → ℝ, IsLocalMin potential p ∧ 6.96 / 10 ^ 35 < potential p ∧
    potential p < 7.04 / 10 ^ 35 ∧ ∀ κ r : ℝ, (3 * κ) ^ 2 < 4 * potential p * r →
      RH.SheetSwap.turning (potential p : ℂ) (κ : ℂ) (r : ℂ) (pt (potential p) κ r) = 0 ∧ 0 < (pt (potential p) κ r).im ∧
      (((pt (potential p) κ r).re, (pt (potential p) κ r).im) ∈ RH.BilliardBound.table ↔
        0 < κ ∧ 3 * κ < potential p ∧ potential p < r)
```
`Vendor/Whole/Dec21/FrontierDeSitter/VacuumUniverse.lean:29`
```lean
theorem hubble {lam : ℝ} (h1 : 6.96 / 10 ^ 35 < lam) (h2 : lam < 7.04 / 10 ^ 35) :
    4.81 / 10 ^ 18 < √(lam / 3) ∧ √(lam / 3) < 4.85 / 10 ^ 18
```
`Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean:52`
```lean
theorem pot_turning (n : ℕ) (A B C x : ℝ) : pot n A B C x = x ^ n * turning C (B / 3) A x
```
`Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean:110`
```lean
theorem window_below_waves {n : ℕ} (hn : 1 ≤ n) {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : ∃ x > 0, IsLocalMin (pot n A B C) x ∧ 0 < pot n A B C x) {ψ : ℂ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ RH.BilliardBound.upper) (hw : RH.BilliardBound.Walls ψ)
    (hE : MeasureTheory.IntegrableOn (RH.BilliardBound.energy ψ) RH.BilliardBound.table)
    (hne : ∃ q ∈ RH.BilliardBound.table, ψ (q.1 + q.2 * Complex.I) ≠ 0) {l : ℂ}
    (hl : ∀ q ∈ RH.BilliardBound.table,
      RH.Paths.Scattering.hypLap ψ (q.1 + q.2 * Complex.I) = l * ψ (q.1 + q.2 * Complex.I)) :
    A * C / B ^ 2 < l.re
```
`Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean:217`
```lean
theorem certified_waves : ∃ (p : Fin 11 → ℝ) (ψ : ℂ → ℂ) (s : ℂ) (a : ℕ → ℂ),
    IsLocalMin RH.ReferenceWell.potential p ∧ 0 < RH.ReferenceWell.potential p ∧ RH.BilliardBound.Walls ψ ∧
    (∃ q ∈ RH.BilliardBound.table, ψ (q.1 + q.2 * Complex.I) ≠ 0) ∧
    (∀ z : UpperHalfPlane, RH.Paths.Scattering.hypLap ψ z = lap 2 s * ψ z) ∧
    (∀ l : ℕ, l.Prime → ∀ z : UpperHalfPlane, ψ (l * z) + ∑ j ∈ Finset.range l, ψ ((z + j) / l) = a l * ψ z) ∧
    s.re = 1 / 2 ∧ ∀ κ : ℝ, κ ≠ 0 → ∃ r : ℝ, 0 < r ∧ (3 * κ) ^ 2 < 4 * RH.ReferenceWell.potential p * r ∧
      lap 2 s = ((RH.ReferenceWell.potential p * r / (3 * κ) ^ 2 : ℝ) : ℂ) ∧
      turokX (cay s) = (((3 * κ) ^ 2 / (RH.ReferenceWell.potential p * r) : ℝ) : ℂ) ∧
      (RH.ReferenceWell.potential p < 2 * π * (3 * κ) → 3 * κ < RH.ReferenceWell.potential p →
        ((pt (RH.ReferenceWell.potential p) κ r).re, (pt (RH.ReferenceWell.potential p) κ r).im) ∈
          RH.BilliardBound.table)
```

- `hubble` is a bound on `√(λ/3)` for a real `λ` in an interval. That `√(λ/3)` is a Hubble rate is the docstring's reading.
- `certified_waves` chooses `r` so that `λr/(3κ)²` equals the wave's eigenvalue (`universe_of_weight`, 178). The wave and the minimum
  come from two separate existence theorems; the only relation stated between them is this choice of `r`.
- `window_below_waves` says the quadratic's number `AC/B²` is less than every eigenvalue on the table. The notes: "the vacuum has a weight
  on the line but is not one of the table's waves."
- The notes on this group: "These are identities on one quadratic. They do not say the internal volume and the scale factor are the same
  field."

### 6.7 `WallFlux`, `WallLattice`, `FluxQuaternion`, `FluxQuantumNumbers`, `RamifiedFrobenius`, `PizerOrder`

Objects: `3 × 3` clock and shift matrices and an integral of their transport; ten rational vectors with the pairing
`∑ wᵢw′ᵢ − (∑w)(∑w′)/9`; Hurwitz quaternions; maximal orders. Proved: Gram matrices, a splitting `E₈ ⊕ U` with `cartanE8` (`split_gram`,
`FDS/WallLattice.lean:162`), residue maps. The notes: "this classifies the exponents of the energy terms. It does not say that the vacuum
is near a singularity, that M-theory has an `E₁₀` symmetry, or that the `E₈` of the wall lattice is the gauge `E8` of the Hořava–Witten
wall."

### 6.8 `VeiledBilliard`, `HYLevel`, `ThermoHalf`, `ScatteringJoin`

- `VeiledBilliard.hecke_wave_hz` (97): the wave vanishes on `Re z = ±1` and `|z| = 1`. The notes call this "a Hecke wave on the ABJM black-hole
  interior's billiard"; the statement gives the vanishing and the Hecke relation, and says nothing on `hzTable`'s energy or spectrum.
- `HYLevel.hy_level_pages` (206): a limit of `log ∑ c^M / M` over a finite index set. **Hypotheses**: `hram : ∀ p ∈ S, (F p).Ramanujan`,
  the eigenvector data `heig`, `hperp`, `hph`, `hv`, and `S` finite. The gauged model itself is not defined; the notes list "the gauge
  reduction to the class set" as open.
- `ThermoHalf`, `HalfColdRung`, `TouchStrip`: hyperbolic functions of `log(D − 1)` and `log q`, with Kerr names.
- `ScatteringJoin.ymRenorm_zero_iff_resonance` (39): zeros of a Mellin transform are the poles of `phi` in `0 < Re s < ½`.

### 6.9 `TurokLetter`, `ScratchGhostParity`

- `Nov16/TurokLetter/TurokLetter167.lean`: signs of an integer `15 × 15` form at level 167 (`inertia_eight_seven`, 88).
- `Nov17/ScratchGhostParity/WeakGhost.lean`: two reflection laws for `coshPart`, `sinhPart`, and `weakGhost_iff` (48), a statement on three
  real numbers. The namespace is `RH.GhostParity.Scratch`; the file calls itself a "Quick test (scratch, not a receipt)".

## 7. Beyond one point of space

**No module of these folders treats more than one point of space.** Searched in the seven folders: `lattice of|field theory|many points|one point of space|minisuperspace`.
"One point of space" matched one docstring (`BB/EnergyBound.lean:7`). "Lattice of" matched arithmetic lattices. No product of tables, no
coupling between points, no spatial derivative and no field over space is defined.

What there is in higher dimension is the same homogeneous problem's group on a larger hyperbolic space:

`Vendor/Whole/Dec22/QuaternionRung/HalfSpace.lean:212`
```lean
structure Pt where
  z : ℍ[ℝ]
  t : ℝ
  pos : 0 < t
```
`Vendor/Whole/Dec22/QuaternionRung/HeckeOperator.lean:170`
```lean
def IsAutomorphic (F : Pt → ℂ) : Prop := ∀ g ∈ Gam O, ∀ P, F (act (g : M2) P) = F P
```
`Vendor/Whole/Dec22/QuaternionRung/HeckeOperator.lean:173`
```lean
def heckeOp (R : Finset M2) (F : Pt → ℂ) (P : Pt) : ℂ := ∑ r ∈ R, F (act r P)
```
`Vendor/Whole/Dec22/QuaternionRung/HeckeOperator.lean:229`
```lean
theorem heckeOp_automorphic {n : ℝ} (hn : 0 < n) {R : Finset M2} (hR : IsReps O n R) {F : Pt → ℂ}
    (hF : IsAutomorphic O F) : IsAutomorphic O (heckeOp R F)
```
`Vendor/Whole/Dec22/QuaternionRung/Hurwitz.lean:155`
```lean
theorem hurwitz_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps hurwitz n R ∧
      (∀ F, IsAutomorphic hurwitz F → IsAutomorphic hurwitz (heckeOp R F)) ∧
      ∀ R', IsReps hurwitz n R' → ∀ F, IsAutomorphic hurwitz F → heckeOp R' F = heckeOp R F
```
`Vendor/Whole/Dec22/HartnollAdelic/BianchiHecke.lean:125`
```lean
theorem modular_ladder :
    Gam ints ≤ Gam gaussian ∧ Gam gaussian ≤ Gam hurwitz ∧ Gam ints ≤ Gam eisenstein ∧ Gam eisenstein ≤ Gam hurwitz
```
`Vendor/Whole/Dec22/HartnollAdelic/BianchiHecke.lean:246`
```lean
theorem gaussian_hecke {n : ℝ} (hn : 0 < n) :
    ∃ R : Finset M2, IsReps gaussian n R ∧
      (∀ F, IsAutomorphic gaussian F → IsAutomorphic gaussian (heckeOp R F)) ∧
      ∀ R', IsReps gaussian n R' → ∀ F, IsAutomorphic gaussian F → heckeOp R' F = heckeOp R F
```
`Vendor/Whole/Dec22/HartnollAdelic/Slices.lean:128`
```lean
theorem gaussian_slice {n : ℝ} {R : Finset M2} (hR : IsReps gaussian n R) {F G : Pt → ℂ}
    (hFG : ∀ Q : Pt, IsCx Q.z → F Q = G Q) {P : Pt} (hP : IsCx P.z) : heckeOp R F P = heckeOp R G P
```
`Vendor/Whole/Dec22/HartnollAdelic/Slices.lean:361`
```lean
theorem ints_hecke_eq_billiard (F : Pt → ℂ) (z : UpperHalfPlane) :
    heckeOp (ratReps p) F (embed z) = RH.BilliardBound.heckeOp p (fun w => F (embed w)) z
```

- These are statements about arbitrary invariant functions. No nonzero, nonconstant invariant function, no Laplacian on `ℍ³` or `ℍ⁵`,
  no fundamental domain, no walls, and no eigenvalue is stated there. The word "billiard" on `ℍ³` and `ℍ⁵` is in the headers.
- `AE3Walls` stays on `ℍ²`: it puts the three walls of the table on the pairing `pairD 3`, the same formula that at `d = 10` is the pairing
  of the vacuum's energy terms.
- `billiard_bound/NOTES.md`: "It is one point of space near a singularity, not a quantisation of the whole metric."
- `MISSING.md` row C2: Hartnoll's "Einstein's equation as an RG flow away from the CQM" is "not the same flow: the thesis says its flow deforms
  the arithmetic and his couples spatial points".

## 8. Hypotheses and gaps

### 8.1 `sorry` and `axiom`

`grep -rnE '\b(sorry|axiom|native_decide|admit)\b'` over the seven folders: no match. The recorded axiom outputs, read as committed and not rerun:

| Folder | `axioms.out` lines "depends on axioms" | Axioms |
|---|---|---|
| `billiard_bound` | 69 (the notes count 393 theorems) | `[propext, Classical.choice, Quot.sound]` |
| `hartnoll_adelic` | 689 | the same, or fewer |
| `frontier_de_sitter` | 443 | the same, or fewer |
| `quaternion_rung` | 85 | the same |

### 8.2 Named inputs met in this reading

| Input | Where | Status in the Lean |
|---|---|---|
| `(lam p).re ^ 2 < 4 * p` (Ramanujan–Petersson) | `WaveGlue.wave_adelic` | hypothesis |
| `SymTrivial p α β k` for all `k` | `SymPowerDoor` | proved at `k = 1`; equivalent to Ramanujan at `p` |
| `Unterberger84 p F z₀` | `UnterbergerTower` | hypothesis; equivalent to Ramanujan under `BoostDecay` |
| `BoostDecay p F z₀` | `UnterbergerTower` | proved for bounded functions (`boostDecay_of_bounded`, 421); waves are bounded (`HeckeWave.bounded`, `HA/RankinAverage.lean:120`). No theorem composing the two was seen |
| `HalfStepFamily.Ramanujan` | `HYLevel.hy_level_pages`, `GeneralSeat.ghost_is_photon` (third part) | hypothesis |
| `TraceData.Trace`, `TraceFormula`, `HornLimit`, `HypConverges`, `GeomIntegrable` | Horn and triangle-family files | hypotheses |
| `RH.Thesis.RiemannHypothesis` | `SelbergHalf.zeros_time_reversal` | hypothesis there; `TouchStrip.bounce_strip` uses the tree's proof |
| a symmetric operator above `spinAxis D ^ 2` | `SelbergHalf.hilbertPolya_half` | hypothesis |
| `IsLocalMin (pot n A B C) x` and signs of `A, C, x` | `HeckeWell`, `HartnollTurokVacuum` | hypothesis; an iff for existence is `exists_well_iff` |

The theorems quoted in sections 2, 3 (outside 3.1) and 4 have no named open input.

### 8.3 The lists in the notes, verbatim

`intake/raw/plans_2026-12-21/billiard_bound/NOTES.md`, lines 117–126:

```text
## What it needs

- **How many waves.** One is proved. That there are infinitely many, that they span `L²(tile)`, and Weyl's law are not.
- **The `L`-function.** The `λ_p` are real (`heckeOp_symm`). They are not tied to the Fourier coefficients of `ψ` (that needs the expansion in `K_{ir}` Bessel functions). `T_{p²}` and the relation at
  `p²` are not built. `|λ_p| ≤ 2√p` is the Ramanujan–Petersson conjecture, open for Maass forms (from memory, the best
  bound is Kim–Sarnak's exponent `7/64`).
- `RH.SelbergHalf.hilbertPolya_half` asks for an operator from a space to itself; `wave_on_half_line` goes through
  `selberg_iff` instead.
- Not covered: even level-one waves (no wall at `x = 0`, `x = ½`), De Clerck–Hartnoll–Yang's table in `ℍ³`, any other level.
- It is one point of space near a singularity, not a quantisation of the whole metric.
```

Out of date in that list, by the Lean read here: "How many waves" (infinitely many: `WaveCount.exists_heckeWave_seq`), "They are not tied to the Fourier coefficients" (`HeckeWave.coeff_numbers`). `L²` completeness and Weyl's law remain as listed.

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 258–275:

```text
## What is not proved

- Nothing here proves that the M-theory vacuum exists. The paper's own claim is conditional on source matching and power
  counting, and those estimates (its §5 and Appendix C) were read, not checked.
- `exists_deSitter_minimum` is about the reference potential. It does not cover the inhomogeneous modes, the corrections or
  the three compact angles, which are flat at this order. The paper's Hessian table (its Table 1) was not recomputed.
- The window of §1 is for the radial ray of the reference potential at fixed shape with the shears at zero (eq. 4.19).
- The join of §1 is an identity of quadratics. The paper says nothing about primes, and no map from the compactification
  to a curve is claimed.
- Taken from the paper as inputs: the curvature `−½(NF/XY)²`, the charge `N c₀ = −32`, the wall condition (flux period =
  Chern–Simons period), the trace conversion in `E6 ⊂ E8`, the equality of the `3 × 3` integral with the period in a
  periodic frame (its Appendix A.2), and `2h ≡ −1/3`, `3h ≡ 1/2` on the smaller cycle.
- The authors' own Lean and Python were not fetched. `wall_period` was proved here from their eqs. 2.33–2.38.

## Attack points

- The hole of the certified point: bounds on the radial coefficients at the minimum, so that `vacuum_regime` applies to it.
- The curvature input from the metric (2.15), so that `A` in the potential has no input left.
```

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 133–136:

```text
Limits: this classifies the exponents of the energy terms. It does not say that the vacuum is near a singularity, that
M-theory has an `E₁₀` symmetry, or that the `E₈` of the wall lattice is the gauge `E8` of the Hořava–Witten wall. That the
walls of the full theory generate `E₁₀` is taken from the literature. Quick tests: `scratch/check_roots.py`,
`scratch/e10_split.sage` (the splitting was found there; the Lean checks it).
```

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 171–173:

```text
Limits: these are statements about the lattice of energy exponents and the Hurwitz order at the prime 2. The Frobenius here is
that of the residue field at 2; the same statement at every prime, and at 167 on the field of `frob167`, is §8.
Quick tests: `scratch/e8_swap.py`, `scratch/e8_octavian.py`.
```

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 199–203:

```text
Limits: `star_frobenius` takes the residue map as input. It is constructed here for `p ≡ 3 mod 4`, for odd `p ≡ 2 mod 3`
and, in §7, at 2; §9 adds every `p ≡ 1 mod 4`. At 167 the join is one field and one
automorphism: the sheet swap on the order's residues and `frob167` on the `j`-invariants are the same `z ↦ z¹⁶⁷` on
`𝔽₁₆₇[i]`. That the fifteen cells are the ideal classes of `Λ₁` with Atkin–Lehner acting on classes as `frob167` is
Deuring's correspondence, the open input of `RH.Thesis.Bridge167`; it is not proved here.
```

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 228–230:

```text
Limits: for Pizer's algebra `ℍ[ℚ, −p, −q]` FLT's `IsDefiniteRamifiedExactlyAt` is not proved here (it is for `Λ₁`, `Λ₀`:
`ramified1`, `ramified0`); it is `RH.OggShtuka.isDefiniteRamifiedExactlyAt_pizer` in `plans_2026-12-23/deuring_bridge/`.
The order is maximal and its residue ring at `p` is `𝔽_{p²}`, which Sage confirms on five primes.
```

`intake/raw/plans_2026-12-21/frontier_de_sitter/NOTES.md`, lines 246–247:

```text
Limits: this explains the vacuum's charge sector from the paper's choice of twist (the curvature wall); it does not derive
the twist. The quantum numbers are those of the energy exponents on the billiard's walls.
```

`intake/raw/plans_2026-12-22/quaternion_rung/NOTES.md`, lines 47–68:

```text
## What is not proved

- The count `1 + p + p² + p³` is not in Lean. Its first input, the number of Hurwitz quaternions of norm `p`, is:
  `RH.QuaternionRung.ncard_norm_prime` (`24(p + 1)` elements of `hurwitz` of odd prime norm `p`, `p + 1` per unit,
  `ncard_norm_prime_units`), transported from `RH.DLadder.Four.card_S_prime'` through `hur_eq_hurwitzQ`
  (`Vendor/Whole/Dec22/HartnollAdelic/HurwitzCount.lean`). Still missing: `[O : Od] = |d|⁴` and the cosets themselves.
- Not built: `T_p T_q = T_q T_p`; the symmetry of `T_p` on `L²` of a fundamental domain (the pattern of
  `RH.BilliardBound.heckeOp_symm`); a fundamental domain of `PSL₂⁽⁰⁾(H)` or of the icosian group on `ℍ⁵`; the Laplacian on
  `ℍ⁵`; waves and their Hecke eigenvalues.
- The icosians: their norms lie in `ℤ[φ]`, not `ℕ`, so `IntNorm` fails for them. They need `Cosets` with the norm of
  `ℚ(√5)/ℚ`, and the Hecke operators indexed by primes of `ℤ[φ]`.
- No door applies these results yet (`dag/backlog.tsv`: no door).

## Attack points

- The count of `Γ \ Hk(p)` in Lean, from right ideals of norm `p`.
- `T_p T_q = T_q T_p`, from the upper-triangular representatives of `Cosets`.
- An observation, not a theorem: `1 + p + p² + p³` is the number of points of `ℙ³(𝔽_p)`. At `p` the group is `SL₄`
  (`SL₂(ℍ) ≅ Spin(5, 1)`, and `Spin(3, 3) ≅ SL₄` over `ℚ_p`), and this is the degree of its Hecke operator of the
  four-dimensional representation. The same factor multiplies `τ(p)` in the rank-16 eigenvalue `μ16(p)`
  (`RH.GluedGenus.CountCL`, `Δ₁₁[4]`). Whether the two are one operator is not tested.
```

`hartnoll_adelic/NOTES.md` has no single list. Its statements of what is open, in order:

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 33–37:

```text
  - Mayer's operator and the Gauss measure in Lean (Tom: "Build the Mayer operator and Gauss measure"):
    `Vendor/Whole/Dec22/HartnollAdelic/GaussMeasure.lean`, namespace `RH.BilliardBound`, 20 theorems, standard axioms.
    `mayer`, `mayer_const_zero` (`(L_s 1)(0) = ζ(2s)`), `mayer_one_gauss` (the Gauss density is fixed by `L₁`),
    `gaussMap_measurePreserving` (the Gauss measure is invariant), `bkl_era_gauss` (the eras of `bkl` are the Gauss map).
    Joins `bkl` and `bkl_era` to Mathlib's `riemannZeta`; no route. Open: Mayer's determinant identity with Selberg's zeta.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 52–57:

```text
  - Tier 2 item 6 in Lean (Tom: "Push and start it"): `HYLevel.lean`, 13 theorems, standard axioms. Hartnoll–Yang's `ℓ = 0`
    sector at every level: the photon's Euler factor beats every Ramanujan state's by `(q + 1 − λ)x ≥ (√q − 1)²x` (the touch
    gap), so the free energy density is the photon's and its share of `Z_M` tends to `1` for real `s > 1`, on any finite set
    of good primes; on half-step families from their Ramanujan bound (`hy_level_pages`). Open: the gauge reduction to the
    class set (their eqs. 120–125), infinitely many primes, the `ℓ > 0` rotor sectors, and Ramanujan for the Brandt pages at
    general `N` (Eichler–Deligne, item 9). No route.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 68–69:

```text
    `v = E H F` from `RH.DLadder.Four.cover`. Joins both to `gaussShtuka` and `d4Shtuka` (their `L'` is in the class of
    `L`); no route. The genus of `D₄` in rank 4 (every even lattice of determinant 4) is not built.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 105–111:

```text
## Not stitched, and why

- `RH.SelbergCounterexample`, `RH.HeckeDimension`, `RH.EichlerRelation`, `RH.LisiTriality`, `RH.BsdRank`: no Turok or
  Hartnoll object in their statements, searched by name. Hecke's widths `2cos(π/q)` are the triangle groups whose `q = 3`
  case is Hartnoll–Yang's table. Whether other `q` are BKL billiards was not looked up.
- Hartnoll–Yang 2612's §6 moments of `ζ` and their random-matrix §5.5: nothing in the record was found by these names
  (searched: sigma model, rotor; moments not searched).
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 228–231:

```text
The functional equation, built after that (Tom: "yeah continue please"): `Λ(w) = −Λ(2 − w)` for every `w` and every smooth
`SL₂(ℤ)`-invariant `ψ` (`mellin_gx_fe`: substitute `y ↦ 1/y` in `gx_S`, with Mathlib's `mellin_comp_inv` and
`mellin_cpow_smul`, which need no convergence), so for every odd Hecke wave (`HeckeWave.fe`) and `Λ(1) = 0` at the fixed
point of `w ↦ 2 − w` (`HeckeWave.lambda_one`). 3 theorems, standard axioms. Not built: the critical-strip zeros of `L`.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 271–276:

```text
the local form of `L(s, Sym² ψ) = ζ(2s) ∑ λ(n²) n^{−s}`; the trivial bound on it is `|α|⁴, |β|⁴ ≤ p` (`symTrivial_two_iff`) and
gives `|a_k|⁴ ≤ (k + 1)⁴ p^{3k}`, `|λ_p|⁴ ≤ 16 p³`, the exponent `¼` (`tower_le_of_symTrivial_two`, `wave_sym2`). Not built: the
lift itself, Gelbart–Jacquet's theorem that `Sym² ψ` is a cusp form on `GL₃` (which with Jacquet–Shalika gives the input
`SymTrivial p α β 2`). It needs the wave's Fourier–Whittaker expansion, Shimura's integral of `|ψ|²` against a theta series
or Eisenstein series on the table, and the converse theorem for `GL₃`; of these the record has only the Archimedean
Rankin–Selberg integral (`RH.Bessel.RankinSelberg.exists_entire_apply_zero_eq_zero_mul_Gamma_mul_mellin_besselProfile_eq_one`).
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 290–293:

```text
The wave's Hecke tower was then bounded unconditionally (Tom: "Bound the Hecke tower at p for the wave?"):
`TowerBound.lean`, `RH.BilliardBound`, 11 theorems, 17 s; the folder's 159 theorems standard axioms or fewer. The bound
that closes stitch 5, the tower a rotation `|a_k| ≤ (k + 1)√p^k`, is Ramanujan–Petersson at `p` (open). What is proved:
each point of the table sees exactly `p + 1` cosets (`card_cosets`), so they cover the table `p + 1` times
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 329–346:

```text
## Resume here

- Stitches 1–7, 9, 11, 12 are in Lean, with the slices of stitch 4; 8 and 10 are identifications. Left: Ramanujan–Petersson
  for the wave's finite places in stitch 5. It is open for Maaß forms; as of 2026-12-22 there is no accepted proof, and the best
  accepted bound is Kim–Sarnak's exponent `7/64`. A. Unterberger's Maass-form paper (arXiv:2001.10956) is withdrawn by its
  author, its Theorem 8.4 false; arXiv:2004.00284 is the holomorphic case. His scheme is in Lean on the wave
  (`UnterbergerTower.lean`): its open input, the weak Theorem 8.4, is Ramanujan at `p` itself (`unterberger84_iff`). What would
  close it is an independent bound on `U^iψ`, the Hecke tower at `p` (`READING_UNTERBERGER.md` §5–6). Proved unconditionally:
  the tower is at most the vacuum's, `|a_k| ≤ 1 + p + ⋯ + p^k` (`TowerBound.lean`, Hecke's trivial bound `|λ_p| ≤ p + 1`). The
  gap between the two is the exponent: the vacuum grows like `p^k`, a rotation like `√p^k`. Door to it
  (`SymPowerDoor.lean`): Ramanujan at `p` ⟺ the trivial bound on every symmetric power of the wave (`ramanujan_iff_symTrivial`);
  the first is proved (`symTrivial_one`); the input is that each symmetric power is a cusp form on `GL_{k+1}`.
- `READING_ADELIC.md` lists what of 2612.30019 I did not read myself.
- `MISSING.md`: what Hartnoll's six papers say they lack, each matched to the Lean that has it (global character, the
  quaternionic `ℍ⁵` step, the octavian step, the Maaß input of the forthcoming sigma model, the M-theory billiard), what
  the record proves of his own derivations, and what is missing on both sides; quick tests `scratch/gl1_glue_lmfdb`,
  `dchy_complex_average`, `e8_harmonic_ladder`, `kesten_mckay_lmfdb`. Open from it: the step from `gl1_glue` to "no global
  character for any of his waves", which needs the wave's Fourier expansion in `K`-Bessel functions.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 411–413:

```text
eigenspace (`heckeWave_of_eigenvalue`). Distinct eigenspaces are orthogonal, so there is a sequence of `HeckeWave`s with
`∫_tile ψ̄ᵢ ψⱼ dμ = 0` for `i ≠ j` (`exists_heckeWave_seq`). Not built: completeness of the waves on `L²` of the table, and
Weyl's count.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 428–429:

```text
Left then: the Fourier expansion of `E(z, s)` and its growth in `z`, which would continue the Rankin–Selberg integral
`∫_tile |ψ|² E(·, s)` past `σ = 1`. The continuation was built without them (below).
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 462–464:

```text
This is Rankin–Selberg's theorem for the wave: the completed Rankin–Selberg series continues to the plane, holomorphic off
`0, 1`, with `w ↔ 1 − w`. Left: `L(Sym², w)` past `σ = 1` through `HeckeWave.rankin_symSq` and the continuation of `besselSq`
(the other session), and the Fourier expansion of `E(z, s)`.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md`, lines 474–476:

```text
`completedRiemannZeta_residue_one`): the value at `1` is the wave's mass on the table (`HeckeWave.symSq_completed`). The
two continuations are one function. Not built: that `Λ(Sym², ·)` is entire (at the zeros of `ξ` the integral side gives
only a quotient).
```

And from `BKL_ARITHMETIC.md` ("Not held") and `MISSING.md` (section D):

`intake/raw/plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md`, lines 244–259:

```text
**Not held:**
- Mayer's theorem in Lean. The tree has no Selberg trace formula for `PSL₂(ℤ)`; the horn files take the trace formulas as
  hypotheses (`TraceData`).
- `WeakBSD` in the tree.
- Ramanujan for the Maass waves (`RH.Glue.wave_adelic`'s hypothesis).
- A gauge group for the octavians.
- Any reason one black hole should sample the ensemble that `L_s` sums over.
- Gross's formula in Lean.

## Candidates to build (none started)

1. **The Gauss measure at `s = 1`.** Built 2026-12-23: `GaussMeasure.lean` (the operator, its fixed point, the invariant measure).
   Left: the operator on a Banach space of holomorphic functions, its nuclearity, and Mayer's determinant identity.
2. **The CM epochs are periodic.** Built 2026-12-23: `Vendor/Whole/Dec22/HartnollAdelic/CMEpochs.lean`. Left: that the
   multipliers are powers of fundamental units (Mathlib's `Pell.IsFundamental`), and that the four `j` are CM.
3. **Hartnoll–Yang at level `N`.** The partition function as the trace of Brandt-matrix powers on the record's 167 data.
```

`intake/raw/plans_2026-12-22/hartnoll_adelic/MISSING.md`, lines 50–63:

```text
## D. Missing on both sides (searched; nothing in the record)

- **Ramanujan–Petersson for his waves.**
  - He assumes it: 2502 eq. 12, where `θ_p` is taken real; 2507 eq. 96.
  - The record proves `|λ_p| ≤ p + 1` (`exists_hecke_wave_bound`). It reduces Ramanujan to Unterberger's Theorem 8.4 (`unterberger84_iff`) and to the symmetric powers (`ramanujan_iff_symTrivial`). `SymTrivial` is proved at `k = 1` (`symTrivial_one`).
  - It is open for Maaß forms.
- **The relation between `θ_p` and `p` for one wave** (2502 §6.2), and Sato–Tate for a fixed wave.
- **For his Maaß `L`-functions:** the inverse map from the primon gas to the wavefunction, the explicit formula, and the inert/split/ramified control in (101) (2507 §§5.3, 6). The record's explicit formulas are for `ζ` (`RH.CMStrip.StripLevel`, `RH.Thesis.Xi`).
- **The period function** (2502 §7.2): no join (`turok_cm_hartnoll_mp/SEAM_REVIEW.md`, eqs. 121–122).
- **Twists, Γ₀(2) physics, adelic QFT** (2612 §§3.1, 7): Dirichlet twists; the `N = 1*` superpotential, the `N = 2*` Coulomb branch and the K3 twined elliptic genus; adelic AdS/CFT; adeles and QFT; the CFKRS moments.
  - Searched: `elliptic genus`, `Mathieu`, `M24`, `twined`, `superpotential`, `Coulomb branch`, `N=1*`, `N=2*`, `p-adic AdS`, `Bruhat`, `Bethe lattice`, `CFKRS`, `Keating–Snaith`, `moments of zeta`, `Dirichlet twist`, `restricted product`.
  - The only matches are a moonshine reading note (`thesis_other/Refs/notes/montrous_moonshine.md`), OpenAI's BSD files and the YM submission, none on these objects.
- **The physics of 2611, 2609 and 2604:** veils at finite `N`, bulk resolution, inhomogeneous sources, quasinormal-mode signatures of the modular symmetry, and the boundary relational observable. There is no record object for any of them.

```

From `HARTNOLL_READING.md`:

`intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/HARTNOLL_READING.md`, lines 91–95:

```text
- **Identified, not proved:**
  - the sign of `Im s` as the physical arrow of time (Boyle–Turok's two sheets);
  - that Hartnoll–Yang's waveform, rather than a character, is the global object their eq. 117 asks for (the GL₁ obstruction is proved; the GL₂ reading is standard automorphic theory, cited);
  - their WDW operator as a Hilbert–Pólya operator for `ζ` (Hartnoll–Yang realise the zeros of odd Maaß `L`-functions
    as zeros of the wavefunction, not as eigenvalues).
```

### 8.4 What is absent from the Lean, item by item

A list of statements not found in this reading, with the section that has the search. It is not a list of what is needed in some other sense.

1. A metric ansatz, an action or a constraint, and the reduction to the exponents `β` and the table (1).
2. The Wheeler–DeWitt equation with its time variable, of which the table problem is the spatial part (1.1).
3. The Laplacian on `H` as a self-adjoint operator, a complete set of waves, Weyl's law, even waves (2.5).
4. An evolution, unitarity, and a probability reading of `ψ` (2.5).
5. The billiard flow, its ergodicity, and any limit or trace formula from the waves to its orbits (4, 5).
6. Mayer's determinant identity (4).
7. A spacetime whose vacuum energy is `potential p`, and the existence of the M-theory vacuum (6.5, 8.3).
8. The Laplacian, table and waves on `ℍ³`, `ℍ⁵` (7).
9. More than one point of space (7).

### 8.5 Where a docstring or note says more than the Lean

| Text | Statement |
|---|---|
| `EnergyBound.lean:7`: Einstein's equations at one point "are a particle on the table" | no such statement (1.1) |
| `HartnollTurok.lean:156`: "Turok's eq. 6 is the Wheeler–DeWitt equation" | an identity for a number `s` given by hypothesis (6.2) |
| `WaveCount.lean` header: "that spectrum is infinite" | infinitely many orthogonal eigenfunctions; distinct eigenvalues only for `Pop` (2.3) |
| `CycleDilation.lean:50`: "The cycle is a closed geodesic of length `2 log μ`" | a matrix conjugacy and a distance (4) |
| `VacuumUniverse.lean` header: "Hubble rate", "universe" | a bound on a square root; a root of a quadratic (6.6) |
| `HeckeWell.lean:255`: "The sign of the vacuum energy is the regime of the hole" | signs of two quadratics (6.4) |
| `HYLevel.lean` header: "at every level" | for any finite family that satisfies the listed hypotheses, Ramanujan included (6.8) |

## Not read

- Every Lean proof. Signatures longer than the extraction limit were read cut, except those quoted here.
- Files marked "filtered" in section 0: the signatures not matching the filter. For `MomentValues1`, `MomentValues2`, `ReferenceLattice`,
  `ReferenceMoments`, `ReferenceCentre`, `WindingTail`, `ReferenceGain` this is nearly all of them.
- The other 48 files of `TurokCmHartnollMp` (only the seven asked for, `Vesica` in part and `Glue` in part were opened).
- Module headers of the files not marked "+ header".
- `hartnoll_adelic/`: `READING_ADELIC.md`, `READING_VEILED.md`, `READING_UNTERBERGER.md`, `READING_THERMO.md`, `L_FUNCTION.md`, `LINEUP.md`, the rest of
  `MISSING.md` and `BKL_ARITHMETIC.md`, and `scratch/`. `frontier_de_sitter/`: `READING.md`, `DICTIONARY.md`, `scratch/`.
- `turok_cm_hartnoll_mp/`: `TUROK_RECENT_READING.md`, `SEAM_REVIEW.md`, `OVERLAP.md`, `TRANSFER.md`, `CH4_READING.md`, `EULER_IN_TREE.md`, `WEIL_I.md`, and
  `NOTES.md` outside the lines named in section 0.
- The papers themselves (arXiv:2502.02661, 2507.08788, 2611.41791, 2612.30019, 2612.30255, 2109.06204): only what the notes and docstrings say of them.
- Nine later files outside the five folders that mention `HeckeWave` or `BilliardBound`: `Dec22/HolePlacement/HoleRotation`,
  `Dec23/ChemicalPotential/HartnollLevel`, `Dec23/DeuringBridge/{EpochSupersingular, DeuringFrobenius}`, `Dec24/FieldLines/GrhForms`,
  `Dec24/HeckeEulerStitch/HeckeRat`, `Dec24/AlpogePortErh/PortErh`, `Dec24/IcosianStitch/Readings`, `Dec24/EisensteinTorus/InertCorners` (all under
  `Vendor/Whole/`), found by search and not opened; and `QuaternionRung/Cosets`, which was read. What they add to sections 2 to 7 is not known here.
- `Vendor/Whole/Dec23/RotorLeeYang` (a rotor on a sphere; one header seen).
- The Lean of the Kerr, near-Kerr, chemical-potential (`Vendor/Whole/Dec23/ChemicalPotential`) and Yang–Mills folders, beyond the search matches
  quoted, and `CKSBondiPenrose.lean` beyond the lines quoted.
