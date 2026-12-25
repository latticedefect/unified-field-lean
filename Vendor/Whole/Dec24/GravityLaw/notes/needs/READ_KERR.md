# READ_KERR: what the black-hole Lean in this tree states

Read on 2026-12-24 for `quantum_gravity_needs`. Read-only; nothing was built, so "compiles" and "axioms" below are taken from the
committed `axioms.out` files and from grep, not from a build made for this reading. Every Lean block was copied by script from the file
at the line given (statement only; proofs dropped). Docstrings and notes are quoted only where marked as such.

**In one paragraph.** Two spacetime metrics are defined in the built tree, `kerr` (4D) and `myersPerry` (dimension `2n + 2`), each as a
real-valued formula in coordinates and coordinate differentials. From them the Lean derives the induced metric, Gauss curvature and total
curvature of 2-surfaces (horizon, ergosurface), and that `∂_t` is null on the ergosurface. In the built tree (search in §2) there is no
Christoffel symbol, Riemann, Ricci or Einstein tensor of a 4- or D-dimensional metric, and no theorem that any metric is Ricci-flat.
Surface gravity, temperature, area, entropy, central charge and free energy are definitions by closed formula. The one file in the
repository with a spatial Ricci tensor, the constraint quantities and a Schwarzschild metric on a manifold is
`intake/raw/openai_knp/CKSBondiPenrose.lean`: outside the built tree, and both of its theorems are `sorry`.

## What was read

"Statement" = every `theorem`/`lemma`/`def`/`structure` signature and every definition body was read; proofs were not. "Header" = the
file's opening docstring was read as well.

| File | Lines | How |
|---|---|---|
| `Vendor/Whole/Dec23/QueensKerr/CellRotations.lean` | 231 | statement |
| `Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean` | 259 | statement, part of the header |
| `Vendor/Whole/Dec23/QueensKerr/HoleTriple.lean` | 160 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/HorizonMap.lean` | 210 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean` | 112 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/IcosianCurve.lean` | 125 | statement |
| `Vendor/Whole/Dec23/QueensKerr/IcosianHecke.lean` | 316 | statement |
| `Vendor/Whole/Dec23/QueensKerr/IcosianLevels.lean` | 539 | statement (the witness tables skipped) |
| `Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean` | 120 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean` | 335 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/OblateSurface.lean` | 197 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean` | 303 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/RungDimension.lean` | 163 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/StaticLimit.lean` | 328 | statement, header |
| `Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean` | 202 | statement, header |
| `intake/raw/plans_2026-12-23/queens_kerr/NOTES.md` | 353 | in full |
| `Vendor/Whole/Nov07/KerrComplexTime.lean` | 740 | statement, header |
| `Vendor/Whole/Nov10/WireKerr.lean` | 116 | statement, header |
| `Vendor/Whole/Nov21/KerrDoubling/KerrDoubling.lean` | 89 | statement, header |
| `Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean` | 299 | statement, header |
| `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean` | 134 | statement, header |
| `Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean` | 777 | statement, header |
| `Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean` | 756 | statement, header |
| `Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean` | 122 | statement, header |
| `Vendor/Whole/Nov16/HawkingPage.lean` | 1394 | statement, header |
| `Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean` | 857 | statement, header |
| `Vendor/Whole/Nov22/HeckeTouch/LatticeStates.lean` | 129 | statement, header |
| `Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean` | 588 | statement, header |
| `Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean` | 289 | statement, header |
| `Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean` | 317 | statement, header |
| `Vendor/Whole/Dec22/HolePlacement/HoleRotation.lean` | 271 | statement, header |
| `Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean` | 162 | in full |
| `Vendor/Whole/Nov21/KerrFactor/KerrFactor.lean` | 81 | in full |
| `Vendor/Whole/Nov16/Bootstrap.lean` | 1739 | Part 7: lines 1278–1430 in full, 1430–1663 by statement; the rest not read |
| `intake/raw/plans_2026-11-22/hecke_touch/SpinReal.lean` | 214 | statement |
| `Definitions/Def_U64_KerrOrbits.lean` | 115 | in full |
| `Vendor/Nov17/KerrOrbits.lean` | 400 | statement, header |
| `Definitions/Def_U63_KerrModeMap.lean` | 33 | in full |
| `Definitions/Def_RH_Thesis_Kerr.lean` | 30 | in full |
| `Theorems/Thm_YangMills_KerrOrbits_*.lean` | 35 files | 8 in full (named in §3), with 4 of the `Solutions/` |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/RungHoles.lean` | 168 | statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean` | 385 | statement |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/HartnollTurok.lean` | 368 | statement |
| `Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean` | 259 | statement |
| `Vendor/Whole/Dec21/FrontierDeSitter/VacuumUniverse.lean` | 85 | statement |
| `Vendor/Whole/Dec22/HartnollAdelic/ThermoHalf.lean` | 197 | statement |
| `Vendor/Whole/Dec22/HartnollAdelic/HalfColdRung.lean` | 82 | statement |
| `Vendor/Whole/Nov16/HorizonWindow.lean` | 172 | statement, to line 158 |
| `Vendor/Whole/Dec24/InversionPath/HoleJoin.lean` | 168 | statement |
| `Vendor/Whole/Dec24/InversionPath/ArithJoin.lean` | 331 | statement |
| `Vendor/Whole/Nov16/ModularBootstrap/Paper.lean` | 799 | statement, to line 414 |
| `intake/raw/plans_2026-11-08/kerr_superradiance/Superradiance.lean` | 79 | statement |
| `intake/raw/plans_2026-11-08/kerr_superradiance/ModeMap.lean` | 76 | statement |
| `intake/raw/plans_2026-11-08/kerr_superradiance/WardSpectral.lean` | 71 | statement |
| `intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean` | 85 | statement |
| `intake/raw/plans_2026-11-01/throat/Throat.lean` | 180 | statement |
| `intake/raw/openai_knp/CKSBondiPenrose.lean` | 3596 | in part: see "Not read" |
| `intake/raw/openai_knp/Dictionary.lean` | 146 | in full |
| `intake/raw/openai_knp/README.md` | 25 | in full |
| `intake/raw/plans_2026-11-17/ym_gap_newer/OAI/Geometry/IsometricImmersion/Metric.lean` | 75 | lines 1–50 |
| `intake/raw/thesis_lean_framework/Framework/Alpha/BekensteinAtVacuum.lean` | 147 | statement |
| `intake/raw/thesis_lean_framework/Framework/Substrate/KerrOrbitStructure.lean` | 182 | statement, header |

Searched by grep but not read as files: see §2 and "Not read".

## 1. The metric

### 1.1 Kerr

`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:35`
```lean
def kerr (M a r θ dt dr dθ dφ : ℝ) : ℝ :=
  -(1 - 2 * M * r / (r ^ 2 + a ^ 2 * cos θ ^ 2)) * dt ^ 2
    - 4 * M * r * a * sin θ ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2) * dt * dφ
    + (r ^ 2 + a ^ 2 * cos θ ^ 2) / (r ^ 2 - 2 * M * r + a ^ 2) * dr ^ 2
    + (r ^ 2 + a ^ 2 * cos θ ^ 2) * dθ ^ 2
    + sin θ ^ 2 * (r ^ 2 + a ^ 2 + 2 * M * r * a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2 * cos θ ^ 2)) * dφ ^ 2
```

It is a function `ℝ⁸ → ℝ`: parameters `M a`, the point `(r, θ)`, and the four components `(dt, dr, dθ, dφ)` of a tangent vector. So it is
the quadratic form at a point, in one Boyer–Lindquist chart. It is not a tensor field on a manifold: no manifold, chart, bilinear form,
signature, non-degeneracy or smoothness is stated for it. `t` and `φ` do not appear as arguments, so stationarity and axial symmetry
are built into the type, not proved. Where a denominator vanishes Lean's `x/0 = 0` applies; the horizon surface below is taken at `r = r₊`
with `dr = 0`, where the `dr²` coefficient has denominator `0`.

The surfaces cut out of it (definitions):

`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:43`
```lean
def ergoR (M a θ : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 * cos θ ^ 2)
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:48`
```lean
def ergoE (M a θ : ℝ) : ℝ := kerr M a (ergoR M a θ) θ 0 (deriv (ergoR M a) θ) 1 0
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:51`
```lean
def ergoG (M a θ : ℝ) : ℝ := kerr M a (ergoR M a θ) θ 0 0 0 1
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:228`
```lean
def horE (M a θ : ℝ) : ℝ := kerr M a (RH.KerrComplexTime.rp M a) θ 0 0 1 0
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:231`
```lean
def horG (M a θ : ℝ) : ℝ := kerr M a (RH.KerrComplexTime.rp M a) θ 0 0 0 1
```
`Vendor/Whole/Dec23/QueensKerr/RungDimension.lean:38`
```lean
def innerE (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 1 0
```
`Vendor/Whole/Dec23/QueensKerr/RungDimension.lean:41`
```lean
def innerG (M a θ : ℝ) : ℝ := kerr M a (rm M a) θ 0 0 0 1
```

`ergoR` is a closed formula; that `∂_t` is null there is the theorem `kerr_dt_ergo`. The horizon radius `rp` is a closed formula
(`Vendor/Whole/Nov07/KerrComplexTime.lean:59`); no theorem says from `kerr` that `r = r₊` is a horizon (null hypersurface, Killing horizon,
or event horizon).

**Theorems about the definition `kerr`** (stated for `kerr` itself or for `ergoE/ergoG/horE/horG/innerE/innerG`, which are by definition values of it):

`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:55`
```lean
theorem kerr_ergo_tangent (M a θ u v : ℝ) :
    kerr M a (ergoR M a θ) θ 0 (deriv (ergoR M a) θ * u) u v = ergoE M a θ * u ^ 2 + ergoG M a θ * v ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:79`
```lean
theorem kerr_dt_ergo (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) : kerr M a (ergoR M a θ) θ 1 0 0 0 = 0
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:93`
```lean
theorem ergoE_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ergoE M a θ = 2 * M ^ 3 * ergoR M a θ / √(M ^ 2 - a ^ 2 * cos θ ^ 2) ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:112`
```lean
theorem ergoG_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) :
    ergoG M a θ = sin θ ^ 2 * (2 * M * ergoR M a θ + 2 * a ^ 2 * sin θ ^ 2)
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:192`
```lean
theorem ergo_totalCurvature (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    totalCurvature (ergoE M a) (ergoG M a) = ergoCurvature M a
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:201`
```lean
theorem ergo_intervalIntegrable (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    IntervalIntegrable (fun θ => gaussK (ergoE M a) (ergoG M a) θ * √(ergoE M a θ * ergoG M a θ)) volume 0 π
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:208`
```lean
theorem ergo_cone (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    Tendsto (fun θ => 2 * π - 2 * π * (deriv (fun t => √(ergoG M a t)) θ / √(ergoE M a θ))) (𝓝[>] 0) (𝓝 (poleDeficit M a))
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:219`
```lean
theorem ergo_totalCurvature_hole {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    totalCurvature (ergoE (lam / 4) (√q / 2)) (ergoG (lam / 4) (√q / 2)) = 4 * π * (√(lam ^ 2 - 4 * q) / lam)
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:238`
```lean
theorem horE_eq (M a : ℝ) : horE M a = oblE (RH.KerrComplexTime.rp M a) a
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:242`
```lean
theorem horG_eq (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) : horG M a = oblG (RH.KerrComplexTime.rp M a) a
```
`Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean:256`
```lean
theorem horizon_totalCurvature (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) : totalCurvature (horE M a) (horG M a) = 4 * π
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:36`
```lean
theorem gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK (horE M a) (horG M a) θ =
      2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:42`
```lean
theorem tendsto_gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    Tendsto (gaussK (horE M a) (horG M a)) (𝓝[>] 0) (𝓝 (horizonPoleCurvature M a))
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:70`
```lean
theorem horizon_embeds_iff (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    EmbedsR3 (horE M a) (horG M a) ↔ a / M ≤ √3 / 2
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:82`
```lean
theorem tendsto_gaussK_horizon_rung {D : ℝ} (hD : 2 < D) :
    Tendsto (gaussK (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2))) (𝓝[>] 0)
      (𝓝 (4 * (D - 4) / ((D - 1) * D ^ 2)))
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:89`
```lean
theorem horizon_embeds_rung_iff {D : ℝ} (hD : 2 < D) :
    EmbedsR3 (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2)) ↔ 4 ≤ D
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:94`
```lean
theorem horizon_embeds_prime_iff {p : ℕ} (hp : p.Prime) :
    EmbedsR3 (horE (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2)) (horG (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2)) ↔ p ≠ 2
```
`Vendor/Whole/Dec23/QueensKerr/HorizonMetric.lean:103`
```lean
theorem rh_iff_horizon_curvature : RiemannHypothesis ↔
    ∀ D : ℝ, 2 < D → ∀ K : ℝ,
      Tendsto (gaussK (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2))) (𝓝[>] 0) (𝓝 K) → K ≤ 0 →
        RH.FoldOrbits.RungDefinite D
```
`Vendor/Whole/Dec23/QueensKerr/RungDimension.lean:44`
```lean
theorem inner_eq {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (hr : 0 < rm M a) :
    innerE M a = oblE (rm M a) a ∧ innerG M a = oblG (rm M a) a
```
`Vendor/Whole/Dec23/QueensKerr/RungDimension.lean:112`
```lean
theorem partner_horizon (k : ℕ) :
    mpHorE k (1 / 2) (spinOf k) = innerE (rungOf k / 4) (spinOf k) ∧
      mpHorG k (1 / 2) (spinOf k) = innerG (rungOf k / 4) (spinOf k)
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:77`
```lean
theorem mpSlice_kerr (M a : ℝ) {r : ℝ} (hr : 0 < r) (θ dt dr dθ dφ : ℝ) :
    mpSlice 0 (2 * M) a r θ dt dr dθ (-dφ) = kerr M a r θ dt dr dθ dφ
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:264`
```lean
theorem mpErgo_kerr {M : ℝ} (ha : 0 < a) (h : a ≤ M) :
    mpErgoE 0 (RH.KerrComplexTime.rp M a) a = ergoE M a ∧ mpErgoG 0 (RH.KerrComplexTime.rp M a) a = ergoG M a
```

`EmbedsR3` is an inequality, not an embedding:

`Vendor/Whole/Dec23/QueensKerr/OblateSurface.lean:38`
```lean
def EmbedsR3 (E G : ℝ → ℝ) : Prop := ∀ θ ∈ Ioo 0 π, deriv (fun t => √(G t)) θ ^ 2 ≤ E θ
```

**Docstring against Lean.** `QueensKerr.lean` is headed "The geometry of Kerr's surfaces", but its `ergoCurvature`, `poleDeficit`,
`horizonPoleCurvature`, `horizonArea`, `weyl`, `detectH`, `detectE` are closed formulas (its header says so). The first three are later
matched to the metric (`ergo_totalCurvature`, `ergo_cone`, `tendsto_gaussK_horizon`). The other four are not:

`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:56`
```lean
def horizonArea (M a : ℝ) : ℝ := 8 * π * M ^ 2 * (1 + √(1 - (a / M) ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:59`
```lean
def weyl (M a r c : ℝ) : ℂ := 48 * (M : ℂ) ^ 2 / ((r : ℂ) + Complex.I * (a * c : ℝ)) ^ 6
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:62`
```lean
def detectH (M a r c : ℝ) : ℝ :=
  a ^ 2 * (1 - c ^ 2) * (r ^ 2 - 2 * M * r + a ^ 2) / (M ^ 2 * (r ^ 2 + a ^ 2 * c ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:66`
```lean
def detectE (M a r c : ℝ) : ℝ :=
  (r ^ 2 - a ^ 2 * c ^ 2) * (r ^ 2 - 2 * M * r + a ^ 2 * c ^ 2) / (M * √(r ^ 2 + a ^ 2 * c ^ 2) ^ 3)
```

No theorem in the folder integrates `√(EG)` over the horizon, so the area is not derived from `kerr`.

### 1.2 Myers–Perry, dimension `2n + 2`

`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:33`
```lean
def myersPerry (n : ℕ) (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) (m : Fin n → ℝ) (dt dr : ℝ) (dm : Fin n → ℝ) (dα : ℝ)
    (dφ : Fin n → ℝ) : ℝ :=
  -dt ^ 2
    + μ * r / ((∏ i, (r ^ 2 + a i ^ 2)) * (1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)))
        * (dt + ∑ i, a i * m i ^ 2 * dφ i) ^ 2
    + (∏ i, (r ^ 2 + a i ^ 2)) * (1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)) / (∏ i, (r ^ 2 + a i ^ 2) - μ * r) * dr ^ 2
    + ∑ i, (r ^ 2 + a i ^ 2) * (dm i ^ 2 + m i ^ 2 * dφ i ^ 2) + r ^ 2 * dα ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:43`
```lean
def mpSlice (k : ℕ) (μ a r θ dt dr dθ dφ : ℝ) : ℝ :=
  -dt ^ 2 + μ * r / ((r ^ 2 + a ^ 2) ^ k * oblE r a θ) * (dt + a * sin θ ^ 2 * dφ) ^ 2
    + (r ^ 2 + a ^ 2) ^ k * oblE r a θ / ((r ^ 2 + a ^ 2) ^ (k + 1) - μ * r) * dr ^ 2
    + oblE r a θ * dθ ^ 2 + (r ^ 2 + a ^ 2) * sin θ ^ 2 * dφ ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:90`
```lean
def mpHorE (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a R θ 0 0 1 0
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:93`
```lean
def mpHorG (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a R θ 0 0 0 1
```

Again a real-valued formula. The constraint `∑ m i² + α² = 1` on the direction cosines is not part of the definition (`α` itself is not an
argument, only `dα`); `myersPerry_slice` supplies directions satisfying it. Theorems proved from it:

`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:50`
```lean
theorem myersPerry_slice (k : ℕ) (μ a : ℝ) {r : ℝ} (hr : 0 < r) (ν : Fin (k + 1) → ℝ) (hν : ∑ i, ν i ^ 2 = 1)
    (θ dt dr dθ dφ : ℝ) :
    myersPerry (k + 1) μ (fun _ => a) r (fun i => sin θ * ν i) dt dr (fun i => cos θ * dθ * ν i) (-(sin θ * dθ)) (fun _ => dφ)
      = mpSlice k μ a r θ dt dr dθ dφ
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:96`
```lean
theorem mpHor_eq (k : ℕ) (hR : 0 < R) (a : ℝ) : mpHorE k R a = oblE R a ∧ mpHorG k R a = oblG R a
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:108`
```lean
theorem mpHor_totalCurvature (k : ℕ) (hR : 0 < R) (a : ℝ) : totalCurvature (mpHorE k R a) (mpHorG k R a) = 4 * π
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:112`
```lean
theorem tendsto_gaussK_mpHor (k : ℕ) (hR : 0 < R) (a : ℝ) :
    Tendsto (gaussK (mpHorE k R a) (mpHorG k R a)) (𝓝[>] 0) (𝓝 ((R ^ 2 - 3 * a ^ 2) / (R ^ 2 + a ^ 2) ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerry.lean:117`
```lean
theorem mpHor_embeds_iff (k : ℕ) (hR : 0 < R) (a : ℝ) : EmbedsR3 (mpHorE k R a) (mpHorG k R a) ↔ 3 * a ^ 2 ≤ R ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:38`
```lean
theorem mpSlice_dt_iff (k : ℕ) (R a : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    mpSlice k (mpMass k R a) a r θ 1 0 0 0 = 0 ↔ statF k R a r = a ^ 2 * sin θ ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:49`
```lean
def mpErgoE (k : ℕ) (R a θ : ℝ) : ℝ :=
  mpSlice k (mpMass k R a) a (ergoRad k R a θ) θ 0 (deriv (ergoRad k R a) θ) 1 0
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:53`
```lean
def mpErgoG (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a (ergoRad k R a θ) θ 0 0 0 1
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:64`
```lean
theorem mpErgoG_eq (hR : 0 < R) (ha : 0 < a) (θ : ℝ) :
    mpErgoG k R a θ = sin θ ^ 2 * (ergoRad k R a θ ^ 2 + a ^ 2 + a ^ 2 * sin θ ^ 2)
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:87`
```lean
theorem mpErgoE_eq (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    mpErgoE k R a θ = oblE (ergoRad k R a θ) a θ * (statF' k R a (ergoRad k R a θ) ^ 2 + 4 * a ^ 2 * cos θ ^ 2)
      / statF' k R a (ergoRad k R a θ) ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:172`
```lean
theorem mpErgo_totalCurvature (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    totalCurvature (mpErgoE k R a) (mpErgoG k R a)
      = 4 * π * (mpKappa k R a / √(mpKappa k R a ^ 2 + mpOmega R a ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:197`
```lean
theorem mpErgo_intervalIntegrable (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    IntervalIntegrable (fun θ => gaussK (mpErgoE k R a) (mpErgoG k R a) θ * √(mpErgoE k R a θ * mpErgoG k R a θ))
      MeasureTheory.volume 0 π
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:204`
```lean
theorem mpErgo_totalCurvature_extremal (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    totalCurvature (mpErgoE k R a) (mpErgoG k R a) = 0
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:209`
```lean
theorem tendsto_gaussK_mpErgo_extremal (hR : 0 < R) (ha : 0 < a) (hext : a ^ 2 = (2 * k + 1) * R ^ 2) :
    Tendsto (gaussK (mpErgoE k R a) (mpErgoG k R a)) (𝓝[>] 0) (𝓝 (-((2 * k + 1) ^ 2 / ((2 * k + 2) * a ^ 2))))
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:312`
```lean
theorem cell_horizon {r₀ : ℝ} (h : 0 < r₀) :
    totalCurvature (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀)) = 4 * π ∧
    Tendsto (gaussK (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀))) (𝓝[>] 0) (𝓝 (-(7 / (18 * r₀ ^ 2)))) ∧
    ¬ EmbedsR3 (mpHorE 2 r₀ (√5 * r₀)) (mpHorG 2 r₀ (√5 * r₀))
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:326`
```lean
theorem cell_ergo {r₀ : ℝ} (h : 0 < r₀) :
    totalCurvature (mpErgoE 2 r₀ (√5 * r₀)) (mpErgoG 2 r₀ (√5 * r₀)) = 0 ∧
    Tendsto (gaussK (mpErgoE 2 r₀ (√5 * r₀)) (mpErgoG 2 r₀ (√5 * r₀))) (𝓝[>] 0) (𝓝 (-(25 / (6 * (√5 * r₀) ^ 2))))
```

These are about a 2-surface (a meridian and the common phase) inside the horizon or ergosurface, which has dimension `2n`; the file headers
say this too. The ergosurface radius `ergoRad` is defined as a root of `statF` (`StaticLimit.lean:131`), and `mpSlice_dt_iff` ties `statF` to the metric.

### 1.3 Other spacetimes: horizon functions, lapses and temperatures, no metric

| Spacetime | What the Lean has | Metric defined? |
|---|---|---|
| Schwarzschild | built tree: only `a = 0` (or `aSq = 0`) in Kerr formulas, §3. Intake: `advancedMetric`, §1.4 | not in the built tree |
| Kerr–Newman | horizon radii written inline in `kerrNewman_kappa_law_iff` | no |
| Myers–Perry beyond §1.2 | horizon functions `mp5` (5D, two spins), `r² + a² − μ/rⁿ` (one spin), `mp8` (8D, equal spins) | no |
| BTZ | lapse and `κ±` written inline in `btz_two_horizons` | no |
| Anti-de Sitter–Schwarzschild | temperature `heat`, `tAdS`; free energy `freeEnergy`, `offShell` | no |
| de Sitter / Reissner–Nordström–de Sitter | lapse written inline in `certified_mirror` | no |
| FLRW | the Friedmann polynomial (`RH.SheetSwap.turning`), used in `HartnollTurok*.lean` | no |

`kerrNewman_kappa_law_iff` (its statement has a `let`):

`Vendor/Whole/Nov07/KerrComplexTime.lean:245`
```lean
theorem kerrNewman_kappa_law_iff {M a Q : ℝ} (ha : 0 < a) (hsub : a ^ 2 + Q ^ 2 < M ^ 2) :
    let D := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
    (((M + D) - (M - D)) / (2 * ((M + D) ^ 2 + a ^ 2)) * (M + D)
      = ((M + D) - (M - D)) / (2 * ((M - D) ^ 2 + a ^ 2)) * (M - D)) ↔ Q = 0
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:265`
```lean
theorem myersPerry_at_most_one_horizon (n : ℕ) {μ a : ℝ} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (e₁ : r₁ ^ 2 + a ^ 2 - μ / r₁ ^ n = 0) (e₂ : r₂ ^ 2 + a ^ 2 - μ / r₂ ^ n = 0) : r₁ = r₂
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:289`
```lean
theorem btz_two_horizons {ℓ M J rp rm r : ℝ} (hℓ : 0 < ℓ) (hr : r ≠ 0) (hM : rp ^ 2 + rm ^ 2 = M * ℓ ^ 2)
    (hJ : rp * rm = J * ℓ / 2) (hp : 0 < rp) (hm : 0 < rm) :
    r ^ 2 / ℓ ^ 2 - M + J ^ 2 / (4 * r ^ 2) = (r ^ 2 - rp ^ 2) * (r ^ 2 - rm ^ 2) / (ℓ ^ 2 * r ^ 2) ∧
      (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rp) * rp = (rp ^ 2 - rm ^ 2) / (ℓ ^ 2 * rm) * rm
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:666`
```lean
def mp5 (μ a b x : ℝ) : ℝ := (x + a ^ 2) * (x + b ^ 2) - μ * x
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/RungHoles.lean:61`
```lean
def mp8 (μ a r : ℝ) : ℝ := (r ^ 2 + a ^ 2) ^ 3 - μ * r
```
`Vendor/Whole/Dec21/FrontierDeSitter/HartnollTurokVacuum.lean:236`
```lean
theorem certified_mirror : ∃ p : Fin 11 → ℝ, IsLocalMin RH.ReferenceWell.potential p ∧ ∃ H : ℝ, 0 < H ∧
    H ^ 2 = RH.ReferenceWell.potential p / 3 ∧ 2.06 * 10 ^ 17 < 1 / H ∧ 1 / H < 2.08 * 10 ^ 17 ∧
    (∀ m q r : ℝ, r ≠ 0 →
      r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - H ^ 2 * r ^ 2) = kerrDelta m q r - H ^ 2 * r ^ 4) ∧
    ∀ r : ℝ, 0 < r → (kerrDelta 0 0 r - H ^ 2 * r ^ 4 = 0 ↔ r = 1 / H)
```

`btz_two_horizons` takes `rp`, `rm` with `hM`, `hJ` as hypotheses and proves two algebraic identities; its docstring calls `(r₊² − r₋²)/(ℓ² r±)` the
surface gravity, which the Lean does not name or derive.

### 1.4 Outside the built tree: a Schwarzschild metric on a manifold (`intake/raw/openai_knp`)

`CKSBondiPenrose.lean` (OpenAI's comparator statement file, Lean v4.34.1; its `README.md` says "Not built, not in the DAG") defines a spacetime
bilinear form at each point of `ℝ × E3`, in advanced (horizon-regular) coordinates. The body, without its instance lines (`:3150`):

```lean
def advancedMetric (m : ℝ) (z : OAI.CKSSchwarzschild.Spacetime) : OAI.CKSSchwarzschild.SpacetimeBilinear :=
  ...
  (-OAI.CKSSchwarzschild.schwarzschildH m ‖z.2‖) • OAI.CKSSchwarzschild.timeForm.smulRight OAI.CKSSchwarzschild.timeForm +
    OAI.CKSSchwarzschild.timeForm.smulRight (OAI.CKSSchwarzschild.radiusForm z.2) + (OAI.CKSSchwarzschild.radiusForm z.2).smulRight OAI.CKSSchwarzschild.timeForm +
    spatialMetric -
    (OAI.CKSSchwarzschild.radiusForm z.2).smulRight (OAI.CKSSchwarzschild.radiusForm z.2)
```

with `schwarzschildH m r = 1 - 2*m/r` (`:3132`). It also defines the induced spatial metric on a manifold with boundary (`metricInner`, `:1356`)
and `HorizonRegularGraph` (`:3198`), a structure of 13 fields: smoothness, symmetry and non-degeneracy of `advancedMetric`, the graph, its
unit normal, the induced metric and second form. The only theorem about them is `schwarzschild_equality_examples`, whose proof is `sorry`:

`intake/raw/openai_knp/CKSBondiPenrose.lean:3568`
```lean
def SchwarzschildExample (m : ℝ) (_hm : 0 < m) : Prop :=
  ∃ (g : OAI.CKSMetricGluing.SmoothMetric OAI.CKSBoundarySurface.I3 (M := OAI.CKSSchwarzschild.Exterior))
    (d : OAI.CKSSourceExterior.CKSData g (OAI.CKSSchwarzschild.tensorInner m))
    (A : OAI.CKSMain.CoefficientAtlas g (OAI.CKSSchwarzschild.tensorInner m)),
    (∀ p, g.inner p = OAI.CKSSchwarzschild.metricInner m p) ∧
    OAI.CKSMain.MainHypotheses.{0,v} g (OAI.CKSSchwarzschild.tensorInner m) d A ∧
    OAI.CKSSchwarzschild.HorizonRegularGraph m ∧
    OAI.CKSMain.bondiMass d = m ∧
    OAI.CKSSourceExterior.minimumEnclosingArea g = 16*Real.pi*m^2 ∧
    OAI.CKSMain.bondiMass d = Real.sqrt (OAI.CKSSourceExterior.minimumEnclosingArea g / (16*Real.pi))
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:3591`
```lean
theorem schwarzschild_equality_examples (m : ℝ) (hm : 0 < m) :
    SchwarzschildExample.{v} m hm
```

## 2. Field equations

### 2.1 Answer

In the folders read and in the rest of the built tree searched, no Christoffel symbols, Riemann tensor, Ricci tensor, scalar curvature or
Einstein tensor is defined for a 4-dimensional or D-dimensional metric, and no theorem says that `kerr`, `myersPerry` or any other metric
is Ricci-flat or solves Einstein's equations, with or without a cosmological constant. `NOTES.md:83` says the same: "That `myersPerry` solves the
vacuum equation is not proved in Lean." What stands in its place is a numerical check, `scratch/mp8_vacuum.py`, whose committed output is:

```
d = 4, spins ['0.7']: largest |Ricci| = 4.29e-16 against single terms of size 1.41
d = 8, spins ['0.9', '0.9', '0.9']: largest |Ricci| = 2.26e-15 against single terms of size 1.89
d = 8, spins ['0.4', '0.9', '1.2']: largest |Ricci| = 2.26e-15 against single terms of size 1.96
```

That is one point per case, by finite differences in Python (not rerun here). The script transcribes the metric; it does not read the Lean.

### 2.2 The 2-surface `christoffel`

`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:31`
```lean
def christoffel (E G : ℝ → ℝ) (θ : ℝ) : ℝ := -deriv G θ / (2 * E θ)
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:35`
```lean
def gaussK (E G : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (deriv (christoffel E G) θ + deriv E θ / (2 * E θ) * christoffel E G θ
    - christoffel E G θ * (deriv G θ / (2 * G θ))) / G θ
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:40`
```lean
def totalCurvature (E G : ℝ → ℝ) : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, gaussK E G θ * √(E θ * G θ)
```

`christoffel` is one function: the single symbol `Γ^θ_φφ` of a 2D metric `E(θ) dθ² + G(θ) dφ²` whose coefficients depend on `θ` only. The two other
non-zero symbols are written inline in `gaussK`. Nothing in Lean ties these formulas to a general Levi-Civita connection; that they are its
symbols is the docstring's statement. What is proved with them:

`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:45`
```lean
theorem gaussK_mul_area {E G F P : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hP : ContDiffOn ℝ 1 P U)
    (hG : ∀ t ∈ U, G t = F t ^ 2) (hE : ∀ t ∈ U, E t = (P t ^ 2)⁻¹) {θ : ℝ} (hθ : θ ∈ U)
    (hF0 : 0 < F θ) (hP0 : 0 < P θ) :
    gaussK E G θ * √(E θ * G θ) = -deriv (fun t => deriv F t * P t) θ
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:87`
```lean
structure Profile (E G F P : ℝ → ℝ) (U : Set ℝ) : Prop where
  isOpen : IsOpen U
  sub : Icc 0 π ⊆ U
  smoothF : ContDiffOn ℝ 2 F U
  smoothP : ContDiffOn ℝ 1 P U
  posF : ∀ t ∈ Ioo 0 π, 0 < F t
  posP : ∀ t ∈ Ioo 0 π, 0 < P t
  eqG : ∀ t ∈ Ioo 0 π, G t = F t ^ 2
  eqE : ∀ t ∈ Ioo 0 π, E t = (P t ^ 2)⁻¹
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:121`
```lean
theorem totalCurvature_eq (h : Profile E G F P U) :
    totalCurvature E G = 2 * π * (deriv F 0 * P 0 - deriv F π * P π)
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:112`
```lean
theorem intervalIntegrable_gaussK (h : Profile E G F P U) :
    IntervalIntegrable (fun θ => gaussK E G θ * √(E θ * G θ)) volume 0 π
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:139`
```lean
theorem tendsto_slope_zero (h : Profile E G F P U) :
    Tendsto (fun θ => deriv (fun t => √(G t)) θ / √(E θ)) (𝓝[>] 0) (𝓝 (deriv F 0 * P 0))
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:153`
```lean
theorem tendsto_gaussK_cusp (h : Profile E G F P U) (hF0 : F 0 = 0) (hP0 : P 0 = 0) (hF1 : deriv F 0 ≠ 0) :
    Tendsto (gaussK E G) (𝓝[>] 0) (𝓝 (-(deriv P 0) ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/SurfaceCurvature.lean:188`
```lean
theorem gaussK_sphere {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Ioo 0 π) :
    gaussK (fun _ => R ^ 2) (fun t => (R * Real.sin t) ^ 2) θ = 1 / R ^ 2
```
`Vendor/Whole/Dec23/QueensKerr/OblateSurface.lean:105`
```lean
theorem gaussK_oblate (hR : 0 < R) (a : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK (oblE R a) (oblG R a) θ = (R ^ 2 + a ^ 2) * (R ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / oblE R a θ ^ 3
```
`Vendor/Whole/Dec23/QueensKerr/OblateSurface.lean:95`
```lean
theorem oblate_totalCurvature (hR : 0 < R) (a : ℝ) : totalCurvature (oblE R a) (oblG R a) = 4 * π
```
`Vendor/Whole/Dec23/QueensKerr/OblateSurface.lean:169`
```lean
theorem oblate_embeds_iff (hR : 0 < R) (a : ℝ) : EmbedsR3 (oblE R a) (oblG R a) ↔ 3 * a ^ 2 ≤ R ^ 2
```

- **Gauss curvature:** of the Kerr horizon (`gaussK_horizon`, §1.1), of the equal-spin Myers–Perry horizon surface (through `gaussK_oblate`), and the
  polar limits. No closed form of the ergosurface's Gauss curvature at a general latitude is stated.
- **Total curvature:** `4π` on the horizon, `4π√(1 − (a/M)²)` on Kerr's ergosurface, `4πκ/√(κ² + Ω²)` on the Myers–Perry one.
- **Gauss–Bonnet:** not a theorem here. `horizon_totalCurvature = 4π` is computed for this family from the boundary term
  `totalCurvature_eq`. `curvature_add_deficits` (`QueensKerr.lean:131`) adds two closed formulas to get `4π`. `NOTES.md:348` lists "the Gauss–Bonnet
  theorem itself" as open.

### 2.3 Search over the folders of this reading

`grep -rnE 'ricci|Ricci|einstein|Einstein|christoffel|Riemann.?[Tt]ensor|vacuum'` over the folders listed in "What was read" (`.lean`, `.md`, `.py`),
`intake/raw/plans_2026-11-22/hecke_touch` and `intake/raw/plans_2026-12-23/queens_kerr` included:

| File | Hits | What they are |
|---|---|---|
| `QueensKerr/SurfaceCurvature.lean` | 7 | the 2-surface `christoffel` above |
| `QueensKerr/{CellRotations,IcosianHecke,IcosianLevels,IcosianCurve}.lean` | 3, 3, 2, 2 | "vacuum" = the top (Perron) eigenvalue `q + 1` of a Hecke step |
| `HorizonHecke`, `KerrCFT`, `FabricEntropy`, `HolePlacement/HoleRotation` | 4, 6, 1, 1 | the same "vacuum" (`vacuum_eq`: `q + 1 = 2√q cosh η`) |
| `DoubleCopy.lean` | 13 | the same; `gravity_vacuum` is about the number `(q + 1)² − 2q` |
| `ChemicalPotential/RicciStep.lean` | 65 | `ricciWalk`, `ricciFlow`: a step on a finite walk with Ollivier curvature |
| `ChemicalPotential/HawkingPotential.lean` | 19 | the same step, `lawStep`, and the prose "Ricci step" |
| `ChemicalPotential/{FluxColour,ChargedGas,HartnollLevel}.lean` | 8, 1, 1 | the vacuum's fluxes (`isRef`), and the same `vacuum_eq` |
| `hecke_touch/NOTES.md`, `hecke_touch/scratch/pixel_flow.py` | 4, 2 | heat ("Ricci") flow in `log x` and on graphs |
| `queens_kerr/NOTES.md` | 5 | line 83 (vacuum equation not proved), line 344 (a search for "Ricci-flat"), and the Hecke "vacuum" |
| `queens_kerr/scratch/*.py` | 6 | the numerical Ricci tensor of `mp8_vacuum.py`; the 2-surface `christoffel` elsewhere |

No hit in the Lean of these folders is the Ricci tensor of a spacetime. The graph objects, for comparison:

`Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean:361`
```lean
def ollivier (d P : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then 0 else 1 - W1 d (P i) (P j) / d i j
```
`Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean:67`
```lean
def lawStep (h : ℝ) (κ p : E → ℝ) (e : E) : ℝ := flowStep h (κ e) (p e) / ∑ f, flowStep h (κ f) (p f)
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:180`
```lean
def boltzCurv (T c : ℝ) : ℝ := T * (1 - Real.exp (-(c / T)))
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:256`
```lean
theorem hawking_eq_ricci {D : ℝ} (hD : 2 < D) (Φ : ℝ) (ω m c p : E → ℝ) :
    hawkingLaw D Φ ω m c p = lawStep (1 / hawkT D) (fun e => boltzCurv (hawkT D) (emission D Φ ω m c e)) p
```

`boltzCurv` is defined as `T(1 − e^{−c/T})`, the number that makes the Boltzmann factor a `lawStep`; the file header says "that they are Ollivier's
curvatures of a graph is not claimed".

### 2.4 Search over the whole repository

Pattern `christoffel|Christoffel|[Rr]iemann.?[Tt]ensor|[Rr]icci.?[Tt]ensor|[Rr]icci.?flat|[Ee]instein.?([Tt]ensor|[Ee]quation|[Ff]ield|vacuum)|scalarCurvature|LeviCivita|leviCivita|Teukolsky|[Qq]uasi.?normal|[Gg]eodesic.?[Ee]quation|Klein.?Gordon|kleinGordon`,
every `*.lean` outside `.lake`: 19 files. A second pass looked for definitions named `*ricci*`, `*curvature*`, `*einstein*`, `*stress*`, `*lorentz*` (that pass
left out `Vendor/FLT`, `Ports`, `work_unit*` and the `bsd_rank` download). What is in them:

1. `Vendor/Whole/Dec23/QueensKerr/{SurfaceCurvature,ErgoMetric,HorizonMetric}.lean`: §2.2.
2. **`intake/raw/openai_knp/CKSBondiPenrose.lean`: a real spatial Ricci tensor.** For a 3-metric given by its inverse and first and second derivatives at
   a point (`Idx = Fin 3`), Christoffel symbols, Ricci tensor, scalar curvature, and the energy and momentum densities of initial data:

`intake/raw/openai_knp/CKSBondiPenrose.lean:170`
```lean
def gamma (j : OAI.CKSRound.MetricJet) (a i k : OAI.CKSRound.Idx) : ℝ :=
  (∑ l, j.inv a l * (j.d i k l + j.d k i l - j.d l i k)) / 2
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:180`
```lean
def ricci (j : OAI.CKSRound.MetricJet) (i k : OAI.CKSRound.Idx) : ℝ :=
  (∑ a, (j.dGamma a a i k - j.dGamma k a i a)) +
  ∑ a, ∑ b, (j.gamma a a b * j.gamma b i k - j.gamma a k b * j.gamma b i a)
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:184`
```lean
def scalar (j : OAI.CKSRound.MetricJet) : ℝ := ∑ i, ∑ k, j.inv i k * j.ricci i k
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:219`
```lean
def energy (g : OAI.CKSRound.MetricJet) (k : OAI.CKSRound.TensorJet) : ℝ :=
  (g.scalar + g.trace k ^ 2 - g.normSq k) / 2
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:222`
```lean
def momentum (g : OAI.CKSRound.MetricJet) (k : OAI.CKSRound.TensorJet) (i : OAI.CKSRound.Idx) : ℝ :=
  g.tensorDivergence k i - g.dTrace k i
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:249`
```lean
def DEC (j : OAI.CKSRound.MetricJet) (k : OAI.CKSRound.TensorJet) : Prop :=
  Real.sqrt (OAI.CKSLocalBending.momentumSq j k) ≤ j.energy k
```
`intake/raw/openai_knp/CKSBondiPenrose.lean:998`
```lean
def PhysicalDECAt (g : OAI.CKSMetricGluing.InnerField I (M := M)) (K : OAI.CKSMetricGluing.InnerField I (M := M)) (x : M) : Prop :=
  ∃ (V : Set M) (f : M → OAI.CKSLorentz.E) (A B : OAI.CKSLorentz.SpatialTensor),
    IsOpen V ∧ x ∈ V ∧ ContMDiffOn I 𝓘(ℝ,OAI.CKSLorentz.E) ∞ f V ∧
    (∀ y ∈ V, Function.Bijective (mfderiv I 𝓘(ℝ,OAI.CKSLorentz.E) f y)) ∧
    (∀ y ∈ V, ContDiffAt ℝ ∞ A (f y) ∧ ContDiffAt ℝ ∞ B (f y)) ∧
    (∀ y ∈ V, (∀ v w, A (f y) v w = A (f y) w v) ∧
      (∀ v : OAI.CKSLorentz.E, v ≠ 0 → 0 < A (f y) v v) ∧
      (∀ v w, B (f y) v w = B (f y) w v)) ∧
    (∀ y ∈ V, g y = OAI.CKSSpatialManifold.endInner I f A y ∧ K y = OAI.CKSSpatialManifold.endInner I f B y) ∧
    OAI.CKSLorentz.spatialDEC A B (f x)
```

   `energy` and `momentum` are the left-hand sides of the constraint equations. In the parts read they enter only through the dominant energy
   condition (`DEC`, an inequality) and integrability (`constraintsIntegrable`, `:3080`); no statement sets them to zero, and no 4-dimensional Ricci
   tensor is defined. `covariantPair` (`:3096`) is a Koszul-type formula for the covariant derivative of a vector field, for any metric on a
   normed space, `Spacetime` included. The file has two theorems, `area_controlled_end_replacement` (`:3312`) and
   `schwarzschild_equality_examples` (`:3591`), both `sorry` (`:3353`, `:3593`).
3. `intake/raw/plans_2026-11-17/ym_gap_newer/OAI/Geometry/IsometricImmersion/Metric.lean`: Christoffel symbols, Riemann tensor and Gauss
   curvature of a general 2-dimensional Riemannian metric (`MetricField := Coord → Matrix (Fin 2) (Fin 2) ℝ`):

`intake/raw/plans_2026-11-17/ym_gap_newer/OAI/Geometry/IsometricImmersion/Metric.lean:25`
```lean
def christoffel (g : MetricField) (k i j : Fin 2) (p : Coord) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, inverseMetric g p k l *
    (coordPartial i (fun q => g q j l) p + coordPartial j (fun q => g q i l) p -
      coordPartial l (fun q => g q i j) p)
```
`intake/raw/plans_2026-11-17/ym_gap_newer/OAI/Geometry/IsometricImmersion/Metric.lean:37`
```lean
def riemann (g : MetricField) (l k i j : Fin 2) (p : Coord) : ℝ :=
  coordPartial i (christoffel g l j k) p - coordPartial j (christoffel g l i k) p +
    ∑ m, (christoffel g m j k p * christoffel g l i m p -
      christoffel g m i k p * christoffel g l j m p)
```
`intake/raw/plans_2026-11-17/ym_gap_newer/OAI/Geometry/IsometricImmersion/Metric.lean:42`
```lean
def gaussianCurvature (g : MetricField) (p : Coord) : ℝ :=
  (∑ l, g p 0 l * riemann g l 1 0 1 p) / (g p).det
```

4. `intake/raw/ym_gap_wick_2026-12-14/YMGap/LadderGap.lean:596` (a copy in `ym_gap_newer`): `conformalCurvature`, the Gauss curvature of a conformal
   metric in the plane.
5. `intake/raw/ym_gap_wick_2026-12-14/YMGap/RicciFlow.lean:87`: `def ricci (G : YM.Gauge) : ℝ := G.casimir / 4`, a number attached to a compact gauge group.
6. "Bardeen–Press–Teukolsky" in the prose of `Framework/Substrate/KerrOrbitStructure.lean` and `Framework/YangMills/QEDLoopCoefficients.lean`; "integrable
   geodesic equation" in the prose of `Framework/Cascade/TowerIsometryMcKay.lean:110`; the "Einstein static universe" in the prose of `HartnollTurok.lean`,
   whose theorem is about a quadratic's discriminant. No definition of those names.
7. The rest are prose, by the matching line only (the files were not read): `WidthWard.lean:120-130` and `HeckeLiterals167.lean:24` call `q = 11` "the Ricci-flat prime"
   because a Hecke trace vanishes there; `RHProof/Main.lean:68` has the comment "MP throat Ricci-flat (COMPUTED, 3.6e-15)";
   `GapCertificate.lean:103` points at item 3; `YMGap/RicciFlow.lean:60` says of item 5 that being the Ricci tensor of the bi-invariant metric "is not in Lean".

`Ricci` definitions that are not the tensor of a spacetime: `ricciStep` (a matrix step, `Vendor/Nov01/RicciBrandt/IharaRicciOperator.lean:47`), `ricciTime` and
`ricciEigen` (`Vendor/Whole/Nov21/WidenRicci/WidenRicci.lean:69,75`), `ricciWalk` and `ricciFlow` (`RicciStep.lean:387,452`).

## 3. Dynamics on the hole

**No wave equation, Klein–Gordon or Teukolsky operator, geodesic equation or quasinormal-mode statement on a black-hole background was found**
(patterns of §2.4, and `wave.?equation|[Gg]eodesic|[Kk]illing...|[Bb]ogoliubov|ringdown|[Rr]egge` over `Vendor` without FLT, `Definitions`,
`intake/raw/thesis_lean_framework`, `ym_gap_wick`, `plans_2026-11-08`, `plans_2026-11-22`, `openai_knp`). "Geodesic" in the hits is the upper
half-plane's or a closed geodesic of a modular surface; the one "wave equation" (`Vendor/Nov01/Scattering.lean:1036`) is prose about `u_tt = −(Δ − ¼)u` on `Γ\ℍ`.

### 3.1 The photon orbits are defined by a formula

There are 35 files `Theorems/Thm_YangMills_KerrOrbits_*.lean`. Eight were read (`schwarzschild_orbit`, `schwarzschild_horizon`, `orbit_param`, `horizon_factor`,
`photonOrbit_of_angle`, `cubic_form`, `exists_param`, `extremal_meet`) with four of the matching `Solutions/`, which point at
`Vendor/Nov17/KerrOrbits.lean`; the statements of all 35 were read there. The orbit is a definition:

`Definitions/Def_U64_KerrOrbits.lean:34`
```lean
def mass (x y : ℝ) : ℝ := (x + y) / 2
```
`Definitions/Def_U64_KerrOrbits.lean:47`
```lean
def spinSq (x y : ℝ) : ℝ := x * y
```
`Definitions/Def_U64_KerrOrbits.lean:60`
```lean
def kerrHorizon (M aSq r : ℝ) : ℝ := r ^ 2 - 2 * M * r + aSq
```
`Definitions/Def_U64_KerrOrbits.lean:73`
```lean
def ladder (x y : ℝ) : ℝ := (x + y) ^ 2 / (x * y)
```
`Definitions/Def_U64_KerrOrbits.lean:98`
```lean
def PhotonOrbit (M aSq r : ℝ) : Prop := r * (r - 3 * M) ^ 2 = 4 * aSq * M
```

So the photon-orbit radius is **defined by a closed equation and then manipulated algebraically**. No metric, no conserved quantities, no effective
potential and no geodesic equation occur. The source header says it: "This is the formula with these symbols; no metric is in this file."
The docstring of `PhotonOrbit` ("A circular photon orbit in the equatorial plane of a Kerr hole") says more than the Lean, which is a polynomial
equation in `r`. The theorems that use it:

`Vendor/Nov17/KerrOrbits.lean:211`
```lean
theorem photonOrbit_of_angle_vendored {M aSq φ : ℝ} (hM : M ≠ 0) (h : Real.cos (3 * φ) ^ 2 = aSq / M ^ 2) :
    PhotonOrbit M aSq (4 * M * Real.cos φ ^ 2)
```
`Vendor/Nov17/KerrOrbits.lean:230`
```lean
theorem orbit_param_vendored {g : ℝ} (hg : 0 < g) (τ φ : ℝ) (h : Real.cos (3 * φ) ^ 2 * Real.cosh τ ^ 2 = 1) :
    PhotonOrbit (mass (g * Real.exp τ) (g * Real.exp (-τ))) (spinSq (g * Real.exp τ) (g * Real.exp (-τ)))
      (4 * mass (g * Real.exp τ) (g * Real.exp (-τ)) * Real.cos φ ^ 2)
```
`Vendor/Nov17/KerrOrbits.lean:244`
```lean
theorem schwarzschild_horizon_vendored (M : ℝ) : kerrHorizon M 0 (2 * M) = 0
```
`Vendor/Nov17/KerrOrbits.lean:248`
```lean
theorem schwarzschild_orbit_vendored (M : ℝ) : PhotonOrbit M 0 (3 * M)
```
`Vendor/Nov17/KerrOrbits.lean:260`
```lean
theorem extremal_meet_vendored (M : ℝ) : kerrHorizon M (M ^ 2) M = 0 ∧ PhotonOrbit M (M ^ 2) M
```
`Vendor/Nov17/KerrOrbits.lean:266`
```lean
theorem extremal_retrograde_vendored (M : ℝ) : PhotonOrbit M (M ^ 2) (4 * M)
```
`Vendor/Nov17/KerrOrbits.lean:102`
```lean
theorem horizon_factor_vendored (r : ℝ) : kerrHorizon (mass x y) (spinSq x y) r = (r - x) * (r - y)
```

The other statements of the module are identities in two positive numbers `x, y` (`cubic_form`, `ladder_*`, `*_param`) or inequalities on power sums of a finite spectrum
(`power_sums`, `p3_nonneg`, `triple_ge`, `defect_between`). Outside the built tree, `Framework/Substrate/KerrOrbitStructure.lean` states only facts on naturals
under orbit names, e.g. `theorem photon_sphere_radius_to_three_halves : (8 : Nat) ^ 2 = 4 ^ 3` (`:109`); its header credits the radii to general relativity.

### 3.2 The nearest things to dynamics

**The tortoise coordinate.** A derivative of a closed formula, with `κ±` the closed formulas of §4. It is not connected to `kerr` or to a wave equation:

`Vendor/Whole/Nov07/KerrComplexTime.lean:149`
```lean
theorem tortoise_hasDerivAt (h : a < M) (ha : 0 < a) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    HasDerivAt (fun r => r + (1 / (2 * kp M a)) * Real.log (r - rp M a) - (1 / (2 * km M a)) * Real.log (r - rm M a))
      ((r ^ 2 + a ^ 2) / ((r - rm M a) * (r - rp M a))) r
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:126`
```lean
theorem tortoise_split (h : a < M) (ha : 0 < a) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    (r ^ 2 + a ^ 2) / ((r - rm M a) * (r - rp M a))
      = 1 + (1 / (2 * kp M a)) / (r - rp M a) - (1 / (2 * km M a)) / (r - rm M a)
```

**"Modes".** `RH.KerrModeMap.omega` is a linear change of variable on `ℂ`; the docstrings speak of modes, oscillation and growth rate:

`Definitions/Def_U63_KerrModeMap.lean:29`
```lean
noncomputable def omega (ρ : ℂ) : ℂ := -I * (ρ - 1 / 2)
```

with `(omega ρ).re = ρ.im`, `(omega ρ).im = 1/2 − ρ.re` and `(omega ρ).im = 0 ↔ ρ.re = 1/2` (`Theorems/Thm_RH_KerrModeMap_*.lean`). No operator has these as frequencies.

**Superradiance.** A definition of an inequality and a sign (`intake`, not in the built tree):

`intake/raw/plans_2026-11-08/kerr_superradiance/Superradiance.lean:49`
```lean
def Superradiant (Ω ω : ℝ) (m : ℤ) : Prop := 0 < ω ∧ ω < m * Ω
```
`intake/raw/plans_2026-11-08/kerr_superradiance/Superradiance.lean:53`
```lean
theorem flux_neg_iff {Ω ω : ℝ} {m : ℤ} (hω : 0 < ω) :
    ω * (ω - m * Ω) < 0 ↔ Superradiant Ω ω m
```

**Resonances.** `photon_rung_resonances` and `rh_iff_resonances_inner_horizon` (`KerrComplexTime.lean:708,725`) concern poles of `RH.Paths.Scattering.phi`, the
scattering function of the modular surface, not of a hole:

`Vendor/Whole/Nov07/KerrComplexTime.lean:725`
```lean
theorem rh_iff_resonances_inner_horizon :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → RH.Paths.Scattering.IsPole RH.Paths.Scattering.phi s →
      (2 * s).re = rm (4 / 4) (Real.sqrt (4 - 1) / 2)
```

**A Laplace eigenfunction**, on the upper half-plane (`intake`, not in the built tree):

`intake/raw/plans_2026-11-22/hecke_touch/SpinReal.lean:163`
```lean
theorem half_plane_mode (s : ℂ) {y : ℝ} (hy : 0 < y) :
    -((y : ℂ) ^ 2) * deriv (deriv fun u : ℝ => (u : ℂ) ^ s) y = s * (1 - s) * (y : ℂ) ^ s
```

**`RH.Thesis.Kerr`** (`Definitions/Def_RH_Thesis_Kerr.lean`) defines `gammaFactor`, `throat`, `rsTheta`: `Γ(¼ + it/2)`, its squared modulus, and the Riemann–Siegel phase. Despite
the namespace no Kerr quantity is in it.

## 4. Thermodynamics

| Quantity | In the Lean | Status |
|---|---|---|
| Surface gravity (Kerr) | `kp`, `km` | definition, closed formula |
| Surface gravity (Myers–Perry), `Ω` | `mpKappa`, `mpOmega`; `omp`, `omm` | definition, closed formula |
| Hawking temperature | `hawkT D = kap D / (2π)`; `heat`, `tAdS` for AdS | definition, closed formula |
| Area | `area`, `innerArea`, `horizonArea` | definition, closed formula; not integrated from the metric |
| Entropy | `area / 4`; `cardy` | definition; equality of the two formulas proved |
| Central charge, `J` | `charge = 12 J`, `angMom = M a` | definition |
| Kerr/CFT temperatures | `tL`, `tR` | definition |
| First law | `first_law_high`, `first_law_low` | identity along the one-parameter rung family |
| Hawking–Page | sign change of `freeEnergy`, stationary points of `offShell` | proved about defined functions |

### 4.1 Definitions

`Vendor/Whole/Nov07/KerrComplexTime.lean:57`
```lean
noncomputable def D : ℝ := Real.sqrt (M ^ 2 - a ^ 2)
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:59`
```lean
noncomputable def rp : ℝ := M + D M a
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:61`
```lean
noncomputable def rm : ℝ := M - D M a
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:63`
```lean
noncomputable def kp : ℝ := (rp M a - rm M a) / (2 * (rp M a ^ 2 + a ^ 2))
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:65`
```lean
noncomputable def km : ℝ := (rp M a - rm M a) / (2 * (rm M a ^ 2 + a ^ 2))
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:394`
```lean
noncomputable def omp : ℝ := a / (rp M a ^ 2 + a ^ 2)
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:396`
```lean
noncomputable def omm : ℝ := a / (rm M a ^ 2 + a ^ 2)
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:165`
```lean
def mpKappa (k : ℕ) (R a : ℝ) : ℝ := ((2 * k + 1) * R ^ 2 - a ^ 2) / (2 * R * (R ^ 2 + a ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:168`
```lean
def mpOmega (R a : ℝ) : ℝ := a / (R ^ 2 + a ^ 2)
```
`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean:44`
```lean
noncomputable def tL (M a : ℝ) : ℝ := (rp M a + rm M a) / (4 * π * a)
```
`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean:47`
```lean
noncomputable def tR (M a : ℝ) : ℝ := (rp M a - rm M a) / (4 * π * a)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:84`
```lean
noncomputable def angMom (M a : ℝ) : ℝ := M * a
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:87`
```lean
noncomputable def charge (M a : ℝ) : ℝ := 12 * angMom M a
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:90`
```lean
noncomputable def entropyL (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tL M a)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:93`
```lean
noncomputable def entropyR (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tR M a)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:96`
```lean
noncomputable def cardy (M a : ℝ) : ℝ := π ^ 2 / 3 * (charge M a * tL M a + charge M a * tR M a)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:99`
```lean
noncomputable def area (M a : ℝ) : ℝ := 4 * π * (rp M a ^ 2 + a ^ 2)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:102`
```lean
noncomputable def innerArea (M a : ℝ) : ℝ := 4 * π * (rm M a ^ 2 + a ^ 2)
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:108`
```lean
def kap (D : ℝ) : ℝ := (D - 2) / (D * (D - 1))
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:111`
```lean
def omg (D : ℝ) : ℝ := 2 / (D * Real.sqrt (D - 1))
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:302`
```lean
def tAdS (r : ℝ) : ℝ := (2 * r ^ 2 + 1) / (2 * Real.pi * r)
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:51`
```lean
def hawkT (D : ℝ) : ℝ := kap D / (2 * Real.pi)
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:48`
```lean
noncomputable def heat (d ρ : ℝ) : ℝ := d * ρ + (d - 2) / ρ
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:57`
```lean
noncomputable def freeEnergy (d ρ : ℝ) : ℝ := ρ ^ (d - 2) * (1 - ρ ^ 2)
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:85`
```lean
noncomputable def offShell (d lam ρ : ℝ) : ℝ := (ρ ^ (d - 2) + ρ ^ d) / (d - 2) - lam * ρ ^ (d - 1) / (d - 1)
```

None of these is obtained from the metric, from a Killing vector, from a state count or from a partition function. In the files read no Killing vector
is defined, and `κ` is not obtained from `∇(ξ²)` or from a period of Euclidean time. (`rotation_periodic`, `KerrComplexTime.lean:171`, says that
`e^{iκτ}` has period `2π/κ`, for any `κ ≠ 0`.) `HorizonFreeEnergy/NOTES.md` says: "Proved (Lean, no physics assumed): everything in the tables, as real-variable
identities and inequalities about the defined functions."

The closest link between a temperature and the metric: a geometric quantity taken from the metric equals a ratio of these formulas.

`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean:172`
```lean
theorem mpErgo_totalCurvature (hR : 0 < R) (ha : 0 < a) (hout : a ^ 2 ≤ (2 * k + 1) * R ^ 2) :
    totalCurvature (mpErgoE k R a) (mpErgoG k R a)
      = 4 * π * (mpKappa k R a / √(mpKappa k R a ^ 2 + mpOmega R a ^ 2))
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:78`
```lean
theorem ergoCurvature_kappa {M a : ℝ} (h : a < M) (ha : 0 < a) :
    ergoCurvature M a = 8 * π * (rp M a * kp M a) ∧ ergoCurvature M a = 8 * π * (rm M a * km M a)
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:91`
```lean
theorem ergoCurvature_temps {M a : ℝ} (hM : 0 < M) (ha : 0 < a) : ergoCurvature M a = 4 * π * (tR M a / tL M a)
```

### 4.2 `S = A/4`

`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:199`
```lean
theorem cardy_eq_area {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    cardy (lam / 4) (√q / 2) = area (lam / 4) (√q / 2) / 4 ∧
      area (lam / 4) (√q / 2) / 4 = π * (rp (lam / 4) (√q / 2) ^ 2 + (√q / 2) ^ 2)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:224`
```lean
theorem entropy_product {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    area (lam / 4) (√q / 2) / 4 * (innerArea (lam / 4) (√q / 2) / 4) =
        (2 * π * angMom (lam / 4) (√q / 2)) ^ 2 * (frobA q lam * frobB q lam / q) ∧
      frobA q lam * frobB q lam = q ∧
      area (lam / 4) (√q / 2) / 4 * (innerArea (lam / 4) (√q / 2) / 4) =
        (2 * π * angMom (lam / 4) (√q / 2)) ^ 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:164`
```lean
theorem entropyL_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : entropyL (lam / 4) (√q / 2) = π * lam ^ 2 / 8
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:393`
```lean
theorem average_entropyL {q : ℝ} (hq : 1 < q) :
    ∫ θ in (0 : ℝ)..π, entropyL (2 * √q * cos θ / 4) (√q / 2) * plancherel q θ = π * (q + 1) / 8
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:224`
```lean
theorem horizonArea_eq {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) (hM : 0 < M) : horizonArea M a = area M a
```

`cardy_eq_area` is an identity between two closed formulas. Its hypotheses are `0 < q` and `4q ≤ λ²` for real `q`, `λ`; with `q = 4a²`, `λ = 4M` that is any `a > 0`, `a ≤ |M|`.
Cardy's formula and `c = 12J` are put in as definitions, so no states are counted.

**Is there a theorem that counts microstates and gets `A/4`?** None found. Names containing `microstate`, and the text `[Mm]icro-?state|[Bb]ekenstein|degenerac` in
`Vendor/Whole`, `Vendor/Nov*`, `Definitions`, `openai_knp`, `ym_gap_wick`, gave no such statement. Two items look like one and are not:

- `LatticeStates.state_entropy`: the docstring says "Their horizon areas over four ... `S = A/4`"; the Lean is three numerical identities:

`Vendor/Whole/Nov22/HeckeTouch/LatticeStates.lean:84`
```lean
theorem state_entropy :
    (7 / 2 : ℝ) ^ 2 + (Real.sqrt 7 / 2) ^ 2 = 14 ∧ (15 / 2 : ℝ) ^ 2 + (Real.sqrt 15 / 2) ^ 2 = 60 ∧
      (23 / 2 : ℝ) ^ 2 + (Real.sqrt 23 / 2) ^ 2 = 138
```

- `Framework/Alpha/BekensteinAtVacuum.lean` (outside the built tree): the docstring says "the Bekenstein-Hawking entropy's denominator 4 IS the Brandt trace"; the Lean is
  `4 = 4`, both names being abbreviations of the numeral:

`intake/raw/thesis_lean_framework/Framework/Alpha/BekensteinAtVacuum.lean:121`
```lean
abbrev sigma1_vacuum : Nat := 4
```
`intake/raw/thesis_lean_framework/Framework/Alpha/BekensteinAtVacuum.lean:127`
```lean
abbrev bekensteinDenominator : Nat := 4
```
`intake/raw/thesis_lean_framework/Framework/Alpha/BekensteinAtVacuum.lean:135`
```lean
theorem bekenstein_eq_inverse_sigma1 :
    bekensteinDenominator = sigma1_vacuum
```

There are partition functions, but not of a hole's states. The charged gas is a double geometric series, and its convergence radius is compared with the hole:

`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:425`
```lean
def gas {K : Type*} [Monoid K] (α β ρ : K) (p : ℕ × ℕ) : K := α ^ p.1 * β ^ p.2 * ρ ^ (p.1 + p.2)
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:433`
```lean
theorem gas_hasSum {K : Type*} [NormedField K] [CompleteSpace K] {α β ρ : K} (hα : ‖α * ρ‖ < 1)
    (hβ : ‖β * ρ‖ < 1) : HasSum (gas α β ρ) (1 / (1 - (α + β) * ρ + α * β * ρ ^ 2))
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:511`
```lean
theorem gas_hole {q lam ρ : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) (hρ : 0 ≤ ρ) :
    (Summable (gas (frobA q lam) (frobB q lam) ρ) ↔ ρ < 1 / frobA q lam) ∧
      (ρ < 1 / frobA q lam →
        HasSum (gas (frobA q lam) (frobB q lam) ρ) (1 / (1 - lam * ρ + q * ρ ^ 2)))
```

`HawkingPage.z` is the single-letter function of a gauge theory on `S³`; `letters_hasSum` expands it with the multiplicities `2((n+2)² − 1)` written in:

`Vendor/Whole/Nov16/HawkingPage.lean:43`
```lean
noncomputable def z (y : ℝ) : ℝ := 2 * y ^ 2 * (3 - y) / (1 - y) ^ 3
```
`Vendor/Whole/Nov16/HawkingPage.lean:432`
```lean
theorem letters_hasSum (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n : ℕ => 2 * (((n : ℝ) + 2) ^ 2 - 1) * y ^ (n + 2)) (z y)
```
`Vendor/Whole/Nov16/HawkingPage.lean:236`
```lean
theorem hagedorn_iff_photon_rung {D : ℝ} (hD : 2 < D) : z (yRung D) = 1 ↔ D = 4
```

`bpsV`, `attractor` (`FabricEntropy.lean:577,621`): the critical point of a function of two variables. The header says "That `π√|D|` is the entropy of a BPS black hole ... is
cited, not proved".

**A neighbouring object, read by statement only.** `Vendor/Whole/Nov16/ModularBootstrap/Paper.lean` (it was not on the list; found by the microstate search) has a spectrum with positive
degeneracies whose reduced partition function `Ẑ(β) = e^{2πβa}(1 − e^{−2πβ})² + Σ dₙ e^{−2πβtₙ}` satisfies `Ẑ(β) = β⁻¹ Ẑ(1/β)` (`Zhat` `:369`, `Admissible` `:374`), with Cardy
kernels `cardyK`, `cardyV`. The section docstring (`:328`) says "Nothing in this section is proved"; `Theorem1`, `Theorem2`, `Theorem3`, ... are `def ... : Prop`. No hole's area appears in it.

### 4.3 First law

`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:528`
```lean
theorem first_law_high {D : ℝ} (hD : 2 < D) :
    HasDerivAt (fun E => Real.pi * E * (E - 1)) (Real.pi * (2 * D - 1)) D ∧
      HasDerivAt (fun E => E * Real.sqrt (E - 1) / 8) ((3 * D - 2) / (16 * Real.sqrt (D - 1))) D ∧
      (1 : ℝ) / 4 = kap D / (8 * Real.pi) * (Real.pi * (2 * D - 1)) +
        omg D * ((3 * D - 2) / (16 * Real.sqrt (D - 1)))
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:553`
```lean
theorem first_law_low {D : ℝ} (h1 : 1 < D) (h2 : D < 2) :
    (1 : ℝ) / 4 = (2 - D) / D / (8 * Real.pi) * Real.pi +
      (2 * Real.sqrt (D - 1) / D) * ((3 * D - 2) / (16 * Real.sqrt (D - 1)))
```

The docstring reads "`dM = (κ/8π) dA + Ω dJ` holds along the rungs". The Lean: two derivatives of explicit functions of `E`, and a numerical identity. That `πE(E − 1)` is the
area and `E√(E−1)/8` is `Ma` is in the docstring; `area` and `angMom` do not occur. It holds along the curve `M = D/4`, `a = √(D−1)/2`, one direction in the
`(M, a)` plane. A first law for independent `δM`, `δJ` was not found in the files read.

### 4.4 Hawking–Page

`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:195`
```lean
theorem freeEnergy_neg_iff {ρ : ℝ} (hρ : 0 < ρ) : freeEnergy d ρ < 0 ↔ 1 < ρ
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:210`
```lean
theorem hecke_one (hd : 2 < d) : hecke d 1 = degree d + 1
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:182`
```lean
theorem heat_min (hd : 2 < d) : heat d (1 / √(degree d)) = 2 * √(d * (d - 2))
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:178`
```lean
theorem hecke_min (hd : 2 < d) : hecke d (1 / √(degree d)) = 2 * √(degree d)
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:98`
```lean
theorem hasDerivAt_offShell (hd : 2 < d) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (offShell d lam) (ρ ^ (d - 3) * (1 - lam * ρ + degree d * ρ ^ 2)) ρ
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:119`
```lean
theorem deriv_offShell_eq_zero_iff (hd : 2 < d) {lam ρ : ℝ} (hρ : 0 < ρ) :
    deriv (offShell d lam) ρ = 0 ↔ hecke d ρ = lam
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:132`
```lean
theorem offShell_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    offShell d (hecke d ρ) ρ = freeEnergy d ρ / ((d - 1) * (d - 2))
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:143`
```lean
theorem offShell_mass_sub_heat_entropy (hd : 2 < d) (H ρ : ℝ) :
    (d - 1) * (d - 2) * offShell d (H / (d - 2)) ρ = (d - 1) * (ρ ^ d + ρ ^ (d - 2)) - H * ρ ^ (d - 1)
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:349`
```lean
theorem hawkingPage_photon_rung :
    tAdS ((4 - 2) / 2) = 3 / (2 * Real.pi) ∧ tAdS ((3 - 2) / 2) = 3 / (2 * Real.pi) ∧
      1 / (3 + 2 * Real.pi * (3 / (2 * Real.pi))) = 1 / 6
```

`freeEnergy` and `offShell` are not derived from an action or from a partition function. `offShell_mass_sub_heat_entropy` is an algebraic identity; that its terms are `M` and `TS`
is "the reading" (file header). `hawkingPage_photon_rung` is three evaluations of `tAdS` and arithmetic; that this is where the transition sits is in the docstring.

### 4.5 Hawking radiation

There is no quantum field, Fock space, vacuum state or Bogoliubov transformation on a hole's background in the files read. What there is:

`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:37`
```lean
theorem hawking_continuation {x : ℝ} (hx : 0 < x) (γ : ℝ) :
    ‖((x : ℂ)) ^ ((γ : ℂ) * I)‖ = 1 ∧ ‖((-x : ℝ) : ℂ) ^ ((γ : ℂ) * I)‖ = Real.exp (-(Real.pi * γ))
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:59`
```lean
theorem planck_of_bogoliubov {A B y : ℝ} (hy : 0 < y) (h1 : A - B = 1) (h2 : A = Real.exp (2 * Real.pi * y) * B) :
    B = 1 / (Real.exp (2 * Real.pi * y) - 1)
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:67`
```lean
theorem fermi_of_bogoliubov {A B y : ℝ} (h1 : A + B = 1) (h2 : A = Real.exp (2 * Real.pi * y) * B) :
    B = 1 / (Real.exp (2 * Real.pi * y) + 1)
```
`Vendor/Whole/Nov22/HeckeTouch/HawkingRungs.lean:234`
```lean
theorem superradiance_survives {ω m : ℝ} (hωm : ω < m) :
    Tendsto (fun D => 1 / (Real.exp (2 * Real.pi * (ω - m * omg D) / kap D) - 1)) (𝓝[>] 2) (𝓝 (-1))
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:244`
```lean
def emission (D Φ : ℝ) (ω m c : E → ℝ) (e : E) : ℝ := ω e - m e * omg D - c e * Φ
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:247`
```lean
def hawkingLaw (D Φ : ℝ) (ω m c p : E → ℝ) : E → ℝ := boltz (hawkT D) (emission D Φ ω m c) p
```
`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean:266`
```lean
theorem hawking_unique_min {D : ℝ} (hD : 2 < D) (Φ : ℝ) (ω m c : E → ℝ) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    IsLaw p (hawkingLaw D Φ ω m c p) ∧ ∀ x, IsLaw p x →
      freeEnergy D Φ ω m c p (hawkingLaw D Φ ω m c p) ≤ freeEnergy D Φ ω m c p x ∧
        (freeEnergy D Φ ω m c p x = freeEnergy D Φ ω m c p (hawkingLaw D Φ ω m c p) ↔ x = hawkingLaw D Φ ω m c p)
```

- `hawking_continuation`: the modulus of a complex power on the two sides of the cut.
- `planck_of_bogoliubov`: algebra. The two relations that carry the physics (`A − B = 1`, `A = e^{2πy} B`) are hypotheses.
- `superradiance_survives`: a limit of an explicit function.
- `hawkingLaw`: defined as the Boltzmann weight at `hawkT` on a finite set `E`; `hawking_unique_min` is the Gibbs variational principle for it. The docstring's
  "Hawking's emission from a hole" is this definition.

## 5. The arithmetic join

The dictionary is `M = λ/4`, `a = √q/2`, so `r² − 2Mr + a²` at `r = x/2` is `(x² − λx + q)/4`. "Real identity" below means: true for all real parameters
in the stated range, so primality, integrality and modularity play no part.

### 5.1 Real identities

**Horizon equation = Hecke polynomial; horizons = the two roots.**

`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:78`
```lean
theorem kerrDelta_hole {q : ℝ} (hq : 0 ≤ q) (lam r : ℝ) :
    kerrDelta (lam / 4) (√q / 2) r = ((2 * r) ^ 2 - lam * (2 * r) + q) / 4
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:91`
```lean
theorem hole_no_horizon_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∀ r : ℝ, kerrDelta (lam / 4) (√q / 2) r ≠ 0) ↔ lam ^ 2 < 4 * q
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:104`
```lean
theorem hole_two_horizons_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (lam / 4) (√q / 2) r₁ = 0 ∧ kerrDelta (lam / 4) (√q / 2) r₂ = 0) ↔
      4 * q < lam ^ 2
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:121`
```lean
theorem hole_extremal_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∃ r₀ : ℝ, ∀ r, kerrDelta (lam / 4) (√q / 2) r = (r - r₀) ^ 2) ↔ lam ^ 2 = 4 * q
```
`Vendor/Whole/Dec18/TurokCmHartnollMp/HeckeHoles.lean:159`
```lean
theorem tempered_horizon {q θ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ((√q : ℂ) * Complex.exp (θ * Complex.I) / 2) ^ 2 -
        2 * ((2 * √q * cos θ / 4 : ℝ) : ℂ) * ((√q : ℂ) * Complex.exp (θ * Complex.I) / 2) +
        ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
      ‖(√q : ℂ) * Complex.exp (θ * Complex.I) / 2‖ = √q / 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:105`
```lean
noncomputable def frobA (q lam : ℝ) : ℝ := (lam + √(lam ^ 2 - 4 * q)) / 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:108`
```lean
noncomputable def frobB (q lam : ℝ) : ℝ := (lam - √(lam ^ 2 - 4 * q)) / 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:148`
```lean
theorem rp_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : rp (lam / 4) (√q / 2) = frobA q lam / 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:156`
```lean
theorem rm_hole {q : ℝ} (hq : 0 < q) (lam : ℝ) : rm (lam / 4) (√q / 2) = frobB q lam / 2
```
`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean:671`
```lean
theorem complex_horizon {A q : ℝ} (hq : 0 ≤ q) (hA : A ^ 2 ≤ 4 * q) :
    (attractor A q / 2) ^ 2 - 2 * ((A / 4 : ℝ) : ℂ) * (attractor A q / 2) + ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
      ((starRingEnd ℂ) (attractor A q) / 2) ^ 2 - 2 * ((A / 4 : ℝ) : ℂ) * ((starRingEnd ℂ) (attractor A q) / 2) +
        ((√q / 2 : ℝ) : ℂ) ^ 2 = 0
```
`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean:269`
```lean
theorem detectH_hole_eq_zero_iff {q : ℝ} (hq : 0 < q) {lam μ c : ℝ} (hl : lam ≠ 0) (hμ : μ ≠ 0) (hc : c ^ 2 < 1) :
    detectH (lam / 4) (√q / 2) (μ / 2) c = 0 ↔ μ ^ 2 - lam * μ + q = 0
```

`frobA`, `frobB` are the roots `(λ ± √(λ² − 4q))/2` of the quadratic for real `q`, `λ`; no Frobenius endomorphism occurs. Outside `λ² ≥ 4q` the square root is `0` in Lean.

**Temperatures = the same roots.**

`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean:110`
```lean
theorem frobenius_of_temps {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    let α := √q * (2 * π * tL (lam / 4) (√q / 2) + 2 * π * tR (lam / 4) (√q / 2))
    let β := √q * (2 * π * tL (lam / 4) (√q / 2) - 2 * π * tR (lam / 4) (√q / 2))
    α + β = lam ∧ α * β = q ∧ ∀ x : ℝ, x ^ 2 - lam * x + q = (x - α) * (x - β)
```
`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean:73`
```lean
theorem photon_temps {q : ℝ} (hq : 1 < q) :
    2 * π * tL ((q + 1) / 4) (√q / 2) = cosh (rapidity q) ∧
      2 * π * tR ((q + 1) / 4) (√q / 2) = sinh (rapidity q)
```

**AdS horizon equation = Hecke factor**, for real `d > 2`, `q = d/(d − 2)`:

`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:51`
```lean
noncomputable def degree (d : ℝ) : ℝ := d / (d - 2)
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:54`
```lean
noncomputable def hecke (d ρ : ℝ) : ℝ := heat d ρ / (d - 2)
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:84`
```lean
theorem horizon_is_hecke_factor (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) :
    1 - hecke d ρ * ρ + degree d * ρ ^ 2 = 0
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:92`
```lean
theorem horizon_iff_root (hd : 2 < d) {ρ H : ℝ} (hρ : ρ ≠ 0) :
    heat d ρ = H ↔ 1 - (H / (d - 2)) * ρ + degree d * ρ ^ 2 = 0
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:109`
```lean
theorem hecke_spectral (hd : 2 < d) (s : ℝ) :
    hecke d (degree d ^ (s - 1)) = degree d ^ s + degree d ^ (1 - s)
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:120`
```lean
theorem hecke_exchange (hd : 2 < d) {ρ : ℝ} (hρ : ρ ≠ 0) : hecke d (1 / (degree d * ρ)) = hecke d ρ
```
`Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean:157`
```lean
theorem ramanujan_le_hecke (hd : 2 < d) {ρ : ℝ} (hρ : 0 < ρ) : 2 * √(degree d) ≤ hecke d ρ
```

`hecke` is by definition `heat/(d − 2)`; the docstring's "Hecke eigenvalue" and "Ramanujan bound" name a real number and the inequality `2√q ≤ qρ + 1/ρ`.

**Five-dimensional Myers–Perry.**

`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:673`
```lean
theorem mp5_eq_hecke (x : ℝ) : mp5 μ a b x = x ^ 2 - (μ - a ^ 2 - b ^ 2) * x + (a * b) ^ 2
```
`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean:681`
```lean
theorem ramanujan_iff_extremal :
    2 * √((a * b) ^ 2) ≤ μ - a ^ 2 - b ^ 2 ↔ (|a| + |b|) ^ 2 ≤ μ
```

**Euler factor = Kerr function.** For real `p > 1`:

`Vendor/Whole/Nov16/Bootstrap.lean:1291`
```lean
theorem kerr_poisson {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    poissonK (a / RH.KerrComplexTime.rp M a) θ = RH.KerrComplexTime.D M a / (M - a * Real.cos θ)
```
`Vendor/Whole/Nov16/Bootstrap.lean:1387`
```lean
theorem euler_term_kerr {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    1 - poissonK (1 / Real.sqrt p) θ
      = (RH.KerrComplexTime.rm ((p + 1) / 4) (Real.sqrt p / 2) - Real.sqrt p / 2 * Real.cos θ)
          / ((p + 1) / 4 - Real.sqrt p / 2 * Real.cos θ)
```
`Vendor/Whole/Nov21/KerrFactor/KerrFactor.lean:53`
```lean
theorem euler_factor_normSq {p : ℝ} (hp : 0 < p) (u : ℂ) (hu : ‖u‖ = 1) :
    Complex.normSq (1 - u / (Real.sqrt p : ℂ)) = 4 / p * ((p + 1) / 4 - Real.sqrt p / 2 * u.re)
```
`Vendor/Whole/Nov21/KerrFactor/KerrFactor.lean:67`
```lean
theorem euler_factor_ge {p : ℝ} (hp : 1 < p) (u : ℂ) (hu : ‖u‖ = 1) :
    (Real.sqrt p - 1) ^ 2 / p ≤ Complex.normSq (1 - u / (Real.sqrt p : ℂ))
```

`Ex_eq_kerr` sums this over the primes `p ≤ x`; each term is the real identity:

`Vendor/Whole/Nov16/Bootstrap.lean:1414`
```lean
theorem Ex_eq_kerr (x τ : ℝ) :
    Ex x τ = archKernel τ + ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Real.log p * ((RH.KerrComplexTime.rm (((p : ℝ) + 1) / 4) (Real.sqrt p / 2)
          - Real.sqrt p / 2 * Real.cos (τ * Real.log p))
        / (((p : ℝ) + 1) / 4 - Real.sqrt p / 2 * Real.cos (τ * Real.log p)))
```

**Rungs.** For real `D > 2`:

`Vendor/Whole/Nov07/KerrComplexTime.lean:306`
```lean
theorem foldKerr_horizons {D : ℝ} (hD : 2 < D) :
    rp (D / 4) (Real.sqrt (D - 1) / 2) = RH.FoldOrbits.spinAxis D ∧ rm (D / 4) (Real.sqrt (D - 1) / 2) = 1 / 2
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:324`
```lean
theorem foldKerr_ratio {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) / kp (D / 4) (Real.sqrt (D - 1) / 2) = D - 1
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:363`
```lean
theorem foldKerr_kappa {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / D ∧ kp (D / 4) (Real.sqrt (D - 1) / 2) = (D - 2) / (D * (D - 1))
```
`Vendor/Whole/Nov21/KerrDoubling/KerrDoubling.lean:36`
```lean
theorem horizon_pw_double (h : a ≤ M) (ha : 0 ≤ a) (k : ℕ) :
    pw (rp M a) (rm M a) (2 * k) = pw (rp M a) (rm M a) k ^ 2 - 2 * a ^ (2 * k)
```
`Vendor/Whole/Nov21/KerrDoubling/KerrDoubling.lean:65`
```lean
theorem rung_horizon_ratio {p : ℝ} (hp : 1 < p) :
    rp ((p + 1) / 4) (Real.sqrt p / 2) / rm ((p + 1) / 4) (Real.sqrt p / 2) = p
```

**Others of this kind:** `ergoCurvature_hole`, `poleDeficit_photon` (`QueensKerr.lean:99,135`), `ergo_totalCurvature_hole` (§1.1, from the metric), `average_entropyL` (§4.2, the average over
the measure `plancherel q θ`, real `q > 1`), all of `DoubleCopy.lean` (`gravity q lam := lam ^ 2 - 2 * q`; its link to gravity is a citation in the header, "cited, not checked here"),
`rung_charge` (`HawkingPotential.lean:154`), `kerr_inversion`, `turok_swap_is_inversion` (`HoleJoin.lean:65,92`), `matter_inversion` (`ArithJoin.lean:158`: integer `a`, with `a² ≤ 4q` as a hypothesis).

### 5.2 Statements that use something arithmetic

| Theorem | Arithmetic input |
|---|---|
| `rh_iff_corner`, `rh_iff_corner_temperature`, `rh_iff_resonances_inner_horizon` (`KerrComplexTime.lean`), `rh_iff_horizonPoleCurvature`, `rh_iff_horizon_curvature` (`QueensKerr`), `rh_iff_confined_rungs` (`HawkingPage`), `rh_iff_window_rungs`, `rh_iff_zero_horizons_coincide` (`HorizonWindow`) | the zeros of `ζ`, through `RungDefinite` or directly; the Kerr part only renames the range `2 < D ≤ 4` |
| `rung_four_is_Z4`, `rung_eight_is_E8` (`HawkingPage.lean:885,894`) | the zeta functions of the lattices `ℤ⁴`, `E₈` |
| `horizon_embeds_prime_iff`, `embeds_prime_iff` | `p` prime, used to separate `p = 2` from `p ≥ 3` |
| `covers_two_primes`, `place_holes` (`HolePlacement`), `periods_independent`, `no_common_torus` (`HoleRotation`) | two distinct primes: `log p`, `log q` not commensurable |
| `frey_hole_inversion` (`ArithJoin.lean:194`) | the point count of the Frey curve mod `p`; Hasse's bound is part of the conclusion |
| `triple_solution_iff`, `cell_tfae` (`HoleTriple`) | coprime solutions of `a^k + b^(k+1) = c^(2k+1)`; the header names Beal's theorem as what excludes `k ≥ 3` |
| `cell_icosahedral` (`HoleTriple`) | orders of the 120 unit icosians, by computation |
| `ramanujan31`, `41`, `61`, `exists_level`, `IcoLevel.gap`, `IcoLevel.gap_of_curve` (`Icosian*`) | Hecke counts on the icosians; the statements contain no hole quantity |

`Definitions/Def_RH_LineCount_Wire.lean:69`
```lean
noncomputable def rungM (D : ℝ) (w : ℂ) : ℂ := riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1)
```
`Definitions/Def_RH_LineCount_Wire.lean:77`
```lean
def RungDefinite (D : ℝ) : Prop := ∀ t : ℝ, rungM D ((D : ℂ) / 4 + t * I) ≠ 0
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:674`
```lean
theorem rh_iff_corner :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → RH.FoldOrbits.RungDefinite D
```
`Vendor/Whole/Nov07/KerrComplexTime.lean:687`
```lean
theorem rh_iff_corner_temperature :
    RiemannHypothesis ↔ ∀ D : ℝ, 2 < D →
      km (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) ≤ km (4 / 4) (Real.sqrt (4 - 1) / 2) / (2 * Real.pi) →
        RH.FoldOrbits.RungDefinite D
```
`Vendor/Whole/Dec24/InversionPath/ArithJoin.lean:194`
```lean
theorem frey_hole_inversion {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic] :
    (freyAB A B).apOfModel p ^ 2 < 4 * (p : ℤ) ∧
      ((Real.sqrt p : ℂ) / 2) ^ 2 / matterRp ((freyAB A B).apOfModel p) p = matterRm ((freyAB A B).apOfModel p) p ∧
      ((Real.sqrt p : ℂ) / 2) ^ 2 / matterRm ((freyAB A B).apOfModel p) p = matterRp ((freyAB A B).apOfModel p) p ∧
      matterRp ((freyAB A B).apOfModel p) p + matterRm ((freyAB A B).apOfModel p) p =
        ((freyAB A B).apOfModel p : ℂ) / 2
```
`Vendor/Whole/Dec23/QueensKerr/HoleTriple.lean:42`
```lean
theorem hole_triple (k : ℕ) :
    RH.GluedGenus.rotationPlanes (2 * k + 4) = k + 1 ∧
      (∀ R a : ℝ, 0 < R → (mpKappa k R a = 0 ↔ a ^ 2 / R ^ 2 = (2 * k + 1 : ℕ))) ∧
      k + (k + 1) = 2 * k + 1 ∧ Nat.Coprime k (k + 1)
```
`Vendor/Whole/Dec23/QueensKerr/HoleTriple.lean:109`
```lean
theorem triple_solution_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)) ↔ k ≤ 2
```
`Vendor/Whole/Dec23/QueensKerr/HoleTriple.lean:137`
```lean
theorem cell_tfae {k : ℕ} (hk : 2 ≤ k) :
    List.TFAE [2 * k + 4 = 8, k.Prime ∧ (k + 1).Prime ∧ (2 * k + 1).Prime,
      groupArea (k : ℕ∞) ((k + 1 : ℕ) : ℕ∞) ((2 * k + 1 : ℕ) : ℕ∞) < 0,
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)]
```
`Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean:58`
```lean
theorem holeBand_horizons {q : ℝ} (hq : 1 < q) :
    (holeBand q hq).intervals =
      {(kerrRm (rungMass (q + 1)) (rungSpin (q + 1)), kerrRp (rungMass (q + 1)) (rungSpin (q + 1)))}
```
`Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean:305`
```lean
theorem place_holes :
    (∀ q : ℝ, ∀ hq : 1 < q, (holeBand q hq).Fundamental q ∧
      (holeBand q hq).intervals =
        {(kerrRm (rungMass (q + 1)) (rungSpin (q + 1)), kerrRp (rungMass (q + 1)) (rungSpin (q + 1)))}) ∧
    (∀ m n : ℝ, ∀ hm : 1 < m, ∀ hn : 1 < n, (stackBand m n hm hn).Fundamental (m * n) ∧
      (stackBand m n hm hn).logLength = (holeBand m hm).logLength + (holeBand n hn).logLength) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ ε : ℝ, 0 < ε →
      ∃ B : Band, B.logLength = ε ∧ ∀ x : ℝ, 0 < x → ∃ i j : ℤ, x * (p : ℝ) ^ i * (q : ℝ) ^ j ∈ B.carrier
```
`Vendor/Whole/Dec22/HolePlacement/HoleRotation.lean:204`
```lean
theorem no_common_torus {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {Lp Lq : ℂ}
    (hLp : Lp.re = Real.log p / 2) (hLq : Lq.re = Real.log q / 2) :
    ¬ DiscreteTopology (span ℤ (Set.range ![2 * π * I, Lp, Lq]))
```

In `cell_tfae` the first entry is `2 * k + 4 = 8`, the dimension; the hole's `κ`, `R`, `a` occur in `hole_triple` only. That the three numbers are the exponents of the equation "is a
reading" (`HoleTriple.lean` header). `KerrPicture` (`KerrOfRH.lean:34`) is a structure of 20 statements about zeros of `ζ`, equivalent to `RiemannHypothesis`:

`Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean:124`
```lean
theorem kerrPicture_iff_rh : KerrPicture ↔ RiemannHypothesis
```
`Vendor/Whole/Nov20/KerrOfRH/KerrOfRH.lean:160`
```lean
theorem kerrPicture : KerrPicture
```

## 6. Hypotheses, `sorry`, `axiom`

**`sorry`, `axiom`, `native_decide`, `admit`:** grep over every built-tree folder and file in the "What was read" table and over `hecke_touch`: no hit. The committed `axioms.out` files of
`queens_kerr`, `kerr_cft`, `fabric_entropy`, `horizon_hecke`, `horizon_free_energy`, `double_copy`, `hole_placement`, `chemical_potential`, and `HawkingRungs.out`, `LatticeStates.out`, `SpinReal.out`, contain no
`sorryAx`. They were not regenerated. `intake/raw/openai_knp/CKSBondiPenrose.lean`: `sorry` at `:3353` and `:3593`, both of its theorems.

**Theorems that take a named statement as a hypothesis or as one side of an equivalence:**

| Theorem | The statement |
|---|---|
| all `rh_iff_*` of §5.2 | an equivalence `RiemannHypothesis ↔ …`; neither side is assumed |
| `riemannHypothesis_of_confined_rungs` (`HawkingPage.lean:262`), `riemannHypothesis_of_cool_corners`, `riemannHypothesis_of_photon_rung_inner_horizon`, `riemannHypothesis_of_hecke_bound` (`WireKerr.lean:32,45,62`), `riemannHypothesis_of_zeros_in_gap`, `riemannHypothesis_of_zeros_in_kerr_range` (`Bootstrap.lean`) | conclude RH from a condition on rungs or zeros |
| `duality_preserving_refutes_rh` (`HawkingPage.lean:1319`) | takes the duality-invariance of `RungDefinite`, concludes `¬ RiemannHypothesis` |
| `kerrPicture_of_rh`, `zero_horizons_coincide_of_rh`, `pairs_within_of_rh`, `heat_paid_by_turn_of_rh`, `zeros_confined_of_rh` (`KerrOfRH`) | take `h : RiemannHypothesis` |
| `kerrPicture_of_everyCharacter` (`KerrOfRH.lean:129`); `zeta_spin_of_grh`, `lfun_spin_of_grh`, `rung_zeros_on_horizons`, `zeta_mode_of_grh`, `lfun_mode_of_grh` (`SpinReal`) | take `RH.AlpoClose.EveryCharacter` (GRH for Dirichlet characters) |
| `zeta_spin_of_vWin_hyps`, `lfun_spin_of_vWin_hyps` (`SpinReal`) | take `UpperTheory.Top.VWin` and a `HypsAlt` instance |
| `kerrPicture` (`KerrOfRH.lean:160`) | no hypothesis; its proof is `kerrPicture_of_rh RH.riemann_hypothesis`, the repository's root |
| `IcoLevel.gap` (`IcosianLevels.lean:406`) | takes `hR : L.family.Ramanujan` |
| `IcoLevel.ramanujan_of_curve`, `IcoLevel.gap_of_curve` (`IcosianCurve.lean:93,109`) | take `hfrob`, `hES` (Eichler–Shimura), `htransfer` |
| `matter_le_hecke` (`HorizonHecke.lean:249`) | takes `\|lam\| ≤ 2 * √(degree d)`, an inequality on one real number |
| `stepped_heat_tendsto`, `walk_heat_tendsto` (`RicciStep.lean:576,567`) | take a spectral gap `hgap` |
| `frey_angles_of_logIndependence` (`ArithJoin.lean:320`) | takes `OAILogIndependence` |
| `rh_of_spectral` (`plans_2026-11-08/kerr_superradiance/WardSpectral.lean:47`) | takes `SpectralPositivity` |

Every other theorem quoted in §§1–5 has only range conditions on its parameters (`0 < M`, `0 ≤ a ≤ M`, `0 < q`, `4q ≤ λ²`, `2 < D`, `p.Prime`) or, where §4.5 says so, the algebraic relations it starts from.

Whether `RH.riemann_hypothesis` itself builds on the standard axioms was not checked here. `ramanujan31`, `ramanujan41`, `ramanujan61` (`IcosianHecke.lean:223,230,237`) have no hypothesis.

## 7. The notes' own "not shown" lists

`intake/raw/plans_2026-12-23/queens_kerr/NOTES.md` (its line 10 counts "205 theorems"; `grep -c '^(theorem|lemma)'` over the 15 files gives 251 today):

- `:30-31` In `ErgoMetric` and `HorizonMetric` the metric is the four-dimensional one, and `D` is the rung, which sets the mass `D/4` and spin `√(D − 1)/2` of a four-dimensional hole; it is not a spacetime dimension.
- `:48` Whether a proof of (19) has been published since 2001 was not searched.
- `:54-56` `horizon_embeds_iff`: PNL's condition (43), `(d√G/dθ)² ≤ E` at every latitude, holds exactly for `a/M ≤ √3/2`. At one latitude it is `r₊⁴ − (2r₊²a² + a⁴)y − a⁴y² − a⁴y³ ≥ 0` in `y = |cos θ|` (`horizon_embeds_at`), least at the pole. `EmbedsR3` is that condition, not an embedding: that it suffices for one is PNL's (41)–(43), not proved here.
- `:57` `rh_iff_horizon_curvature`: `rh_iff_corner` with its bound `D ≤ 4` read as the sign of that limit. It says nothing new about zeros.
- `:81-82` These are two-dimensional surfaces inside the `(2k + 2)`-dimensional horizon and ergosurface. The curvature of the whole surfaces, unequal spins and odd dimensions are open.
- `:83-86` That `myersPerry` solves the vacuum equation is not proved in Lean. `scratch/mp8_vacuum.py`: its Ricci tensor is below `3·10⁻¹⁵` in 4 dimensions and in 8, with equal and with three different spins. `scratch/mp_check.py` evaluates the Lean definitions as written: the integral agrees with `4πκ/√(κ² + Ω²)` to 9 digits in 4, 6, 8 and 10 dimensions, and the cell's equatorial radius is the thesis's `2.21032007285 r₀`.
- `:106` Even `D`, equal spins and the extremal hole only.
- `:124-125` The hole gives three numbers; that they are the exponents of the equation is a reading. The next section is a route from the cell to `2, 3, 5` that does not use it.
- `:155` Steps 2 to 4 hold for the cell alone. The two cited theorems are not in Lean; stating and proving them for this group is the open step.
- `:175-177` **Not proved:** that `g` and `h` generate a discrete group with exactly these relations (Poincaré's polygon theorem), and that its algebra is `(φ − 3, 3φ)` (Takeuchi). Read as matter of a Hecke step, `h` sits at one `q`; a Hecke operator on the triangle group's Shimura curve, which would make all its eigenvalues such rotations, is not built.
- `:200-201` **The bound for every level at once** is Ramanujan for Hilbert modular forms of parallel weight 2 over `ℚ(√5)` (Blasius), the input `RH.TowerDoors` takes as cited. Here it is proved level by level; at every level it is the named input of `IcoLevel.gap` (next section).
- `:311-314` **Open between them** is Eichler–Shimura at `3` for a Shimura curve over `ℚ(√5)` whose Jacobian carries the level's forms, with the icosian classes of the level carried into it (Čerednik–Drinfeld at a second prime `𝔭 ∤ 3𝔫`, Ribet). The cell's algebra `(φ − 3, 3φ)` exchanges at `3` itself, which is bad reduction at the Hecke prime. The `ℚ` version of the same chain stops at the same place: `X₀(q)` mod `ℓ` as a scheme, `EichlerShimuraPointCountLe`, `JZeroReduction`.
- `:315-320` **Not done:** - Prime-power levels `𝔭ⁿ`. A level over `O/𝔭ⁿ` needs the splitting lifted (Hensel); the generic family applies once one is given. - Levels divisible by 2 or 3. There the operator at 3 is not this one. - That the generic family at 31, 41, 61 is `fam31`, `fam41`, `fam61`: the same orbits, counted on vectors instead of points. - That the classes are the Eichler classes and the family is the Brandt matrix (`RH.LevelJoin`, cited). - `RH.TowerDoors`' icosian Iwasawa tower built from these levels. It needs the prime powers and the degeneracy maps.
- `:336-337` `rh_iff_horizon_curvature` is `rh_iff_corner` with `D ≤ 4` rewritten as a sign of curvature. It restates that theorem and proves nothing new about zeros. What is new is that the boundary `D = 4` is also the Queen's threshold.
- `:344-348` Searched `*.lean` outside `.lake` for Kretschmann, Weyl invariant / scalar / tensor, Gauss–Bonnet, conical, deficit, Ricci-flat, total curvature, ergosurface. Not found for these holes: a metric or any curvature; the Weyl invariants and `Q₁, Q₂, Q₃`; the cone points and their Gauss–Bonnet theorem; the ergosurface's area (PNL 11); mass and spin from one point (AL 15–18); "Kerrness". `RH.QueensKerr` now has the metric, and from it the total curvatures, the cone, the horizon's curvature and its embedding bound; and the closed forms of `W₁`, `Q₁` and `Q₂`. Still open: those last three from the metric, the Gauss–Bonnet theorem itself, the ergosurface's area, `Q₃`, mass and spin from one point, "Kerrness".

File headers and other notes:

`Vendor/Whole/Dec23/QueensKerr/QueensKerr.lean`
- `:9-12` "Properties of the instantaneous ergo surface of a Kerr black hole" (gr-qc/0012052, "PNL"), and Abdelqader, Lake, "Invariant characterization of the Kerr spacetime" (arXiv:1412.8757, "AL"). Their closed forms are definitions here (`ergoCurvature`, `poleDeficit`, `horizonPoleCurvature`, `horizonArea`, `weyl`, `detectH`, `detectE`). `ErgoMetric.lean` takes the first two from the Kerr metric and `HorizonMetric.lean` the third; the others are not derived from it. The theorems evaluate them on the record's holes: the hole of a Hecke eigenvalue `λ` at `q` has `M = λ/4`,

`Vendor/Whole/Dec23/QueensKerr/MyersPerryErgo.lean`
- `:9-10` (`mpSlice_dt_iff`), and the metric induced there at a constant time is `mpErgoE dθ² + mpErgoG dφ²`. This is a two-dimensional surface in the ergosurface, which has dimension `2k + 2`; its curvature is not that of the whole ergosurface.

`Vendor/Whole/Dec23/QueensKerr/HoleTriple.lean`
- `:26-27` The hole gives the three numbers. That they are the exponents of the equation is a reading. `HorizonMap.lean` gives the cell another way to the exponents `2, 3, 5`, through its horizon equation and the icosians, with two cited theorems on the way.

`Vendor/Whole/Dec23/QueensKerr/HorizonMap.lean`
- `:27-28` Proved here are the map, its branching, the invariants and the identity. The two cited theorems, that the algebra is that of the triangle group and that the exchange leads to the icosians, are not in Lean.

`Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`
- `:28-29` For `|λ| < 2√q` the hole spins faster than extremal and `T_R` has no physical meaning (the record's `D` clamps the square root to 0); only `T_L` is stated there.
- `:33-34` are cited from Castro, Maloney, Strominger, "Hidden conformal symmetry of the Kerr black hole", Phys. Rev. D 82 (2010) 024008; they are definitions here.

`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`
- `:15-17` **Absolute values are a convention.** Every absolute entropy below depends on the module's choice `M = λ/4` (with `G = ħ = 1`) and is not physical; a different scale of `M` and `a` rescales them all. Only the ratios are meaningful: `S/(2πJ)`, `S₊/S₋`, `S_R/S_L`, and the Plancherel average of `S_L` against the photon's.
- `:63-64` That `π√|D|` is the entropy of a BPS black hole with charge discriminant `D` (Moore, "Arithmetic and attractors", hep-th/9807087) is cited, not proved; so is the reading of the BPS flow as a physical attractor flow.

`Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean`
- `:7-9` `RH.HorizonHecke` puts the Schwarzschild hole of `AdS_{d+1}` (`d > 2`, horizon radius `r₊ = ρR`) on the Hecke factor of degree `q = d/(d − 2)` (`degree`) at eigenvalue `λ = 4πRT/(d − 2)` (`hecke`): `1 − λρ + qρ² = 0`. This module adds five things, each stated in `hecke` terms; the physical reading is in the docstrings only.
- `:69-71` the readers' Sage checks (`dig2/blackholes/checks.py` §2, §4, `checks2.py`). The Myers–Perry horizon function `(r² + a²)(r² + b²) − μr²` (Myers–Perry 1986) and the Castro–Maloney–Strominger temperatures are cited; they are definitions here.

`Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean`
- `:6-7` The classical double copy reads the gravitational impulse as the electromagnetic one with the rapidity doubled (new-physics `thesis_final` Chapter 12 §12.1.3, line 339, citing Arkani-Hamed, Huang, O'Connell; cited, not checked here).

`Vendor/Whole/Dec23/ChemicalPotential/HawkingPotential.lean`
- `:31-33` Why it is here: it joins the gas of `RH.ChemicalPotential` and the Ricci step to the rungs of `RH.HawkingRungs`. The rungs carry no electric charge, so `Φ` is a free number here. The curvatures of `hawking_eq_ricci` are those that make the law a step; that they are Ollivier's curvatures of a graph is not claimed.

`Vendor/Whole/Dec23/ChemicalPotential/RicciStep.lean`
- `:36-38` Why it is here: it makes one step of the curvature flow a chemical equilibrium, on the walks whose entropy `RH.ChemicalPotential.second_law` dissipates, and puts it beside the heat flow that the doors of `RH.RicciHorth` use. The cost and the reference law change at every step; no one function is shown to decrease along the flow.

`Vendor/Whole/Nov21/KerrFactor/KerrFactor.lean`
- `:19-21` On the proof path: the Kerr reading of each Euler factor of the deep RH door (`drh_challenge/DRHDoors.lean`). Each factor is bounded away from 0; the open node `exists_ne_zero_limit` is about the limit of the product of infinitely many of them, which this does not settle.

`Vendor/Nov17/KerrOrbits.lean`
- `:73-76` the defect at a larger spatial side compares with the defect at a smaller one. No recursion for the tripling defect is proved here (the counterpart of `Spectrum.p_double_le`). The Kerr reading is exact for two eigenvalues; for a longer spectrum the statements of part 3 hold and the horizon and the orbit are not defined. -/

`intake/raw/plans_2026-12-14/fabric_entropy/NOTES.md`
- `:109-111` **Cited, not proved:** that `π√|D|` is the entropy of a BPS black hole of charge discriminant `D` (Moore); that `T_L`, `T_R`, `c = 12J` and Cardy's formula are the Kerr/CFT data (CMS, GHSS); these are definitions here. The reading of `V`'s gradient flow as a physical attractor flow is cited from the source note, not derived.
- `:112-114` **Identifications only:** the fabric's hole `M = λ/4`, `a = √q/2` (from `RH.KerrCFT`); `ρ` as the gas's Boltzmann factor and as the AdS horizon radius of `RH.HorizonHecke` (the same polynomial `1 − λρ + qρ²`, a shared root set, not a derived equivalence); "the photon's cost per flip" for `1/(q + 1)`.
- `:115-116` **Convention:** every absolute entropy (`entropyL_hole`, `photon_entropy`, ...) depends on `M = λ/4`; only the ratios (`S/(2πJ)`, `S₊/S₋`, `S_R/S_L`, the Plancherel ratio) are meaningful.
- `:120-122` **`π√|D| = 2π√q·|2πT_R|` with the record's real `T_R` is false over-extremal**: `tR` clamps the square root, so it is `0` there (`tR_overExtremal`) while `π√|D| > 0`. The identity is proved with the real `T_R` for `D ≥ 0` and with the complex `T_R` of the complex horizons for `D < 0`; there is no single real statement covering both.
- `:125` **`circle_invariant` assumes a solution defined for all times**; existence of the flow is not proved.

`intake/raw/plans_2026-12-14/horizon_free_energy/NOTES.md`
- `:141-145` That `F` is the free energy held at temperature `T` with the radius free (a Landau function), and that `(d − 1)(ρ^d + ρ^(d−2))` and `4πρ^(d−1)` are the hole's mass and entropy up to positive factors: the AdS–Schwarzschild thermodynamics, cited. The Lean proves only the algebraic identity `offShell_mass_sub_heat_entropy`. The `AdS₅` factor `3/2` (`R/N² · F` with `G₅ = πR³/2N²`) is the thesis's normalisation, matched, not derived. - That the lepton kernel `I − uB` is a Wilson fermion on the Brandt graph, that `κ = m_e/m`, and that the companion

`intake/raw/plans_2026-12-23/chemical_potential/NOTES.md`
- `:94` The electric potential `Φ` of `hawking_unique_min`: a free number; the rungs carry no electric charge.
- `:95` The curvatures of `hawking_eq_ricci`: those that make the law a step. That they are Ollivier's curvatures of a graph is not claimed.
- `:96` The gap of the stepped walk in `stepped_heat_tendsto`: a hypothesis.
- `:97` `level_pressure` takes Ramanujan's bound for the states other than the photon as a hypothesis, as `hy_level_photon` does.

## Docstrings that say more than the Lean (collected)

| Where | Docstring | Lean |
|---|---|---|
| `Def_U64_KerrOrbits.lean:96` | "A circular photon orbit in the equatorial plane of a Kerr hole" | the equation `r (r − 3M)² = 4 a² M` |
| `HawkingRungs.lean:526` | "`dM = (κ/8π) dA + Ω dJ` holds along the rungs" | two derivatives and `1/4 = …`; `A` and `J` are not named |
| `LatticeStates.lean:82` | "Their horizon areas over four … `S = A/4`" | `(7/2)² + (√7/2)² = 14` and two more |
| `HawkingRungs.lean:346` | "The Hawking–Page point is the photon rung" | three evaluations of `tAdS`, and arithmetic |
| `HawkingPotential.lean:255`, header | "Hawking's emission is a Ricci step" | a Boltzmann weight written as `lawStep` with `boltzCurv` chosen for it |
| `KerrComplexTime.lean:286` | BTZ "keeps two fixed points", lapse and `κ±` | two algebraic identities under `hM`, `hJ` |
| `HorizonHecke.lean` header | "The black hole's horizon equation is a Hecke factor" | an identity for a real function defined as `dρ + (d − 2)/ρ` |
| `Def_U63_KerrModeMap.lean` and its theorems | "mode frequency", "growth rate" | `ω(ρ) = −i(ρ − ½)` |
| `DoubleCopy.lean` header | "gravity is `T_{q²} − q`" | identities for `λ² − 2q` |
| `BekensteinAtVacuum.lean` (outside the built tree) | "the Bekenstein-Hawking entropy's denominator 4 IS the Brandt trace" | `4 = 4` |

## Not read

- **All proofs.** Only signatures, definition bodies, the proof of `KerrOfRH` and `KerrFactor`, and the lines of `Bootstrap.lean` named in the table were read. Which facts a proof uses is stated only where the
  signature, header or that text shows it.
- `Vendor/Whole/Nov16/Bootstrap.lean` outside Part 7 (lines 1–1277), and the definitions of `poissonK`, `Ex`, `archKernel`.
- `ChemicalPotential/{ChargedGas,ColourCharge,FluxColour,HartnollLevel}.lean` (grep hits only).
- `HeckeTouch/{E8Touch,FrontWave,RungsTouch,TowerTouch}.lean`, and in `intake/raw/plans_2026-11-22/hecke_touch/` every file but `SpinReal.lean` (`ErgoTemp`, `ErgoBand`, `StoppedHole`, `GRHWire`, ...); its `NOTES.md` by grep only.
  `HawkingRungs`, `LatticeStates`, `KerrComplexTime`, `HawkingPage`, `KerrOrbits` were read in their `Vendor/` copies, not compared with the intake ones.
- 27 of the 35 `Thm_YangMills_KerrOrbits_*` files and 31 of the `Solutions/` ones (their statements were read in `Vendor/Nov17/KerrOrbits.lean`).
- `CKSBondiPenrose.lean`: lines 180–252, 763–870, 995–1015, 1272–1440, 3090–3596 read; the rest by a list of its declarations. Its `paper.pdf`, `tex/`, `formalization.yaml` not opened.
- `intake/raw/openai_near_kerr/` (a paper on near-Kerr vacuum evolution; no `.lean` file in it): the first part of `NOTES.md` only.
- `Dec24/InversionPath` other than `HoleJoin` and `ArithJoin`; `Dec21/FrontierDeSitter` other than `VacuumUniverse` and `HartnollTurokVacuum`; `Dec18/TurokCmHartnollMp` other than `RungHoles`, `HeckeHoles`, `HartnollTurok`;
  `SheetSwap.lean` (`turning`) and `FriedmannBilliard` (`pt`).
- `YMGap/{HorizonFlip,CubeA1gTouch}.lean`; `YMGap/{SurfaceGravity,HoloCoupling}.lean` read by statement in part and not used above.
- The intake `NOTES.md` of the other folders, except the sections quoted in §7. The papers cited in docstrings. The `scratch/` scripts other than `mp8_vacuum.py`.
- The remaining files (871 matched a name search for Kerr, Schwarzschild, black hole, Hawking, Bekenstein, de Sitter, FLRW, Friedmann, BTZ, Reissner outside FLT, Ports and the BSD download, most of them in the `thesis_rh` copies): searched
  for metric-like definition names, not read.
