# Sym¹⁰ on U: geometry of U and Weil II's hypothesis — found-table (2026-12-29)

Target: `Vendor/Whole/Dec29/Sym10Weil/` (namespace `RH.Sym10Weil`). (1) the compactification `U ⊂ ℙ²_{𝔽_p}`, `dim U ≤ 2`,
the instances `pointSum_eq_alternating` / `LAdicSheaf.weightBound` ask for at `X = UObj`, `f = UToSpec`, `B = siteU`;
(2) `HasDeligneConclusions` for the weight-0 twist `ρ = Sym¹⁰ σ ⊗ det σ⁻⁵` of the monodromy of the universal curve.
Route: `dag/plans/2026-12-29_sym10_route.md` (step 3, 4).

Searched: `rg --no-ignore -n` over `Vendor Theorems Definitions Ports/AxiomWeil/StacksFrontier .lake/packages/mathlib/Mathlib`
(and `rg --no-ignore --hidden -l` over the whole tree for the Deligne names) for `CompactificationOf`, `IsCompactificationOf`,
`ofFactorizationGeneral`, `ofIsProper`, `compactU`, `affineChart`, `projectiveSpaceOver`, `isProper_projectiveSpaceOver`,
`Proj.awayι`, `Proj.toSpecZero`, `SpecIso`, `topologicalKrullDim`, `ringKrullDim`, `IsSeparated (UToSpec`, `QuasiCompact (UToSpec`,
`IsRightAdjoint`, `HasWeakSheafify`, `containing`, `HasDeligneConclusions`, `exists_companions`, `exists_numberField`,
`norm_eq_one`, `padicEquiv`, `primesEquiv`, `natGenerator`, `botEquiv`, `adicCompletion`, `HeightOneSpectrum`, `withValEquiv`,
`uniformEquiv`, `hasse_bound`, `spin_circle`, `norm_satake`, `twistSymPow`, `charpoly_twist`, `SymPower`, `sym10`, `Sym10`,
`symTrace`, `powSum`, `Fin 11`, `(α * β) ^ 5`.

## Found

| path:line | name | statement | use |
|---|---|---|---|
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/DeligneConjectureConclusions.lean:201` | `Stacks.EtaleCohomology.HasDeligneConclusions` | (1) `∃ E : IntermediateField ℚ K`, f.d., charpoly coeffs of `ρ(Fr x)` in `E`; (2) roots of `charpoly.map ι` have `‖z‖ = 1`; (3) `∃ E` number field, `Q : P → E[X]` with `Q x ↦ charpoly`, and for every `v : HeightOneSpectrum (𝓞 E)`, `(p : 𝓞 E) ∉ v` a continuous `ρv : G →* GL (Fin r) (v.adicCompletion E)` with charpolys `Q x` | **the target** |
| same file `:232` | `HasDeligneConclusions.contragredient` | passes to `ρ^∨` | model for the structure proof |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/WeilIIWeightBound.lean:66` | `LAdicSheaf.weightBound` | Weil II: eigenvalues on `Hⁱ_c` of weight `≤ i`, given `hD : ∀ ι, HasDeligneConclusions (geometricFrobeniusFamily f x) p ι ρ`; instance block lines 39–48 | consumer of (2); its instance block is discharged in (1c) |
| `Vendor/Whole/Dec29/TauWeilII/TauWeilII.lean:161` | `RH.TauWeilII.h1cRoots_weight` | Weil II in degree 1 from `hD` | consumer |
| `Vendor/Whole/Dec29/TauWeilII/TauTrace.lean:92` | `RH.TauWeilII.pointSum_eq_alternating` | trace formula, `X : B.Scheme`, `[IsNoetherian X.1] [ConnectedSpace X.1] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]`, `j : CompactificationOf (Over.mk f)` | consumer of (1) |
| `Vendor/Whole/Dec29/WeilFamily/Monodromy.lean:183` | `RH.WeilFamily.UBase` | `Spec (Coord k)`, `Coord k = Localization.Away (disc k)` (`UniversalCurve.lean:38,41`, `disc = 4A³ + 27B²`) | the scheme |
| `Monodromy.lean:191,194` | `isNoetherianRing_coord`, `isNoetherian_UBase` | `IsNoetherian (UBase k)` | instance for `X = UObj` |
| `Monodromy.lean:218,230,235,246` | `disc_ne_zero`, `isDomain_coord`, `connectedSpace_UBase`, `connectedSpace_UObj` | `U` irreducible, connected | instance for `X = UObj` |
| `Monodromy.lean:241,244` | `siteU`, `UObj` | `BigEtaleSite.containing (UBase k)`, `⟨UBase k, _⟩` (so `(UObj k).1 = UBase k` by `rfl`) | `B`, `X` |
| `Monodromy.lean:439,441` | `UToSpec`, `LocallyOfFiniteType (UToSpec k)` | `Spec.map (algebraMap k (Coord k))` | `f` |
| `Monodromy.lean:450,455` | `curveAtPoint`, `MonodromyFrobeniusTrace` | `E_y = univCurve.map (evalAt y)`; `Tr σ(F_y) = a_{E_y}` | traces for (2) |
| `Vendor/Whole/Dec29/WeilFamily/DegreeZero.lean:883` | `RH.WeilFamily.exists_monodromy_rep_frobenius` | `p ≥ 5`, `ℓ ≠ p`: continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)`, `MonodromyFrobeniusTrace`, `det σ(F_y) = #κ(y)` | `σ` and, at every `ℓ' ≠ p`, the companions |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/Flatness/Flattening/Compactifications.lean:90,95` | `IsCompactificationOf`, `CompactificationOf` | open immersion over `S` into a proper `S`-scheme | target of (1a) |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/LowerShriekAffineLine/QuasiFiniteLowerShriek.lean:72` | `CompactificationOf.ofFactorizationGeneral` | `g = j ≫ π`, `j` open immersion, `π` proper ⟹ `CompactificationOf (Over.mk g)` | builds `compactU` |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/ProjectiveSpace/StandardAffineChart.lean:149,154,181` | `projectiveSpaceOver.affineChart`, its `IsOpenImmersion`, `affineChart_over` | `𝔸(σ; S) ⟶ ℙⁿ_S` onto `D₊(Tᵢ)`, open immersion, over `S` | `𝔸² ⊂ ℙ²` |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/Morphisms/Proper/Projective.lean:121` | `AlgebraicGeometry.isProper_projectiveSpaceOver` | `IsProper (projectiveSpaceOver n S ↘ S)` | properness of `ℙ²` |
| Mathlib `AlgebraicGeometry/AffineSpace.lean:228` | `AffineSpace.SpecIso` | `𝔸(n; Spec R) ≅ Spec R[n]` | `Spec k[A, B] ≅ 𝔸²` |
| `Vendor/Whole/Dec29/WeilFamily/UniversalScheme.lean:104` | `isProper_toU` | `Proj.toSpecZero` proper (Proj route) | the other route; not needed |
| `Vendor/Whole/Dec29/WeilFamily/UniversalCount.lean:125` | `awayι_toU` | `Proj.awayι` chart of the curve | the other route; not needed |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Trace/GeometricLAdicUpperVanishing.lean:203` | `LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt` | `hdim : topologicalKrullDim X.1 ≤ d`, `2d < i` ⟹ `Hⁱ_c = 0` | consumer of (1b), with `d = 2` |
| Mathlib `RingTheory/KrullDimension/Polynomial` | `MvPolynomial.ringKrullDim_of_isNoetherianRing` | `dim R[Fin n] = dim R + n` | (1b) |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/EtaleModulesCtf.lean:106,117` | `SmallEtale.hasWeakSheafify_over_moduleCat_ring`, `SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring` | the first two instance families, any `B`, any ring | (1c); used locally in `Monodromy.lean:67` |
| `Ports/AxiomWeil/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Constructible/FiniteLocallyConstantLimitDescent.lean:173` | `hasWeakSheafify_smallEtale_of_scheme` | site-level weak sheafification from the localized one | third instance family |
| Mathlib `NumberTheory/Padics/HeightOneSpectrum.lean:112,123,145` | `Rat.HeightOneSpectrum.primesEquiv`, `valuation_equiv_padicValuation`, `adicCompletion.padicEquiv` | for any `R` with `[Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] [IsFractionRing R ℚ]`: `v.adicCompletion ℚ ≃A[ℚ] ℚ_[primesEquiv v]` | (3): applied with `R = 𝓞 ⊥`, `⊥ ⊂ K` |
| same `:96` | `natGenerator_dvd_iff` | `natGenerator v ∣ n ↔ n ∈ v.map intEquiv` | `p ∉ v ⟹ primesEquiv v ≠ p` |
| `Vendor/Whole/Dec15/CdData/LocalForms.lean:73` | `RH.CdData.mem_asIdeal_iff` | `q ∈ v ↔ primesEquiv v = q` for `𝓞 ℚ` | same argument, generalised to `𝓞 ⊥` |
| Mathlib `FieldTheory/IntermediateField/Adjoin/Defs.lean:207` | `IntermediateField.botEquiv` | `⊥ ≃ₐ[F] F` | `E = ⊥ ≅ ℚ` |
| Mathlib `RingTheory/Localization/Basic.lean:331` | `IsLocalization.isLocalization_of_algEquiv` | transport of `IsLocalization` | `IsFractionRing (𝓞 ⊥) ℚ` |
| Mathlib `RingTheory/DedekindDomain/AdicValuation.lean:334,623,769` | `valuation_of_mk'`, `adicCompletion.equiv`, `adicCompletion.uniformEquiv` | valuation on fractions; `adicCompletion` = completion of `WithVal` | `v_⊥ ∘ (botEquiv)⁻¹ = v_ℚ`, transport of completions |
| Mathlib `Topology/Algebra/Valued/WithVal.lean:175` / `Topology/Algebra/UniformRing.lean:155` | `WithVal.congr`, `UniformSpace.Completion.mapRingHom` | ring iso of `WithVal`s; completion of a continuous ring hom | `ℚ_[ℓ'] → v.adicCompletion ⊥` |
| `Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:113` | `RH.FreyStitch.hasse_bound` | `W.traceOfFrobenius ^ 2 ≤ 4 #k` for `W` elliptic over a finite field | (2) at every closed point |
| `Vendor/Whole/Dec29/WeilFamily/TowerOrbits.lean:183`, `FrobeniusTrace.lean:206` | `univCurve_isElliptic` ⟹ `(curveAtPoint y).IsElliptic`; `finite_residueField_U` | `E_y` elliptic, `κ(y)` finite | hypotheses of `hasse_bound` |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/TowerCancellation.lean:28,34` | `RH.TowerCancellation.powSum`, `powSum_eq` | `s₀ = 2, s₁ = t, s_{n+2} = t s_{n+1} − P s_n`; `= αⁿ + βⁿ` | the coefficients of the twisted `Sym¹⁰` charpoly: `(X − 1) ∏_{j=1}^{5} (X² − s_{2j} q^{−j} X + 1)` |
| `Vendor/Whole/Dec29/WeilFamily/Sym10PointSide.lean:46,60,99` | `symTraceR`, `trace_pow_fin_two`, `sym10Char` | `Sym¹⁰` character via `h₁₀(tr, det)` | the trace-side interface; the charpoly side is new here |
| `Vendor/Whole/Dec22/HartnollAdelic/SymPowerDoor.lean:120` | `norm_satake_of_sq_le` | `α + β = μ ∈ ℝ`, `αβ = 1`, `μ² ≤ 4` ⟹ `‖α‖ = ‖β‖ = 1` | same fact; here `α = (a + i√(4q − a²))/2`, `β = ᾱ` directly |
| `dag/plans/2026-12-29_sym10_sympower_found.md` | `RH.SymPower.twistSymPowGL 10 5`, `charpoly_twist` (agent running, folder absent at search time) | charpoly of the twist `= ∏ (X − αⁱβ^{10−i}/(αβ)⁵)` | the hypothesis shape of (2) |

## Patterns that found nothing

- No `CompactificationOf` of a non-proper scheme in `Vendor/`, `Theorems/`, `Definitions/`; no use of `affineChart`,
  `projectiveSpaceOver` or `ofFactorizationGeneral` there.
- No dimension statement for `UBase` (`topologicalKrullDim`, `ringKrullDim` of `Coord`) anywhere.
- No `IsSeparated` / `QuasiCompact` statement for `UToSpec` (they follow from Mathlib's affine-morphism instances).
- `HasDeligneConclusions` appears only as a hypothesis (`TauWeilII`, `TauTrace`, the port); no instance of it is proved
  anywhere in the tree, for any representation.
- No transport of `HeightOneSpectrum` / `adicCompletion` from an `IntermediateField` (`⊥`) to `ℚ`; `padicEquiv` is used in
  the tree only at `R = 𝓞 ℚ`, `K = ℚ`.
- No charpoly of `Sym^k` or of its twist (`twistSymPow`, `charpoly_twist`) yet: `Vendor/Whole/Dec29/SymPower/` did not exist.

## Plan

- `Sym10Weil/TwistPoly.lean` (Mathlib + `TowerCancellation`): `sym10TwistPoly a q ∈ ℚ[X]`; for `α + β = a`, `αβ = q ≠ 0` in any
  field, its image is `∏_{i ≤ 10} (X − αⁱβ^{10−i}/(αβ)⁵)`; with `a² ≤ 4q` every complex root has norm 1; the bridge from the
  `charpoly_twist` shape to `charpoly = sym10TwistPoly`.
- `Sym10Weil/Places.lean` (Mathlib): for `E = ⊥ ⊂ K`, `𝓞 E` as an `R` with fraction field `ℚ`; every finite place `v ∤ p`
  gives a prime `ℓ' ≠ p` and a continuous ring map `ℚ_[ℓ'] → v.adicCompletion E` (`padicEquiv` + `WithVal.congr`).
- `Sym10Weil/Deligne.lean`: `HasDeligneConclusions` for any `ρ` with `sym10TwistPoly` Frobenius charpolys, Hasse, and
  continuous `ℓ'`-adic companions at every `ℓ' ≠ p`.
- `Sym10Weil/Geometry.lean`: `compactU` (`𝔸² ⊂ ℙ²` by `affineChart`), `dim U ≤ 2`, the instances.
- `Sym10Weil/OnU.lean`: Hasse at every closed point of `U`; `hasDeligneConclusions_sym10` for `geometricFrobeniusFamily
  (UToSpec (ZMod p)) x`, with the companions built from `exists_monodromy_rep_frobenius` at every `ℓ' ≠ p`.

## Built (2026-12-29; every listed declaration prints `[propext, Classical.choice, Quot.sound]`, default heartbeats)

| file | declarations |
|---|---|
| `Vendor/Whole/Dec29/Sym10Weil/TwistPoly.lean` | `sym10TwistPoly`, `sym10Root`, `pair_mul`, `map_sym10TwistPoly`, `norm_sym10Root`, `exists_roots_norm_eq`, `norm_eq_one_of_isRoot`, `exists_charpoly_eq_mul`, `add_mul_of_charpoly_eq_mul`, `charpoly_eq_sym10TwistPoly` |
| `…/Places.lean` | `continuous_withValCongr`, `numberField_bot`, `botAlgEquiv`, `isFractionRing_bot`, `isIntegralClosure_bot`, `valuation_bot`, `placePrime`, `placePrime_ne`, `withValBot`, `toAdic`, `continuous_toAdic` |
| `…/Deligne.lean` | `continuous_map_GL`, `charpoly_map_GL`, `hasDeligneConclusions_of_sym10TwistPoly` |
| `…/Weight0.lean` | `charpoly_sym10Weight0_eq` (joins `RH.SymPower.charpoly_sym10Weight0`) |
| `…/OnU.lean` | `traceAt`, `cardAt`, `cardAt_ne_zero`, `hasse_U`, `hasDeligneConclusions_U`, `charpoly_sym10_frobenius`, `hasDeligneConclusions_sym10`, `exists_sym10_hasDeligneConclusions` |
| `…/Geometry.lean` | `UToAffine`, `affineToProj`, `UToProj`, `UToProj_over`, `compactU`, `topologicalKrullDim_UBase_le`, `quasiCompact_UToSpec`, `isSeparated_UToSpec`, `isRightAdjoint_levels`, `hasWeakSheafify_over_levels`, `hasWeakSheafify_levels`, `pointSum_eq_alternating_U`, `isZero_h_c_U_of_four_lt`, `isZero_h_c_U_of_neg` |
| `…/Axioms/{Algebra,OnU,Geometry}.lean` | `#print axioms` of the above |
