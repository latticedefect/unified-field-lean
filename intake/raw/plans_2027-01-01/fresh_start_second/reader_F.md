# Reader F: fresh_start 56–60 against the tree of 2027-01-01

Read whole: 56 (668 lines, four parts), 57, 58 (with its October header), 59, 60; LOOKED_AT.md. Lean statements below were opened in the source; nothing was built.
Paths are relative to /Users/tomblackburn/Developer/unified-field-lean; `VW` = `Vendor/Whole`. Arithmetic marked (py) was checked exactly in python3.

## 1. Claims

### 56, the Fano plane as the cell's projection

| note:line | claim | status | Lean, path:line, or search | why |
|---|---|---|---|---|
| 56:3, 7, 57–61, 69–81, 99, 327 | The standard Fano drawing is a shadow along [111], the centre being the projection axis | NEW, PROVABLE in corrected form (N2) | Parts: `RH.ThesisCh8.Sept.fano_is_pg22` VW/Dec31/ThesisCh8/Fano.lean:58 (point i is the binary i+1; e₇ = 111); `hurwitz_lines_meet_at_time` VW/Dec30/ThesisCh8/Octonion.lean:87; `axis_shadow` VW/Dec31/ThesisCh8/Cell.lean:98. The ch. 8 list has the claim as [out] (item 98) | The thing that casts it is the cube {0,1}³ of octonion labels, not the hole. Seen from 0 onto x+y+z=1: 001, 010, 100 are the triangle; 011, 101, 110 its edge midpoints; 111 the centre. Exact (py) |
| 56:17, 97, 270 | The seventh line cannot be drawn straight | NEW, PROVABLE (N2) | Searched: Fano matroid, representable, Sylvester–Gallai, collinear, characteristic two: none | det(011, 101, 110) = ±2 and the other six are 0 (py). The line closes only where 2 = 0 |
| 56:445 | That curvature is frame dragging | NO CONTENT | – | It is the number 2 |
| 56:23, 207, 443 | 168 non-associative triples = 168 automorphisms, "the same 168" | NEW, PROVABLE (N3); the counts are IN LEAN | `RH.ThesisCh8.assoc_counts` Octonion.lean:103; `RH.ThesisCh8.Sept.aut168` VW/Dec31/ThesisCh8/FanoAut.lean:53; `card_GL32` Fano.lean:47 | Fano.lean's docstring says "a count, not a map". There is a map: σ ↦ (σ0, σ1, σ3) is a bijection (py): ordered bases of 𝔽₂³ |
| 56:204, 209–211 | 168 = 167 + 1 | COINCIDENCE | – | December verdict right |
| 56:77, 113, 119–129 | Three medians = three colours; SU(3) = Stab_{G₂}(e₇), dimension 14 − 6 = 8 | IN LEAN | `RH.ThesisCh8.Sept.stab_eq_su3` VW/Dec31/ThesisCh8/Su3Stab.lean:283; `finrank_der` DerOct.lean:267 (14); `finrank_stab` :295 (8); `colour_frame` Octonion.lean:76 | New since December, at Lie-algebra level: derivations of 𝕆 killing e₇ are exactly su(3) on ({1,e₇}^⊥, e₇·). The three medians are the three complex axes (e₁,e₆), (e₂,e₅), (e₃,e₄) |
| 56:77, 121–125 | SU(3) acts on the three lines by the ℤ/3 rotation, which is its centre | REFUTED | `colour_frame` | The centre of SU(3) is scalar and fixes each axis; the 120° rotation is a permutation, not central |
| 56:65–79, 113 | The cell's three spin axes carry SU(3) colour; equality of the spins is what makes it round | NEW, PROVABLE (N1) | Tree has only the torus of plane rotations: `RH.GravityLaw.MyersPerryVacuum.isKilling_orbit` VW/Dec24/GravityLaw/MyersPerryVacuum/HorizonFunction.lean:34; `hole_is_round` VW/Dec31/SpinningTop/Joins.lean. Searched IsKilling (all 20 files), U(3), commutant, commutes with | The centrepiece. Checked numerically: a random U(3) matrix keeps r and carries K (1e-16) |
| 56:31, 302 | r₊/a = 1/√(d−3); 1/√5 at d = 8 | IN LEAN | `RH.QueensKerr.hole_triple` VW/Dec23/QueensKerr/HoleTriple.lean:42; `cell_extremal`, `cell_mass` MyersPerryErgo.lean:294, 291; `cell_isVacuum` VW/Dec24/GravityLaw/MyersPerryVacuum.lean:43 | December: "correct arithmetic, not built". Now: κ = 0 iff a²/R² = 2k+1 in every even dimension; the cell with spins √5 r₀ solves the vacuum equations |
| 56:31 | No other dimension is golden | IN LEAN, CORRECTED | `RH.QueensKerr.cell_tfae` HoleTriple.lean:137; `cell_icosahedral` :149 | √45 = 3√5 at d = 48, so the field is not unique. What singles out d = 8 (among d ≥ 8): 2, 3, 5 all prime ⇔ spherical triangle ⇔ coprime solution (Beal) |
| 56:33, 149–155 | 3, 7, 11 rotation planes at d = 8, 16, 24 | IN LEAN | `RH.GluedGenus.rotationPlanes` Definitions/Def_U64_MyersPerry.lean:27; `partner_planes` VW/Dec23/QueensKerr/RungDimension.lean:86; `spin_ladder` Cell.lean:152 | |
| 56:153, 159, 223, 280 | b = 7 is the 16D spin count; α⁻¹ = 144 − 7 subtracts it | COINCIDENCE | `RH.AlphaDigits.backbone` VW/Dec14/AlphaDigits/AlphaDigits.lean:148 (137 itself) | No map |
| 56:37, 137, 295 | The cell's horizon is a squashed S⁷ over ℂP³ | REFUTED | `mpMetric` VW/Dec24/GravityLaw/MyersPerryVacuum/Metric.lean:52 at n = 3: coordinates t, r, 3 latitudes, 3 phases | The section has 6 dimensions: an S⁶ ⊂ ℂ³ ⊕ ℝ. S⁶ = G₂/SU(3) is the sphere of imaginary units. S⁷ → ℂP³ is a 9D hole's |
| 56:39, 137 | dim_k = (k+1)(k+2)²(k+3)/12 = 1, 15, 84, 300 | IN LEAN, CORRECTED | `RH.Thesis.Framework.Brandt.Ch5.cp3Mult` VW/Dec31/ThesisCh5/FrameworkPorts.lean:158, `dim0…dim3` :164 | Printed formula gives 1, 6, 20, 50 (py). Right one: (k+1)²(k+2)²(2k+3)/12. The Lean has the formula's values, not the Laplacian |
| 56:39, 139, 79 | 15 = H(167) = first ℂP³ mode; the inscribed circle is that mode | COINCIDENCE | – | And the cell has no ℂP³ |
| 56:41, 298 | {110}, {101}, {011} contain [111] | REFUTED | `RH.ThesisCh8.Sept.two_thirds` Cell.lean:91 | The normal is not perpendicular to [111]: cos² = 2/3 |
| 56:41, 57 | Normals at 60°, sum ∝ [111], cos² = 2/3 | IN LEAN | `trace_ray` Cell.lean:80; `two_thirds` :91 | |
| 56:53 | E₈'s 240 roots fall in shells 24, 24, 144, 24, 24 under [I \| φI] | IN LEAN | `RH.ThesisCh12.Moments.radius_classes` VW/Jan01/ThesisCh12/Moments.lean:181; `radius_norm` :190; `central_equal` :202 | New today: \|S∥x\|² = (8 + φk)/4, k = −4, 0, 4, 8, 12 |
| 56:53, 284 | That 144 is the fourth moment, 12², NB₆, F₁₂ | COINCIDENCE | each is a theorem: `RH.ThesisCh8.fourth_moment` VW/Dec30/ThesisCh8/Roots.lean:77; `RH.AlphaDigits.NB6_eq` :86 | No map joins them |
| 56:143 | "non-backtracking six-walk count" = 144 | REFUTED | `RH.ThesisCh10.Ihara.two_counts` VW/Dec31/ThesisCh10/Ihara.lean:166 | Ihara's N₆ = 83; 144 is Tr T₆₄. December item 5 |
| 56:233–237 | Every root has the same fourth moment 144 | IN LEAN | `fourth_moment`; every direction: `design_moments` VW/Dec31/ThesisCh8/E8Moments.lean:52 | "Equivalence principle" is a reading |
| 56:247–251 | Gravity = two sets of medians; φ⁻²¹⁴ at six decimals | REFUTED | φ⁻²¹⁴/α_G(e) = 1.079 (py). Real double copy: `RH.DoubleCopy.doubled_rapidity` VW/Dec14/DoubleCopy/DoubleCopy.lean:33 | 8% off |
| 56:355, 466–475, 511 | Extremal Kerr: horizon M, static limit M(1+\|sin θ\|), ISCO M and 9M | IN LEAN | `RH.QueensKerr.ergoR` VW/Dec23/QueensKerr/ErgoMetric.lean:43; `isco_extremal` Cell.lean:131; `i27` VW/Dec31/ThesisCh4/PhiIdentities.lean:154 | New since December. `isco_extremal` substitutes in BPT's formula; only a = 0 is from geodesics (`isco` KerrGeodesic/Isco.lean:348). See N4 |
| 56:395 | Frame dragging sends both hands one way inside 2M | IN LEAN | `RH.MirrorRing.bwd_sign` VW/Dec30/ShannonGravity/MirrorRing.lean:94; `drag_rp`, `drag_rm` VW/Dec24/GravityLaw/KerrTorus.lean:174, 178 | |
| 56:491–503, 640 | The horizon projects to a circle of radius M√(2/3) | IN LEAN, CORRECTED | `axis_shadow` Cell.lean:98 | √(2/3) is the length of a projected cubic axis. A sphere of radius M casts a disc of radius M |
| 56:505–652 | Two half-ellipsoids with equatorial radii M and 9M | REFUTED | – | The note's own check fails (12.65 ≠ 1, l. 582). In the drawing vertex : midpoint is 2 : 1 (py), not 9 : 1 |
| 56:401–411, 626 | Elliptic orbits are elliptic curves; the supersingular curves are the orbits | IN LEAN, CORRECTED (another torus) | `RH.GravityLaw.KerrTorus.kerr_interior_torus` KerrTorus.lean:93; `RH.MirrorRing.light_is_the_shape` MirrorRing.lean:212 | An ellipse has genus 0. Kerr's torus is that of its two symmetries between the horizons: a point z of the half-plane, and the two rates of light there are −z and −z̄ |
| 56:413–423, 431 | Supersingular (matter) modes live in the ergoregion; the photon is not among them | IN LEAN, CORRECTED | `RH.ErgoTemp.ergo_outside_iff_ramanujan` Theorems/Thm_RH_ErgoTemp_ergo_outside_iff_ramanujan.lean:22 (proof Vendor/Nov22/ErgoTemp.lean:42); `ergo_photon_vendored` :51; `RH.OpenEnd.Resonances.cusp_ramanujan` VW/Dec30/OpenEnd/Resonances167.lean:304 | For the hole of p read at cos θ = λ/(2√p): ergosurface at or outside the horizon ⇔ λ² ≤ 4p; at λ = p+1 the ergosurfaces meet. Algebra of λ² ≤ 4p. It was there in December and missed. Not joined at 167: N6 |
| 56:419 | Supersingular because rotations do not commute there | NO CONTENT | – | |
| 56:425–433, 629–634 | 15 = 1 + 2 + 12 | IN LEAN (the split) | `RH.ThesisCh4.charpoly_eq` VW/Dec31/ThesisCh4/CharPoly.lean:96; `photon_every_level` VW/Dec31/ThesisCh8/Photon.lean | Orbits, six per hemisphere: NO CONTENT |
| 56:437–443 | Rotations do not associate: that is the octonions | REFUTED | – | Composition of rotations is associative |
| 56:163–191 | Loop order climbs the tower; C₂, C₃, C₄, C₅ visit 197, 349, 263, 167 | COINCIDENCE | `loop_hierarchy_distances` VW/Dec31/ThesisCh9/QED.lean:80 (class numbers 15, 17, 23, 29 only) | |
| 56:175, 343 | C₅ = −3C₄ | NO CONTENT (a guess) | `RH.ThesisCh9.fractions_within` VW/Dec30/ThesisCh9/Checks.lean:198 | 17 small fractions fit the window |
| 56:316 | Open: realise PSL(2,7) as the symmetries of the 2D shadow | REFUTED as stated | `aut168`; `Oh_facts` Cell.lean | PSL(2,7) has no faithful real 2-dimensional representation; the drawing keeps S₃ |

### 57, the 72 diagrams

| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 57:13 | Γ_eff = −z + log det(z − B) + 122 log z has a unique saddle | IN LEAN | `RH.ThesisCh10.Action.saddle_exists_unique` VW/Dec31/ThesisCh10/Action.lean:150 | New. At 137.0315–137.0322, not 137.035999; the digits need δ: `RH.AlphaDigits.alpha_fixed_point` AlphaDigits.lean:624 |
| 57:13, 17–20; 59:15 | The Lagrangian is the Taylor series log Z = Σ NB_k u^k/k with NB₃ = 18, NB₄ = 38, NB₆ = 144 | REFUTED | `two_counts` Ihara.lean:166 | Ihara's are 10, 13, 83; the two sequences agree only at k = 1 for k ≤ 9 |
| 57:25–30 | Each particle has its level | NO CONTENT | – | |
| 57:42 | C₃ closed form = 1.1812414565… | IN LEAN (integers) | `c3_integers` QED.lean:61; `c3_denominator_rule` :69 | Value checked (py) |
| 57:50, 52, 54 | 17101 = 7²·349, 139 = 144 − 5 | COINCIDENCE | same | |
| 57:62 | The banana's quartic is a K3 | overtaken by 58:156 | – | The massive case is not a smooth K3. E₈² ⊕ U³ is H² of every K3 |
| 57:64 | Six-denominator graph gives the cubic fourfold E₈² ⊕ U² ⊕ A₂ | overtaken by 58:157 | – | The three-loop 𝓕 is quartic |
| 57:74 | The massive sunset lives on X₁(6) | NEW, PROVABLE (N5) | Searched sunrise, sunset, banana, X₁(6), Γ₁(6), Apéry, Tate normal form, t²−6t−3: nothing of it | |
| 57:124, 126 | Hodge numbers 1, 20(21), 1 and 1, 266, 1108, 266, 1 | IN LEAN for cubics | `hodge_cubic_fourfold` FrameworkPorts.lean:176 | 1, 266, 1107 primitive from (1+t+t²)⁸ (py) |
| 57 §5–9 | The seven-step plan | overtaken | – | 58 §0 carried it out another way |

### 58 and 59, C₃

| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 58:17–32, 188–199, 221–226 | All 72 amplitudes reduced to 17 masters, poles cancel, C₃ exact; graph g22 derived independently | outside Lean; overtakes 57–60 | The tree's page agrees (scripts/thesis9view.py:132) | Standard QED |
| 58:156–161 | The nine classes and the CLEAN labels are historical; I₁₅ = tadpole × sunrise carries X₁(6) at t = p²/m² | NEW, PROVABLE (N5) | – | |
| 58:166–168 | At t = 1 the sunrise cubic is (a+b)(a+c)(b+c), period π²/4 | NEW, PROVABLE (N5) | – | Identity exact (py); ∫∫ da db/((a+b)(1+a)(1+b)) = 2Σ(2k+1)⁻² = π²/4 |
| 58:207–215 | 215 = Tr(4B₁₉₇² + 3B₁₉₇) | COINCIDENCE | `cross_level` VW/Dec31/ThesisCh8/Hecke.lean:88 uses Tr B₁₉₇² = 53 | 4·53 + 3·1; the 4 and 3 are chosen |
| 58:217 | 43 is not a Monster prime | IN LEAN | `RH.Thesis.Framework.YangMills.forty_three` QED.lean:74 | |
| 58:79–87 | The finite Wilson kernel as non-backtracking walks | near in the tree | `bass_change` Ihara.lean:41; `RH.IharaKM.gKM_det_eq_ihara_vendored` Vendor/Nov11/IharaKM.lean:370 | Scalar hops; the spinor form (reverse hops multiply to 7/144) is not there |
| 58:264, 59:60 | h³⁴ = 84 = dim₂ ℂP³ | COINCIDENCE | `hodge_matches_cp3` FrameworkPorts.lean:175 is decide | |
| 58:266, 59:64 | Sunset's fibre t = 9 is the retrograde ISCO | exact polynomial, no mechanism | N5 with N4 | (t²−6t−3)² − 64t = (t−1)³(t−9) is both the product of the two ISCO quartics at a = M and the discriminant factor. Both are quartics with roots ±1±1±1. No map from the orbit to the loop |
| 58:272, 59:70 | 266 = 2·7·19, 1108 = 4(144+133) | COINCIDENCE | – | |
| 58:307–346, 348–366; 59 §4 | 83/72, 139/18, 298/9, 17101/810, 28259/5184 in framework integers | COINCIDENCE | `c3_integers` | Arithmetic only |
| 59:94, 114, 124 | 349 = τ, 288 = Schwinger coupling, 72 = α_s⁻² inside C₃ | COINCIDENCE | – | |
| 58:325; 59:138 | Li₄(1/2): 1/2 is the horizon rate | COINCIDENCE | `geodesic_extremal_meet` VW/Dec24/GravityLaw/KerrGeodesic/Photon.lean:301 proves the rate 1/(2M) | |
| 59:9, 60:95 | QED denominators are always {2, 3, 5} | REFUTED | dag/plans/2026-12-30_derivation_chain_reading.md:148 | C₄'s rational term has 7 in its denominator |

### 60, insights

| note:line | claim | status | Lean | why |
|---|---|---|---|---|
| 60:11–25 | 139 + 149 = 288 | COINCIDENCE | `c3_integers` | |
| 60:27–41 | α_s⁻² in 83/72 | COINCIDENCE | – | |
| 60:43–69 | Rates 1/2, 1/7, 1/9, 1/26, 1/28 are five independent hits | IN LEAN in part; COINCIDENCE as hits | `geodesic_extremal_meet` Photon.lean:301, `geodesic_extremal_retrograde` :307 (light at 4M, Ω = −1/(7M) exactly); `i27_freq` PhiIdentities.lean:159 (arithmetic) | One formula, n³ ± 1 at n = √(r/M) = 1, 2, 3. 1/28 is at 9M, not the prograde ISCO |
| 60:85 | (√q−1)² is the Yang–Mills gap | REFUTED as an identification | `window_eq_gap_floor` VW/Dec14/HorizonHecke/HorizonHecke.lean:223 | December item 9 |
| 60:99 | Three generations from Coxeter exponents | COINCIDENCE | – | |
| 60:101 | Colour is SU(3) because 14 − 6 = 8 | IN LEAN | `stab_eq_su3` | |
| 60:107 | Hierarchy "exactly" φ⁻²¹⁴ | REFUTED | see 56:247 | |
| 60:137 | Every polylog argument is a Kerr rate | REFUTED | thesis9view.py:157 | Through C₄ they sit at turns of order 2, 3, 4, 6 |
| 60:160 | 263 in C₄'s numerators | REFUTED | derivation_chain_reading.md:148 | In none |
| 60:183 | Graph RH at 167; lift to ζ | IN LEAN, both, separately | `ramanujan_circle_167` Ihara.lean:99; `RH.AlpogePortErh.riemann_hypothesis` VW/Dec24/AlpogePortErh/PortErh.lean:77 | Overtaken |

## 2. New and provable

N1. **Colour acts on the cell by isometries.** For every `X : RotData D` and every skew `A` with `A * X.J = X.J * A` and `A` zero on the time index: `IsKilling (ksMetric X.eps (X.H μ) X.k) (fun q => A *ᵥ q) X.V`. Then at `J = a · Jm` on {1, e₇}^⊥ (Jm = left multiplication by e₇): all of `su3Q = stab` acts, with the common turn `Jm` that makes u(3); for spins of three different sizes only the torus is left. Proof: with P = (r − J)⁻¹ commuting with A, v·(Aq) = K·AK = 0, so ξ·∂r = 0, ξ·∂K = AK, ξ·∂s = 0. Lemmas: `RotData.pd_r`, `pd_K`, `H_eq`, `P_pos`, field `P_inv` (Core.lean:163, 174, 225, 99), `cell_isVacuum`, `stab_eq_su3`, `Jm_is_left_mul`, `colour_frame`. The octonions do not enter the hole: they cut u(3) to su(3). That this is QCD's colour stays a reading.

N2. **The drawing.** With lab i = binary digits of i+1 in ℤ³: for l in `fanoLines`, det(lab) = 0 unless l = [2,4,5], where it is ±2; on x+y+z = 1 the points 011, 101, 110 are the midpoints of the triangle 001, 010, 100 and 111 its centroid, at squared distances 1/6 and 2/3 from it; and for a field K, seven vectors of K³ with exactly the Fano dependences exist iff char K = 2. From `fano_is_pg22`, `fanoLines`, `axis_shadow`, `cyc`.

N3. **The two 168s are one.** σ ↦ (σ 0, σ 1, σ 3) is a bijection from `autL` onto the ordered triples of distinct units with `Assoc = false`. Kernel check. Corrects Fano.lean's docstring.

N4. **Kerr's Kepler law and marginal stability, every spin.** (a) r ≠ 0, Δ(r) ≠ 0: `IsGeodesic (kerrBL M a) (orbit t₀ r φ₀ 1 Ω) ↔ r³Ω² = M(1 − aΩ)²`. From `orbit_BL_iff` Photon.lean:72 and `ring_eq` :130, two lines; gives all five rates of 60:49. (The tree has Newton's `kepler_third` and Schwarzschild–de Sitter's `kepler_exact`, no spin.) (b) For r > 0, 2M ≤ 3r, a² ≤ 3r²: the equatorial radial quartic of `radial_equation` Carter.lean:100 has a triple root at r for some E, L iff (r² − 6Mr − 3a²)² = 64Ma²r; at a = M this is (r − M)³(r − 9M) = 0. Elimination checked (py).

N5. **The sunrise curve is the family of Γ₁(6).** F_t = (a+b+c)(ab+bc+ca) − t·abc. F₁ = (a+b)(b+c)(c+a); F₉ has a node at (1,1,1). E_t : y² = x³ + (t²−6t−3)x² + 16t x has Δ = 2¹²t²(t−1)³(t−9), (4, 4(t−1)) of order 3 and (4t, 4t(t−1)) of order 6. F_t → E_t by x = −4(ab+bc+ca)/c², y = 4(a−b)(ab+bc+ca)(a+c)(b+c)/(abc³). All checked (py): orders at six t, map mod 10007, equal point counts at all 74 smooth (p,t), p ≤ 23. So on the electron's shell, t = 1, the curve has broken into three lines: why this master in C₃ has no elliptic function. It is also the level-6 curve of C₄'s elliptic part on the tree's ch. 9 page (s from 1 to 9), which has no Lean. Mathlib `WeierstrassCurve` only.

N6. **The matter modes of 167 sit in the ergoregion of the hole of 2.** For every i with spec167 i ≠ 3, the left side of `ergo_outside_iff_ramanujan` at p = 2, and at 3 the ergosurfaces meet. Two lines from `cusp_ramanujan` and `ergo_photon`; every level from `RH.FltInputs.ramanujan_every_level` VW/Dec23/FltInputs/EveryLevel.lean:21.

## 3. One line per file

- 56: the hole does not cast the drawing (horizon S⁶, no ℂP³, wrong planes). Two true things under it: the cube of labels casts it, and SU(3) = Stab(e₇) acts on the equal-spin cell.
- 57: plan; overtaken by the notes' own October work. Its "Lagrangian as a Taylor series of walk counts" is refuted by `two_counts`.
- 58: body superseded by its header of 2026-10-03, which has real QED and one clean piece of mathematics (sunrise, X₁(6), three lines at t = 1).
- 59: numerology in C₃'s rationals; only the sunrise curve survives.
- 60: the Kerr rates are right physics and one formula; the tests it proposes (polylogs, 263, denominators) have since failed.
