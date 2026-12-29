# TowerShape, piece 3a: Deuring's upper bound over 𝔽_q for ordinary traces (found-table and build plan)

Route: `dag/plans/2026-12-29_towershape_route.md`, step 3 (upper half). Target, for `p ≥ 5` prime, `k ≥ 1`, `q = pᵏ`,
`K = GaloisField p k`:

`DeuringUpperQ p k`: for every `t` with `t² < 4q` and `p ∤ t`,
`#{(A, B) ∈ K², 4A³ + 27B² ≠ 0, a(A, B) = t} ≤ (q − 1)/2 · H(4q − t²)`.

The consumer is `RH.TowerShape.curve_side`'s hypothesis `hexact` (`Vendor/Whole/Dec29/TowerShape/CurveSide.lean:94`, another
session's file, uncommitted at 18:27): `∀ t, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n → ((models p n t).card : ℚ) =
((p : ℚ) ^ n − 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) − t ^ 2).toNat`, with `models p n t` (`CurveSide.lean:32`) the
`Finset.univ.filter` over `GaloisField p n` with `Fintype.ofFinite`, `Classical.decEq`. `DeuringUpperQ` below is stated in
exactly that shape (≤ for =), over a Finset that is the same term.

Searched (rg --no-ignore, Lean, all of `Vendor/` incl. `Vendor/FLT`, `Vendor/FLT/P2M/Sol`, `Vendor/Nov*`, `Vendor/Dec*`,
`Theorems/`, `Definitions/`, `Solutions/`, `Ports/`, `intake/`): `DeuringQ`, `DeuringUpperQ`, `deuringCountQ`,
`modelsWithTrace[QK]`, `GaloisField` with `deuring`, `frobCharEqOnPoints`, `frobeniusAlgEquivOfAlgebraic`,
`frobeniusAlgHom`, `IsAlgClosed.lift`, `hurwitz(H|12) (4 * q…)`, every `deuring`-named file outside FLT (80 files; the
Dec14/Dec23/Dec24 ones are the supersingular/Hasse/Ogg side, piece 3b). No 𝔽_q version of the ordinary count exists. The
𝔽_p proof (`Vendor/Whole/Dec29/DeuringCount/`) is the whole of it once its `ZMod p` places are replaced.

## 1. Found-table

| path:line | name | statement | use |
|---|---|---|---|
| `Vendor/Whole/Dec29/DeuringCount/DeuringClosed.lean:48` | `RH.DeuringCount.deuringInjection`, `deuringUpper` (l.51) | `DeuringInjection p`, `DeuringUpper p` at `p ≥ 5` | the 𝔽_p theorem being generalized; template for the closing file |
| `…/DeuringCount/LiftAll.lean:56` | `mem_rationalHomSet_baseChange` | rational over `F` ⇒ rational over `k` for base-changed curves, any `F → k` | reuse (frobShiftF rational) |
| `…/LiftAll.lean:70,73,76` | `kbar`, `K0`, `Omega` | `AlgebraicClosure (ZMod p)`, `Frac W(kbar)`, its algebraic closure | reuse unchanged (`kbar` stays 𝔽̄_p) |
| `…/LiftAll.lean:85,99` | `Place`, `place` | the one place `(V, φ : kbar ≃ κ(V))` of `Ω` over `W(kbar)` | reuse unchanged |
| `…/LiftAll.lean:365` | `two_ne_zero_kbar` | `(2 : kbar p) ≠ 0` | reuse |
| `…/LiftAll.lean:153,273,286` | `exists_good_n`, `nOf`, `side_conditions` | good `n` and FLT's side conditions at `m = n² + tn + p` | copy-edit to `q` (see §2, §4 R1–R2) |
| `…/LiftAll.lean:375` | `exists_lift` | FLT lift of `(E_k, π + n)` at the one place | copy-edit (curve over `F`, `q`-Frobenius); the FLT call is identical |
| `…/DeuringCount/FixedLift.lean:122` | `P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.main_at` | FLT's Deuring lifting with the place given; `k` any alg. closed field of char `p`, `W` any elliptic curve over `k`; hyps `hβ₀` rational, `hchar`, `hirr`, `hprim`, `(m : k) ≠ 0`, `Odd m`, `¬ IsSquare m` | reuse unchanged (no `ZMod p` anywhere) |
| `…/FixedTwoTorsion.lean:33,62` | `wittToΩ`, `exists_fixedPlace` | ring map `W(k) → Ω`; a fixed place | reuse (through `place`) |
| `…/DeuringCount/Integral.lean:56,174` | `exists_integral_variableChange`, `reduceHom_equivOfVariableChangeEq` | isomorphisms of good-reduction models are integral and reduce | reuse (through `compare_core`) |
| `…/DeuringCount/Compare.lean:35,39` | `kappa`, `LiftAt` | residue field; a lift of `(W, β₀)` at the one place, any `W` over `kbar` | reuse unchanged |
| `…/Compare.lean:59,64,69` | `betaRes`, `LiftAt.T`, `LiftAt.compat_residue` | `β₀` on `κ(V)`; `β₀^φ(T(red Q)) = T(red(β'Q))` | reuse |
| `…/Compare.lean:82,90,108` | `two_ne_zero_kappa`, `three_ne_zero_kappa`, `compare_core` | an `Ω`-iso of lifts intertwining `β'` gives a `κ`-iso intertwining `β₀^φ` | reuse unchanged |
| `…/DeuringCount/Descent.lean:34` | `pullback_mem_rationalHomSet` | rational over `κ` read back through `φ` is rational over `k` | reuse |
| `…/Descent.lean:88,90,96,147` | `frobK`, `frobK_smul`, `descent`, `cls_eq_of_liftIso` | `p`-Frobenius; descent to 𝔽_p; classes equal | copy-edit with `σ = frobeniusAlgEquivOfAlgebraic F kbar` |
| `…/DeuringCount/OmegaComplex.lean:67` | `nonempty_omega_ringEquiv_complex` | `Nonempty (Omega p ≃+* ℂ)` | reuse |
| `…/DeuringCount/Multiplier.lean:33,41,111` | `natCast_kappa_ne_zero`, `LiftAt.charPoly_torsion`, `LiftAt.exists_multiplier` | `β'` is `z ↦ az`, `a² − sa + m = 0`, any `LiftAt` | reuse |
| `…/DeuringCount/MultiplierProps.lean:34,44` | `LiftAt.HasMultiplier`, `MultiplierMemMaximal` | multiplier on a uniformization; (O2) for `Model p` | reuse the first; copy-edit the second |
| `…/DeuringCount/Forms.lean:227,329,338,357` | `exists_reducedForm`, `jLattice_eq_of_form_eq`, `jLattice_of_formAut_four`, `jLattice_of_formAut_six` | oriented reduced form of disc `s² − 4m`; equal forms ⇒ equal `j`; `j = 1728, 0` | reuse |
| `…/DeuringCount/Homothety.lean:53,92,98,112` | `LiftAt.hasMultiplier_spec`, `LiftAt.isElliptic`, `LiftAt.j_eq_jLattice`, `exists_liftIso` | equal lattice `j` ⇒ lifts isomorphic compatibly with `β'` | reuse |
| `…/DeuringCount/AutBound.lean:32,110` | `LiftAt.curve_j_eq`, `formAut_le_card_aut` | integer `j` of the lift is `j(E/𝔽_p)`; `formAut ≤ #Aut_{𝔽_p}` | copy-edit (`ZMod p → F`; the `A ≢ 0 mod p` step from `p ∤ t`, §4 R3) |
| `…/DeuringCount/LatticeProof.lean:49,57` | `dvd_of_intCast_mem_nonunits`, `add_mem_nonunits` | integer in `𝔪_V` ⇒ `p ∣` it; `𝔪_V` closed under `+` | reuse |
| `…/LatticeProof.lean:74,126` | `oneMultiplier_of_orientation`, `deuringLattice_of_oneMultiplier` | (O2)+(O3) ⇒ one multiplier ⇒ lattice classification | copy-edit (drop (O3): `p ∤ t` closes the branch) |
| `…/LatticeProof.lean:63` | `eq_zero_of_dvd` | `t² < 4p ∧ p ∣ t ⇒ t = 0` | not used (false at `q = pᵏ`, `k ≥ 2`; replaced by `hpt`) |
| `…/DeuringCount/Orientation.lean:47,58,77,121,126` | `xc`, `VeluK`, `LiftAt.HasMultiplier.quad`, `LiftAt.shift`, `LiftAt.veluK` | Vélu identity at the one place for `β' + k`, any degree `N = m + ks + k²` | reuse |
| `…/Orientation.lean:283,287,334,346,358` | `conj_add`, `conj_zsmul_id`, `exists_nonsingular_of_x`, `exists_pow_ne_self`, `xc_mem_of_reduceHom_eq_some` | general lemmas | reuse |
| `…/Orientation.lean:255–326,380,402` | `frobPt`, `isElliptic_of_liftAt`, `frobShift_charPoly'`, `LiftAt.T_reduce_shift`, `betaRes_frobPt_injective`, `betaRes_frobPt_some`, `LiftAt.reduce_shift_some`, `multiplierMemMaximal` | (O2) for the `p`-Frobenius | copy-edit `p ↦ q = Fintype.card F` in the exponent and in `N` |
| `…/Orientation.lean:762` | `swapLift` | (O3), `t = 0` only | not needed (`t = 0` has `p ∣ t`) |
| `…/DeuringCount/OrientationPlace.lean:244` | `mem_of_isIntegral_witt` | integral over `W(kbar)` ⇒ in `V` | reuse |
| `…/DeuringCount/LiftLattice.lean:51,56` | `IsReducedForm`, `formAut` | reduced form of disc `−D`; `#Aut(f) ∈ {2,4,6}` | reuse |
| `…/DeuringCount/Upper.lean:51,93,97,109` | `reducedForms`, `formAut_pos`, `sum_inv_formAut`, `mem_reducedForms` | `Σ_{f reduced} 1/formAut f = H(D)/2` | reuse |
| `…/Upper.lean:139,171` | `sum_inv_aut_le_of_injOn`, `deuringUpper_of_deuringInjection` | injection ⇒ `Σ 1/#Aut ≤ H/2` ⇒ upper bound | copy-edit (`Cls F`, `D = 4q − t²`) |
| `…/DeuringCount/Classes.lean:32–235` | `Model`, `scaleModel`, `trace_smul`, `variableChange_shortW`, `exists_smul_eq_iff_variableChange`, `Aut`, `natCard_stabilizer_eq_aut`, `Cls`, `card_units`, `card_modelsWithTrace_eq_classes` | models ↔ classes over 𝔽_p, orbit–stabilizer | copy-edit `ZMod p → F` |
| `…/DeuringCount/Halves.lean:51,65,69` | `DeuringUpper`, `two_ne_zero_zmod`, `three_ne_zero_zmod` | the 𝔽_p bound; `2, 3 ≠ 0` | statement template; F versions |
| `Vendor/Whole/Nov07/WeilPositivity/HasseElliptic.lean:290,294` | `WeilPos.frobeniusPoint`, `frobeniusPoint_mem_rationalHomSet` | `Point.map (frobeniusAlgHom F k)`, rational; any finite `F`, alg. closed `F`-algebra `k` | reuse (`frobShiftF = frobeniusPoint + n` definitionally) |
| `…/HasseElliptic.lean:399` | `WeilPos.frobenius_charPoly` | `π² − t_deg π + #F = 0`, degree trace, any finite `F` | not needed (FLT below gives the point-count trace directly) |
| `Vendor/Whole/Dec28/FrobeniusCount/Joins.lean:29` | `RH.FrobeniusCount.frobenius_charPoly_ap` | `π² − a_p π + p = 0`, **`W` over `ZMod p` only** | not usable over `F`; replaced by FLT's `frobCharEqOnPoints` |
| `Vendor/Whole/Dec28/FrobeniusCount/FixedPoints.lean:357` | `frobeniusTrace_eq_traceOfFrobenius` | degree trace = point-count trace, **`ZMod p` only** | not needed |
| `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.lean:53` | `P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.frobCharEqOnPoints` | `{F} [Field F] [Fintype F] {k : Type} [IsAlgClosed k] [Algebra F k] (W) [W.IsElliptic] (σ : k ≃ₐ[F] k) (hσ : ∀ x, σ x = x ^ #F)`: `∀ P, σ•σ•P − a•σ•P + #F•P = 0`, `a = #F + 1 − #W(F)` | **the char poly of the `q`-Frobenius** (precedent: `RH.CurveZeta.count_eq`, `Vendor/Whole/Dec25/CurveZeta/PointCounts.lean:158`) |
| `Vendor/FLT/Definitions/Def_EllipticCurve_FrobeniusEndo.lean:50` | `FrobeniusEndo.FrobCharEqOnPoints` | the predicate above | unfold |
| `Definitions/Def_FLTPrelim_GaloisRep.lean:69` | `WeierstrassCurve.Affine.Point.algEquiv_smul_def` | `σ • P = Point.map σ.toAlgHom P` | `frobKF_smul` (as `frobK_smul`, `Descent.lean:90`) |
| `Vendor/FLT/Definitions/Def_FLTPrelim_Modularity.lean:72` | `WeierstrassCurve.traceOfFrobenius` | `Nat.card F + 1 − W.card` | `a = traceF` via `Nat.card_eq_fintype_card` |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul.lean` | `WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul` | any finite `F`, `σ` the `#F`-Frobenius: rational over `k` commuting with `σ` ⇒ rational over `F` | reuse in `descentF` |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet.lean` | `WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet` | rational iso both ways ⇒ change of variables over `F`, any `F` | reuse in `descentF` |
| `Vendor/FLT/P2M/Sol/S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.lean:524` | `…DeuringLocal.zsmul_id_mem_rationalHomSet` | `[n]` rational | reuse |
| `Vendor/FLT/Theorems/Thm_WeierstrassCurve_add_mem_rationalHomSet.lean` | `WeierstrassCurve.add_mem_rationalHomSet` | sums of rational maps are rational | reuse |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/TowerCancellation.lean:156,161` | `RH.TowerCancellation.shortW`, `towerSum` | `y² = x³ + Ax + B`; `τ`'s tower over `GaloisField p n` (`Fintype.ofFinite`, `Classical.decEq`) | statement conventions |
| `Vendor/Whole/Dec29/WeilES/EisensteinWeights.lean:326` | `RH.WeilES.towerSumK` | `Sym^k` tower sum, same instances | conventions |
| `Vendor/Whole/Dec29/WeilES/DeuringSelberg.lean:38,87,90` | `mem_hasseRange`, `hurwitzH`, `modelsWithTrace` | `t ∈ hasseRange m ↔ t² < 4m` (any `m`); `H = hurwitz12/12`; 𝔽_p models | `hurwitzH`; template |
| `Vendor/Whole/Dec29/WeilFamily/JLine.lean:84` | `RH.WeilFamily.traceOfFrobenius_scale` | trace constant on `(u⁴A, u⁶B)`, any finite `F`, `ringChar F ≠ 2` | reuse in `trace_smulF` |
| `…/WeilFamily/JLine.lean:327,330,333` | `galoisField_ringChar_ne_two`, `galoisField_two_ne_zero`, `galoisField_three_ne_zero` | for `GaloisField p n`, `p ≥ 5` | pattern for `two_ne_zero_F` (via `ringChar.eq F p`, `CharP.cast_eq_zero_iff F p`) |
| `Vendor/Whole/Dec29/WeilFamily/UniversalCurve.lean:240` | `RH.WeilFamily.card_points` | `#{4A³+27B² ≠ 0} = q² − q`, any finite `F` | not this piece (lower bound by counting) |
| `Vendor/Whole/Dec18/TurokCmHartnollMp/RankinPower.lean:287` | `RH.RankinPower.isElliptic_shortW` | `2 ≠ 0`, `4A³+27B² ≠ 0` ⇒ elliptic, any field | reuse |
| `Vendor/Whole/Dec14/FreyStitch/SpinCircle.lean:113` | `RH.FreyStitch.hasse_bound` | `a² ≤ 4·#k`, any finite field | not needed for the bound (used by `towerSumK_eq`) |
| `Vendor/Whole/Dec28/FrobeniusCount/FixedPoints.lean:284` | (in `natCard_fixed_frobeniusPoint_sq`) `IsAlgClosed.lift : E →ₐ[ZMod p] k` | embedding of a finite field into an alg. closure of 𝔽_p | precedent for `Algebra (GaloisField p k) (kbar p)` |
| `Vendor/Whole/Dec25/CurveZeta/PointCounts.lean:89` | `RH.CurveZeta.frobN` | `frobeniusAlgEquivOfAlgebraic (GaloisField p n) K` | precedent for `frobKF` |
| `Vendor/Whole/Dec29/TowerShape/CurveSide.lean:32,94,172` | `RH.TowerShape.models`, `curve_side`, `tower_of` | consumer of the exact count | target shape of `DeuringUpperQ`; do not import (other session) |
| `Vendor/Whole/Dec29/TowerShape/ClassIdentity.lean:46,452` | `RH.TowerShape.ord`, `classIdentity` | ordinary class sums at level `pᵏ` | consumer (assembly) |
| `Vendor/Whole/Dec29/EichlerSelbergLevel/PZCosetLevel.lean:265` | `cosetW_eq` | Popa–Zagier coset weights at every level `D` | Kronecker–Hurwitz at `pᵏ`: the lower bound (piece 3b), not this piece |
| `Vendor/Whole/Dec29/HurwitzP2/Relation.lean:344` | `RH.HurwitzP2.hurwitzH_p2` | Hurwitz relation at `p²` | assembly, not this piece |
| `Vendor/Whole/Dec14/FreyStitch/Deuring.lean`, `Vendor/Whole/Dec23/DeuringBridge/{CMReduction,CMSplit,DeuringFrobenius,HasseForms}.lean`, `Vendor/Whole/Dec23/FltInputs/DeuringDescent.lean` | `natCard_points` (`#W(K) ≡ 1 − H_q`), Hasse criteria, `[p] = ε∘Frob²` | supersingular side over any finite `K` | piece 3b (supersingular count and traces), not this piece |

## 2. Where 𝔽_p enters each file of the chain, and what replaces it

`kbar p = AlgebraicClosure (ZMod p)`, `K0`, `Omega`, `place p`, `kappa p` stay as they are: a curve over `F` is
base-changed to `kbar p` through an embedding `F → kbar p` (an `[Algebra F (kbar p)]` section variable; for
`GaloisField p k` it is `IsAlgClosed.lift`, non-canonical, and the final statement does not mention it). Everything that
lives over `kbar p`, `Ω`, `κ(V)` or `ℂ` is therefore reused verbatim; only what lives over the base field changes.

| file | where 𝔽_p / `ZMod p` / `p`-Frobenius / `t² < 4p` / `p ∣ t` enters | over `F` (`q = Fintype.card F`) |
|---|---|---|
| `FixedTwoTorsion`, `FixedLevelTwo`, `FixedLift` | nowhere (`k` any alg. closed field of char `p`; `grep ZMod` empty) | reuse; do not copy |
| `Integral`, `OmegaComplex`, `Multiplier`, `Forms`, `Homothety`, `OrientationPlace`, `OrientationWeierstrass` | only through `kbar p` (residue char `p`, `W(kbar)`, `#kbar = ℵ₀`), which stays | reuse |
| `Compare` | l.51 `exists_liftAt` (`Model p`, `hasseRange p`); l.93 `algebraMap (ZMod p) (kbar p)` for `3 ≠ 0` (stays: still 𝔽̄_p) | only `exists_liftAt` → `exists_liftAtF` |
| `Halves` | l.51 `DeuringUpper`: `ZMod p` models, `(p−1)/2`, `H(4p−t²)`, `t ∈ hasseRange p`; l.65–73 `2, 3 ≠ 0` via `ZMod.ringChar_zmod_n`, `ZMod.natCast_eq_zero_iff`; l.80–112 total `p² − p` and Hasse at a prime (`t² ≠ 4p`) | `DeuringUpperF`: `t² < 4q ∧ p ∤ t`, `(q−1)/2`, `H(4q−t²)`; `2, 3 ≠ 0` via `ringChar.eq F p`, `CharP.cast_eq_zero_iff F p`; the total is not needed for the upper bound |
| `Classes` | everywhere `ZMod p`, `(ZMod p)ˣ`; l.58 `ZMod.ringChar_zmod_n`; l.179 `card_units` via `ZMod.card_units_eq_totient`, `Nat.totient_prime`; l.234 `Nat.cast_sub hp.out.one_lt.le` | `F`, `Fˣ`; `ringChar.eq F p`; `Nat.card_units` + `Nat.card_eq_fintype_card` (`= q − 1`); `Nat.cast_sub Fintype.card_pos` |
| `LiftLattice` | l.61 `DeuringInjection`: `Cls p`, `hasseRange p`, `4p − t²` | `DeuringInjectionF`: `ClsF F`, `t² < 4q ∧ p ∤ t`, `4q − t²` |
| `Upper` | l.139 `sum_inv_aut_le_of_injOn` (`hasseRange p`, `D = 4p − t²`); l.171 `deuringUpper_of_deuringInjection` (`p − 1 ≥ 0`) | same proof, `D = (4q − t²).toNat`, `q − 1 ≥ 0` |
| `LiftAll` | l.109 `isElliptic_curve` (`Model p`); l.113–115 `frobShift`: `frobeniusAlgHom (ZMod p) (kbar p)`, the **`p`-power** map; l.127 `mOf = n² + tn + p`; l.130–147 `frobShift_charPoly` from `frobenius_charPoly_ap` (`ZMod p` only); l.153–271 `exists_good_n`: `t² < 4p`, primality of `p` (l.163–178: an odd prime dividing `D` and `t` is `p`, then `t = 0`), the `t = 0` branch (l.179–208), size with `n = D(c + 2p)` (l.264–271); l.286–357 `side_conditions` (`4p`, `p` odd, `m − p = n(n+t)`); l.389 `hasseRange p` | `frobShiftF = Point.map (frobeniusAlgHom F (kbar p)) + n`, the **`q`-power** map; `mOfQ q t n = n² + tn + q`; char poly from FLT `frobCharEqOnPoints` with `σ = frobeniusAlgEquivOfAlgebraic F (kbar p)`; `exists_good_nQ` with `q = pᵏ`, `p ∤ t`: prime divisors of `D` and `t` divide `4pᵏ`, so are `2` or `p`; no `t = 0` branch; `n = D(c + 2q)` (R1); `side_conditionsQ` with `q` odd and `m − q = n(n+t)`; the `main_at` call is unchanged |
| `Descent` | l.88 `frobK : kbar ≃ₐ[ZMod p] kbar`; l.90 `frobK_smul` (`W` over `ZMod p`); l.96–105 `descent` (`Model p`, `VariableChange (ZMod p)`); l.130–131 `frobeniusAlgHom (ZMod p)`; l.137 `hσ` with `Fintype.card (ZMod p)`; l.147 `cls_eq_of_liftIso` (`Cls p`) | `frobKF : kbar ≃ₐ[F] kbar := frobeniusAlgEquivOfAlgebraic F (kbar p)` (needs `[Algebra.IsAlgebraic F (kbar p)]`); `hσ := fun _ => rfl`; FLT's two descent theorems are already over any finite `F`; conclusion `∃ C : VariableChange F` |
| `Lattice` | l.35 `DeuringLattice` (`hasseRange p`, `Cls p`, `frobShift p`, `nOf p t`) | `DeuringLatticeF` (`t² < 4q`, `p ∤ t`, `ClsF F`, `frobShiftF`, `nOfQ p q t`) |
| `MultiplierProps` | l.44 `MultiplierMemMaximal` (`Model p`, `frobShift p`); l.49 `SwapLift` (`t = 0`) | `MultiplierMemMaximalF`; `SwapLift` not needed |
| `AutBound` | l.52–57 `curve_j_eq` via `algebraMap (ZMod p) (kbar p)` injective; l.59–91 `2, 3 ≠ 0` in `ZMod p`; l.94–108 `(ZMod p)ˣ`; l.119 `hp0`; l.127–131 cast `t² + 4A² = 4p` into `ZMod p` with `ZMod.natCast_self`; **l.133–145 `(A : ZMod p) ≠ 0` from `A² ≤ p`**; l.176–193 same for `B` (`3B² ≤ 4p`) | `algebraMap F (kbar p)` injective; cast `t² + 4A² = 4q` into `F` with `FiniteField.cast_card_eq_zero`; **`(A : F) ≠ 0` from `p ∤ t`**: `(A : F) = 0 ⇒ (t : F)² = 0 ⇒ (t : F) = 0 ⇒ p ∣ t` (`CharP.intCast_eq_zero_iff F p`); same for `B`; the rest is the same proof in `F` |
| `LatticeProof` | l.37 `OneMultiplier` (`hasseRange p`); l.43 `frobShift_charPoly_apply` (`Model p`); l.63 `eq_zero_of_dvd` (`t² < 4p ∧ p ∣ t ⇒ t = 0`); l.108–123 the `t = 0` branch through `SwapLift`, else `eq_zero_of_dvd`; l.136 `4m − s² = 4p − t²`; l.149 `IsReducedForm (4p − t²)` | `OneMultiplierF` for `p ∤ t`; if two multipliers differ, `σ⁻¹a − n + σ⁻¹a₀ − n = t ∈ 𝔪_V` gives `p ∣ t` (`dvd_of_intCast_mem_nonunits`), contradicting `hpt` directly; `4m − s² = 4q − t²` |
| `Orientation` | l.255 `frobPt` (`p`-power); l.260 `isElliptic_of_liftAt` (`ZMod p → kbar`); l.272 `frobShift_charPoly'` (`frobenius_charPoly_ap`); l.315–326 `betaRes_frobPt_some`: `x' ^ p` via `ZMod.card`; l.380–385 `reduce_shift_some` (`^ p`); in `multiplierMemMaximal` l.411–425 `γ² − tγ + p = 0` and the integrality polynomial `X² − tX + p`, l.434 `veluK … (−n) p hp.out.pos` (degree `N = p`), l.458/488/501/517 `^ p`, l.507 `zero_pow hp.out.ne_zero`, l.512 `exists_pow_ne_self (kappa p) hp.out.one_lt`; l.522–813 `swapLift` | `^ q` with `q = Fintype.card F` (`FiniteField.coe_frobeniusAlgHom`, no `ZMod.card`); `γ² − tγ + q = 0`, polynomial `X² − tX + q`; `veluK … (−n) q Fintype.card_pos` (`q = m − ns + n²`); `zero_pow Fintype.card_ne_zero`; `exists_pow_ne_self (kappa p) Fintype.one_lt_card`; `swapLift` not needed |
| `DeuringClosed` | l.48–52 `deuringInjection`, `deuringUpper` from `multiplierMemMaximal` **and** `swapLift` | `deuringInjectionF`, `deuringUpperF`, `deuringUpperQ` from `multiplierMemMaximalF` alone |

## 3. Build plan

Folder `Vendor/Whole/Dec29/DeuringQ/`, namespace `RH.DeuringQ`. New files only: the 𝔽_p files stay as they are (they are
proved, compiled, and imported by `CountCheck`, `ClassRelations`, `DeuringClosed`; generalizing them in place would rebuild
that cone and touch other sessions' imports). Every new statement is over an arbitrary finite field `F` of characteristic
`p` (`[Field F] [Fintype F] [DecidableEq F] [CharP F p]`, `F : Type`); `GaloisField p k` is instantiated once, in the last
file. Taking `F = ZMod p` recovers the 𝔽_p bound for `p ∤ t`.

Names carry an `F`/`Q` suffix (`ModelF`, `curveF`, `traceF`, `AutF`, `ClsF`, `frobShiftF`, `frobKF`, `mOfQ`, `nOfQ`, …)
so that `open RH.DeuringCount` can be used for the reused lemmas without ambiguity (`Model`, `trace`, `curve`, `Aut`,
`Cls`, `frobShift`, `frobK`, `frobPt`, `descent` all exist there). Options: `set_option autoImplicit false` only; no
heartbeat options are needed (none of the files being copied had any; the FLT-copied files `FixedTwoTorsion`,
`FixedLevelTwo`, `FixedLift`, which carry `maxHeartbeats 4000000/6400000`, `synthInstance.maxHeartbeats 400000`,
`backward.isDefEq.respectTransparency.types false` and long `attribute [-instance]`/`[-simp]` lines inside
`namespace P2MW.…`, are **imported, not copied**; attribute erasure does not leak to importers). Put `open scoped
Classical` where the originals have it (Compare/Descent/Lattice/LatticeProof/AutBound/Orientation style) and nowhere else.

Build order, one module per `lake build` (inside memguard, per the memory rules): `Classes → Lift → Descent → AutBound →
Orientation → Lattice → DeuringUpperQ → Axioms/DeuringUpperQ`. All imported `DeuringCount` oleans exist
(`.lake/build/lib/lean/Vendor/Whole/Dec29/DeuringCount/*.olean`, 12:30–13:06 today). Add the eight imports to `Vendor.lean`
by hand (not `mk_roots.sh`), check `git diff Vendor.lean`.

### 3.1 `Classes.lean` (copy-edit of `DeuringCount/Classes.lean` + the bound part of `Upper.lean`; ≈ 300 lines)

Imports `Vendor.Whole.Dec29.DeuringCount.Upper`.

```lean
namespace RH.DeuringQ
open Finset MulAction RH.TowerCancellation RH.WeilES

section Models
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

abbrev ModelF : Type := {ab : F × F // 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0}
def scaleModelF (u : Fˣ) (x : ModelF F) : ModelF F            -- (u⁴A, u⁶B), as `scaleModel`
instance : MulAction Fˣ (ModelF F)
theorem smul_valF (u : Fˣ) (x : ModelF F) : (u • x).1 = ((u : F) ^ 4 * x.1.1, (u : F) ^ 6 * x.1.2)
def traceF (x : ModelF F) : ℤ := (shortW x.1.1 x.1.2).traceOfFrobenius
abbrev curveF (x : ModelF F) : WeierstrassCurve F := shortW x.1.1 x.1.2
/-- Word for word `RH.TowerShape.models` at `F = GaloisField p n`. -/
def modelsWithTraceF (t : ℤ) : Finset (F × F) :=
  univ.filter fun ab => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ (shortW ab.1 ab.2).traceOfFrobenius = t
abbrev AutF (x : ModelF F) : Type := {C : WeierstrassCurve.VariableChange F // C • curveF F x = curveF F x}
abbrev ClsF : Type := orbitRel.Quotient Fˣ (ModelF F)
instance : Fintype (ClsF F) := Fintype.ofFinite _
def traceClsF (ω : ClsF F) : ℤ := traceF F ω.out
end Models

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem two_ne_zero_F (h5 : 5 ≤ p) : (2 : F) ≠ 0
theorem three_ne_zero_F (h5 : 5 ≤ p) : (3 : F) ≠ 0
theorem ringChar_ne_two_F (h5 : 5 ≤ p) : ringChar F ≠ 2
theorem trace_smulF (h5 : 5 ≤ p) (u : Fˣ) (x : ModelF F) : traceF F (u • x) = traceF F x
  -- RH.WeilFamily.traceOfFrobenius_scale (ringChar_ne_two_F p F h5) u.ne_zero _ _ x.2
theorem variableChange_shortWF (h5 : 5 ≤ p) (C : WeierstrassCurve.VariableChange F) {a b a' b' : F}
    (h : C • shortW a b = shortW a' b') :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ a' = (C.u⁻¹ : Fˣ) ^ 4 * a ∧ b' = (C.u⁻¹ : Fˣ) ^ 6 * b
theorem exists_smul_eq_iff_variableChangeF (h5 : 5 ≤ p) (x y : ModelF F) :
    (∃ u : Fˣ, u • x = y) ↔ ∃ C : WeierstrassCurve.VariableChange F, C • curveF F x = curveF F y
theorem natCard_stabilizer_eq_autF (h5 : 5 ≤ p) (x : ModelF F) :
    Nat.card (stabilizer Fˣ x) = Nat.card (AutF F x)
theorem traceClsF_mk (h5 : 5 ≤ p) (x : ModelF F) : traceClsF F (Quotient.mk'' x) = traceF F x
theorem card_unitsF : Nat.card Fˣ = Fintype.card F - 1          -- Nat.card_units, Nat.card_eq_fintype_card
theorem card_modelsWithTrace_eq_classesF (h5 : 5 ≤ p) (t : ℤ) :
    ((modelsWithTraceF F t).card : ℚ) = ((Fintype.card F : ℚ) - 1) *
      ∑ ω ∈ univ.filter (fun ω : ClsF F => traceClsF F ω = t), (1 : ℚ) / Nat.card (AutF F ω.out)

def DeuringInjectionF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t → ∃ ι : ClsF F → ℤ × ℤ × ℤ,
    Set.InjOn ι {ω | traceClsF F ω = t} ∧ ∀ ω, traceClsF F ω = t →
      RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
        RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)

def DeuringUpperF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ((modelsWithTraceF F t).card : ℚ) ≤
      ((Fintype.card F : ℚ) - 1) / 2 * hurwitzH (4 * (Fintype.card F : ℤ) - t ^ 2).toNat

theorem sum_inv_aut_le_of_injOnF (t : ℤ) (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (ι : ClsF F → ℤ × ℤ × ℤ)
    (hinj : Set.InjOn ι {ω | traceClsF F ω = t})
    (hred : ∀ ω, traceClsF F ω = t → RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
      RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)) :
    ∑ ω ∈ univ.filter (fun ω : ClsF F => traceClsF F ω = t), (1 : ℚ) / Nat.card (AutF F ω.out) ≤
      hurwitzH (4 * (Fintype.card F : ℤ) - t ^ 2).toNat / 2
theorem deuringUpperF_of_deuringInjectionF (h5 : 5 ≤ p) (hI : DeuringInjectionF p F) : DeuringUpperF p F
```

Uses by name: `RH.WeilFamily.traceOfFrobenius_scale`, `RH.DeuringCount.mem_reducedForms`, `sum_inv_formAut`,
`formAut_pos`. Proofs: `DeuringCount.Classes` l.35–235 and `Upper` l.139–181 with `ZMod p → F`, `p → Fintype.card F`.

### 3.2 `Lift.lean` (copy-edit of `LiftAll` §Frob, §Choice, §Lift; ≈ 330 lines)

Imports `Vendor.Whole.Dec29.DeuringQ.Classes`, `Vendor.Whole.Dec29.DeuringCount.Descent` (brings `LiftAll`, `Integral`,
`Compare`), `Vendor.FLT.Theorems.Thm_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub`.

```lean
open RH.DeuringCount (kbar Omega place kappa LiftAt mem_rationalHomSet_baseChange two_ne_zero_kbar)

/-! choice of `n` (no field) -/
def mOfQ (q : ℕ) (t n : ℤ) : ℤ := n ^ 2 + t * n + q

theorem exists_good_nQ {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : ∃ k, 0 < k ∧ q = p ^ k) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    ∃ n : ℤ, 0 ≤ n ∧ Even n ∧ ¬ (p : ℤ) ∣ n * (n + t) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * q - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * n) ∧
      4 * (q : ℤ) - t ^ 2 < t + 2 * n
  -- n := D * (c + 2 * q), D = 4q − t², c ∈ {2, 4} with p ∤ 1 − c t (the `t ≠ 0` branch of `exists_good_n`)

def nOfQ (p q : ℕ) (t : ℤ) : ℤ :=
  if h : p.Prime ∧ 5 ≤ p ∧ (∃ k, 0 < k ∧ q = p ^ k) ∧ t ^ 2 < 4 * (q : ℤ) ∧ ¬ (p : ℤ) ∣ t then
    Classical.choose (exists_good_nQ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 0
theorem nOfQ_spec … -- as nOf_spec
theorem side_conditionsQ {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : ∃ k, 0 < k ∧ q = p ^ k) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    let n := nOfQ p q t
    let m := mOfQ q t n
    0 < m ∧ Odd m.toNat ∧ ¬ (p : ℤ) ∣ m ∧ ¬ IsSquare m.toNat ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ t + 2 * n → ¬ (ℓ : ℤ) ^ 2 ∣ m) ∧
      (∀ x : ℤ, x ^ 2 - (t + 2 * n) * x + m ≠ 0)

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem exists_card_eq_pow : ∃ k, 0 < k ∧ Fintype.card F = p ^ k      -- FiniteField.card F p
theorem isElliptic_curveF (h5 : 5 ≤ p) (x : ModelF F) : (curveF F x).IsElliptic   -- isElliptic_shortW

variable [Algebra F (kbar p)]

def frobShiftF (x : ModelF F) (n : ℤ) :
    ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curveF F x) (FiniteField.frobeniusAlgHom F (kbar p)) + n • AddMonoidHom.id _
theorem frobShiftF_mem_rationalHomSet (h5 : 5 ≤ p) (x : ModelF F) (n : ℤ) :
    frobShiftF p F x n ∈ rationalHomSet (kbar p) ((curveF F x).baseChange (kbar p)) ((curveF F x).baseChange (kbar p))

variable [Algebra.IsAlgebraic F (kbar p)]

abbrev frobKF : kbar p ≃ₐ[F] kbar p := FiniteField.frobeniusAlgEquivOfAlgebraic F (kbar p)
theorem frobKF_smul (W : WeierstrassCurve F) (P : (W.baseChange (kbar p)).toAffine.Point) :
    frobKF p F • P = Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom F (kbar p)) P
  -- rw [algEquiv_smul_def]; congr 1   (as `frobK_smul`)
theorem frobShiftF_charPoly (h5 : 5 ≤ p) (x : ModelF F) (n : ℤ) :
    (frobShiftF p F x n).comp (frobShiftF p F x n) + mOfQ (Fintype.card F) (traceF F x) n • AddMonoidHom.id _ =
      (traceF F x + 2 * n) • frobShiftF p F x n
  -- TraceFrobeniusTateModuleAux.frobCharEqOnPoints (curveF F x) (frobKF p F) (fun _ => rfl), frobKF_smul,
  -- traceOfFrobenius, Nat.card_eq_fintype_card; linear_combination (norm := module)

open scoped Classical in
theorem exists_liftQ (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (hpt : ¬ (p : ℤ) ∣ t)
    (x : ModelF F) (hx : traceF F x = t) :
    ∃ (E' : WeierstrassCurve (place p).V) (_ : E'.IsElliptic)
      (hΔ' : (E'.map (IsLocalRing.residue (place p).V)).Δ ≠ 0)
      (_ : IsAlgebraic ℚ (E'.map (place p).V.subtype).j)
      (v' : VariableChange (IsLocalRing.ResidueField (place p).V))
      (hv' : v' • E'.map (IsLocalRing.residue (place p).V) =
        ((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom),
      ∃ β' ∈ rationalHomSet (Omega p) (E'.map (place p).V.subtype) (E'.map (place p).V.subtype),
        ∀ (Q : (E'.map (place p).V.subtype).toAffine.Point) (P₀ : ((curveF F x).baseChange (kbar p)).toAffine.Point),
          ratPointHom (place p).φ.toRingHom P₀ = (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' Q) →
          ratPointHom (place p).φ.toRingHom (frobShiftF p F x (nOfQ p (Fintype.card F) t) P₀) =
            (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (β' Q))
  -- DeuringLocal.main_at p (two_ne_zero_kbar p h5) ((curveF F x).baseChange (kbar p))
  --   (frobShiftF_mem_rationalHomSet …) (t + 2n) m.toNat hchar hirr hprim hmk hodd hsq (Omega p) (place p).V …
theorem exists_liftAtF (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (hpt : ¬ (p : ℤ) ∣ t)
    (x : ModelF F) (hx : traceF F x = t) :
    Nonempty (LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x (nOfQ p (Fintype.card F) t)))
```

Uses: `RH.DeuringCount.mem_rationalHomSet_baseChange`, `WeilPos.frobeniusPoint_mem_rationalHomSet`,
`…DeuringLocal.zsmul_id_mem_rationalHomSet`, `WeierstrassCurve.add_mem_rationalHomSet`,
`TraceFrobeniusTateModuleAux.frobCharEqOnPoints`, `WeierstrassCurve.Affine.Point.algEquiv_smul_def`,
`…DeuringLocal.main_at`, `RH.DeuringCount.two_ne_zero_kbar`, `FiniteField.card`, `RH.RankinPower.isElliptic_shortW`.

### 3.3 `Descent.lean` (copy-edit of `Descent` l.85–163 and `Lattice`; ≈ 130 lines)

Imports `Vendor.Whole.Dec29.DeuringQ.Lift`. Variables as in 3.2 with both algebra instances.

```lean
theorem descentF (h5 : 5 ≤ p) (x₁ x₂ : ModelF F) (n : ℤ)
    (u : (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point ≃+
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Point)
    (hu : u.toAddMonoidHom ∈ rationalHomSet (kappa p) (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hu' : u.symm.toAddMonoidHom ∈ rationalHomSet (kappa p)
      (((curveF F x₁).baseChange (kbar p)).map (place p).φ.toRingHom)
      (((curveF F x₂).baseChange (kbar p)).map (place p).φ.toRingHom))
    (hcomm : ∀ P, betaRes (frobShiftF p F x₁ n) (u P) = u (betaRes (frobShiftF p F x₂ n) P)) :
    ∃ C : VariableChange F, C • curveF F x₂ = curveF F x₁
theorem cls_eq_of_liftIsoF (h5 : 5 ≤ p) {t : ℤ} (ω₁ ω₂ : ClsF F)
    (L₁ : LiftAt p ((curveF F ω₁.out).baseChange (kbar p)) (frobShiftF p F ω₁.out (nOfQ p (Fintype.card F) t)))
    (L₂ : LiftAt p ((curveF F ω₂.out).baseChange (kbar p)) (frobShiftF p F ω₂.out (nOfQ p (Fintype.card F) t)))
    (γ : VariableChange (Omega p))
    (hγ : γ • L₁.E'.map (place p).V.subtype = L₂.E'.map (place p).V.subtype)
    (hcomm : ∀ Q, Affine.Point.equivOfVariableChangeEq hγ (L₂.β Q) =
      L₁.β (Affine.Point.equivOfVariableChangeEq hγ Q)) : ω₁ = ω₂
def DeuringLatticeF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ∃ (L : ∀ ω : ClsF F, traceClsF F ω = t →
        LiftAt p ((curveF F ω.out).baseChange (kbar p)) (frobShiftF p F ω.out (nOfQ p (Fintype.card F) t)))
      (ι : ClsF F → ℤ × ℤ × ℤ),
      (∀ ω, traceClsF F ω = t → RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) (ι ω) ∧
        RH.DeuringCount.formAut (ι ω) ≤ Nat.card (AutF F ω.out)) ∧
      ∀ ω₁ (h₁ : traceClsF F ω₁ = t) ω₂ (h₂ : traceClsF F ω₂ = t), ι ω₁ = ι ω₂ →
        ∃ (γ : VariableChange (Omega p))
          (hγ : γ • (L ω₁ h₁).E'.map (place p).V.subtype = (L ω₂ h₂).E'.map (place p).V.subtype),
          ∀ Q, Affine.Point.equivOfVariableChangeEq hγ ((L ω₂ h₂).β Q) =
            (L ω₁ h₁).β (Affine.Point.equivOfVariableChangeEq hγ Q)
theorem deuringInjectionF_of_deuringLatticeF (h5 : 5 ≤ p) (hL : DeuringLatticeF p F) : DeuringInjectionF p F
```

Uses: `RH.DeuringCount.compare_core`, `pullback_mem_rationalHomSet`, FLT
`WeierstrassCurve.mem_rationalHomSet_of_mem_rationalHomSet_baseChange_of_forall_apply_smul` (with `frobKF p F`,
`hσ := fun _ => rfl`), `WeierstrassCurve.exists_variableChange_of_comp_eq_id_of_mem_rationalHomSet`,
`exists_smul_eq_iff_variableChangeF`, `frobKF_smul`.

### 3.4 `AutBound.lean` (copy-edit of `DeuringCount/AutBound.lean`; ≈ 245 lines)

Imports `Vendor.Whole.Dec29.DeuringCount.AutBound` (Homothety, Forms, Multiplier…), `Vendor.Whole.Dec29.DeuringQ.Descent`.

```lean
theorem curve_j_eq_of_liftAt (h5 : 5 ≤ p) (x : ModelF F)
    {β₀ : ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point}
    (L : LiftAt p ((curveF F x).baseChange (kbar p)) β₀) (J : ℤ)
    (hJ : @WeierstrassCurve.j _ _ (L.E'.map (place p).V.subtype) L.isElliptic = J) :
    @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = J
theorem curve_j_mul_ΔF (h5 : 5 ≤ p) (x : ModelF F) : …                      -- as `curve_j_mul_Δ`
theorem curve_a₆_eq_zero_of_jF (h5 : 5 ≤ p) (x : ModelF F) (h : … = 1728) : x.1.2 = 0
theorem curve_a₄_eq_zero_of_jF (h5 : 5 ≤ p) (x : ModelF F) (h : … = 0) : x.1.1 = 0
theorem orderOf_le_card_autF (h5 : 5 ≤ p) (x : ModelF F) (u : Fˣ) (hu : u • x = x) : orderOf u ≤ Nat.card (AutF F x)
theorem smul_eq_selfF {x : ModelF F} {u : Fˣ} (h4 : (u : F) ^ 4 * x.1.1 = x.1.1) (h6 : (u : F) ^ 6 * x.1.2 = x.1.2) :
    u • x = x
theorem orderOf_eq_of_valF {u : Fˣ} {n : ℕ} (hn : 0 < n) (h1 : (u : F) ^ n = 1)
    (h2 : ∀ m < n, 0 < m → (u : F) ^ m ≠ 1) : orderOf u = n
theorem formAut_le_card_autF (h5 : 5 ≤ p) {t : ℤ} (hpt : ¬ (p : ℤ) ∣ t) (x : ModelF F) (f : ℤ × ℤ × ℤ)
    (hf : RH.DeuringCount.IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) f)
    (hj4 : f.2.1 = 0 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 1728)
    (hj6 : f.2.1 = f.1 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 0) :
    RH.DeuringCount.formAut f ≤ Nat.card (AutF F x)
```

Proof edits in `formAut_le_card_autF`: `hcast` from `t² + 4A² = 4q` with `FiniteField.cast_card_eq_zero F` in place of
`ZMod.natCast_self`; `hA0 : (A : F) ≠ 0` (and `hB0`) from `hpt`: `(A : F) = 0 → (t : F) ^ 2 = 0 → (t : F) = 0 →
(p : ℤ) ∣ t` (`CharP.intCast_eq_zero_iff F p`). The `i`, `ζ`, `−1` parts are the same in `F`. Uses
`natCard_stabilizer_eq_autF`, `Nat.card_zpowers`, `Subgroup.card_le_of_le`, `WeierstrassCurve.map_j`,
`variableChange_j`, `map_residue_Δ_ne_zero_iff`.

### 3.5 `Orientation.lean` (copy-edit of `Orientation` §Frob and §O2; ≈ 280 lines)

Imports `Vendor.Whole.Dec29.DeuringCount.Orientation`, `Vendor.Whole.Dec29.DeuringQ.Descent`.

```lean
abbrev frobPtF (x : ModelF F) :
    ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curveF F x) (FiniteField.frobeniusAlgHom F (kbar p))
theorem isElliptic_of_liftAtF {x : ModelF F} {β₀ : _} (L : LiftAt p ((curveF F x).baseChange (kbar p)) β₀) :
    (curveF F x).IsElliptic
theorem frobShiftF_charPoly' (x : ModelF F) [(curveF F x).IsElliptic] (n : ℤ) (P) :
    frobShiftF p F x n (frobShiftF p F x n P) + mOfQ (Fintype.card F) (traceF F x) n • P =
      (traceF F x + 2 * n) • frobShiftF p F x n P
theorem T_reduce_shiftF {x : ModelF F} {n : ℤ} (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    (Q : (L.E'.map (place p).V.subtype).toAffine.Point) :
    L.T (reduceHom L.hΔ (L.shift (-n) Q)) = betaRes (frobPtF p F x) (L.T (reduceHom L.hΔ Q))
theorem betaRes_frobPtF_injective (x : ModelF F) : Function.Injective (betaRes (p := p) (frobPtF p F x))
theorem betaRes_frobPtF_some (x : ModelF F) {x' y' : kappa p}
    (h : (((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom).toAffine.Nonsingular x' y') :
    ∃ h', betaRes (frobPtF p F x) (.some x' y' h) = .some (x' ^ Fintype.card F) (y' ^ Fintype.card F) h'
theorem reduce_shift_someF {x : ModelF F} {n : ℤ}
    (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    {R : (L.E'.map (place p).V.subtype).toAffine.Point} {xb yb : kappa p}
    {h : (L.E'.map (IsLocalRing.residue (place p).V)).toAffine.Nonsingular xb yb}
    (hR : reduceHom L.hΔ R = .some xb yb h) :
    ∃ y' h', reduceHom L.hΔ (L.shift (-n) R) = .some (Affine.vcX L.v ((Affine.vcXInv L.v xb) ^ Fintype.card F)) y' h'
def MultiplierMemMaximalF : Prop :=
  ∀ (x : ModelF F) (n : ℤ) (L : LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x n))
    (σ : Omega p ≃+* ℂ) (a : ℂ), L.HasMultiplier σ a → σ.symm a - n ∈ (place p).V.nonunits
theorem multiplierMemMaximalF : MultiplierMemMaximalF p F
```

Edits in the O2 proof: `γ² − tγ + q = 0`; polynomial `X² − C t · X + C (q : WittVector p (kbar p))`; `L.veluK σ s m hchar ha
(-n) (Fintype.card F) Fintype.card_pos (by simp only [s, m, mOfQ]; ring)`; every `^ p` → `^ Fintype.card F`;
`zero_pow Fintype.card_ne_zero`; `exists_pow_ne_self (kappa p) Fintype.one_lt_card`. Uses `LiftAt.HasMultiplier.quad`,
`LiftAt.veluK`, `LiftAt.shift`, `LiftAt.compat_residue`, `conj_add`, `conj_zsmul_id`, `mem_of_isIntegral_witt`,
`exists_nonsingular_of_x`, `exists_pow_ne_self`, `xc_mem_of_reduceHom_eq_some`, FLT `reduceHom_surjective_of_henselianLocalRing`,
`ValuationSubring.henselianLocalRing_of_isAlgClosed`, `ValuationSubring.isAlgClosed_residueField`,
`DeuringTransport.{vcAddEquiv_symm_some, mapEquiv_symm_some, mapEquiv_some, some_eq_some', equivOfVariableChangeEq_some}`.

### 3.6 `Lattice.lean` (copy-edit of `LatticeProof` l.36–176, without (O3); ≈ 150 lines)

Imports `Vendor.Whole.Dec29.DeuringCount.LatticeProof`, `Vendor.Whole.Dec29.DeuringQ.AutBound`,
`Vendor.Whole.Dec29.DeuringQ.Orientation`.

```lean
def OneMultiplierF : Prop :=
  ∀ t : ℤ, t ^ 2 < 4 * (Fintype.card F : ℤ) → ¬ (p : ℤ) ∣ t →
    ∃ (σ : Omega p ≃+* ℂ) (a₀ : ℂ), ∀ ω : ClsF F, traceClsF F ω = t →
      ∃ L : LiftAt p ((curveF F ω.out).baseChange (kbar p)) (frobShiftF p F ω.out (nOfQ p (Fintype.card F) t)),
        L.HasMultiplier σ a₀
theorem oneMultiplierF_of_multiplierMemMaximalF (h5 : 5 ≤ p) (hO2 : MultiplierMemMaximalF p F) : OneMultiplierF p F
theorem deuringLatticeF_of_oneMultiplierF (h5 : 5 ≤ p) (hM : OneMultiplierF p F) : DeuringLatticeF p F
theorem deuringLatticeF (h5 : 5 ≤ p) : DeuringLatticeF p F
theorem deuringInjectionF (h5 : 5 ≤ p) : DeuringInjectionF p F
```

`oneMultiplierF_…`: as `oneMultiplier_of_orientation` l.74–123 with `exists_liftAtF`, `frobShiftF_charPoly'`, and the
second branch closed by `hpt (dvd_of_intCast_mem_nonunits hsum)` (no `ht0` split, no `SwapLift`, no `eq_zero_of_dvd`).
`deuringLatticeF_…`: as l.126–176 with `hD : 4m − s² = 4q − t²`, `formAut_le_card_autF h5 hpt`, `curve_j_eq_of_liftAt`.
Uses `nonempty_omega_ringEquiv_complex`, `LiftAt.exists_multiplier`, `LiftAt.hasMultiplier_spec`, `exists_reducedForm`,
`LiftAt.j_eq_jLattice`, `jLattice_of_formAut_four`, `jLattice_of_formAut_six`, `jLattice_eq_of_form_eq`, `exists_liftIso`,
`dvd_of_intCast_mem_nonunits`, `add_mem_nonunits`.

### 3.7 `DeuringUpperQ.lean` (new; ≈ 70 lines)

Imports `Vendor.Whole.Dec29.DeuringQ.Lattice`.

```lean
/-- **Deuring's upper bound over every finite field of characteristic `p ≥ 5`, ordinary traces.** -/
theorem deuringUpperF (h5 : 5 ≤ p) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] :
    DeuringUpperF p F := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  let ι : F →ₐ[ZMod p] kbar p := IsAlgClosed.lift
  letI : Algebra F (kbar p) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) F (kbar p) := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  haveI : Algebra.IsAlgebraic F (kbar p) := Algebra.IsAlgebraic.tower_top (ZMod p)
  exact deuringUpperF_of_deuringInjectionF p F h5 (deuringInjectionF p F h5)

/-- The models over `𝔽_{pᵏ}` with trace `t`: the same term as `RH.TowerShape.models p k t`. -/
def modelsQ (p k : ℕ) [Fact p.Prime] (t : ℤ) : Finset (GaloisField p k × GaloisField p k) :=
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p k) := Classical.decEq _
  modelsWithTraceF (GaloisField p k) t

def DeuringUpperQ (p k : ℕ) [Fact p.Prime] : Prop :=
  ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ k →
    ((modelsQ p k t).card : ℚ) ≤ ((p : ℚ) ^ k - 1) / 2 * hurwitzH (4 * ((p ^ k : ℕ) : ℤ) - t ^ 2).toNat

/-- **Deuring's upper bound over `𝔽_{pᵏ}`** for every trace prime to `p`. -/
theorem deuringUpperQ (h5 : 5 ≤ p) {k : ℕ} (hk : k ≠ 0) : DeuringUpperQ p k
  -- letI the two instances; Fintype.card (GaloisField p k) = p ^ k (Fintype.card_eq_nat_card, GaloisField.card p k hk);
  -- deuringUpperF p h5 (GaloisField p k); push_cast
```

`Axioms/DeuringUpperQ.lean`: `#print axioms` for `RH.DeuringQ.deuringUpperQ`, `deuringUpperF`, `deuringInjectionF`,
`multiplierMemMaximalF`, `exists_good_nQ`, `formAut_le_card_autF`. In the assembly, `RH.TowerShape.models p n t =
RH.DeuringQ.modelsQ p n t` should be `rfl` (identical body and instances); check it there, not here.

## 4. Risks

* **R1 (statement false as copied): the size condition of `exists_good_n` at `q`.** The 𝔽_p choice `n = D(c + 2p)` gives
  `2n ≥ 2c + 4p`, while `D − t ≤ 4q`; for `k ≥ 2` and `2√q` just above an integer (`D` small, `|t| ≈ 2√q > D(2c + 4p − 1)`)
  `4q − t² < t + 2n` fails. Concretely (exact integer arithmetic, `p ∈ {5, 7, 11, 13}`, `k ≤ 7`): `p = 5`, `q = 5⁷ = 78125`,
  `t = −559`: `D = 19`, `c = 2`, `n = 19·12 = 228`, `t + 2n = −103 < 19`. Use `n = D(c + 2q)`: still even, still
  `≡ Dc (mod p)`, `n + t = t(1 − ct) + q(4c + 2D)`, and `2n − D ≥ 4q + 3 > −t`; it passes at every `t` in that range. With
  this change the statement holds.
* **R2: the rest of `exists_good_n`/`side_conditions` at `m = n² + tn + q`.** `hdvdt` used `p` prime (an odd prime dividing
  `D` and `t` divides `4p`); at `q = pᵏ` it divides `pᵏ`, so is `p`, which `p ∤ t` excludes. `t = 0` is excluded by
  `p ∤ t`, so the branch goes. `m` odd needs `q` odd (`p ≥ 5`); `p ∤ m` from `m − q = n(n + t)` and `p ∣ q`; `m` not a
  square, `hprim`, `hirr` are the same arguments with `D = 4q − t²`. All of FLT's side conditions hold; no change to
  `main_at` is needed.
* **R3: `AutBound`'s `(A : 𝔽_p) ≠ 0` used `A² ≤ p`.** False at `q`: e.g. `q = 125`, `t = 4`: `500 = 16 + 4·11²`, the form
  `(11, 0, 11)` has `A = 11 > p`. Replace by `p ∤ t` (`p ∣ A ⇒ p ∣ t² = 4q − 4A²`); then `i = t/(2A) ∈ F` has `i² = −1`
  (in the example `i = 2/11 ∈ 𝔽_5`). Same for `(B, B, B)`.
* **R4: `eq_zero_of_dvd` is false at `q`** (`t = ±p`, `p² < 4q` for `k ≥ 2`); it is not used: the ordinary hypothesis closes
  the branch. The `t = 0`/`SwapLift` machinery is not needed.
* **R5: the char poly of Frobenius.** `RH.FrobeniusCount.frobenius_charPoly_ap` and `frobeniusTrace_eq_traceOfFrobenius`
  are stated for `W` over `ZMod p` only. Use FLT's `frobCharEqOnPoints` (any finite `F`), as `RH.CurveZeta.count_eq`
  does; convert `a = #F + 1 − #W(F)` to `traceOfFrobenius` (`Nat.card F` vs `Fintype.card F`). `frobKF_smul` relies on
  `(frobeniusAlgEquivOfAlgebraic F L).toAlgHom` being `frobeniusAlgHom F L` by unfolding, as `frobK_smul` already does.
* **R6: the embedding `F → kbar p` is non-canonical.** All the place/lattice files are about `kbar p`, not `F`, so they do
  not see it; it is a section variable in the new files and is built only inside `deuringUpperF`
  (`ZMod.algebra F p`, `IsAlgClosed.lift`, `IsScalarTower.of_algebraMap_eq'`, `Algebra.IsAlgebraic.tower_top`). If
  `IsAlgClosed.lift`'s side instances (`IsTorsionFree`, `Algebra.IsAlgebraic (ZMod p) F`) are not found with
  `ZMod.algebra`, take `[Algebra (ZMod p) F]` as a hypothesis of `deuringUpperF` (GaloisField has it) as in
  `FixedPoints.lean:284`.
* **R7: instances on `GaloisField p k`.** `towerSum`, `towerSumK`, `RH.TowerShape.models` use `Fintype.ofFinite` and
  `Classical.decEq`; `modelsQ` uses the same, so `models = modelsQ` should be `rfl`. Do not import `CurveSide.lean`
  (another session's uncommitted file).
* **R8: name clashes.** `open RH.DeuringCount` with unsuffixed names (`Model`, `trace`, `curve`, `Aut`, `Cls`, `frobShift`,
  `frobK`, `frobPt`, `descent`, `cls_eq_of_liftIso`, `mOf`, `nOf`) would be ambiguous inside `RH.DeuringQ`; keep the
  `F`/`Q` suffixes.
* **R9: only the upper bound.** `curve_side`'s `hexact` is an equality. Equality comes from route step 3b (counting:
  `#models = q² − q` by `RH.WeilFamily.card_points`, the supersingular models `(q − 1)·M_q`, and the class identity
  `Σ_{p ∤ t, t² < 4q} H(4q − t²)/2 = q − M_q`), exactly as `deuringCount_of_upper_of_le` squeezes at `p`.
* **R10: elaboration cost.** The copied proofs ran at default heartbeats over `ZMod p`; with a variable
  `[Algebra F (kbar p)]` instance search is slightly longer. If a proof times out, a local `set_option maxHeartbeats` on
  that declaration only.
