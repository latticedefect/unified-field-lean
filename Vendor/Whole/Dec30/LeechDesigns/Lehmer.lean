import Mathlib
import Vendor.Whole.Dec30.LeechDesigns.Design
import Vendor.Whole.Dec18.TurokCmHartnollMp.Weight24
import Vendor.Nov03.LadderRing
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingNumLowerBound.DeltaHatSqTable
import Vendor.Whole.Dec18.TurokCmHartnollMp.RamanujanBlock
import Vendor.Whole.Dec24.LehmerClasses.TauTwoAdic
import Vendor.Whole.Dec24.LehmerClasses.TauTwentyThree
import Vendor.Whole.Nov07.Euler23
import Vendor.Whole.Nov07.MonsterFlip

/-!
# Leech designs and `Δ²`: a shell of `Λ` kills the isotropic weights of degree 12 exactly when `[q^m] Δ² = 0`, that is, when the two normalised `T₂`-eigenforms of weight 24 agree at `q^m`; no shell `S_2, …, S_49` does, and no shell `S_{2k²}`, `k` odd

Tom, 2026-12-30: "Leech designs and Δ²: 196560 minimal vectors as an 11-design, then the Lehmer-type statement for Δ²".
The last of six modules (`IsoTheta`, `Venkov`, `MinShell`, `Count`, `Design`, `Lehmer`).

## Found in the tree and used (searched by name, by object, and by the numbers 196560, 65520, 9909043200, 37800, 144169)

| Found | File | What it states | Used in |
|---|---|---|---|
| `RH.EichlerTheta.iso_transform_S`, `isoSpan`, `isoForm`, `IsIso`, `norm_le_of_mem_isoSpan`, `isoSpan_neg`, `isoSpan_apply_zero` | `Dec25/EichlerTheta/IsoFourier.lean` | `Θ_{L,P}(−1/τ) = covol⁻¹ (τ/i)^{d/2} (−τ)ⁿ Θ_{L*,P}(τ)` for `P` in the span of `ℓ_aⁿ`, `a` isotropic, every rank | `IsoTheta` |
| `wSeries_differentiableAt_pow`, `hasSum_wSeries_pow` | `Dec25/EichlerTheta/PolyTheta.lean` | holomorphy; `q^m` coefficient `= Σ_{‖v‖²=2m} P(v)` | `IsoTheta` |
| `RH.ThetaEveryRank.exists_modularForm`, `wSeries`, `shell`, `mem_shell`, `shell_zero`, `wSeries_add_one` | `Dec24/ThetaEveryRank/Weighted.lean` | a modular form from its `S`, `T` laws and `q`-expansion | `IsoTheta`, `MinShell` |
| `cpow_half`; `dvd_eight_of_theta`; `dualLattice_eq_of_integral_unimodular`; `integral_of_evenNormSq` | `Dec24/ThetaEveryRank/Hecke.lean`; `WittSixteen/RankEight/ThetaN.lean`; `SPn/DualSelf.lean`; `SPn/LatticeInvariants.lean` | `(τ/i)^{n/2} = τ^w`; `8 ∣ n`; `L* = L`; even implies integral (the chain of `harm_S`) | `IsoTheta` |
| `RH.ThetaEveryRank.harm_S`, `harm_isCuspForm`; `RH.DimensionVelocity.HarmonicIso.thetaV`; `RH.EichlerTheta.sum_S_eq_zero_of_odd` | `Dec24/ThetaEveryRank/HarmThetaN.lean`; `Dec29/DimensionVelocity/HarmonicIso.lean`; `Dec25/EichlerTheta/ThetaForm.lean` | the degree-2 weight `Pw a b` (not shown to lie in `isoSpan`); `E8` along every isotropic `u`; odd degrees on the Hurwitz order | not used: special cases or the same proof elsewhere, not duplicates |
| `RH.ThetaEveryRank.noCusp_of` | `Dec24/ThetaEveryRank/HarmThetaN.lean` | no cusp form of weight `< 12` or `14` | `Venkov` |
| `RH.NiemeierClasses.Harm.shell_sum_harm_eq_zero` | `Dec24/NiemeierClasses/HarmTheta24.lean` | degree-2 harmonic shell sums vanish for every even unimodular rank-24 lattice | the `k = 2` case of `leech_harmonic_eq_zero`, cited there |
| `RH.DimensionVelocity.HarmTheta.exists_qExpansion_thetaK_twelve` (method), `heckeTau_zero/one/two/three` | `Dec29/DimensionVelocity/HarmonicTheta.lean` | `E8`: `Θ₁₂ = −210 Δ E₄`; `τ(0..3)` | `Venkov` (method, `d₂` values) |
| `RH.LeechLattice.Λ`, `leech_no_roots`, `leechMin`, `leechMin_cases`, `leechMin_ncard`, `oddVec`, `fourVec`, `octVec`, `OctSign`, `card_signs`, `vecMul_golayLeech`, `golaySigma`, `norm_sq_leechVec`, `mem_Λ_iff`, `leechVec_injective` | `Dec14/LeechLattice/LeechLattice.lean` | `Λ`, no roots, its 196560 minimal vectors in three shapes | `Venkov`, `MinShell`, `Count` |
| `RH.PackingJoins.leechShortest`, `mem_leechShortest`, `leechShortest_card`, `leechMin_dot_le`, `leechPoint`, `leechPoint_injective`, `leechPoint_inner`, `leechPoint_norm`, `leechPoint_inner_le_half` (also `leechKissingCode`) | `Dec24/PackingJoins/LeechKissing.lean` | the minimal vectors as a `Finset`, their count, `x · y ≤ 16`, the map `x ↦ x/√32` to the unit sphere | `MinShell` (`minF_eq_leechShortest`), `Design` (`kissF`) |
| `SPPort…Dim24.leech_evenNormSq`, `leech_unimodular` | `Dec14/LeechLattice/SP/Dim24/Uniqueness/LatticeInvariants.lean` | `Λ` even unimodular | `Venkov` |
| `RH.CodeLadder.golayGen_eq`, `golayMask`, `maskGen`, `maskWord`, `spanMask`, `wt_maskWord`, `maskWord_spanMask`, `finFunctionFinEquiv_symm_eq` | `Dec14/CodeLadder/CodeLadder.lean` | counting Golay words by bit masks (`golay_counts`) | `Count` (the kernel sum over the octad words) |
| `SPPort…BS81.CodingTheory.WittParams.card_blocksContaining_two`, `card_blocksContaining_one` | `Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/CodingTheory/WittParams.lean` | in an `S(5, 8, 24)`, 77 blocks through two points, 253 through one | cited in `Count` for the octad counts |
| `SPPort…BS81.Thm14.gegenbauerDesign10_of_optimal`, `IsGegenbauerDesign24`, `gegenbauerDoubleSum24`, `BuildSteps.IsAntipodalFinset`, `…Design11.gegenbauerDoubleSum24_eq_zero_of_antipodal_of_odd`, `BS81.IsSphericalCode`, `LP.gegenbauer`, `LP.Gegenbauer24`, `LP.Gegenbauer24_eval_one` | `Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/Thm14/Design/FromSharpness.lean`, `…/Design11/OddDegree.lean`, `…/LP/Gegenbauer24/Defs.lean` | Bannai–Sloane: a `(24, 196560, 1/2)` spherical code has vanishing Gegenbauer sums of degrees `1..10`; odd degrees vanish on antipodal sets | `Design` |
| `SPPort…Thm14.IsHarmonicDesign24`, `isHarmonicDesign24_of_isGegenbauerDesign24`, `isBS81SphericalDesign24_of_isHarmonicDesign24`, `AdditionTheorem.exists_add_harm_add_mulR2Pk` | `…/BS81/Thm14/AdditionTheorem/DoubleSumsToHarmonics24.lean`, `DesignEquivBridge24.lean`, `FischerReduction24/Basic.lean` | the port's harmonic designs over its real `Harm k`, and the Fischer decomposition | not used: no theorem says the isotropic powers `ℓ_aᵏ` span `Harm k`, so `IsIsoDesign` is not bridged to it |
| `RH.GluedGenus.IsDesign`, `IsDesignDelsarte`, `gegenbauer`, `sphereMoment` | `Definitions/Def_U64_Designs.lean` | the tree's moment and Delsarte forms | `Design` |
| `RH.PackingJoins.isDesign_iff_isDesignDelsarte` | `Dec24/PackingJoins/DesignsGegenbauer.lean` | Delsarte's test `⟺` moment form (`n ≥ 3`) | `Design` |
| `RH.DimensionVelocity.e8Shell_isDesign_iff`, `lehmerTau_iff_no_design` | `Dec29/DimensionVelocity/LehmerDesigns.lean` | `E8`: `S_n` is an 8-design `⟺ τ(n) = 0` | the shape of the statements here |
| `RH.Weight24.eq_of_coeff_one_two`, `aPlus`, `aMinus`, `eigen_exists`, `hecke_two_iff`, `eigen_unique`, `no_rational_root` | `Dec18/TurokCmHartnollMp/Weight24.lean` | `S₂₄` is fixed by `a(1), a(2)`; its two normalised forms with the Hecke relation at 2 have `a(2) = 540 ± 12√144169`, irrational | `Lehmer` §3 (the first five; `eigen_unique`, `no_rational_root` cited) |
| `RH.LadderRing.qExpansion_discriminant_coeff_vendored`, `cube4`, `sq6`, `e4c`, `e6c`, `cauchy`, `sig` | `Nov03/LadderRing.lean`, `Definitions/Def_RH_Triangle_LadderRing.lean` | `[qⁿ] Δ = ((E₄³)_n − (E₆²)_n)/1728` for every `n`, in `σ₃`, `σ₅` | `Lehmer` §4 |
| `SPPort…AppendixA.coeffDelta`, `coeffDeltaSq`, `coeffE4`, `coeffE6`, `coeffE4Sq`, `coeffE4Cube`, `coeffE6Sq`, `conv`, `coeffDeltaSq_eq_table`, `deltaHatSqCoeffsZ_table` | `Dec14/LeechLattice/SP/Dim24/Inequalities/AppendixA/{EisensteinSeriesBounds, QSeries, BLeadingNumLowerBound/{QSeriesHelpers, PhiDeltaQSeries/Identities, DeltaHatSqTable}}.lean` | the port's `Δ²` coefficients, and their table for `n < 50` by kernel `decide` | `Lehmer` §4 |
| `RH.HeckeTau.tau` | `Dec18/TurokCmHartnollMp/HeckeTau.lean` | `τ(n) = [qⁿ] Δ` | `Venkov`, `Lehmer` §4 |
| `RH.RamanujanBlock.tauZ`, `tau_eq_tauZ`; `RH.DimensionVelocity.HarmTheta.heckeTau_eq_leech`, `heckeTau_two` | `Dec18/TurokCmHartnollMp/RamanujanBlock.lean`; `Dec29/DimensionVelocity/HarmonicTheta.lean` | `τ(n)` is the integer `tauZ n`; `τ(2) = −24` | `Lehmer` §5 |
| `RH.LehmerClasses.tau_mod23`, `a23`, `etaEta23`, `tau_eq_tauZ` | `Dec24/LehmerClasses/TauTwentyThree.lean`, `TauCongruences.lean` | Wilton: `τ(n) ≡ a₂₃(n) (mod 23)`, `a₂₃` the coefficients of `η(z)η(23z)` | `Lehmer` §6 |
| `RH.Euler23.a`, `goldenLit`, `golden_table`, `golden_first` | `Nov07/Euler23.lean` | a table `aₙ = xₙ + yₙλ`, `n ≤ 100`, from the binary theta counts, `4f = (θ_P² − θ_C²) + λ(θ_P − θ_C)²`; that it is the newform 23.2.a.a is classical, not in Lean | `Lehmer` §6 (`yₘ`) |
| `RH.MonsterFlip.brandt23`, `brandt23_golden` (p = 23) | `Nov07/MonsterFlip.lean` | at the Leech prime 23, `B₂² + B₂ − 1` kills the cusp part of the Brandt module | `Lehmer` §6 (`brandt23_weight24_mod23`) |
| `RH.LehmerClasses.HeckeEtaTheta23` (open); `RH.Gross23.eta_identity`; `.lake/ym_gap` `Wilton23.etaEta_classGroup`, `Level23`, `ThetaBrandt23.B3_charpoly` | `Dec24/LehmerClasses/TauTwentyThree.lean`; `Nov07/Gross23.lean`; `.lake/ym_gap/YMGap/` | Hecke's identity `θ_P − θ_C = 2ηη₂₃` (named, open; kernel-checked to `q⁶⁰`, and to `n ≤ 30` in ym_gap); `B₂(23)` charpoly `(x − 3)(x² + x − 1)`; `(B₃ − 4)(B₃² − 5) = 0` | not used: the bridge from `Gross23`'s list to `a23` is not built |
| `RH.LehmerClasses.tauZ_mod128`, `tauZ_zero`; `RH.HeckeTau.hecke_eigen` | `Dec24/LehmerClasses/TauTwoAdic.lean`; `Dec18/TurokCmHartnollMp/HeckeTau.lean` | `128 ∣ n⁷(τ(n) − σ₁₁(n))`; `τ(pn) + p¹¹τ(n/p) = τ(p)τ(n)` | `Lehmer` §5 (τ mod 2) |
| `RH.HeckeTau.heckeT`, `heckeMF`, `heckeMF_coeff`, `heckeCoeff` | `Dec18/TurokCmHartnollMp/HeckeTau.lean` | `T_p` on level-one forms of every weight `k ≥ 1`, with coefficients `a(pm) + p^{k−1} a(m/p)` | `Lehmer` §3 (`heckeT_two_eq`) |
| `RH.SixteenEuler.IsHecke`, `isHecke_of_rank_one` | `Dec24/SixteenEuler/HeckeEigen.lean` | the tree's normalised Hecke eigenform (`T_p f = a(p) f` at every `p`); automatic when `dim S_k = 1` | not used: `dim S₂₄ = 2`, and `IsHecke` at every `p` needs `T_p T₂ = T₂ T_p`, not proved in the tree |
| `RH.PhaseIndependence.LehmerTau`; `RH.LehmerClasses` | `Dec13/PhaseIndependence/DeltaAngles.lean`; `Dec24/LehmerClasses/` | Lehmer's `τ(p) ≠ 0` as a named statement, and its proofs below `396156469247999` | the statement `LehmerDeltaSq` mirrors; about `τ`, not `Δ²` |
| `SPPort…AppendixA.coeffE4_eq_cast`, `coeffE6_eq_cast`, `conv_cast_eq_mulFunZ`, `coeffE4Cube_eq_cast`, `coeffE6Sq_eq_cast`, `coeffDeltaSq_eq_cast` | `…/AppendixA/BLeadingNumLowerBound/CoeffZModel.lean` | the port's rational coefficients equal its integer model `coeffE4Z`, `mulFunZ` | not used: tying `coeffE4Z`, `mulFunZ` to `RH.LadderRing`'s `e4c`, `cauchy` is the same work as `coeffE4_eq`, `conv_intCast` here |
| `SPPort…AppendixA.Delta_it_eq_qseries`, `Delta_sq_it_eq_qseries` | `…/BLeadingNumLowerBound/PhiDeltaQSeries/Identities.lean` | `Δ(it) = Σ coeffDelta n qⁿ`, `Δ(it)² = Σ coeffDeltaSq n qⁿ` for `t ≥ 1` | not used: analytic on the imaginary axis only; `tau_eq_coeffDelta` goes through `RH.LadderRing` |
| the glued-genus notes and receipt | `intake/raw/plans_2026-12-12/glued_genus/NOTES.md`; `compute/receipts/2026-12-12_glued_genus_extra_dimension/` | degree-12 zonal sums on Leech `S_2`, `S_3` with ratio `−48 = d₂(3)`: "Leech breaks at 12 with `Δ²`" | the numerical forerunner of `leech_isoForm_twelve` |
| Mathlib `ModularForm.qExpansion_eq_qExpansion_discriminant_mul`, `CuspForm.discriminantEquiv`, `CuspForm.exists_smul_discriminant_of_weight_eq_twelve`, `ModularForm.discriminant_qExpansion_coeff_one`, `qExpansion_sub`, `qExpansion_smul` | Mathlib | `f = Δ · g`; `S₁₂ = ℂ Δ`; `[q¹] Δ = 1` | `Venkov`, `Lehmer` |

Found and not used: `RH.LeechLattice.leech_shell_two` (the `Set.ncard` form; `leechMin_ncard` used instead);
`Thm14.design11_of_optimal` / `IsBS81SphericalDesign24` (the port's homogeneous-polynomial form: its sphere averages are
computed only to degree 4, so the Gegenbauer form was taken instead); `RH.LeechLock.ThetaLeech`.

## The statements

Write `S_m = {v ∈ Λ : ‖v‖² = 2m}` and `IsIsoDesign t m` for: `Σ_{v ∈ S_m} ℓ_a(v)ᵏ = 0` for every isotropic `a ∈ ℂ²⁴` and
`1 ≤ k ≤ t`; `d₂(m)` is the `q^m` coefficient of `Δ² = q² − 48 q³ + 1080 q⁴ − …` (`Venkov.d2`). This is the harmonic
condition in isotropic form: the `ℓ_aᵏ` span the complex harmonic polynomials of degree `k` (classical), which the tree
does not prove, so `IsIsoDesign` is not the port's `IsHarmonicDesign24`. The direction "`d₂(m) ≠ 0` ⇒ `S_m` is not a
spherical 12-design" needs only that `Re ℓ_{a₀}¹²` is a real harmonic; for the minimal shell the moment form is proved
(`Design.lean`, `IsDesign t 32 minQ ↔ t ≤ 11`).

* **`isIsoDesign_eleven`**: every shell kills the isotropic weights of degree `≤ 11` (`Venkov.leech_harmonic_eq_zero`).
* **`isIsoDesign_twelve_iff`**, **`isIsoDesign_fifteen_iff`**: `S_m` is an isotropic 12-design `⟺` an isotropic
  15-design `⟺ d₂(m) = 0`. Degree 12 is `Σ_{S_m} ℓ_a¹² = (Σ_{S_2} ℓ_a¹²) d₂(m)` (`leech_isoForm_twelve`), degrees 13, 14, 15
  vanish always, and for `a₀ = (1, i, 0, …, 0)` the constant is `Re = −37800 ≠ 0` (`Count.re_sum_shell_two`). At `m = 0, 1`
  both sides hold trivially (`S_0 = {0}`, `S_1 = ∅`, `d₂(0) = d₂(1) = 0`).
* **`LehmerDeltaSq`** (`∀ m ≥ 2, d₂(m) ≠ 0`, the analogue of Lehmer's `τ(n) ≠ 0`; a named statement, not proved) and
  **`lehmerDeltaSq_iff`**: it holds exactly when no shell `S_m`, `m ≥ 2`, is an isotropic 12-design (or 15-design).
* **The two eigenforms (§3).** For `f, g ∈ S₂₄` normalised with `a(2) = a₊ = 540 + 12√144169` and `a₋ = 540 − 12√144169`
  (the two forms of `RH.Weight24.eigen_exists`, the only ones with the Hecke relation at 2): **`heckeT_two_eq`**, each is an
  eigenform of the tree's Hecke operator at 2, `T₂ f = a(2) f` (`RH.HeckeTau.heckeT`); **`sub_eq_smul_deltaSq`**,
  `f − g = (a₊ − a₋) Δ² = 24√144169 · Δ²`, so **`d2_eq_eigen`**: `d₂(m) = (a_f(m) − a_g(m))/(24√144169)`. Hence
  **`isIsoDesign_twelve_iff_eigen`**: `S_m` is an isotropic 12-design exactly when the two eigenforms have the same `q^m`
  coefficient, and **`lehmerDeltaSq_iff_eigen`**: `LehmerDeltaSq` says the two `T₂`-eigenforms of weight 24 share no
  coefficient past `q¹`.
* **The first cases (§4).** `[qⁿ] Δ` is the port's `coeffDelta n` (`tau_eq_coeffDelta`, from `RH.LadderRing`'s formula for
  every `n`), so `d₂(m)` is the port's `coeffDeltaSq m` (**`d2_eq_coeffDeltaSq`**), and its table gives
  **`lehmerDeltaSq_lt_fifty`**: `d₂(m) ≠ 0` for `2 ≤ m < 50`. No shell `S_2, …, S_49` of `Λ` is an isotropic 12-design
  (**`not_isIsoDesign_twelve_lt_fifty`**), and the two eigenforms differ at every `q^m`, `2 ≤ m < 50` (**`eigen_ne_lt_fifty`**).
* **Parity (§5).** `τ(n)` is odd exactly when `n` is an odd square (**`tauZ_zmod_two`**: for odd `n` from the tree's
  `τ(n) ≡ σ₁₁(n)` mod 2, `σ₁₁(n)` odd exactly for squares; for even `n` from the Hecke relation at 2). In
  `d₂(m) = Σ τ(i)τ(m − i)` the swap `i ↦ m − i` pairs the terms and leaves `τ(m/2)²`, so **`odd_d2Z_iff`**: `d₂(m)` is odd
  exactly when `m = 2k²` with `k` odd; in other words Frobenius mod 2, `Δ² ≡ Δ(q²)`, so `d₂(m) ≡ τ(m/2)`
  (**`d2Z_zmod_two_eq`**), a classical congruence formalized here. Hence **`d2_two_mul_sq_ne_zero`**: the Lehmer-type
  statement holds at every `m = 2k²`, `k` odd, an infinite set of density zero (about `√(X/8)` values up to `X`); no shell `S_{2k²}` of `Λ` is an isotropic 12-design
  (**`not_isIsoDesign_twelve_two_mul_sq`**), and the two eigenforms differ at every such `q^m` (**`eigen_ne_two_mul_sq`**).
* **The golden newform of level 23 (§6).** Wilton squared: `d₂(m) ≡ [qᵐ] η(z)²η(23z)² (mod 23)` for every `m`
  (**`d2Z_mod23`**, from `RH.LehmerClasses.tau_mod23`). Classically that form is the `λ`-part of the golden newform of
  level 23 (`4f = (θ_P² − θ_C²) + λ(θ_P − θ_C)²`, `λ² + λ − 1 = 0`, `RH.Euler23`), by Hecke's identity
  `θ_P − θ_C = 2η(z)η(23z)`, which is open in the tree (`HeckeEtaTheta23`) and checked to `q⁶⁰` (`RH.Gross23.eta_identity`).
  Independently of that, **`d2Z_golden_lt_fifty`**: `d₂(m) ≡ yₘ (mod 23)` for `m < 50`, `aₘ = xₘ + yₘλ`, a kernel check of the
  port's table against `Euler23`'s. **`brandt23_weight24_mod23`**: the Brandt matrix `B₂(23)` on the three supersingular
  curves at 23 (`RH.MonsterFlip.brandt23`) is annihilated, mod 23, by the polynomial of `T₂` on the weight-24 forms,
  `(X − (1 + 2²³))(X² − 1080X − 20468736)` (an instance of Serre's congruence between weight `p + 1` at level 1 and the
  supersingular module at `p`); mod 23 that polynomial is `(X − 3)(X² + X − 1)` (**`hecke_two_poly_golden_mod23`**), and
  `144169 ≡ 5`, `24 ≡ 1` (**`disc_golden_mod23`**). §6 gives no new `d₂(m) ≠ 0`: the coefficients of `η(z)²η(23z)²` are known
  in the tree only through tables, and `23 ∣ d₂(23)` (`y₂₃ = 0`).

What it does not say: whether `d₂(m)` vanishes for some `m ≥ 50` not of the form `2k²` with `k` odd (`LehmerDeltaSq` is
stated, not proved; the even values of `d₂` are where the parity says nothing); the moment form for
shells other than `S_2`; anything about degree `≥ 16`. The forms are eigenforms of `T₂` (`heckeT_two_eq`); that they are
eigenforms of every `T_p` (`RH.SixteenEuler.IsHecke`) needs `T_p T₂ = T₂ T_p`, which the tree does not prove, so the reading
"`a₊(p) = a₋(p)` exactly when `T_p` is scalar on `S₂₄`" is not stated here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open RH.EichlerTheta RH.ThetaEveryRank

/-- `S_m` is an isotropic `t`-design: `Σ_{v ∈ S_m} ℓ_a(v)ᵏ = 0` for every isotropic `a ∈ ℂ²⁴` and every `1 ≤ k ≤ t`
(the harmonic condition in isotropic form; the spanning of `Harm k` by the `ℓ_aᵏ` is classical and not in the tree). -/
def IsIsoDesign (t m : ℕ) : Prop :=
  ∀ a : Fin 24 → ℂ, IsIso a → ∀ k, 1 ≤ k → k ≤ t → ∑ v ∈ shell RH.LeechLattice.Λ m, isoForm a v ^ k = 0

theorem isIsoDesign_mono {s t m : ℕ} (hst : s ≤ t) (h : IsIsoDesign t m) : IsIsoDesign s m :=
  fun a ha k hk1 hks => h a ha k hk1 (hks.trans hst)

/-- **Every shell of `Λ` is an isotropic 11-design.** -/
theorem isIsoDesign_eleven (m : ℕ) : IsIsoDesign 11 m :=
  fun _ ha _ hk1 hk => leech_isoForm_eq_zero ha hk1 (Or.inl hk) m

/-- **`S_m` is an isotropic 12-design exactly when the `q^m` coefficient of `Δ²` is `0`** (at `m = 0, 1` both sides
hold trivially). -/
theorem isIsoDesign_twelve_iff (m : ℕ) : IsIsoDesign 12 m ↔ d2 m = 0 := by
  constructor
  · intro h
    have h12 := h a0 isIso_a0 12 (by norm_num) le_rfl
    rw [leech_isoForm_twelve isIso_a0 m] at h12
    exact (mul_eq_zero.1 h12).resolve_left sum_shell_two_ne_zero
  · intro hd a ha k hk1 hk12
    rcases Nat.lt_or_ge k 12 with hk | hk
    · exact leech_isoForm_eq_zero ha hk1 (Or.inl (by omega)) m
    · obtain rfl : k = 12 := by omega
      rw [leech_isoForm_twelve ha m, hd, mul_zero]

/-- **`S_m` is an isotropic 15-design exactly when `[q^m] Δ² = 0`**: degrees 13, 14, 15 vanish on every shell. -/
theorem isIsoDesign_fifteen_iff (m : ℕ) : IsIsoDesign 15 m ↔ d2 m = 0 := by
  constructor
  · intro h
    exact (isIsoDesign_twelve_iff m).1 (isIsoDesign_mono (by norm_num) h)
  · intro hd a ha k hk1 hk15
    rcases Nat.lt_or_ge k 13 with hk | hk
    · exact (isIsoDesign_twelve_iff m).2 hd a ha k hk1 (by omega)
    · exact leech_isoForm_eq_zero ha hk1 (Or.inr (by omega)) m

/-- **The 196560 minimal vectors are not an isotropic 12-design** (`d₂(2) = 1`). -/
theorem minShell_not_isIsoDesign_twelve : ¬ IsIsoDesign 12 2 := by
  rw [isIsoDesign_twelve_iff, d2_two]
  exact one_ne_zero

theorem shell_three_not_isIsoDesign_twelve : ¬ IsIsoDesign 12 3 := by
  rw [isIsoDesign_twelve_iff, d2_three]
  norm_num

theorem shell_four_not_isIsoDesign_twelve : ¬ IsIsoDesign 12 4 := by
  rw [isIsoDesign_twelve_iff, d2_four]
  norm_num

/-- **The Lehmer-type statement for `Δ²`**: `d₂(m) ≠ 0` for every `m ≥ 2`. A named statement, not proved. -/
def LehmerDeltaSq : Prop := ∀ m : ℕ, 2 ≤ m → d2 m ≠ 0

/-- **The Lehmer-type statement for `Δ²` is a statement about Leech designs**: it holds exactly when no shell `S_m`,
`m ≥ 2`, of the Leech lattice is an isotropic 12-design. -/
theorem lehmerDeltaSq_iff : LehmerDeltaSq ↔ ∀ m : ℕ, 2 ≤ m → ¬ IsIsoDesign 12 m := by
  simp only [LehmerDeltaSq, isIsoDesign_twelve_iff]

theorem lehmerDeltaSq_iff_fifteen : LehmerDeltaSq ↔ ∀ m : ℕ, 2 ≤ m → ¬ IsIsoDesign 15 m := by
  simp only [LehmerDeltaSq, isIsoDesign_fifteen_iff]


/-! ## 3. `d₂` is the difference of the two normalised `T₂`-eigenforms of weight 24, over `24√144169` -/

section Eigen

open UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- `a₊ − a₋ = 24√144169`. -/
theorem aPlus_sub_aMinus : RH.Weight24.aPlus - RH.Weight24.aMinus = 24 * √(144169 : ℝ) := by
  unfold RH.Weight24.aPlus RH.Weight24.aMinus
  ring

theorem aPlus_sub_aMinus_ne_zero : ((RH.Weight24.aPlus : ℂ) - RH.Weight24.aMinus) ≠ 0 := by
  have h : (0 : ℝ) < RH.Weight24.aPlus - RH.Weight24.aMinus := by
    rw [aPlus_sub_aMinus]
    positivity
  exact_mod_cast h.ne'

theorem qExpansion_cusp_sub (f g : CuspForm 𝒮ℒ 24) : qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [show (⇑(f - g) : ℍ → ℂ) = ⇑f - ⇑g from rfl]
  exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g

theorem qExpansion_cusp_smul (c : ℂ) (f : CuspForm 𝒮ℒ 24) : qExpansion 1 ⇑(c • f) = c • qExpansion 1 f := by
  rw [show (⇑(c • f) : ℍ → ℂ) = c • ⇑f from rfl]
  exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f

/-- **`T₂ f = a(2) f`**: a normalised `f ∈ S₂₄` with `a(2) = a₊` or `a₋` is an eigenform of the tree's Hecke operator at 2
(`RH.HeckeTau.heckeT`, `heckeMF`): `T₂ f` is a cusp form with `b(1) = a(2)` and `b(2) = a(4) + 2²³ = a(2)²` (the Hecke
relation at 2, `RH.Weight24.hecke_two_iff`), the same as `a(2) f`, so they are equal by Sturm. -/
theorem heckeT_two_eq (f : CuspForm 𝒮ℒ 24) (hf1 : (qExpansion 1 f).coeff 1 = 1)
    (hf2 : (qExpansion 1 f).coeff 2 = RH.Weight24.aPlus ∨ (qExpansion 1 f).coeff 2 = RH.Weight24.aMinus) :
    RH.HeckeTau.heckeT 2 24 ⇑f = (qExpansion 1 f).coeff 2 • ⇑f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf4 : (qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23 :=
    (RH.Weight24.hecke_two_iff f hf1).1.2 ((RH.Weight24.hecke_two_iff f hf1).2.2 hf2)
  have hf0 : (qExpansion 1 f).coeff 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  let g := RH.HeckeTau.heckeMF (p := 2) (k := 24) f (by norm_num)
  have h0 : (qExpansion 1 ⇑g).coeff 0 = 0 := by
    rw [RH.HeckeTau.heckeMF_coeff]
    simp [RH.HeckeTau.heckeCoeff, hf0]
  have h1 : (qExpansion 1 ⇑g).coeff 1 = (qExpansion 1 f).coeff 2 := by
    rw [RH.HeckeTau.heckeMF_coeff]
    norm_num [RH.HeckeTau.heckeCoeff]
  have h2 : (qExpansion 1 ⇑g).coeff 2 = (qExpansion 1 f).coeff 2 ^ 2 := by
    rw [RH.HeckeTau.heckeMF_coeff]
    norm_num [RH.HeckeTau.heckeCoeff, hf4, hf1]
  let G : CuspForm 𝒮ℒ 24 := ModularForm.toCuspForm g h0
  have hG : (⇑G : ℍ → ℂ) = ⇑g := rfl
  have hGf : G = (qExpansion 1 f).coeff 2 • f := by
    apply RH.Weight24.eq_of_coeff_one_two
    · rw [hG, h1, qExpansion_cusp_smul, PowerSeries.coeff_smul, hf1, smul_eq_mul, mul_one]
    · rw [hG, h2, qExpansion_cusp_smul, PowerSeries.coeff_smul, smul_eq_mul, sq]
  calc RH.HeckeTau.heckeT 2 24 ⇑f = ⇑G := rfl
    _ = ⇑((qExpansion 1 f).coeff 2 • f) := congrArg (fun F : CuspForm 𝒮ℒ 24 => (⇑F : ℍ → ℂ)) hGf
    _ = (qExpansion 1 f).coeff 2 • ⇑f := rfl

variable {f g : CuspForm 𝒮ℒ 24} (hf1 : (qExpansion 1 f).coeff 1 = 1) (hg1 : (qExpansion 1 g).coeff 1 = 1)
  (hf2 : (qExpansion 1 f).coeff 2 = RH.Weight24.aPlus) (hg2 : (qExpansion 1 g).coeff 2 = RH.Weight24.aMinus)
include hf1 hg1 hf2 hg2

/-- **`Δ²` is the difference of the two eigenforms of weight 24, over `24√144169`**: for `f, g ∈ S₂₄` normalised with
`a(2) = a₊, a₋` (the forms of `RH.Weight24.eigen_exists`, `T₂`-eigenforms by `heckeT_two_eq`), `f − g = (a₊ − a₋) Δ²`, by
Sturm (`RH.Weight24.eq_of_coeff_one_two`). -/
theorem sub_eq_smul_deltaSq : f - g = ((RH.Weight24.aPlus : ℂ) - RH.Weight24.aMinus) • deltaSq := by
  have h1 : (qExpansion 1 deltaSq).coeff 1 = 0 := d2_one
  have h2 : (qExpansion 1 deltaSq).coeff 2 = 1 := d2_two
  apply RH.Weight24.eq_of_coeff_one_two
  · rw [qExpansion_cusp_sub, qExpansion_cusp_smul, map_sub, PowerSeries.coeff_smul, hf1, hg1, h1]
    simp
  · rw [qExpansion_cusp_sub, qExpansion_cusp_smul, map_sub, PowerSeries.coeff_smul, hf2, hg2, h2]
    simp

/-- `a_f(m) − a_g(m) = (a₊ − a₋) d₂(m)` for every `m`. -/
theorem eigen_coeff_sub (m : ℕ) :
    (qExpansion 1 f).coeff m - (qExpansion 1 g).coeff m = ((RH.Weight24.aPlus : ℂ) - RH.Weight24.aMinus) * d2 m := by
  have h := congrArg (fun F : CuspForm 𝒮ℒ 24 => (qExpansion 1 ⇑F).coeff m) (sub_eq_smul_deltaSq hf1 hg1 hf2 hg2)
  simp only [qExpansion_cusp_sub, qExpansion_cusp_smul, map_sub, PowerSeries.coeff_smul, smul_eq_mul] at h
  exact h

/-- **`d₂(m) = (a₊(m) − a₋(m))/(24√144169)`**: the coefficients of `Δ²` are the differences of the coefficients of the
two eigenforms of weight 24. -/
theorem d2_eq_eigen (m : ℕ) :
    d2 m = ((qExpansion 1 f).coeff m - (qExpansion 1 g).coeff m) / ((24 * √(144169 : ℝ) : ℝ) : ℂ) := by
  have e : ((RH.Weight24.aPlus : ℂ) - RH.Weight24.aMinus) = ((24 * √(144169 : ℝ) : ℝ) : ℂ) := by
    rw [← aPlus_sub_aMinus]
    push_cast
    ring
  have hne : ((24 * √(144169 : ℝ) : ℝ) : ℂ) ≠ 0 := e ▸ aPlus_sub_aMinus_ne_zero
  rw [eq_div_iff hne, eigen_coeff_sub hf1 hg1 hf2 hg2, e]
  ring

/-- **`d₂(m) = 0` exactly when the two eigenforms agree at `q^m`.** -/
theorem d2_eq_zero_iff_eigen (m : ℕ) : d2 m = 0 ↔ (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m := by
  rw [← sub_eq_zero (a := (qExpansion 1 f).coeff m), eigen_coeff_sub hf1 hg1 hf2 hg2, mul_eq_zero,
    or_iff_right aPlus_sub_aMinus_ne_zero]

/-- **A Leech shell is an isotropic 12-design exactly when the two eigenforms of weight 24 agree at `q^m`.** -/
theorem isIsoDesign_twelve_iff_eigen (m : ℕ) :
    IsIsoDesign 12 m ↔ (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m := by
  rw [isIsoDesign_twelve_iff, d2_eq_zero_iff_eigen hf1 hg1 hf2 hg2]

/-- **The Lehmer-type statement for `Δ²` is that the two eigenforms of weight 24 share no coefficient past `q¹`.** -/
theorem lehmerDeltaSq_iff_eigen :
    LehmerDeltaSq ↔ ∀ m : ℕ, 2 ≤ m → (qExpansion 1 f).coeff m ≠ (qExpansion 1 g).coeff m := by
  simp only [LehmerDeltaSq, ne_eq, d2_eq_zero_iff_eigen hf1 hg1 hf2 hg2]

omit hf1 hg1 hf2 hg2

/-- The pair exists: the two forms of `RH.Weight24.eigen_exists`, each with the Hecke relation at 2 (so `T₂`-eigenforms,
`heckeT_two_eq`), and for them a shell is an isotropic 12-design exactly when they agree at `q^m`. -/
theorem exists_eigen_pair : ∃ f g : CuspForm 𝒮ℒ 24,
    (qExpansion 1 f).coeff 1 = 1 ∧ (qExpansion 1 g).coeff 1 = 1 ∧
    (qExpansion 1 f).coeff 2 = RH.Weight24.aPlus ∧ (qExpansion 1 g).coeff 2 = RH.Weight24.aMinus ∧
    (qExpansion 1 f).coeff 4 = (qExpansion 1 f).coeff 2 ^ 2 - 2 ^ 23 ∧
    (qExpansion 1 g).coeff 4 = (qExpansion 1 g).coeff 2 ^ 2 - 2 ^ 23 ∧
    ∀ m, IsIsoDesign 12 m ↔ (qExpansion 1 f).coeff m = (qExpansion 1 g).coeff m := by
  obtain ⟨f, hf1, hf2, hf4⟩ := RH.Weight24.eigen_exists RH.Weight24.aPlus (Or.inl rfl)
  obtain ⟨g, hg1, hg2, hg4⟩ := RH.Weight24.eigen_exists RH.Weight24.aMinus (Or.inr rfl)
  exact ⟨f, g, hf1, hg1, hf2, hg2, hf4, hg4, isIsoDesign_twelve_iff_eigen hf1 hg1 hf2 hg2⟩

end Eigen

/-! ## 4. `d₂(m) ≠ 0` for `2 ≤ m < 50` -/

section Table

open SPPort.SpherePacking.Dim24.AppendixA

theorem coeffE4_eq (n : ℕ) : coeffE4 n = (RH.LadderRing.e4c n : ℚ) := by
  unfold coeffE4 RH.LadderRing.e4c
  split_ifs
  · simp
  · simp [RH.LadderRing.sig, ArithmeticFunction.sigma_apply]

theorem coeffE6_eq (n : ℕ) : coeffE6 n = (RH.LadderRing.e6c n : ℚ) := by
  unfold coeffE6 RH.LadderRing.e6c
  split_ifs
  · simp
  · simp [RH.LadderRing.sig, ArithmeticFunction.sigma_apply]

theorem conv_intCast (a b : ℕ → ℤ) (n : ℕ) :
    conv (fun i => (a i : ℚ)) (fun i => (b i : ℚ)) n = (RH.LadderRing.cauchy a b n : ℚ) := by
  simp [conv, RH.LadderRing.cauchy]

theorem coeffE4Cube_eq (n : ℕ) : coeffE4Cube n = (RH.LadderRing.cube4 n : ℚ) := by
  have h4 : coeffE4 = fun i => (RH.LadderRing.e4c i : ℚ) := funext coeffE4_eq
  have hsq : coeffE4Sq = fun i => (RH.LadderRing.cauchy RH.LadderRing.e4c RH.LadderRing.e4c i : ℚ) := by
    funext i
    show conv coeffE4 coeffE4 i = _
    rw [h4, conv_intCast]
  show conv coeffE4Sq coeffE4 n = _
  rw [hsq, h4, conv_intCast]
  rfl

theorem coeffE6Sq_eq (n : ℕ) : coeffE6Sq n = (RH.LadderRing.sq6 n : ℚ) := by
  have h6 : coeffE6 = fun i => (RH.LadderRing.e6c i : ℚ) := funext coeffE6_eq
  show conv coeffE6 coeffE6 n = _
  rw [h6, conv_intCast]
  rfl

/-- The port's `coeffDelta` is the `q`-expansion of Mathlib's `Δ`: `τ(n) = coeffDelta n` for every `n`. -/
theorem tau_eq_coeffDelta (n : ℕ) : RH.HeckeTau.tau n = ((coeffDelta n : ℚ) : ℂ) := by
  have h : coeffDelta n = ((RH.LadderRing.cube4 n - RH.LadderRing.sq6 n : ℤ) : ℚ) / 1728 := by
    show (1 / 1728 : ℚ) * (coeffE4Cube n - coeffE6Sq n) = _
    rw [coeffE4Cube_eq, coeffE6Sq_eq]
    push_cast
    ring
  unfold RH.HeckeTau.tau
  rw [RH.LadderRing.qExpansion_discriminant_coeff_vendored, h]
  push_cast
  ring

/-- **`d₂(m)` is the port's `coeffDeltaSq m`.** -/
theorem d2_eq_coeffDeltaSq (m : ℕ) : d2 m = ((coeffDeltaSq m : ℚ) : ℂ) := by
  rw [d2_eq]
  show _ = ((conv coeffDelta coeffDelta m : ℚ) : ℂ)
  simp only [conv, Rat.cast_sum, Rat.cast_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, tau_eq_coeffDelta]

theorem d2_table (m : ℕ) (hm : m < 50) :
    d2 m = ((deltaHatSqCoeffsZ_table.getD m 0 : ℤ) : ℂ) / 1728 ^ 2 := by
  rw [d2_eq_coeffDeltaSq, coeffDeltaSq_eq_table m hm]
  push_cast
  ring

theorem table_ne_zero : ∀ m ∈ Finset.Ico 2 50, deltaHatSqCoeffsZ_table.getD m 0 ≠ 0 := by
  decide +kernel

/-- **`LehmerDeltaSq` for `2 ≤ m < 50`**: no `q^m` coefficient of `Δ²` vanishes there. -/
theorem lehmerDeltaSq_lt_fifty (m : ℕ) (h2 : 2 ≤ m) (h50 : m < 50) : d2 m ≠ 0 := by
  rw [d2_table m h50]
  exact div_ne_zero (Int.cast_ne_zero.2 (table_ne_zero m (Finset.mem_Ico.2 ⟨h2, h50⟩))) (by norm_num)

/-- **No shell `S_2, …, S_49` of the Leech lattice is an isotropic 12-design.** -/
theorem not_isIsoDesign_twelve_lt_fifty (m : ℕ) (h2 : 2 ≤ m) (h50 : m < 50) : ¬ IsIsoDesign 12 m := by
  rw [isIsoDesign_twelve_iff]
  exact lehmerDeltaSq_lt_fifty m h2 h50

open UpperHalfPlane in
open scoped MatrixGroups ModularForm in
/-- **The two eigenforms of weight 24 differ at every `q^m`, `2 ≤ m < 50`.** -/
theorem eigen_ne_lt_fifty {f g : CuspForm 𝒮ℒ 24} (hf1 : (qExpansion 1 f).coeff 1 = 1)
    (hg1 : (qExpansion 1 g).coeff 1 = 1) (hf2 : (qExpansion 1 f).coeff 2 = RH.Weight24.aPlus)
    (hg2 : (qExpansion 1 g).coeff 2 = RH.Weight24.aMinus) (m : ℕ) (h2 : 2 ≤ m) (h50 : m < 50) :
    (qExpansion 1 f).coeff m ≠ (qExpansion 1 g).coeff m := fun h =>
  lehmerDeltaSq_lt_fifty m h2 h50 ((d2_eq_zero_iff_eigen hf1 hg1 hf2 hg2 m).2 h)

end Table


/-! ## 5. The parity of `d₂`: `d₂(m)` is odd exactly at `m = 2k²`, `k` odd -/

section Parity

open RH.RamanujanBlock (tauZ)
open scoped ArithmeticFunction.sigma

/-- The analytic `τ` of `HeckeTau` is the integer `RH.RamanujanBlock.tauZ`. -/
theorem heckeTau_eq_tauZ (n : ℕ) : RH.HeckeTau.tau n = (tauZ n : ℂ) := by
  rw [RH.DimensionVelocity.HarmTheta.heckeTau_eq_leech, RH.RamanujanBlock.tau_eq_tauZ]

/-- A sum in `ZMod 2` over a set with an involution under which the summand is invariant is the sum over the fixed
points: the other terms cancel in pairs. -/
theorem sum_zmod_two_involution {s : Finset ℕ} {f : ℕ → ZMod 2} {g : ℕ → ℕ} (hg : ∀ a ∈ s, g a ∈ s)
    (hgg : ∀ a ∈ s, g (g a) = a) (hf : ∀ a ∈ s, f (g a) = f a) :
    ∑ a ∈ s, f a = ∑ a ∈ s.filter (fun a => g a = a), f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a => g a = a)]
  have h0 : ∑ a ∈ s.filter (fun a => ¬ g a = a), f a = 0 := by
    refine Finset.sum_involution (fun a _ => g a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [hf a ha.1, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro a ha _
      exact (Finset.mem_filter.1 ha).2
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨hg a ha.1, fun h => ha.2 ?_⟩
      rw [hgg a ha.1] at h
      exact h.symm
    · intro a ha
      exact hgg a (Finset.mem_filter.1 ha).1
  rw [h0, add_zero]

/-- **The number of divisors is odd exactly for squares**, in `ZMod 2`: `d ↦ n/d` pairs the divisors, with `√n` alone. -/
theorem card_divisors_zmod_two {n : ℕ} (hn : n ≠ 0) :
    ((n.divisors.card : ℕ) : ZMod 2) = if IsSquare n then 1 else 0 := by
  classical
  have h := sum_zmod_two_involution (s := n.divisors) (f := fun _ => (1 : ZMod 2)) (g := fun d => n / d)
    (fun d hd => Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩)
    (fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn) (fun _ _ => rfl)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, h, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfix : ∀ d ∈ n.divisors, (n / d = d ↔ d * d = n) := by
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    constructor
    · intro h; nth_rewrite 1 [← h]; exact Nat.div_mul_cancel hdv
    · intro h; rw [← h, Nat.mul_div_cancel _ hd0]
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hfil : n.divisors.filter (fun d => n / d = d) = {r} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, h⟩
        have := (hfix d hd).1 h
        exact Nat.mul_self_inj.1 (this.trans hr)
      · rintro rfl
        have hd : d ∈ n.divisors := Nat.mem_divisors.2 ⟨⟨d, hr⟩, hn⟩
        exact ⟨hd, (hfix d hd).2 hr.symm⟩
    rw [hfil, Finset.card_singleton, Nat.cast_one]
  · have hfil : n.divisors.filter (fun d => n / d = d) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hd h
      exact hsq ⟨d, ((hfix d hd).1 h).symm⟩
    rw [hfil, Finset.card_empty, Nat.cast_zero]

/-- `σ₁₁(n)` of an odd `n` is odd exactly when `n` is a square. -/
theorem sigma_eleven_zmod_two {n : ℕ} (hn : Odd n) :
    ((σ 11 n : ℕ) : ZMod 2) = if IsSquare n then 1 else 0 := by
  rw [← card_divisors_zmod_two (Nat.pos_of_ne_zero (fun h => by simp [h] at hn)).ne', ArithmeticFunction.sigma_apply,
    Nat.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdo : Odd d := hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  rw [Nat.cast_pow, (ZMod.natCast_eq_one_iff_odd).2 hdo, one_pow, Nat.cast_one]

/-- **`τ(n)` is odd exactly when `n` is an odd square.** For odd `n`, `τ(n) ≡ σ₁₁(n) (mod 2)` from the tree's
`RH.LehmerClasses.tauZ_mod128`; for even `n` the Hecke relation at 2 gives `τ(2m) = −24 τ(m) − 2¹¹ τ(m/2)` (the second term
only when `2 ∣ m`). -/
theorem tauZ_zmod_two (n : ℕ) : ((tauZ n : ℤ) : ZMod 2) = if Odd n ∧ IsSquare n then 1 else 0 := by
  rcases Nat.even_or_odd n with he | ho
  · rw [if_neg (fun h => (Nat.not_even_iff_odd.2 h.1) he)]
    obtain ⟨m, rfl⟩ := he
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [RH.LehmerClasses.tauZ_zero]
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h := RH.HeckeTau.hecke_eigen 2 m
      have h2 : RH.HeckeTau.tau 2 = -24 := RH.DimensionVelocity.HarmTheta.heckeTau_two
      rw [h2] at h
      simp only [heckeTau_eq_tauZ] at h
      have key : (2 : ℤ) ∣ tauZ (2 * m) := by
        split_ifs at h with hd
        · have e : ((tauZ (2 * m) : ℤ) : ℂ) = ((-24 * tauZ m - 2 ^ 11 * tauZ (m / 2) : ℤ) : ℂ) := by
            push_cast at h ⊢; linear_combination h
          rw [Int.cast_inj.1 e]
          exact ⟨-12 * tauZ m - 2 ^ 10 * tauZ (m / 2), by ring⟩
        · have e : ((tauZ (2 * m) : ℤ) : ℂ) = ((-24 * tauZ m : ℤ) : ℂ) := by
            push_cast at h ⊢; linear_combination h
          rw [Int.cast_inj.1 e]
          exact ⟨-12 * tauZ m, by ring⟩
      rw [show m + m = 2 * m by ring]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 key
  · have h := RH.LehmerClasses.tauZ_mod128 n
    have h2 : ((((n : ℤ) ^ 7 * (tauZ n - σ 11 n) : ℤ)) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (dvd_trans ⟨64, by norm_num⟩ h)
    push_cast at h2
    rw [(ZMod.natCast_eq_one_iff_odd).2 ho, one_pow, one_mul, sub_eq_zero] at h2
    rw [h2, sigma_eleven_zmod_two ho]
    simp only [ho, true_and]

/-- `d₂(m)` as an integer, `Σ_{i ≤ m} τ(i) τ(m − i)`. -/
def d2Z (m : ℕ) : ℤ := ∑ i ∈ Finset.range (m + 1), tauZ i * tauZ (m - i)

theorem d2_eq_d2Z (m : ℕ) : d2 m = (d2Z m : ℂ) := by
  rw [d2_eq, d2Z]
  push_cast
  simp only [heckeTau_eq_tauZ]

/-- **`d₂(m) mod 2`**: in `Σ τ(i) τ(m − i)` the swap `i ↦ m − i` pairs the terms, leaving `τ(m/2)²` when `m` is even. -/
theorem d2Z_zmod_two (m : ℕ) :
    ((d2Z m : ℤ) : ZMod 2) = if Even m ∧ Odd (m / 2) ∧ IsSquare (m / 2) then 1 else 0 := by
  classical
  rw [d2Z, Int.cast_sum]
  simp only [Int.cast_mul]
  rw [sum_zmod_two_involution (g := fun i => m - i)
    (fun i hi => Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
    (fun i hi => by have := Finset.mem_range.1 hi; omega)
    (fun i hi => by have := Finset.mem_range.1 hi; rw [Nat.sub_sub_self (by omega), mul_comm])]
  rcases Nat.even_or_odd m with he | ho
  · have hfil : (Finset.range (m + 1)).filter (fun i => m - i = i) = {m / 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      obtain ⟨j, rfl⟩ := he
      omega
    rw [hfil, Finset.sum_singleton, show m - m / 2 = m / 2 by obtain ⟨j, rfl⟩ := he; omega, tauZ_zmod_two]
    simp only [he, true_and]
    split_ifs <;> simp
  · have hfil : (Finset.range (m + 1)).filter (fun i => m - i = i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      obtain ⟨j, rfl⟩ := ho
      omega
    rw [hfil, Finset.sum_empty, if_neg (fun h => (Nat.not_even_iff_odd.2 ho) h.1)]

/-- **Frobenius mod 2: `Δ² ≡ Δ(q²)`**, that is `d₂(m) ≡ τ(m/2)` for even `m` and `d₂(m) ≡ 0` for odd `m`. -/
theorem d2Z_zmod_two_eq (m : ℕ) : ((d2Z m : ℤ) : ZMod 2) = if Even m then ((tauZ (m / 2) : ℤ) : ZMod 2) else 0 := by
  rw [d2Z_zmod_two, tauZ_zmod_two]
  by_cases he : Even m <;> simp [he]

/-- **`d₂(m)` is odd exactly when `m = 2k²` with `k` odd.** -/
theorem odd_d2Z_iff (m : ℕ) : Odd (d2Z m) ↔ ∃ k, Odd k ∧ m = 2 * k ^ 2 := by
  rw [← ZMod.intCast_eq_one_iff_odd, d2Z_zmod_two]
  constructor
  · intro h
    split_ifs at h with hc
    · obtain ⟨he, hodd, r, hr⟩ := hc
      have hro : Odd r := by
        rcases Nat.even_or_odd r with hre | hro
        · exact absurd (hr ▸ hodd) (Nat.not_odd_iff_even.2 (hre.mul_right r))
        · exact hro
      refine ⟨r, hro, ?_⟩
      obtain ⟨j, rfl⟩ := he
      have : j + j = 2 * ((j + j) / 2) := by omega
      rw [this, hr, sq]
    · exact absurd h (by decide)
  · rintro ⟨k, hk, rfl⟩
    have hm : 2 * k ^ 2 / 2 = k ^ 2 := by omega
    rw [if_pos ⟨⟨k ^ 2, by ring⟩, by rw [hm]; exact hk.pow, by rw [hm]; exact ⟨k, sq k⟩⟩]

/-- **`d₂(2k²) ≠ 0` for every odd `k`**: the Lehmer-type statement for `Δ²` holds on an infinite set, of density zero
(about `√(X/8)` values up to `X`). -/
theorem d2_two_mul_sq_ne_zero {k : ℕ} (hk : Odd k) : d2 (2 * k ^ 2) ≠ 0 := by
  rw [d2_eq_d2Z, Int.cast_ne_zero]
  intro h
  have ho := (odd_d2Z_iff _).2 ⟨k, hk, rfl⟩
  rw [h] at ho
  exact (Int.not_odd_iff_even.2 ⟨0, rfl⟩) ho

/-- **No shell `S_{2k²}`, `k` odd, of the Leech lattice is an isotropic 12-design.** -/
theorem not_isIsoDesign_twelve_two_mul_sq {k : ℕ} (hk : Odd k) : ¬ IsIsoDesign 12 (2 * k ^ 2) := by
  rw [isIsoDesign_twelve_iff]
  exact d2_two_mul_sq_ne_zero hk

open UpperHalfPlane in
open scoped MatrixGroups ModularForm in
/-- **The two eigenforms of weight 24 differ at every `q^{2k²}`, `k` odd.** -/
theorem eigen_ne_two_mul_sq {f g : CuspForm 𝒮ℒ 24} (hf1 : (qExpansion 1 f).coeff 1 = 1)
    (hg1 : (qExpansion 1 g).coeff 1 = 1) (hf2 : (qExpansion 1 f).coeff 2 = RH.Weight24.aPlus)
    (hg2 : (qExpansion 1 g).coeff 2 = RH.Weight24.aMinus) {k : ℕ} (hk : Odd k) :
    (qExpansion 1 f).coeff (2 * k ^ 2) ≠ (qExpansion 1 g).coeff (2 * k ^ 2) := fun h =>
  d2_two_mul_sq_ne_zero hk ((d2_eq_zero_iff_eigen hf1 hg1 hf2 hg2 _).2 h)

end Parity


/-! ## 6. `d₂` mod 23: Wilton squared, and the golden newform of level 23 -/

section Golden23

open RH.RamanujanBlock (tauZ)

/-- **Wilton's congruence for the integer `τ`**: `τ(n) ≡ a₂₃(n) (mod 23)` for every `n`, with `a₂₃` the coefficients of
`η(z) η(23z)` (`RH.LehmerClasses.tau_mod23`, and `τ(0) = a₂₃(0) = 0`). -/
theorem tauZ_sub_a23 (n : ℕ) : (23 : ℤ) ∣ tauZ n - RH.LehmerClasses.a23 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [RH.LehmerClasses.tauZ_zero, RH.LehmerClasses.a23, RH.LehmerClasses.etaEta23, RH.LehmerClasses.eulerProd]
  · have h := RH.LehmerClasses.tau_mod23 hn
    rwa [RH.LehmerClasses.tau_eq_tauZ hn] at h

/-- The coefficients of `η(z)² η(23z)²`: `Σ_{i ≤ m} a₂₃(i) a₂₃(m − i)`, Wilton squared. -/
def d2W (m : ℕ) : ℤ := ∑ i ∈ Finset.range (m + 1), RH.LehmerClasses.a23 i * RH.LehmerClasses.a23 (m - i)

/-- **`d₂(m) ≡ [qᵐ] η(z)² η(23z)² (mod 23)`** for every `m`. -/
theorem d2Z_mod23 (m : ℕ) : (23 : ℤ) ∣ d2Z m - d2W m := by
  rw [d2Z, d2W, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have e : tauZ i * tauZ (m - i) - RH.LehmerClasses.a23 i * RH.LehmerClasses.a23 (m - i) =
      (tauZ i - RH.LehmerClasses.a23 i) * tauZ (m - i) +
        RH.LehmerClasses.a23 i * (tauZ (m - i) - RH.LehmerClasses.a23 (m - i)) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left (tauZ_sub_a23 i) _) (dvd_mul_of_dvd_right (tauZ_sub_a23 (m - i)) _)

/-- `d₂(m)` as an integer, from the port's table: `1728² d₂(m) = table[m]` for `m < 50`. -/
theorem d2Z_mul_eq_table (m : ℕ) (hm : m < 50) :
    d2Z m * 1728 ^ 2 = SPPort.SpherePacking.Dim24.AppendixA.deltaHatSqCoeffsZ_table.getD m 0 := by
  have h := d2_table m hm
  rw [d2_eq_d2Z] at h
  have e : ((d2Z m * 1728 ^ 2 : ℤ) : ℂ) =
      ((SPPort.SpherePacking.Dim24.AppendixA.deltaHatSqCoeffsZ_table.getD m 0 : ℤ) : ℂ) := by
    push_cast
    rw [h]
    field_simp
    norm_num
  exact_mod_cast e

/-- **`d₂(m)` is, mod 23, the `λ`-coordinate of the golden newform of level 23**, for `m < 50`: with
`aₘ = xₘ + yₘ λ` (`λ² + λ − 1 = 0`) the coefficients of `RH.Euler23`, `23 ∣ d₂(m) − yₘ`. A kernel check of the two
tables, independent of `d2Z_mod23` (classically the `λ`-part `¼ (θ_P − θ_C)²` is `η(z)² η(23z)²`, by Hecke's identity,
open in the tree). -/
theorem d2Z_golden_lt_fifty (m : ℕ) (hm : m < 50) : (23 : ℤ) ∣ d2Z m - (RH.Euler23.a m).2 := by
  have key : ∀ m ∈ Finset.range 50, (23 : ℤ) ∣
      SPPort.SpherePacking.Dim24.AppendixA.deltaHatSqCoeffsZ_table.getD m 0 / 1728 ^ 2 - (RH.Euler23.a m).2 := by
    decide +kernel
  have e : d2Z m = SPPort.SpherePacking.Dim24.AppendixA.deltaHatSqCoeffsZ_table.getD m 0 / 1728 ^ 2 := by
    rw [← d2Z_mul_eq_table m hm, Int.mul_ediv_cancel _ (by norm_num)]
  rw [e]
  exact key m (Finset.mem_range.2 hm)

/-- **The Hecke polynomial at 2 of `S₂₄` is the golden polynomial mod 23**: `z² − 1080z − 20468736 = z² + z − 1` in
`ZMod 23` (irreducible there: `5` is not a square mod 23, so its roots, `540 ± 12√144169` and `(−1 ± √5)/2`, live in
`𝔽₅₂₉`). -/
theorem hecke_two_poly_golden_mod23 (z : ZMod 23) : z ^ 2 - 1080 * z - 20468736 = z ^ 2 + z - 1 := by
  have h1 : (1080 : ZMod 23) = -1 := by decide
  have h2 : (20468736 : ZMod 23) = 1 := by decide
  rw [h1, h2]
  ring

/-- The weight-24 Hecke field reduces to the golden field: `144169 ≡ 5`, and `24 ≡ 1`, mod 23. -/
theorem disc_golden_mod23 : (144169 : ZMod 23) = 5 ∧ (24 : ZMod 23) = 1 := by decide

/-- **`T₂` on the weight-24 forms and the Brandt matrix `B₂(23)` agree mod 23**: `B₂(23)` (`RH.MonsterFlip.brandt23`,
golden by `brandt23_golden`) is annihilated, over `ZMod 23`, by `(X − (1 + 2²³))(X² − 1080X − 20468736)`, the polynomial of
`T₂` on `M₂₄ = ℂE₂₄ ⊕ S₂₄` (`σ₂₃(2) = 1 + 2²³`, and the Hecke polynomial of `RH.Weight24.hecke_two_iff`). -/
theorem brandt23_weight24_mod23 :
    let B : Matrix (Fin 3) (Fin 3) (ZMod 23) := RH.MonsterFlip.brandt23.map (Int.castRingHom (ZMod 23))
    (B - (1 + 2 ^ 23 : ZMod 23) • 1) * (B * B - (1080 : ZMod 23) • B - (20468736 : ZMod 23) • 1) = 0 := by
  decide +kernel

end Golden23

end RH.LeechDesigns
