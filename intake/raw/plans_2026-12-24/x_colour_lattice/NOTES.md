# x_colour_lattice (2026-12-24): one colour centre, one E8, one Eisenstein ring and one Hurwitz order across the folders, in Lean

Tom: "multiple agents to review the Riemann and Yang-Mills lean and look for areas that haven't been stitched together or
opens the ones that have been fixed and just go fix it. Go nuts."

The brief was `intake/raw/plans_2026-12-23/stitch_review/briefs/x_colour_lattice.json`: six candidates (X1-03, X1-06,
X1-08, X1-09, X1-11, Y3-13), five with the verdict keep and one with fix (X1-11), none dropped. All six are built, with
no sorry, together with the third copy of the rung recursion that the checker found under Y3-13. After a second check,
E8Models states construction A on the tree's subgroup `RH.E8Jitterbug.e8Int` instead of a copy of it, states the
isometry and the roots about one map `cAEquiv`, and adds the join of the two rational E8s and of the Kneser step of the
absolute shtuka to the jitterbug's `neighbour_roots`.

The Lean is in `Vendor/Whole/Dec24/ColourLattice/`, four modules, namespace `RH.ColourLattice`:
`Vendor.Whole.Dec24.ColourLattice.Centre`, `.E8Models`, `.Eisenstein`, `.Orders`.

## Centre (X1-03): the wall's clock and shift are a 't Hooft pair of the colour group

- `root_three`: `RH.ColourGlue.root 3 = RH.HeckeGauge.centreSU3`. `su3Torus_omega`: `RH.SU3Torus.ω = RH.HeckeGauge.centreSU3`.
  Joins the cube root of unity of the colour fluxes (CubeGlue), of the SU(3) torus (YangMillsTheta) and of the wall
  (FrontierDeSitter, through HeckeGauge's `centreSU3`).
- `clockSU`, `shiftSU`: `RH.WallFlux.clock` and `RH.WallFlux.shift` as elements of `StatementsV3.SUN 3` (with
  `clock_mem`, `shift_mem`: unitary, determinant 1).
- `clock_shift_centre`: `clockSU * shiftSU = RH.ColourGlue.centre 3 * (shiftSU * clockSU)`.
  `commutator_clock_shift`: `clockSU * shiftSU * clockSU⁻¹ * shiftSU⁻¹ = RH.ColourGlue.centre 3`.
  Joins `RH.WallFlux.clock_shift` (a matrix identity) to the centre of the group on which `RH.ColourGlue.Flux 3` are
  representations: the wall's face identifications are a 't Hooft twisted pair.
- `rep_commutator`: for a flux `r : RH.ColourGlue.Flux 3` with `RH.ColourGlue.Nality r n`, `r.rep` of that commutator is
  `centreSU3 ^ n • 1`. Joins the wall's twist to the triality of every colour flux.
- `quark_char_clock`, `quark_char_shift`: `(RH.ColourGlue.quark 3).char clockSU = 0` and the same for `shiftSU`.
- `coe_centre_pow`: the matrix of `centre 3 ^ m` is `centreSU3 ^ m • 1`. `wilson_int`: for `m : ℤ`,
  `RH.WallFlux.wilson m` is the matrix of `centre 3 ^ (m % 3).toNat`.
- `wilson_nat`: for `m : ℕ`, `RH.WallFlux.wilson m` is the matrix of `centre 3 ^ m`. This is the proposal's `wilson_nat`;
  it follows from `wilson_int` and `RH.ColourGlue.centre_pow` (`centre N ^ N = 1`), through Mathlib's `pow_eq_pow_mod`.
- `flat_wilson_iff`: `shift * wilson a = wilson a * shift` exactly when `wilson a` is the matrix of `centre 3 ^ m` for some
  `m < 3`. Joins `RH.WallFlux.wilson_commute_iff` (flat lines have integer `a`) to the centre of `SUN 3`. It is an iff over
  all real `a`; for an integer `a` it gives some `m < 3` and does not say which, so it does not imply `wilson_nat`.
- `root_two`: `RH.ColourGlue.root 2 = -1`. `oneBox_negOne_eq_centre`: `RH.OneBox.negOne = RH.ColourGlue.centre 2`.
  `concreteHaar_negOne_eq_centre`: `YMIRBasin.ConcreteHaar.negOne = RH.ColourGlue.centre 2`.
  `genusZ_eq_centre`: `RH.YangMillsTheta.genusZ β g n tw = RH.YangMillsTheta.surface β g n (RH.ColourGlue.centre 2 ^ tw.val)`.
  `rep_negOne`: a flux of `SU(2)` with 2-ality `n` sends `RH.OneBox.negOne` to `(-1) ^ n • 1`.
  Joins the four-dimensional box twist (OneBox) and the twisted genus sector (YangMillsTheta, through Seth's ConcreteHaarSU2)
  to the colour centre of CubeGlue.

## E8Models (X1-06): construction A of the code is the doubled E8, and the two rational E8s are one

- `inE8Dbl_iff_isE8`: `RH.GluedGenus.InE8Dbl x ↔ RH.E8Absorption.IsE8 x` (Iff.rfl). `inE8_iff_inE8Dbl`:
  `RH.Thesis.PackingE8.InE8 x ↔ RH.GluedGenus.InE8Dbl x` (Iff.rfl). `e8RootsDbl_eq`:
  `RH.GluedGenus.e8RootsDbl = RH.Thesis.PackingE8.e8RootsDbl` (rfl). The three doubled-coordinate E8 predicates and their
  root sets are one.
- The doubled E8 as a subgroup of `ℤ⁸` is the tree's `RH.E8Jitterbug.e8Int`
  (`Vendor/Whole/Dec18/TurokCmHartnollMp/E8Jitterbug.lean:573`, carrier `{x | InE8 x}`); the module imports it and defines
  no subgroup of its own. `mem_e8Int_iff`: `x ∈ RH.E8Jitterbug.e8Int ↔ RH.GluedGenus.InE8Dbl x` (Iff.rfl).
- `Φ_add`, `dot_Φ`: `RH.E8Absorption.Φ` is additive and `Φ c ⬝ᵥ Φ c' = 4 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c'))`.
  `phiEquiv`: `Φ` as an additive isomorphism `(Fin 8 → ℤ) ≃+ RH.E8Jitterbug.e8Int` (inverse `Ψ`).
- `cAEquiv`: one definition, `RH.OpenAIERH.Tensor.cA ≃+ RH.E8Jitterbug.e8Int`, the inverse of the isometry that
  `RH.OpenAIERH.Tensor.constructionA_e8` gives (by `Classical.choose`) followed by `phiEquiv`. Both theorems below are about
  this one map:
  `cAEquiv_dot`: `cAEquiv y ⬝ᵥ cAEquiv y' = 2 * (y ⬝ᵥ y')`.
  `cA_roots`: `y ⬝ᵥ y = 4 ↔ cAEquiv y ∈ RH.GluedGenus.e8RootsDbl`.
  `cA_doubled` puts the two under one existential: there is `f : cA ≃+ e8Int` with `f y ⬝ᵥ f y' = 2 * (y ⬝ᵥ y')` for all
  `y, y'` and `y ⬝ᵥ y = 4 ↔ f y ∈ e8RootsDbl` for all `y` (the witness is `cAEquiv`).
  Joins the code E8 of `RH.OpenAIERH.Tensor.constructionA_e8` (behind `RH.AbsoluteShtuka.e8`) to the doubled E8
  `RH.E8Jitterbug.e8Int` of the Kneser steps and of `RH.GluedGenus` (tetracode, WallFlux, designs). The proposal asked for
  an `Equiv`; this is an additive isomorphism.
- `card_cA_roots`: `Nat.card {y : cA // y ⬝ᵥ y = 4} = 240`. The norm-4 vectors of construction A are the 240 roots that
  `RH.ColourGlue.roots_states` reads as colour states (uses `RH.ColourGlue.mem_e8RootsDbl` and
  `RH.Thesis.PackingE8.e8RootsDbl_card`).
- The two rational E8s, the join the checker named: `RH.AbsoluteShtuka.e8 = cA.map castVec` with `½ x · y`
  (`RH.AbsoluteShtuka.halfDot 8`, the lattice of `RH.AbsoluteShtuka.e8Kneser` and `e8Shtuka`) and
  `RH.E8Jitterbug.e8Q = e8Int.map castVec` with `¼ x · y` (`RH.E8Jitterbug.quarterDot`, the lattice of
  `RH.E8Jitterbug.neighbour_roots` and `jitter_eq`).
  `twoInto`, `twoMap` (`u ↦ cAEquiv (2u)`, with `twoMap_dot`: `twoMap u ⬝ᵥ twoMap u' = 8 * (u ⬝ᵥ u')`), `isoCol`, `isoLin`
  (the `ℚ`-linear map with columns `½ cAEquiv (2 eᵢ)`), `isoLin_castVec_int`, `quarterDot_isoLin_int`, `castVec_single`,
  `quarterDot_isoLin`, `isoLin_injective` are the steps.
  `e8Iso`: a `ℚ`-linear automorphism of `ℚ⁸` (`LinearEquiv.ofInjectiveEndo isoLin`).
  `quarterDot_e8Iso`: `quarterDot (e8Iso x) (e8Iso x') = halfDot 8 x x'` for all `x, x' : ℚ⁸`.
  `e8Iso_castVec`: `e8Iso (castVec 8 y) = castVec 8 (cAEquiv y)` for `y ∈ cA`.
  `map_e8_eq_e8Q`: `RH.AbsoluteShtuka.e8.map e8Iso = RH.E8Jitterbug.e8Q`.
- Kneser data along an isometry: `kneserMap g hg K` carries a `RH.AbsoluteShtuka.KneserData B` along a linear equivalence
  `g` with `B' (g x) (g x') = B x x'` to a `KneserData B'` (lattice `K.L.map g`, same `p`, vectors `g K.v`, `g K.y`).
  `kneserMap_L'`: its neighbour is `K.L'.map g`.
- `e8KneserQ p hp := kneserMap e8Iso quarterDot_e8Iso (RH.AbsoluteShtuka.e8Kneser p hp)`, a `KneserData quarterDot` with
  `e8KneserQ_L`: lattice `RH.E8Jitterbug.e8Q`, and `e8KneserQ_v`: vector `castVec 8 (e8V0 p)`, where
  `e8V0 p = cAEquiv (RH.AbsoluteShtuka.e8V p)`.
- `e8Kneser_roots`: for an odd prime `p` (`[Fact p.Prime]`, `p ≠ 2`) and `w : ℚ⁸` with `halfDot 8 w w = 2`,
  `w ∈ (RH.AbsoluteShtuka.e8Kneser p _).L'` exactly when `e8Iso w = castVec 8 r` for some
  `r ∈ RH.E8Jitterbug.oldRoots (red p (e8V0 p))`, or `e8Iso w = p⁻¹ • castVec 8 z` for some
  `z ∈ RH.E8Jitterbug.newRoots (red p (e8V0 p))`. Joins the Kneser step of the absolute shtuka (`RH.AbsoluteShtuka.e8Kneser`,
  behind `e8Shtuka`) to `RH.E8Jitterbug.neighbour_roots`, which until now had no Kneser datum it was applied to (searched
  `e8Kneser`, `neighbour_roots`, `KneserData quarterDot` over every `*.lean`: `neighbour_roots` appears only in its own file
  and in `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/Axioms.lean`).

## Eisenstein (X1-08, X1-09): the colour states are the units of ℤ[ω], and the Bianchi order is 𝓞(ℚ(ζ₃))

`K` is any field with `[NumberField K] [IsCyclotomicExtension {3} ℚ K]`; `eps`, `pt`, `z`, `bas` are those of
`RH.EisensteinCount`.

- `eps_pow_zero'` … `eps_pow_five`, `unitPt`, `eps_pow_eq`: `εᵏ = pt K m n` for the six listed `(m, n)`.
- `card_units`: `Nat.card (𝓞 K)ˣ = 6` (from `RH.EisensteinCount.unit_eq_eps_pow`).
- `quad_eq_norm`: `RH.ColourGlue.quad w = Algebra.norm ℤ (pt K w.1 w.2)`. Joins TetracodeRoots' norm form to
  `RH.EisensteinCount.norm_pt`.
- `states_one`, `states_two`: the explicit Finsets of `RH.ColourGlue.states 1` and `states 2`.
- `quark_states_iff`: `w ∈ states 1 ↔ ∃ k < 3, pt K w.1 w.2 = eps K ^ (2 * k)`.
  `antiquark_states_iff`: `w ∈ states 2 ↔ ∃ k < 3, pt K w.1 w.2 = -eps K ^ (2 * k)`.
  `charged_states_iff_unit`: `(∃ a : ZMod 3, a ≠ 0 ∧ w ∈ states a) ↔ IsUnit (pt K w.1 w.2)`.
  Joins CubeGlue's states of `3` and `3̄` in each A2 slot of E8 to the units of the SU(3) torus's ring. With
  `RH.ColourGlue.roots_states` (which needs a nonzero tetracode word, `h0 : w ≠ 0`), the 27 roots of a nonzero word are the
  choices of a unit in each of the word's three charged slots; its neutral slot holds `(0, 0)`, and `pt K 0 0 = 0` is not a
  unit. The zero word has 24 roots (`RH.ColourGlue.card_rootsOf_zero`), the roots of the four copies of `A₂`, and this
  theorem says nothing about them.
- `pt_sub_mem_span`: `pt K m n - ((m - n : ℤ) : 𝓞 K) ∈ Ideal.span {1 - z K}`. `colour_residue`: for `w ∈ states a` there is
  `c : ℤ` with `(c : ZMod 3) = a` and `pt K w.1 w.2 - c ∈ Ideal.span {1 - z K}`. The triality label of a state is its residue
  modulo `1 − ζ₃`. (An addition beyond the brief.)
- `eisFun`, `eisEmbed`: a new ring map `𝓞 K →+* ℍ[ℝ]`, built from the coordinates of `bas K`
  (`c₀ + c₁ζ₃ ↦ qmk (c₀ − c₁/2) (c₁/2) (c₁/2) (c₁/2)`); `pt_mul`, `pt_add` are its multiplication and addition laws in the
  `pt` coordinates. `eisEmbed_pt`: `eisEmbed K (pt K m n) = qmk (m + n/2) (n/2) (n/2) (n/2)`.
  `eisEmbed_z`: `eisEmbed K (z K) = qmk (-1/2) (1/2) (1/2) (1/2)`, the `ω` of `RH.QuaternionRung.omega_mem`.
  `eisEmbed_injective`.
- `eisEmbed_range`: `(eisEmbed K).range = RH.QuaternionRung.eisenstein`. Joins the Eisenstein order of the Bianchi Hecke
  operators (HartnollAdelic BianchiHecke) to `𝓞(ℚ(ζ₃))` of the SU(3) torus (YangMillsTheta EisensteinCount).
- `normSq_eisEmbed`: `Quaternion.normSq (eisEmbed K x) = (Algebra.norm ℤ x : ℝ)`.
- `castQ_fluxOmega`: `RH.QuaternionRung.castQ RH.FluxQuantumNumbers.omega = eisEmbed K (eps K)`. The vacuum fluxes'
  `ω = hurwitzEmbed (rep 2) = ½(1 + i + j + k)` (checked in the Lean: `rep 2 = ![0, 0, 0, 1]`) is the image of `ε = 1 + ζ₃`.
- `norm_nonneg'`: `0 ≤ Algebra.norm ℤ x`. `card_norm_eq`: for `1 ≤ n`,
  `Nat.card {x : 𝓞 K // Algebra.norm ℤ x = n} = 6 * Nat.card {I : Ideal (𝓞 K) // absNorm I = n}` (bijection with
  ideals × units, by `IsCyclotomicExtension.Rat.three_pid`).
- `ncard_eisenstein_norm`: for `1 ≤ n`,
  `Set.ncard {x : ℍ[ℝ] | x ∈ RH.QuaternionRung.eisenstein ∧ Quaternion.normSq x = n} = 6 * Nat.card {I : Ideal (𝓞 K) // absNorm I = n}`.
  The proposal's "substantial follow-up": the elements of each norm of the Bianchi order are counted by the ideals of
  `RH.EisensteinCount.card_ideals_eq`, as HurwitzCount does for the Hurwitz order.

Searched before calling `eisEmbed` new: `→+* ℍ[ℝ]`, `eisenstein.*range`, `eisEmbedding` over every `*.lean`. The only
`eisEmbedding` is in `intake/raw/research/scratchpads/*` (OpenAI bridge), a complex embedding (`‖eisEmbedding u‖`), not a map
into the quaternions; the only ring map into `ℍ[ℝ]` in the tree is `RH.QuaternionRung.castQ`.

## Orders (X1-11 with the checker's fix, Y3-13): one Hurwitz order, one rung recursion

- `hurwitzOrder_eq_hurwitzQ`: `(RH.CdBalance.hurwitzOrder : Set ℍ[ℚ, -1, -1]) = (RH.QuaternionRung.hurwitzQ : Set ℍ[ℚ])`
  (`Set.ext fun _ => Iff.rfl`: `ofH` is the identity and both carriers are `DesertOctavian.V172.IsHurwitz`).
  `hur_eq_hurwitzOrder`: `(RH.DLadder.Four.Hur : Set ℍ[ℚ]) = RH.CdBalance.hurwitzOrder`.
  Joins DeuringBridge's prime 2 (CdBalance's maximal, one-class Hurwitz order) to the Hecke operators of SL2(H) on ℍ⁵
  (QuaternionRung) and to DLadder.Four's Jacobi count.
- `hurwitzQ_isMaximalOrder`: `∃ Λ : Submodule ℤ ℍ[ℚ, -1, -1], QuaternionAlgebra.IsMaximalOrder Λ ∧ (Λ : Set _) = hurwitzQ`,
  stated as the checker corrected it (the proposal's `restrictScalars` term was not valid Lean).
- `ncard_hurwitzQ_norm_prime`: for an odd prime `p`,
  `Set.ncard {x : ℍ[ℚ] | x ∈ RH.QuaternionRung.hurwitzQ ∧ Quaternion.normSq x = p} = 24 * (p + 1)` (transported from
  `RH.QuaternionRung.ncard_norm_prime` along `castQ`).
- `ncard_hurwitzOrder_nrd_prime`: for an odd prime `p`,
  `Set.ncard {x : ℍ[ℚ, -1, -1] | x ∈ RH.CdBalance.hurwitzOrder ∧ QuaternionAlgebra.nrd x = p} = 24 * (p + 1)`: the same count
  in CdBalance's order with the reduced norm `QuaternionAlgebra.nrd` that `RH.CdBalance` uses (by
  `RH.CdBalance.nrd_toH`). This is the proposal's
  `ncard_hurwitzOrder_norm_prime` in the order's own norm, which avoids the membership clash the checker named.
- `ihPow_eq_dk`: `RH.BrandtLoops.ihPow q lam m = RH.IcosianTower.dk lam q m` for every `m`.
  `icosianTower_dk_eq`: `RH.IcosianTower.dk lam q m = RH.ExponentEveryLevel.dk lam q m` over every commutative ring (the third
  copy the checker found). `ihPow_eq_exponentEveryLevel_dk`: `ihPow q lam m = RH.ExponentEveryLevel.dk lam q m`.
  `icosianTower_pw_eq`: `RH.IcosianTower.pw a b k = RH.ExponentLadder.pw a b k` (rfl). Joins the Ihara cycle weights of a
  Brandt mode (used by `brandt167_ihara` and TensorLoops) to the icosian tower's rungs (TowerDilation) and the exponent
  ladder's rungs; `ihPow_roots`/`pw_eq_dk` and `ihPow_cos`/`dk_cos` are now one statement each.

## Not built

Nothing in the brief was left out. `checker_missed_notes` was empty; the extra item in the Y3-13 check (the third `dk`) is
built.

## Something the main session should know

Every module that imports `Vendor.Whole.Dec16.ShtukaRH.ShtukaRH` (here through `RH.EisensteinCount`) imports `New.Main` of
the grh-compact port, whose `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:68-71` makes `Classical.propDecidable`
(priority low) and `Classical.decEq` (priority 101) global instances and lowers `instDecidableEqProd`, `instDecidableEqFin`,
`ZMod.decidableEq` and others to priority 20. After that import `decide` fails on `ZMod 3` and `Fin 6` statements, and a
Finset literal of `ℤ × ℤ` is built with `Classical.decEq`, so it is not definitionally the same as TetracodeRoots'
`states` (found with `#synth DecidableEq (ZMod 3)` in `scratch/Synth.lean`: it returns `Classical.decEq (ZMod 3)`).
`Eisenstein.lean` erases the two classical instances for itself (`attribute [-instance] Classical.decEq
Classical.propDecidable`), which is local to that file. No file outside this folder was edited.

E8Models now imports `Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug` (for `e8Int`, `e8Q`, `quarterDot` and
`neighbour_roots`), which imports all of Mathlib, `RH.AbsoluteShtuka` and `RH.HurwitzShtuka`; the declarations `e8Dbl` and
`mem_e8Dbl` are gone, and `phiEquiv`, `cA_doubled`, `cA_roots`, `card_cA_roots` are stated on `RH.E8Jitterbug.e8Int`. No
other module in this folder used them.

## Memory and time

The imports of all four files together peak at 7.7 GB (`scratch/Imports.lean`, 8 s, with E8Models' new import
`Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug`, which imports all of Mathlib, AbsoluteShtuka and HurwitzShtuka); the
imports of E8Models alone peak at 7.0 GB (`scratch/ImportsE8Models.lean`, 12 s).
`lake env lean` per file: Centre 6.4 GB, 4 s; E8Models 7.1 GB, 11 s; Eisenstein 7.9 GB, 34 s; Orders 7.1 GB, 29 s.
`lake build` per module (every dependency was already built; a `--no-build` dry run listed only the module itself):
Centre 19 s (peak 6.7 GB), E8Models 15 s (7.6 GB, on the rebuild after the checker's corrections), Eisenstein 36 s
(7.9 GB; 25 s and 8.5 GB on the rebuild after its docstrings were corrected), Orders 12 s (7.5 GB). After the third check
(`wilson_nat` added to Centre, one docstring each in Eisenstein and Orders corrected): `lake env lean` on Centre 6.4 GB,
11 s; `lake build` Centre 17 s (6.6 GB), Eisenstein 24 s (8.5 GB), Orders 17 s (7.5 GB), each with only that module out of
date. `Axioms.lean`: 19 s, 7.9 GB. The highest peak was 8.5 GB.

## How to check

`lake env lean intake/raw/plans_2026-12-24/x_colour_lattice/Axioms.lean` (here run through
`sh intake/raw/plans_2026-12-23/stitch_review/tools/admit.sh 12 12000 900 …`); the output is `axioms.out`, one
`#print axioms` line per theorem and definition of the four modules (104 lines). 101 lines show
`[propext, Classical.choice, Quot.sound]`; `unitPt` and `icosianTower_dk_eq` show `[propext]`; `icosianTower_pw_eq` depends
on no axioms.
