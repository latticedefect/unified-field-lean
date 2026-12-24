# FLT inputs as theorems of this tree (2026-12-23)

Task: turn the propositions `RHIntake.FLTInputs.<Stem>` into theorems from what is on disk.

**Where the Lean is.** `Vendor/Whole/Dec23/FltInputs/`, namespace `RH.FltInputs`:

- `ResidueFields.lean`: residue fields algebraically closed; residue fields algebraic over `ZMod p`.
- `FrobeniusPlace.lean`: a place over each prime with a Frobenius, through grh-compact.
- `CorrespondenceSingle.lean`: the correspondence of a point divisor.
- `DegeneracyIntegral.lean`: both degeneracy maps integral, through `Vendor/FLT`'s modular polynomial. Also the door
  `ringHom_isIntegral_of_adjoin`.
- `PrincipalRoof.lean`: principal divisors on the degeneracy curve, through `Vendor/FLT`'s separability of `j(q^m)` and
  `Vendor/P2M`'s `hasPrincipalDivisors_of_transcendental_of_isSeparable`.
- `EichlerTower.lean` (Tom: "Build it", "should build all 3 with agents"): `eichlerCorrespondence_ss`, Eichler's correspondence
  (`RH.EsTower.EichlerCorrespondence`) for the supersingular family at every odd prime level, from `|λ| ≤ 2√2` of
  `Levels.flt_site_sq_le_four` and the tree's `RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan`
  (`Vendor/Whole/Nov07/EichlerFromRamanujan.lean`, which also gives `esWeilDatum_of_bound`, a two-dimensional datum);
  and `EsTower.ramanujan_of_eichler`, `pencil_of_eichler`, `lap_gap_of_eichler` with both their hypotheses supplied: the
  bound `|λ| ≤ 2√ℓ`, the pencil bound and the Laplacian gap `ℓ + 1 − 2√ℓ` of the supersingular Brandt walk at every odd
  prime level. As the tree states it, `EichlerCorrespondence` asks only for some `ESWeilDatum` with the eigenvalue, so it is
  the Ramanujan bound; its docstring in `Definitions/Def_RH_Tower_EsTower.lean` still calls it not in Lean.
- `DeuringDescent.lean`: `deuringFrobenius : RH.OggShtuka.DeuringFrobenius` with no hypothesis — over every algebraically
  closed `κ` of characteristic `p`, a supersingular curve has `j^p = j` exactly when its endomorphism ring has a square
  root of `−p`. The descent: `j(X) ∈ 𝔽_{p²}`, a model `W` over a finite field with that `j` on which Frobenius is a scalar
  (`exists_frobenius_model`), all its endomorphisms defined over that field (the Fermat tree's
  `rationalEndSubring_baseChange_eq_of_frobenius_eq_smul`), the square root carried between `𝔽̄_p` and `κ`
  (`exists_mul_self_eq_neg_iff`) and across the variable change to `X`, and `deuringFrobenius_every_prime` over `𝔽̄_p`.
- `OggDeuringEnd.lean`: `OggShtuka.oggRings_of_deuring_of_ogg` and `OggShtuka.monster_of_containsSqrtNeg_of_ogg`, the two
  theorems that take `DeuringEnd`, with it and `DeuringEvery` supplied; they keep `OggCurves` and `DeuringFrobenius`. (The
  tree already had `OggRings` from `OggCurves` alone: `HeckeMatchLevelOne.oggRings_of_curves`.)
  Written by three agents, each in its own file; rebuilt and axioms rerun here.
- `OggFrobenius.lean` (Tom: "Feed it in"): the six theorems that take `DeuringFrobenius`, with `RH.FltInputs.deuringFrobenius`
  and the other proved inputs supplied: `OggShtuka.j_frob_iff_containsSqrtNeg` (for a supersingular curve matched with an
  order `Λ`, `j^p = j` exactly when `Λ` contains `√−p`, with no hypothesis), `OggShtuka.ogg_rings_curve` (keeps `OggRings`),
  and `containsSqrtNeg_of_monster_of_curves`, `monster_of_containsSqrtNeg_of_curves`, `oggRings_of_deuring_of_curves`,
  `oggRings_of_flt_of_curves` (each keeps only `OggCurves`). So Ogg's statement in the rings, `OggRings`, and both its
  directions rest on `OggCurves` alone.
- `IharaEveryLevel.lean` (Tom: "did we get ruelle as well?", "Write it"): `RH.FltInputs.ihara_rh_every_level`, Ihara's
  Riemann hypothesis for the supersingular 2-isogeny graph at every odd prime level: for a mass-zero eigenvector of `B(2)` of
  level 1 mod `p` with eigenvalue `λ`, every root `u` of `2u² − λu + 1` has `|u|² = 1/2`. It is the Ruelle route's
  `RH.ConnectRuelle.ihara_rh_of_leeYang_site` fed `λ² ≤ 8` from `Levels.flt_site_sq_le_four` (through `ramanujan_iff_site`);
  the record had it at level 167 only (`brandt167_ihara_rh_via_site`).
- `Applied.lean` (Tom: "Apply them"): the theorems of the tree that take FLT inputs as their first hypotheses, with those
  hypotheses supplied: 44 of them, each `RH.FltInputs.<namespace>.<name> : type_of% (@T p₁ … p_k) := @T p₁ … p_k`, so its
  statement is exactly `T`'s with the k inputs removed, and `fltLevelInputs`, the eleven-field bundle
  `RH.FLTRamanujan.Levels.FLTLevelInputs`. Among them: `Levels.rh_of_flt_sites`, `Levels.rh_of_flt_sites_vitali`,
  `Levels.rh_of_flt_banach`, `Levels.flt_site_sq_le_four`, `BrandtRamanujan.brandt_ramanujan_of_flt`,
  `GluedGenus.ramanujan_ssGenus`, `ShtukaRungs.shtuka_rungs`, `CdBalance.cd_ss_shtuka_ramanujan`, the `CdData` instances at
  levels 2, 3, 5, 7, 13, `DeepEveryLevel.deepRH_every_level`, `ExponentEveryLevel.rung_every_level`,
  `ThetaLifts.theta_bound_every_level`, and the Deuring theorems of `RH.OggShtuka` (`deuring_both_ways`, `deuringEnd_every_prime`,
  `deuringFrobenius_every_prime`, …). The list came from Lean: every theorem whose type mentions an `RHIntake.FLTInputs`
  proposition, `RH.OggShtuka.DeuringEvery` or `FLTLevelInputs`, with the position of each such binder. Not written: the
  `RH.KroneckerFill` and `Theorems/` copies of the same theorems, the two `RH.MixedEichlerShimura` routes to Eichler–Shimura
  through `SpecialFibreData`, and the 15 whose input binders are not first, which are in `AppliedInner.lean`. Built with
  `scripts/memguard.sh` (floor 5 GB, at most 12 GB for one Lean process): 88 s, 9.1 GB at most.
- `AppliedInner.lean`: the 15 theorems whose FLT inputs come after other hypotheses (the Ogg and `HeckeMatchLevelOne`
  statements, with `OggCurves`, `DeuringFrobenius` or the field `κ` first; the `CdData` doors `cd_ss_shtuka_ramanujan_of_matching`,
  `…_of_matching_definite`, `…_of_deuring`, `…_of_deuring_definite`, whose Čerednik–Drinfeld or Deuring input comes after the
  curve and the order). Each restates only the hypotheses before its last input, as Lean prints them, and takes the rest of
  its statement from `type_of% (@T …)`. A first version restated the whole statements and its build ran the machine out of
  memory; this one built in 36 s, 8.8 GB at most.
- `EveryLevel.lean`: `RH.FltInputs.ramanujan_every_level`, which is `RH.FLTRamanujan.Levels.ramanujan_every_level_vendored`
  with its nineteen FLT inputs supplied by the theorems here: for every prime `p`, a place `A` of `ℚ̄` over `p` and a prime
  `ℓ ≠ p` with both degeneracy maps of level 1 integral, a half-step family on the supersingular places of level 1 with the
  transposed supersingular Hecke matrix as counts and the inverse widths as masses satisfies the Ramanujan bound
  `Σ mᵢ (Σⱼ cᵢⱼ uⱼ)² ≤ 4ℓ Σ mᵢ uᵢ²` on observables of weighted sum zero. No FLT hypothesis.
- `FromFlt.lean`: supersingular places finite and nonempty, their widths at least 1, Galois commuting with Hecke on
  `J₀(N)`, the Hecke operators on `J₀(N)` commuting, the `q`-expansion function field of `Γ₀(M)`, reduction mod `ℓ`
  carrying a Frobenius at `ℓ` to the Frobenius mod `ℓ`, the reduction inputs mod `ℓ` and injectivity on prime-to-`ℓ` torsion,
  the two width balances, Deuring (every maximal order is an endomorphism ring), the Čerednik–Drinfeld matching,
  Eichler–Shimura on `J₀(N)`, Weil for the curve mod `p` and the toric part of `J₀` at `p`, each the Fermat tree's
  own theorem, built in `Vendor/FLT` from the fetched closure.

`Axioms.lean` prints the axioms of each theorem and checks that each has exactly its input's type; the output is in
`axioms.out`. The modules are in `Vendor.lean`.

**Which doors these feed.** Each of the 23 inputs is a hypothesis of the same theorems as before (`dag/plans/2026-12-23_missing_joins.md` §1);
those theorems are not restated here.

**What is open.** `MISSING.md`, per input.

**The proofs of the 16 open inputs, fetched** (Tom: "Fetch them"): 7,419 files of their closure, from the pinned Fermat repository,
in `.lake/flt_fetch/src/`, with the 1,192 already in `Vendor/FLT` and `Vendor/P2M` not fetched again (`MISSING.md`, last section).
They are laid out in `Vendor/FLT` by `tools/layout.py` and built input by input by `tools/build.py` (Tom: "Build them"); the
repairs are in `flt_ports.json` and listed in `MISSING.md`, last section. The files were scanned by machine, not read end to end;
a theorem from them is used only once `#print axioms` shows it on the standard axioms.

`scratch/t1.lean`–`t5.lean` are the probes the modules were written from. They compile, with no `sorry`.
