import Lake
open Lake DSL

/-! THE one pin of this workspace: Prove2me's default environment, Lean v4.33.1 / Mathlib 0df444a.
Every file verifies on the server exactly as it builds here. Change the pin only by a `bump/` branch. -/
package «rh» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Blueprint data generated from `@[blueprint]` annotations (hanwenzhu/LeanArchitect), tag matching the pin. -/
require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @ "v4.33.1"

/-- leanblueprint's declaration checker (`leanblueprint checkdecls`), pinned. -/
require checkdecls from git
  "https://github.com/PatrickMassot/checkdecls.git" @ "3d425859e73f"

/-- Mathlib last, so its dependency pins take precedence (Lake's advice). -/
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

/-- Prove2me workspace tactics (`p2m_exact_reverting`, `#p2m_type_eq`, namespace plumbing), verbatim from
anthropics/fermats-last-theorem `P2M/Util.lean` (Apache-2.0, see LICENSE.flt-tools). -/
lean_lib «P2M» where
  globs := #[.andSubmodules `P2M]

/-- Kernel-checked data from `compute/` (`decide`/`rfl` only). -/
lean_lib «Certificates» where
  globs := #[.andSubmodules `Certificates]

/-- Vendored source modules (Tom 2026-11-01: "yeah please here"): each plan module laid out at Gate A, compiled once,
minus the declarations frozen in Definitions/; a Solution may import it and point at the compiled theorem
(scripts/pipeline/vendor.py). -/
lean_lib «Vendor» where
  globs := #[.andSubmodules `Vendor]

/-- The front page: physics as one theorem, `RH.FrontPage.physics` (Tom 2027-01-01: "Yes, build it"). Built only when targeted. -/
lean_lib «Physics»

lean_lib «Definitions» where
  globs := #[.andSubmodules `Definitions]

/-- grh-compact's cone of `sphericalCompat_std` (lsernau/grh-lean @72fead10, `grh-compact/src`, Apache-2.0), under its own
module names `Lib.*`, repaired for this pin with `-- PORT:` lines (Tom 2026-12-13: the ports in their own libraries, built
only when targeted). Options are grh-compact's lakefile's. Notes: intake/raw/plans_2026-12-13/rho_delta/NOTES.md.
Since 2026-12-14 the whole proof (`New.*`, `Statements`; Tom: "copy it over the parts and just port it", "just fix the
errors"). Notes: intake/raw/plans_2026-12-14/grh_full_port/NOTES.md. -/
lean_lib «GrhCompact» where
  srcDir := "Ports/GrhCompact"
  globs := #[.submodules `Lib, .submodules `New, .one `Statements]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩,
    ⟨`maxHeartbeats, (4000000 : Nat)⟩]
  moreLeanArgs := #["--tstack=400000"]

/-- OpenAI's ERH proof (openai/math @0a7d702b, `lean/`, Apache-2.0), under its own module names `OAI.*`, repaired for
this pin with `-- PORT:` lines (Tom 2026-12-13: the ports in their own libraries, built only when targeted). Options are
theirs. Notes: intake/raw/plans_2026-12-12/openai_erh/port/NOTES.md. -/
lean_lib «OAIPort» where
  srcDir := "Ports/OpenaiErh"
  globs := #[.submodules `OAI]
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := #["--tstack=400000"]

/-- Alpöge–Anonymous–Claude project-zeros, the edition published with Sutherland's verification report
(math.mit.edu/~drew/alpoge-anon-claude/source/, `Arithmetic_part12of14.tar.gz`; Lean v4.34.1, Mathlib d13f23b7; no licence
file): the import cone of its proofs of Artin holomorphy, Dedekind's conjecture and ERH, under module names `AlpogeZeros.*`,
repaired for this pin with `-- PORT:` lines (Tom 2026-12-23: "Redo the port"), built only when targeted. Options are
project-zeros' lakefile's: `P` and `Statements` here, `Q` in `AlpogeZerosQ`. Notes:
intake/raw/plans_2026-12-23/alpoge_zeros_port/NOTES.md. -/
lean_lib «AlpogeZerosPort» where
  srcDir := "Ports/AlpogeZeros"
  globs := #[.one `AlpogeZeros.PortShim, .submodules `AlpogeZeros.Backport, .submodules `AlpogeZeros.P,
    .submodules `AlpogeZeros.Statements]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩]

/-- project-zeros' `Q` library, with its own options (`autoImplicit` and `relaxedAutoImplicit` on). -/
lean_lib «AlpogeZerosQ» where
  srcDir := "Ports/AlpogeZeros"
  globs := #[.submodules `AlpogeZeros.Q]
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, true⟩]

/-- Alpöge–Anonymous–Claude project-05, the same edition (`Arithmetic_part6of14`, `…part7of14`; Lean v4.34.1, Mathlib
d13f23b7; Apache-2.0, Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude): the import cone of
`iocLeB : UniformImpl` (P.M69823) and `uniformCondition_12 : UniformCondition_11` (P.M19069), 2,254 modules under module
names `AlpogeP05.*`, every declaration in `namespace AlpogeP05` (the release codes are project-zeros' too), repaired for
this pin with `-- PORT:` lines (Tom 2026-12-25: `LogMaxCondition_2`), built only when targeted. Options are project-05's
lakefile's: `P` here, `Q` in `AlpogeP05Q`. Notes: intake/raw/plans_2026-12-25/alpoge_p05_port/NOTES.md. -/
lean_lib «AlpogeP05Port» where
  srcDir := "Ports/AlpogeP05"
  globs := #[.submodules `AlpogeP05.Backport, .submodules `AlpogeP05.P]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩]

/-- project-05's `Q` library, with its own options (`autoImplicit` and `relaxedAutoImplicit` on). -/
lean_lib «AlpogeP05Q» where
  srcDir := "Ports/AlpogeP05"
  globs := #[.submodules `AlpogeP05.Q]
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, true⟩]

/-- OpenAI's Yang–Mills submission of 2026-10-28 (`intake/raw/yangmills_ym/submissions/openai-20261028/submission`; Lean
v4.32.0, Mathlib 81a5d257) and ym_gap (`intake/raw/ym_gap_wick_2026-12-14/YMGap`, latticedefect/ym_gap @8fa51115): the 43
modules the tree uses, the import cone of `RH.OpenaiLawBridge` and `ChallengeSpec`, under module names `OpenaiYm.*` and
`YmGapWick.*`, repaired for this pin with `-- PORT:` lines (Tom 2026-12-23: "Add the library"; cut to these 2026-12-24: "Start
the port cut"), built only when targeted. Options are the submission's lakefile's. Notes:
intake/raw/plans_2026-12-23/openai_ym_port/NOTES.md. -/
lean_lib «OpenaiYmPort» where
  srcDir := "Ports/OpenaiYm"
  globs := #[.submodules `OpenaiYm, .submodules `YmGapWick]
  leanOptions := #[⟨`maxHeartbeats, (0 : Nat)⟩, ⟨`maxRecDepth, (4096 : Nat)⟩]


/-- Levent Alpöge's tree (alpo.ge, 2026-11-20; the exact copy tamnd/riemann-lean @54f24d40, `lean/src`; Lean v4.33.1, Mathlib
0df444a, this pin; no licence file, copyright stays with the author, `Ports/AlpogeRow0b/NOTICE.md`): the import cone of the
statement of `UpperTheory.GalStar.Row0b` (`TypeConditions/WeightsConjBis`), of `UpperTheory.Zero.LLC.IsRecT`
(`LocalLanglands/IsRecTOfIsRec`) and of `UpperTheory.V.Af.FrobEig` (`BlochKatoSelmerVanishes`), with the Satake lemmas
`hasSatake_of_isSatVecGL`, `exists_hasSatGL_of_isIrreducible`, `isSatVecGL_of_mem_iSup` (Tom: "do it") and his proof
`GlobalTheory.automorphicFormsFiniteGL` (Tom: "Port the 1,336 files"), 4,986 modules under their own names, not the proof of `Row0b` (Tom 2026-12-27: "Port Row0b's statement only"). Options are the tree's lakefile's. Notes:
intake/raw/plans_2026-12-27/row0b_port/NOTES.md. -/
lean_lib «AlpogeRow0b» where
  srcDir := "Ports/AlpogeRow0b"
  globs := #[.submodules `Development, .submodules `Formalism, .submodules `GroundTheory, .submodules `Lemmata,
    .submodules `ReciprocityTheory]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩,
    ⟨`pp.unicode.fun, true⟩, ⟨`maxHeartbeats, (4000000 : Nat)⟩]
  moreLeanArgs := #["--tstack=400000"]

/-- AxiomMath's proof of the Weil conjectures (https://github.com/AxiomMath/Weil @ 27cdb20, Apache-2.0, Lean v4.34.0-rc2,
Mathlib 16edf57) with the cone of AxiomMath/Stacks @ 012108f it uses (Apache-2.0): the import cone of
`LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, 69 Weil and 20,434 Stacks modules under their own names, and 17
Mathlib modules newer than our pin as `WeilPortMathlib.*` shims (Tom 2026-12-27: "AxiomMath/Weil first", "Port the 980-file
Weil copy to discharge the tree's WeilConjecturesStatement"). Options are Stacks' and Weil's lakefiles'. Notes:
intake/raw/plans_2026-12-27/weil_port/NOTES.md. -/
lean_lib «AxiomWeil» where
  srcDir := "Ports/AxiomWeil"
  globs := #[.submodules `Weil, .submodules `StacksFrontier, .andSubmodules `StacksCore, .submodules `WeilPortMathlib]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩,
    ⟨`pp.unicode.fun, true⟩]

lean_lib «Theorems» where
  globs := #[.andSubmodules `Theorems]

@[default_target]
lean_lib «Solutions» where
  globs := #[.andSubmodules `Solutions]

/-- The axiom gate (Gate C): `#guard_msgs` on `#print axioms RH.riemann_hypothesis`. Fails until the root closes on the
three standard axioms; explicit target until then, then default. An executable, not a library, so that
`leanblueprint checkdecls` (which imports every library root) does not import it. -/
lean_exe «FinalCheck» where
  root := `FinalCheck
