# The bridge from OpenAI's cusps to constantterm/gln's cuspidal representations

Tom, 2027-01-01: "do the bridge". Started the same day.

## What it buys
The tree already has `RamanujanPetersson` from constantterm/gln's accepted statements (`RH.GLnGalois.ramanujanPetersson_of_representation`). The bridge adds what OpenAI's named statements (`Vendor/Whole/Jan01/OpenAILanglands/`) say and gln's do not:
- zeros on the line for Rankin–Selberg products of the waves, ψ ⊗ ψ and `Sym^m ψ × Sym^n ψ'` included (`GrandRiemannHypothesisStatement`, `self_pair`, `pair`);
- temperedness at the real place, Selberg's ¼ in OpenAI's form, for every cusp that gln produces (`GeneralizedRamanujanStatement`, `tempered_at_infinity`).

## The two sides
- OpenAI (`Jan01/OpenAIGalois/GRDefs.lean`): `Completions F` (abstract completions with dense embeddings and fixed norms), `Adeles C` (restricted product), `Atlas C n` with `Sound`, `Atlas.Cusp π` for a Hilbert representation `π` of `GL_n(Adeles C)` embedded isometrically in cuspidal `L²`, `Atlas.SatakeMatch π v roots` through a local unitary component and the Hecke cells `Satake.Cell`.
- gln (`Dec29/GLnGalois/Statement.lean`): `Ad F = AdeleRing (𝓞 F) F`, `G F n = GL (Fin n) (Ad F)`, `IsCuspForm`, `CuspidalRep` (a set of cusp forms closed under `generated`), `Sat v φ a` through the double cosets `KO·diag(ϖ,…,ϖ,1,…,1)·KO`, `CuspidalRep.roots` through local L-factors.
- OpenAI's statements say `∃ C A, …`: the bridge must work for an arbitrary `C` and `A` satisfying their axioms.

## Parts
- **B1. Completions.** For every `C : Completions F` and place `v`, a field isomorphism `C.K v ≃+* v.adicCompletion F` (finite) / the real or complex completion (infinite), commuting with the embeddings of `F`, with `‖e x‖ = ‖x‖ ^ c` for a constant `c > 0`. From density, completeness and the norm condition (`AbstractCompletion`).
- **B2. Adeles and `GL_n`.** From B1 and `Sound.uniformizer`, `Sound.integral`: the integers match, `Adeles C ≃+* Ad F` (restricted products), hence `MGL n (Adeles C) ≃* G F n`, continuous both ways, sending `A.rational` to gln's rational points, `A.single v` to `finitePlaceEmbedding v`, `A.K v` to `KO v n`.
- **B3. Hecke cells.** For a finite place, the sum over `Satake.Cell n (C.K v) r` of `σ.ρ W.rep` and gln's `hecke v (blockScalarDiagonal r ϖ)` are the same operator after B1–B2: the cells are a set of representatives for `KO·diag(ϖ^r, 1^{n−r})·KO / KO`. Both normalise by `√q^{r(n−r)}`.
- **B4. Cusps.** From a gln `CuspidalRep ℚ` of rank `n`, the `L²`-closure of its vectors on `A.space` is a `HilbRep` of `MGL n (Adeles C)` that is `Atlas.Cusp`.
- **B5. Components and Satake.** At an unramified place, an OpenAI `Component` with `Hecke` roots equal to `π.roots v`; needs uniqueness of the spherical vector (Gelfand pair) and gln's roots equal to the Hecke roots of its spherical forms.
- **B6. Assembly.** For the waves: `GrandRiemannHypothesisStatement` + bridge ⇒ zeros on the line for Rankin–Selberg products of waves and their symmetric powers; `GeneralizedRamanujanStatement` + bridge ⇒ temperedness at infinity for gln's cusps.

## Order
B1, B2, B3 in parallel (independent), then B4, B5, then B6. Folder `Vendor/Whole/Jan01/CuspBridge/`, namespace `RH.CuspBridge`. No `sorry`, no `axiom`, no named hypothesis standing for a part of the bridge.

## Status, 1 January (late)
- **B1 done** (`CuspBridge/Completions.lean`): every `C : Completions F`, every number field: `finEquiv`, `infEquiv`, norms up to a fixed power, unit balls matched.
- **B2 done** (`CuspBridge/Adeles.lean`): `adeleEquiv : Adeles C ≃+* Ad F`, continuous both ways; `glEquiv : MGL n (Adeles C) ≃ₜ* G F n` matching `A.rational`, `A.single v`, `A.K v ↦ KO v n` (uses `Sound.diagonal`, `single`, `integral`).
- **B3 done** (`CuspBridge/HeckeCells.lean`): `cells_bijOn` (the cells are the cosets `K₀ t_r K₀ / K₀`), `cells_eq_gln_hecke` (OpenAI's cell sum is gln's `hecke`), `eigenvalue_normalisation`; `Sound.lattice` follows from a uniformizer (`sound_lattice_of_uniformizer`).
- **B4 started** (`CuspBridge/Cusp.lean`): the central character has norm 1 and is common to a representation (`norm_char_eq_one`, `char_common`), translates stay in it (`translate_mem`), OpenAI's split centre maps into gln's centre (`glEquiv_center`). **Blocked on M1**: `Atlas.Sound` does not tie `A.space` to `A.haar`; irreducibility needs it (to smooth an `L²` vector into a continuous cusp form). M1 is true: uniqueness up to a scalar of the invariant finite measure on `G/(Γ·Z)`; Mathlib has the fundamental-domain form for discrete subgroups (`MeasureTheory/Measure/Haar/Quotient.lean`), not for this quotient. Also to write: the twist `t` (characters of ℝ_{>0}), orbit continuity, the transfer of cuspidality (both unipotent measures are Haar on the compact `N(F)\N(𝔸)`), and the push-forward of `A.space` to gln's quotient.
- **B5 started**: the Cartan decomposition and Gelfand's trick (uniqueness of the spherical vector), in progress. Still to design: gln's roots (local L-factors) against the Hecke eigenvalues of the representation's own spherical vectors.

### B6 route (2027-01-01, afternoon)
- `GrandRiemannHypothesisStatement` returns its own `S, α` with `SatakeAway`; to read off the wave's Euler product we need
  `satakeMatch_unique` (two Satake matches of one irreducible unitary cusp at `v` have the same parameters): `SatakeUnique.lean`, in progress.
- gln gives the symmetric powers only as completed `L`-functions (`SymmetricPowers.lean`, `IsCompletion`), not as `CuspidalRep`s of
  `GL_{m+1}` with a Sat vector. So B6 targets: `L(s, ψ₁ × ψ₂)` for any two waves, and `L(s, ψ × τ)` for a wave and any OpenAI cusp `τ`.
  `Sym^m × Sym^n` would need the symmetric-power lift as a cusp with a spherical vector; not in the tree.
- Inputs: `cusp_of_irred'` + T6 (`Irred.lean`), `SatJoin.lean` (wave Sat vector ⇒ `SatakeMatch`), `SatakeUnique.lean`.

### Done (2027-01-01, join 867)
B1–B5 and B6 for the waves: `Irred.globalRep_cusp_of` (every gln cusp of rank `≥ 2` is an OpenAI cusp), `SatJoin.wave_satakeMatch`,
`SatakeUnique.satakeMatch_unique`, `WaveRS.wave_pair`. Open: `n = 1`; Selberg's ¼ at ∞ from `GeneralizedRamanujanStatement`
(the component at the infinite place); `Sym^m × Sym^n`.
