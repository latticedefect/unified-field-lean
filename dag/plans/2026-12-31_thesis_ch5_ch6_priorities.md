# Chapters 5 and 6 (September text): what matters next, and the wires

Tom, 2026-12-31: "a lot of stuff to look at and wire and check"; "can you look at them and prioritize the important ones and the wires".
Sources: `dag/plans/2026-12-31_thesis_ch5_lean_todo.md` (283 items, found-table: 70 joined to the tree, 44 built today, 32 missing, 1 port)
and `dag/plans/2026-12-31_thesis_ch6_lean_todo.md` (177 items, found-table: 55 joined, 30 built today (10 in part), 44 missing).
Lean: `Vendor/Whole/Dec31/ThesisCh5/` (73 theorems), `ThesisCh6/` (64), both standard axioms, pushed.

"Joined" in a found-table means a tree theorem proves the item, but in most rows nothing yet states the chapter's item with that proof, and the item is
not marked done in the list: that is a **wire**. "Missing" means nothing in the tree or Tom's Lean proves it.

## 1. The important open items (the chapters' arguments), in order

**Chapter 5 — the Brandt Hamiltonian**
1. **Jacquet–Langlands at 167 as a theorem** (items 5, 67, 220, 236). `charpoly(B₂(167))/(T − 3)` is the Hecke polynomial of `T₂` on `S₂(Γ₀(167))`.
   Route by joins: the tree's Eichler trace formula on the Brandt side (`CMCorners.trace_formula`, n = 1 … 12) and the Eichler–Selberg side
   (`DeuringCount/ClassRelations:classRelation_two_proved`, `towerOne_iff_eichlerSelberg_proved`), `dim S₂(Γ₀(167)) = 14` (ch. 5's
   `VacuumPrime.cusp_dims` on the FLT port's genus formula), then Newton on the traces (`Nov15/NewtonBridge`). This is the bridge from the network
   to modular forms that the rest of the chapter stands on.
2. **[done 12-31, join 774: `RH.DedekindGalois.Qb.galois_S12`, on Dedekind's theorem `RH.DedekindGalois.dedekind_frobenius`; corrected argument: 11-cycle mod 11, transposition `σ₁₃¹⁵`]** **`Gal(Q_b) = S₁₂`** (79, 96, 164; condition C4 of Theorem 1.6.L, the one condition not proved). Irreducible from `Q_b mod 5` (item 84); then the
   corrected argument: cycle types `[1,4,7]` mod 37, `[5,7]` mod 43, the odd class mod 13, Jordan's theorem (Mathlib `GroupAction.Jordan`). Missing:
   Dedekind's theorem (factorisation mod p gives a Frobenius cycle type) — neither Mathlib nor the tree has it; it is the one new foundation.
3. **The golden abelian surface** (5, 68, 73, 74, 77): real multiplication by `ℤ[φ]` is the golden Hecke table (`HeckeLadder.golden_hecke_table`); root
   number `−1` is the Fricke sign (`Spectrum167.fricke_minus`, item 235); rank 2 and Ш finite by Kolyvagin–Logachev and the Heegner multipliers as
   named statements. Joins ch. 6 item 153 (the golden L-function vanishes at the centre).
4. **[the product: done 2027-01-02, `RH.NightLight.PrimeWalks.walk_product`, join 1042]** **Bowen–Lanford** (4, 139, 140, 224–226): the combinatorial half (`π_d` counts prime closed walks) on ch. 5's `FlipOrbits.prime_orbits_167` and
   the tree's `GravityLaw.ClassicalLimit.det_one_sub_eq_exp`; the pencil's product over the 14 newforms once item 1 is in.
5. **The rest of the Dirac triple**: `det Q = 9`, the Connes distance `√(2/3)` across the triple edge (`GraphTriple`, `DiracKernel`).

**Chapter 6 — α (speculative throughout)**
1. **The geometry-only fixed point and the sensitivity** (15, 110): the δ = 0 fixed point `137.031867026725…` by `AlphaDigits`' window method, and
   `∂β*/∂c_k = 240^{−k}/(1 − R′(β*))` (implicit function on `alphaFull`). These say how much of α⁻¹ is the network and how sharp the digits are.
2. **[done 12-31, join 774: `RH.ThesisCh6.Degree16.F0Z_irreducible`, `geometry_degree` (mod 167); interlacing `InterlaceAlpha`; item 75 open]** **α⁻¹ is algebraic of degree exactly 16** (170–171, 75): irreducibility of `ThesisCh6.Algebraic.F0Z` (mod-p factorisation, with the ch. 5
   Dedekind gap) and the interlacing of its other 15 roots with the spectrum (from `LightCoupling.OneUnit.one_unit`).
3. **Why the rows are characters of ℤ/12** (118–122, 131, 138–140, 119): `SL₂(ℤ)^ab ≅ ℤ/12`, the η² character, the Weil representation of
   `(ℤ/12, x²/24) = disc(A₃) ⊕ disc(A₂(−1))`. Search first: `Dec25/SymSqEntire/Shimura/ThetaMultiplier` for η; the discriminant forms in the
   tree's Niemeier/lattice files.
4. **[Smith form done 12-31: `ThesisCh6.DigitStructure.smith_form`; 94 open]** **`det A` from the resultants and the Smith form** (94, 95): `2304 = 16·4·9·4·1·1`, `diag(1, 1, 1, 1, 2, 2, 8, 24)`.
5. **The resolvent as the prime-orbit gas** (66, 67): `Σσ_k/β^k = Σ dπ_d/(β^d − 1)`; `π_d` is ch. 5's `prime_orbits_167` (same numbers) — a
   cross-chapter wire.

## 2. The wires, by what they carry

**Done 12-31** (`ThesisCh5/Wires.lean`, 9 theorems; `ThesisCh6/Wires.lean`, 7; standard axioms): the gap and the critical line (ch. 5 212, 213, 233, 264; ch. 6 13, 14, 43, 44, 149), the class numbers at every level (27, 82), the golden census (124, 163), the Frobenius-odd golden pair (66, 261), the hop (209, 219); ch. 6's fixed point and window (6, 7, 142–144, 154), the resolvent, log-derivative and action (53, 54, 72, 160), the digit system (70, 73, 77–83, 108, 151), the cavity (17, 18, 23). **Second batch, done 12-31** (`ThesisCh5/Wires2.lean`, 5; `ThesisCh6/Wires2.lean`, 7): the isogeny graph and its shape (6, 9, 10, 12, 18, 31, 33, 34, 176), Fricke and Atkin–Lehner (98, 170, 235, 240, 241), the Hecke algebra (101, 104, 136, 137, 217, 234), the pencil (224, 229); ch. 6's golden pair and b = 7 (21, 42), walk counts (55), route two (88), Weyl–Ricci (30, 32), the golden norms (98, 105), the lepton levels (58, 65), (3, 4, 5) (86). **Third batch, done 12-31** (`ThesisCh5/Wires3.lean`, 8; `ThesisCh6/Wires3.lean`, 8): the one-line wires. **All wires of the two found-tables are now built.** Next: §1, the important open items.

Each wire: a theorem stating the chapter's item, proved by the named tree theorem (pattern `ThesisCh4/FrameworkJoins*.lean`), and the item marked done.
One `Wires.lean` per chapter.

**Chapter 5, first**
- **The gap and the critical line** (212, 213, 233, and the missing 264 `Δ₁₆₇ ≥ (√2 − 1)²`, one line from these):
  `Ramanujan167.brandt167_ramanujan_vendored`, `ihara_root_on_circle_vendored`, `brandt167_ihara_rh_vendored`, `Network.cusp_in_band`,
  `Readings.hop_edge_iff`. This is the network's mass gap; it joins ch. 6 items 13, 14, 43, 44, 149 and the tree's Ramanujan at every level.
- **The class-number side** (27, 82, 81, 177): `Dec29/DeuringCount:deuringCount_proved`, `ClassRelations:classRelation_two_proved`,
  `Cascade.class_numbers`, `BrandtCharpoly.trace_B`.
- **The pencil and the hop** (140, 209, 219, 224, 229): `Hop.pencil_split`, `hop_photon`, `Ricci167.pencil_photon_factor_167`, `pencil_eigen_167`,
  `GapSurvival.spectral_rapidity`, `OpenEnd.SerreExchange.shells_averaged`.
- **The golden census** (124, 163, 182, 186): `LevelJoin/Phi4Cert:goldenSector_* / noGolden_*`, `Cascade.cascade_golden`, `golden_hecke_table`.
- **Fricke, Atkin–Lehner, root numbers** (66, 98, 128, 130, 170, 235, 240, 241, 261): `Spectrum167.fricke_plus/minus`, `alTable_from_fricke`,
  `Connect167.frobMat*`.
- **The network itself** (6, 9, 10, 12, 13, 17, 18, 31, 33, 34, 42, 61, 63, 136, 137, 175, 176, 278): `Network`, `Exchange167`, `RicciBrandt`,
  `CharPoly`, `Connect167`, `FrameworkJoins` — mechanical.
- **Hecke algebra** (100–104, 217, 234): `HeckeLadder`, `FrameworkJoins2` (multiplicativity, commutation, regularity).
- The rest (25, 26, 52, 55, 76, 89, 93, 97, 119, 120, 134, 168, 191, 195, 199, 203, 246, 248, 249, 268, 269, 273): one line each.

**Chapter 6, first**
- **The fixed point and its window** (6, 7, 142, 143, 144, 154): `AlphaDigits.fixed_unique`, `alpha_theorem`, `resolvent_strictAnti`,
  `abs_resolvent_le`, `GapSurvival.contraction167_le`.
- **The resolvent, the log-derivative and the action** (10, 11, 53, 54, 72, 160): `AlphaDigits.resolvent_hasSum`, `DressedLight.steps_is_mean`,
  `log_gas`, `OneUnit.coupling_is_minimum`, `steps_eq_shares`.
- **The poles on the critical line** (13, 14, 43, 44, 149): the same Ramanujan/Ihara theorems as ch. 5's gap wire — one shared join.
- **The digit system** (70, 73, 77–83, 88, 108, 151): `AlphaDigits.cornerA`, `det_cornerA`, `digits_solve`, `digits_unique_*`, `rhs_eq`,
  `route_two`, `delta_eq`, `digit_sums`, `backbone`.
- **The cavity** (17, 18, 19, 23, 55, 57): `nb6_is_144`, `AlphaDigits.NB6_eq`, `trace_p6_two`, `ZA_sq`, `sigma_values`, `CharPoly.charpoly_eq`,
  `NewtonBridge`.
- The rest (21, 27, 30–32, 38–40, 42, 58, 65, 86, 97, 98, 105, 125, 145): joins to today's ch. 4 Lean, one line each.

**Cross-chapter wires**
- ch. 6 items 66–67 (prime-orbit gas) ↔ ch. 5 `FlipOrbits.prime_orbits_167`.
- ch. 6 item 153 ↔ ch. 5 items 73, 235 (the golden sector's odd root number).
- ch. 5 items 212, 264 ↔ ch. 6 items 13, 14, 149 (one gap, one critical line).
- ch. 6 item 27 and ch. 5 item 168 ↔ ch. 4 `Leftovers.e8_fourth_moment`, `Dec30/ThesisCh8/Roots.fourth_moment`.
- ch. 5 item 89 ↔ ch. 4 `H4Items.two_shells`; ch. 6 items 103–104 ↔ ch. 4 items 42–43 (the E₈ root graph; wants a structural proof, not a
  240 × 240 enumeration).

## 3. Quick closes (one line each, after the wires)

ch. 5: 45, 133, 169 (the census arithmetic), 92, 153, 166, 215, 245 (braid group: `B₃/Z ≅ PSL₂(ℤ)`, named), 271 (named), 274.
ch. 6: 8 (`ContractingWith.apriori_dist_iterate_fixedPoint_le`), 33, 37, 45, 46 (with the Δ₋ correction), 47, 48, 64, 91, 102, 126, 127, 167
(Mathlib `riemannZeta_neg_nat_eq_bernoulli`).

## 4. Last (finite searches and heavy enumerations)

ch. 6: 90 [done: `DigitStructure.balanced_count`, by interval lengths], 96, 99, 100, 106, 123, 135, 136 (digit searches, Pfaffian); ch. 5: 16, 35, 88, 90, 194, 202; 103–104 / ch. 4 42–43 structurally.

## 5. Corrections to carry onto the chapter pages

ch. 5: the Galois argument (PGL(2, 11) omitted; fix via the 7-cycle and Jordan), ℚ(√−167) is not in the splitting field of `Q_b`, the detailed-balance
weights inverted, `ā₀ − 2 = −√5φ`, Deligne does not force `Δ_q < 0`, `½(I − σ_x)`, the invariant core `{3, 1/φ, −φ}`, 191 and 199 have dimension 17,
5 ramifies in ℚ(√5), `det B₂(197) = #E₁₉₇(𝔽₁₆₇) = 156` (not 52), `h(−263) = 13`, no golden factor at 197, the SO(10) 16 has six pieces, every `N_B_k`
is a Hecke trace. ch. 6: `Δ₋ = −(3 − √5)/2 − 5`, the residues are B's spectral projectors, `N_B6 = Tr T₆₄`, `132 = 135 − 3`. ch. 4 (for the same
pages): five shapes of `a₂` in ℚ(√5), not four; Fricke sums `42 = Σ tr(T₂W)`, `−28 = Σ(tr T₂ − tr(T₂W))`.

## 6. Then: a viewer page per chapter

Tom, 12-31: "maybe we write it up in the viewer as well each chapter". One page each for chapters 4, 5, 6 (and 7 when its session reports), with the
headline theorems, the corrections, and what stays open, each linked to its Lean; chapter 4 first (its list is checked item by item).

## 7. Jacquet–Langlands at 167: the chain found in the tree (12-31, searched before building)

- **JL for the Brandt step at every prime level, no hypothesis**: `Dec29/RHPhysics/HeckeLattice.brandt_hecke_exact_every_level` (every eigenvalue of
  the abstract supersingular Hecke matrix `ssHeckeMatrixC p K 1 ℓ` on a sum-zero vector is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`) and
  `brandt_kill_every_level` (every integer polynomial killing `T_ℓ` on `S₂(Γ₀(p))` kills the Brandt step on sum-zero vectors).
- **The abstract entry is a root multiplicity**: `Dec27/PastExtremal/EntryMult.entry_eq_rootMult` (Tom 12-28 "Prove EntryMult").
- **The explicit matrix is the Φ₂ factorisation**: `Dec30/ThesisCh5/Network.phi_two_correspondence` over `FLT167.F167 = 𝔽₁₆₇²`, with
  `Brandt167Isogeny.ssJ_injective`.
- **Supersingular j's under field maps, Hasse**: `Dec29/SupersingularQ/{Hasse, SsJ}` (`hasse_eq_zero_iff_mem_ssJSet`, `mem_ssJ_map_iff`).
- **The one bridge to build**: an embedding `𝔽₁₆₇² → K` carrying the 15 explicit j's onto the supersingular places of `K`, so that
  `ssHeckeMatrixC 167 K 1 2` is `B167` (transposed, relabelled). Then: minpoly of `B167` on the cusp space (14 simple roots) divides the minpoly of
  `T₂` on `S₂(Γ₀(167))` (dim 14, `ThesisCh5.VacuumPrime.cusp_dims`), so **charpoly(T₂ | S₂(Γ₀(167))) = charpoly(B₂(167))/(T − 3)** — item 67.
- **Built 12-31, `Vendor/Whole/Dec31/JL167/`, no hypothesis, axioms standard (`JL167/Axioms.lean`)**:
  `Bridge.sj_mem` (the 15 `j`'s are supersingular in every algebraically closed `K` of characteristic 167: from `1728`
  along a spanning tree of `B167`'s graph by FLT's `mem_ssJSet_of_mem_roots_fibrePoly`, no Hasse invariant computed),
  `placeEquiv : Fin 15 ≃ ssPlaces 167 1 K` (with FLT's `card_eq_of_ssJSet`), `hecke_entry`
  (`ssHeckeMatrixC 167 K 1 2 (σ k) (σ i) = B167 i k`: FLT's matrix is `B167ᵀ`); `JL.jl167_eigenvalue` (every eigenvalue
  `≠ 3` of `B167` is a `T₂`-eigenvalue on `S₂(Γ₀(167))`), **`jl167_charpoly`**: `charpoly(T₂)·(X − 3) = charpoly(B₂(167))`,
  `jl167_charpoly_explicit`: `charpoly(T₂) = (X² + X − 1)Q_b`. The 14 cusp roots are simple since
  `Q_b ≡ −64X + 16 mod X² + X − 1`. Item 67 done at 167.
- **Every `T_q` at 167 (12-31, `JL167/{Pair, AllPrimes}`, join 715)**: `brandt_kill_pair` (relations of `T_q + k T_ℓ` pass to
  `B(q) + k B(ℓ)` at every prime level, through FLT's Hecke-algebra transfer), `jl167_joint`, **`jl167_every_prime`**:
  `charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167))` for every prime `q ≠ 167`; item 67 done in full.
- **Every level (12-31, `Dec31/JLEveryLevel/`, join 724)**: `jl_every_level`: the Brandt matrices of `X₀(L)` mod `p` carry the
  `T_ℓ`/`U_ℓ` eigenvalues of `S₂(Γ₀(Lp))` (up to conjugation; exactly for real ones); item 236 at `(167, 2)`: 42 places,
  `dim S₂(Γ₀(334)) = 41 = 2·14 + 13`, `jl_334`.
- **The edge modes (12-31, `Dec31/EdgeModes/`, join 731)**: the 42 level-2 points are the network's edges; old `1 + 28`, new 13,
  reversal (`W₂`) `+1` on 7, `−1` on 6 (`net167_split`, from the general `flip_split`); `tr W₂ | new = f − 1`.
