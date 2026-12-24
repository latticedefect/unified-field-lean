# Crossover lane: what can feed `hpush`, and what cannot (Claude, 2026-12-13)

Status: PAPER. No Lean build (Codex holds the single Lean worker). Nothing here is O-GAP progress;
`clay_complete = false`. Repo at 9d451bf6. Revision 3 (after two independent paper reviews by Codex).

## 0. Pinned objects

- `hpush`: `scratch/antigravity/polymer-effective-mass-gap-lean-2026-12-07/candidate/YMCentre/Dobrushin/`
  `PolymerEffectiveMassGap.lean:76-77` (`microscopic_gap_of_polymer_rg_pushforward`).
- `PolymerActionFamily` (`S`, `C`, `C_mixed`, `hDob`): `.../polymer-thermo-limit-lean-2026-12-07/candidate/`
  `YMCentre/Dobrushin/PolymerThermoLimit.lean:112-123`.
- `mixedDiff`, `mixedOsc`, `abs_mixedDiff_le_mixedOsc`: `.../general-action-dobrushin-lean-2026-12-07/candidate/`
  `YMCentre/Dobrushin/GeneralActionDobrushin.lean:107-111, :134`.
- `wilsonAction`, `gaugeTransform`, `latticeShift`: `lean/src/Statements.lean:270, :253, :245`.
  `wilsonAction N L β U = β * Σ_x Σ_{μ<ν} (1 - Re tr U_p / N)`.

## 1. Stride gives nothing in operator norm (exact, trivial)

The OS transfer operator `T` is self-adjoint with `0 ≤ T ≤ 1`, so on the vacuum complement
`‖T_c^p‖ = ‖T_c‖^p`. Hence for 0 < ε < 1, p ≥ 1: `‖T_c^p‖ ≤ 1-ε` iff `1 - ‖T_c‖ ≥ 1 - (1-ε)^(1/p)`, i.e.
(for positive norm) `-ln ‖T_c‖ ≥ -ln(1-ε)/p`. (Revision 1 put `-ln(1-ε)/p` against `1 - ‖T_c‖`; that is
sufficient, not equivalent.) This is for the open-time semigroup. The periodic two-row operator is not a power
of it without a separate identification. In operator norm a stride can only help through a comparison onto a
different (coarse) system; `hpush` is one such comparison.

## 2. P1: the exact comparison, with its remainder

Let the fine law be a mixture `μ = ∫ κ_V ν(dV)` (ν = coarse law, κ_V = fine law given the coarse data V).
For bounded F, G:

    Cov_μ(F,G) = Cov_ν(κF, κG) + ∫ Cov_{κ_V}(F,G) ν(dV).                                  (TC)

- Zero remainder if F or G is coarse-measurable, and also whenever F, G are conditionally uncorrelated given the
  coarse data (complete wall separating both periodic arcs). `wilson_decimation_exact`
  (Exact4DLinkDecimation.lean:184-185) is the first case for `I4D`; it requires BOTH continuous observables to be
  unchanged by every eliminated link update.
- `hpush` asks `|conn(2bm)| ≤ κ·|Cov_F(G₁∘lift, G₂∘shift_{2m})|` with G₁, G₂, κ fixed in m. It has no additive
  slot for the remainder of (TC), and Dobrushin gives no lower bound on `|Cov_F|`. It asks eventual absolute
  domination per dense vector by fixed continuous box probes; no intertwining or equality is required, and a
  uniformly relative error is absorbed in κ. What it cannot absorb is a remainder not dominated by `|Cov_F|`.
  A form with `≤ κ·|Cov_F(...)| + C·exp(-γ'·2m)` runs through the proof at :78-82 with rate `min(γ, γ')/b`;
  C and m₀ may depend on the vector, only the rate γ' must be uniform over the dense set.
- The remainder is the conditional (fluctuation) covariance. For blocks separated by retained walls it vanishes
  by the lattice Markov property. The retained wall action then keeps the bare in-wall plaquettes. P3 does not
  apply to it as stated: the stars of wall links are not intact (their off-wall plaquettes are integrated).

## 3. P2: gauge invariance + Dobrushin forces bounded one-link oscillation (new; dup-gated)

Dup gate: `/usr/bin/grep` over scratch for lower bounds on `mixedOsc` (`≤ mixedOsc`, `mixedOsc_ge`): only the
upper-bound API exists. No "Dobrushin necessity" statement found in scratch/antigravity or scratch/codex.

**Lemma A.** G a group, f : G → ℝ bounded, `|f(gk) - f(g) - f(k)| ≤ δ` for all g, k. Then `|f| ≤ δ`.
Proof: `|f(bⁿ) - n f(b)| ≤ (n-1)δ`, so `|f(b)| ≤ M/n + δ` for every n. ∎

**Lemma B.** S : G × X → ℝ bounded, G acting on X, `S(g h⁻¹, h·R) = S(g, R)` for all g, h, R. Put
`ε = sup |S(g,R) - S(g',R) - S(g,R') + S(g',R')|`. Then `|S(g,R) - S(g',R)| ≤ 5ε`.
Proof: fix R₀, A(g) = S(g,R₀). (1) `S(g,R) - S(g',R) = A(g) - A(g') ± ε`. (2) By the symmetry and ε with
R = h·R₀, R' = R₀: `|A(g) - A(g') - A(gh⁻¹) + A(g'h⁻¹)| ≤ ε`. Take g' = h and f = A - A(1):
`|f(gh⁻¹) - f(g) + f(h)| ≤ ε`. (3) g = 1 gives `|f(h⁻¹) + f(h)| ≤ ε`, hence `|f(gk) - f(g) - f(k)| ≤ 2ε`.
(4) Lemma A: `|f| ≤ 2ε`, so `|A(g) - A(g')| ≤ 4ε`. With (1): 5ε. ∎

**Lattice form.** L ≥ 2, S : LatticeConfig 2 L → ℝ continuous and invariant under `gaugeTransform` supported at
one site. Link e = (x, μ), y = `latticeShift x μ`, e₁..e₇ the other links at y (4 outgoing, 3 incoming). Take
g = U_e, R = (U_{e₁},…,U_{e₇}); the transformation h at y acts as `U_e ↦ U_e h⁻¹`, outgoing `↦ h U`, incoming
`↦ U h⁻¹`. Changing R one link at a time, ε ≤ Σ_j mixedOsc S e e_j. Therefore for all U, g, g':

    |S(U[e:=g]) - S(U[e:=g'])| ≤ 5 · Σ_{j=1..7} mixedOsc S e e_j.

**Corollary P2.** If F : PolymerActionFamily and F.S L is gauge invariant, then by `C_mixed` and `hDob`
(γ > 0, so every weight is ≥ 1): one-link oscillation of F.S L ≤ 5·4·Σ_{e'} F.C L e e' ≤ 20·ρ < 20.

Reading: if an exact gauge-covariant RG image ν has a continuous positive density, put `S_eff = -log(dν/dHaar)`.
It can enter the landing pad only if
its one-link log-density oscillation is below 20 for every coarse background. This is a sup-norm twist
(vortex-type) free-energy bound. Necessary, not sufficient. Earlier twisted-ratio routes were refuted as
sufficient mechanisms; that verdict stands.

## 4. P3: the bare action and any star-intact marginal are outside the pad for β ≥ 1/18

**Lemma C.** L ≥ 3, β ≥ 0, e ≠ e' two links of one plaquette p. Then `4β ≤ mixedOsc (wilsonAction 2 L β) e e'`.
Proof: base U ≡ 1, values {1, -1} on e and on e'. Plaquettes containing at most one of e, e' cancel in
`mixedDiff`. For L ≥ 3, p is the only plaquette containing both, and its term is β(1 - σσ'). So
`mixedDiff = 0 - 2β - 2β + 0 = -4β`; conclude with `abs_mixedDiff_le_mixedOsc`. ∎

In 4D each link has 18 such neighbours (6 plaquettes × 3). With `C_mixed`: C ≥ β on each, so `hDob` gives
18β ≤ ρ < 1. The same holds for a proposed coarse action S = (the six intact plaquettes at e) + R with R
independent of U_e. This excludes only such proposed coarse actions; it says nothing about other comparisons.
(5D counts differ: 9 other links at an endpoint in P2, 8 plaquettes and 24 neighbours here.)

## 5. "First SU(2)-specific input" for fixed ε at physical stride, volume first (CONJECTURAL beyond line 1)

What is exact: the replica/cut identity with tanh factors, the Z₂ centre pairing (−1 ∈ U(1) too), (TC), P2 and
P3 hold for U(1) and U(1)³ verbatim, and for SU(2) in five dimensions with the 5D counts (9 other links at an
endpoint in P2; 8 plaquettes, 24 neighbours and β < 1/24 in P3). So none of them can produce ε.

| control | what it kills | status of the control |
|---|---|---|
| K1, 4D U(1), large β | any group-agnostic input, incl. signed cut products | Coulomb phase (Guth; F–S) |
| U(1)³ | inputs using only dim G = 3 or Gaussian link fluctuations | as K1 |
| D5, 5D SU(2) | any single-link or centre input (S³, Z₂, Mandelstam) | expected gapless; not rigorous |
| MATTER-A/B | inputs blind to Haar purity | expected; not rigorous |

Conjectural reading (not a theorem; D5 and MATTER are unproved controls): the first admissible input cannot be
local in one link or one plaquette. The smallest object in
which non-abelian, d = 4 and purity all appear is the response of a block free energy to a twist at two scales,
i.e. the sign of the running. One loop: `β_eff(b) = β - (11/(3π²))·ln b` for SU(2) in 4D; zero slope for
U(1), U(1)³; growth ~ β·b in 5D. This is lever L1 of the closure map, not new.

With P2 it becomes a concrete target: landing needs the one-link twist cost of the b-blocked law to fall below
20 for every background, which one loop places at `b ≈ exp((3π²/11)·β)`, the physical scale. With §1 the needed
one-step gap is `≈ ε·a/τ`, which is `exp(-(3π²/11)β)` up to powers. Heuristic. The rigorous hole is uniformity
in b: finite-box Laplace asymptotics give the slope at fixed b as β → ∞, never along b = b(β).

## 6. Lean plan (not built)

One unit importing `GeneralActionDobrushin` only: Lemmas A, B, lattice form, Corollary P2 restated on the
literal fields `C_mixed`, `hDob`; Lemma C; (TC) for `Measure.bind`. Estimated 250–400 lines. Waiting for the
worker.
