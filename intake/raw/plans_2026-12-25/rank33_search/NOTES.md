# rank33_search: an elliptic curve over ℚ of rank ≥ 33 (2026-12-25)

Tom: "so we can't create a rank 33 elliptic curve", "check the record", "yeah can we use what we know to find it",
"we have bsd now", "and bunch fo stuff you did".

## The record (checked 2026-12-25)

- Dujella's page (https://web.math.pmf.unizg.hr/~duje/tors/rankhist.html): rank ≥ 32, Elkies–Klagsbrun–Li 2026;
  ≥ 31 and ≥ 30 Alpöge–Howell 2026 (with Claude); ≥ 29 Elkies–Klagsbrun 2024; ≥ 28 Elkies 2006.
- ICARM leaderboard (https://elliptic-rank.icarm.cloud/curves?minrank=32): nine curves of rank ≥ 32, none ≥ 33
  (query `minrank=33` returns no curve, 9,187 curves in all).
- R. Jain (rankbound, https://zenodo.org/records/24984593): all nine rank-32 curves have rank exactly 32 under ERH for
  Dedekind zeta functions (for #4239, ERH for totally real fields). S. Hackfort (radix-rank,
  https://github.com/sectio-aurea-q/radix-rank/blob/main/highrank/record_4239.md): explicit-formula bound
  r_an(#4239) < 34 under GRH, root number +1, with all primes p < 6.02e10.

## The family (from ICARM #4239's commentary, checked here)

The rank-17 elliptic fibration of the K3 surface X₁₁₅₂ (discriminant 1152) over ℚ(T):

    y² + (L x + B) y = x (x + D)(x + E),  B = pE + qD + pq(L − p − q),
    L = 466548T² − 828066T + 32416,  p = −478380T² − 1076788T + 103008,  q = 82612T² − 180205T + 81622,
    D = −26666192028T⁴ − 91335649060T³ + 11566653808T² + 239872553168T − 53374213248,
    E = −47423161625T⁴ + 118525002574T³ − 104259187849T² + 76235905664T − 24372268764.

At T* = −2868768/362209 it is isomorphic to #4239 (rank ≥ 32), checked in Sage 2026-12-25 (same j-invariant,
`is_isomorphic`, all 32 leaderboard points on it). So #4239 is a fiber that gained 15 over the generic rank 17.
Rank 33 from this family needs a fiber that gains 16. #6782 is a rank-16 fibration of the same surface (gain 16).
17 is the largest Mordell–Weil rank of an elliptic K3 over ℚ(T).

## The method (Elkies, "Three lectures on elliptic surfaces and curves of high rank", arXiv:0709.2908, §III)

1. Essential lattice N_ess as a slice of a Niemeier lattice (the tree has all 24 with glue codes:
   `Vendor/Whole/Dec24/NiemeierClasses/`, `PackingJoins/NiemeierGlue.lean`).
2. Generic sections: exhaustive search mod a small prime, p-adic Newton lift, lattice reduction to rationals,
   symbolic check. (Not published for X₁₁₅₂'s rank-17 fibration: to be recovered.)
3. Mestre's heuristic sieve: make Σ_{p<x} log(N_p/p) large; N_p depends on t mod p only, so tabulate once and
   sieve over millions of specializations with thousands of primes. By BSD (`RH.DensityFunctional.weakBSD_rat`, in the
   tree) this sum estimates ord_{s=1} L(E_t, s), which is the rank.
4. Extra points: near half-lattice holes of the rank-17 sublattice, quartics y² = Q(x) with small coefficients, ratpoints
   ("fake 2-descent"); canonical heights for the rank of the known points.
5. Rank 33 is odd: the fiber needs root number −1.

## Certification, through the tree

- Lower bound: 33 points independent (ICARM's 2-descent-character certificate on submission; Néron–Tate regulator).
- Upper bound: rank = analytic order (`weakBSD`, proved in the tree); explicit-formula bound under RH for L(E, s), or
  Jain's class-group witnesses under ERH for Dedekind zeta, which the tree proves (`OAI…ExtendedRiemannHypothesis.Main.
  dedekindZeta_criticalLine`).
- Submitting to ICARM is outward-facing: only with Tom's go-ahead.

## Earlier attempts in the tree

`intake/raw/thesis_rh/rank_dft_writeup.md` §2.4: a Nagao screen over 607,926 twists of y² = x³ − x (primes to 8000)
found certified rank 4 at best; short prime windows alias sign coincidences. Scripts
`intake/raw/thesis_rh/sage/212_…`, `215_e8_pencil_rank_engine.sage` (rational elliptic surfaces, generic rank ≤ 8),
`217_…`; leaderboard snapshot `intake/raw/thesis_other/05_brandt_hamiltonian/sage/_in/elliptic_rank_leaderboard_2026-08-23.json`.

## Jobs

- A. Sections of the rank-17 fibration (tools `scripts/rank33/sections*`, output `sections.json` here).
- B. The sieve (tools `scripts/rank33/sieve*`, output `candidates*.tsv` here).
- C. Points and certification on the best candidates (after A and B).

## State

(updated as the jobs go)

**Job A (2026-12-25): the generic Mordell–Weil group, done.** Tools `scripts/rank33/sections_{search.py, lift.sage,
lattice.sage, special.sage}` (pipeline in `sections_lift.sage`'s docstring), output `sections.json` here.
- Fibers: Δ(T) = 2⁸·23² · (one irreducible polynomial of degree 24), prime to c₄, smooth at ∞: 24 fibers I₁ over ℚ̄ and
  nothing else. So the trivial lattice is U, there is no torsion and no fiber correction: ⟨P, Q⟩ = 2 + P·O + Q·O − P·Q,
  ⟨P, P⟩ = 4 + 2 P·O ≥ 4, and NS = U ⊕ MW(−1). The integral sections (x of degree ≤ 4, y ≤ 6) are the vectors of norm 4.
- The integral model is degenerate at every prime below 211 (disc Δ(T) = −2⁸⁶⁶·3¹⁶⁴·5¹⁴⁴·…·509⁴·…): I₁ fibers collide
  mod p. Search over 𝔽_p[T] at p = 113, 73, 89, 101, 103 (1442, 1158, 2211, 2070, 1206 𝔽_p-sections), p-adic Newton lift
  (12 unknowns, 13 equations) and rational reconstruction: 1184 sections over ℚ (one of each ±P), each checked exactly in
  ℚ[T]. Many 𝔽_p-sections do not lift, and many genuine ones have a degenerate Jacobian mod p (they run through a collided
  node); the denominators of the sections' coefficients are exactly the collision primes (2, 3, 5, …, 467, 509).
- Gram of all 1184 from P·Q = deg gcd(x_P − x_Q, y_P − y_Q) + (term at ∞), with P·Q + P·(−Q) = 4 for every pair and
  P·Q = (P − Q)·O by the group law on 60 sampled pairs. Rank 17. PARI's qfminim then showed 2 norm-4 vectors not found;
  both were made by the group law from the basis (coefficient denominators 37³ and 7³) and checked: **1186 pairs of integral
  sections, which is every norm-4 vector of the lattice.**
- **17 sections forming a basis (`lattice.basis_sections`, Gram `lattice.basis_gram`), determinant 1152 = |disc NS|**
  (Shioda–Tate: det NS = det U · det MW(−1) / |tors|² = 1152). Saturation is also proved without the record's 1152: the
  discriminant group is cyclic ℤ/1152, so a larger MW would contain the index-2 or the index-3 overlattice, and these have
  7 and 15 pairs of norm-2 vectors, which no section has. So MW(ℚ(T)) is exactly this lattice, given rank 17 (above).
- The lattice: rank 17, even, minimum 4, 2372 minimal vectors, none of norm 2; pairs by norm 4, 6, 8, 10, 12: 1186,
  24209, 208695, 1121306, 4363244; discriminant group ℤ/1152; automorphism group {±1} only (PARI qfauto).
- At T* = −2868768/362209 the 17 map to #4239 (`isomorphism_to`; JSON fetched read-only): Néron–Tate Gram determinant
  1.75·10²⁴ (independent), heights 60 to 75 (≈ 4·h(T*) = 59.5, plus O(1)); each is an integer combination of the 32
  leaderboard points with coefficients in {−2, …, 2}, checked exactly in E(ℚ), and the 17 × 32 coefficient matrix has all
  elementary divisors 1: **the generic group is a direct summand of #4239's 32-point lattice.** The 15 extra points of
  #4239 are the fiber's own, and for job C a rank-33 fiber needs 16 points beyond these 17.
