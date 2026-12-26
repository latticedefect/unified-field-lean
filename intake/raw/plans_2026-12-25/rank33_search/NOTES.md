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

**Job B (2026-12-25): the sieve (Elkies, arXiv:0709.2908 III), stopped.** Tools `scripts/rank33/sieve_{family.gp,
box.c, rescore.gp, rootno.py, cascade.py, run.sh}`; output `candidates.tsv`, `candidates_sieve.tsv`, `calibration.tsv`,
`sieve_run.log` here; the raw sieve survivors stay in the session scratchpad.
- Tables: N_p(t) for every t ∈ 𝔽_p ∪ {∞} by the character sum on the reduced cubic, singular point counted, so a bad
  prime gets the L-function's a_p. The model is not minimal on two disks: p = 5 at t ≡ 8 mod 25 (a_5 a function of t mod
  125) and p = 23 at t ≡ 19 mod 23 (good reduction there, a_23 a function of t mod 529); the tables run mod 125 and 529
  there. Checked against PARI `ellap`: #4239 at all 2,261 primes ≤ 20000, and 600 fibers × 238 primes ≤ 1500, no mismatch.
- Leaderboard fibers of this fibration (j matched, isomorphism checked): #4239 r32 at T*, **#6534 r32 at −248188/1981293**
  (Butler–Combes–Levav-Porat), #4594 r25 at 125/11, #5160 r24 at 870/737, #4647 r21 at −17/6. The other 367 X₁₁₅₂
  curves of the leaderboard lie on other fibrations.
- The score. Mestre's sum over all primes does not see the extra rank here: at p ≤ 300 both rank-32 fibers are below the
  family's median (z ≈ −0.7 to −1.4), and over all p ≤ 3000 T* is at z = +1.9. Every prime below 211 is degenerate for
  the model (job A) and every fiber already has rank 17, so a_p sits near the Hasse clip for every t there: a
  family-wide offset. With those primes out, **S1 = Σ_{211<p≤P} log(N_p/p)** (primary; alternate S2 = Σ (1 − (p−1)/N_p)
  log p over the same primes) puts the two rank-32 fibers at z = 5.3, 6.8 (P = 10⁴) and 8.2, 9.1 (P = 10⁶) against
  2000 random fibers of |a|, b ≤ 3·10⁶ (max z 3.2 and 3.8); the rank 21–25 fibers at 3.4–4.8 and 5.7–7.2
  (`calibration.tsv`).
- T* in its neighbourhood (a* ± 10⁵, b* ± 10³, 2.4·10⁸ coprime pairs): 9th by S1 at P = 10⁴, and 1st after rescoring the
  top 60 to 10⁶ (24.68 against 22.20 for the next).
- Across the 349 X₁₁₅₂ leaderboard curves of rank ≥ 18 (all fibrations) the score's correlation with rank is negative up
  to 3000 primes (the rank 31–32 curves have about 11 bad primes below 150, ranks ≤ 27 about 6.5), turns positive near
  10⁴, and reaches 0.76–0.82 at 10⁶; the residual is ±2.2–2.8 ranks, and rank 32 against ≤ 30 has AUC 0.73–0.82 from
  3·10⁵ primes on. The score picks candidates; it does not read the rank to one unit.
- Root numbers: Δ(a,b) = 2⁸·23²·F(a,b) with F irreducible of degree 24, so F(a,b) is factored by GMP-ECM to the 35-digit
  level (300 curves) and PARI's quadratic sieve below 85 digits; "unfactored" otherwise, with the root number if the
  cofactor has exactly two primes as w_if_2 (not a result). Checks: #4239 w = +1 (its two large primes from the
  leaderboard), 125/11 −1, −17/6 −1, 870/737 +1, the parities of their ranks.
- Sieve: 8 threads; stage 1 in int16 over 211 < p ≤ 3000, kept at z ≥ 3.0 (the rank-32 fibers are at 4.3 and 5.6 there);
  out at z ≥ 4.5 over 211 < p ≤ 10⁴; 3.3–3.6·10⁸ pairs/s. Cascade: C at 3·10⁴ → PARI to 10⁵ (top 10⁵) → PARI to 10⁶ (top
  5000) → root numbers for the top 50 and on until 10 with w = −1. Flags for job C in `candidates.tsv`: z at 10⁶ above
  both rank-32 fibers (above 9.13) with w = −1, and each box's top 10 with w = −1.
- Boxes, one line each as they finish:
  Stopped 2026-12-25 evening during Box A, before any box finished (Tom: "I was aksing if you could derive it not
  search", "i'm not really intresting in the seiving vs. see if we can compute the curve or find it"). Not to be
  resumed unless Tom asks. Its calibration stands (the cut at 211, the 10⁴-prime separation, #6534 on this fibration).

**Job D (2026-12-25): derive, by quadratic base change.** Base change along a double cover s ↦ T branched at the roots
of a quadratic f gives rank 17 + r_f over ℚ(s), r_f = rank of the quadratic twist E^f over ℚ(T) (χ = 3, two I₀*
fibers, r_f ≤ 20). Rank 33 over ℚ(s) needs r_f ≥ 16, and then Silverman's specialization theorem gives infinitely many
rank-33 curves over ℚ. Computed exactly: the hole code of L/2L (q(v) = ⟨v,v⟩/2 mod 2, coset minima), and the sections
of the twists, x ∈ ℚ(T) with (Lx + B)² + 4x(x + D)(x + E) = c·f·h², grouped by f.

