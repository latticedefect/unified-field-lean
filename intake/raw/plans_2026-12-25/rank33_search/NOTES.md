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
Results (tools `scripts/rank33/twist_{holes.c, bisections.sage, search.c, lift.sage, hole_exact.sage, rank.sage}`,
output `twists.json` here):
- **Hole code.** Cosets of 2L in L by (q, minimum): q = 0: 1 of minimum 0, 1186 of 4, 63895 of 8, 198 of 12; q = 1: 24209
  of 6 (one per pair of norm-6 vectors), **41583 of 10**. Every coset is reached by norm 12. So there are 41583 holes, all
  of minimum exactly 10, so C·O = 0. Each has 7 to 31 minimal pairs, whose bisections are translates of one another by
  sections: one bisection C = P_v + O − F, one branch quadratic f and one twist point per coset.
- **Branch quadratics.** For each hole, C is the residual pair of the line through −P_v with slope l/d (x(P_v) = A/d²,
  d² | l² + a₁dl − A), and s₁² − 4s₂ = c·f·g². Mod p = 2³¹ − 19 for all holes (145 s): **41583 different f, one per
  hole.** Over ℚ for 300 holes: one integral bisection each, f equal to the mod-p one, and the twist point W = R − σR on
  E^f has W·O = 0 and meets the identity component at both I₀*, so its height is 6: r_f ≥ 1.
- **Every hole's double cover is rational.** C·P ≡ ⟨P_v, P⟩ mod 2 for a section P, so C has a 0-cycle of odd degree, hence
  a rational point (Springer), unless v is in the radical of ⟨ , ⟩ mod 2. That radical is one coset, with q = 0, so it is
  not a hole. So ℚ(C) = ℚ(s) and s² = f(T) is a base change over ℚ(s) for each of the 41583 f (Sage's
  `has_rational_point` agrees on all 300).
- **Twist points with polynomial x** (x of degree ≤ 4, height 4 on E^f, a 5-nodal rational curve in |2O + 4F|):
  mod-p search with χ(Δ(x)(t)) = ±χ(f(t)) on all of P¹(𝔽_p), the characters of all squarefree quadratic forms hashed on
  22 points. p = 113: 24 hits (14 lift to ℤ_p but not to ℚ, 10 have a degenerate Jacobian because they pass through a
  collided node). p = 103: no hits. p = 197, the first prime of good reduction (disc Δ(T) is divisible by every prime
  below it): 1 hit, which lifts to ℤ_p and not to ℚ. **None over ℚ.** Step 4 (r_f ≥ 3 from polynomial x) is not reached.
- **Largest r_f found: 1** (every hole twist; Gram rank 1 on all 300 exact ones). **Best rank over ℚ(s) by this route:
  18 = 17 + 1**, for each of 41583 explicit rational double covers, e.g. f = 506206633T² − 380620000T + 147100288
  (hole 25).
- Why it stops at 1, a Noether–Lefschetz count: E^f has p_g = χ − 1 = 2, so each new section of E^f is a class that must
  stay of type (1,1) against a 2-dimensional H^{2,0}, which is 2 conditions on the 2-parameter family of branch pairs. One
  section appears at isolated f (the 41583 hole quadratics are such points, and no two coincide). Two need 4 conditions
  on 2 parameters, and 16 need 32. Nothing in L forces coincidences: Aut(L) = {±1}, and holes sharing an f would have to
  form a subgroup of L/2L. This is a count, not a proof that no f has r_f ≥ 2. The only proved upper bound is
  Shioda–Tate's r_f ≤ 20.


**Job E (2026-12-25): a rank-35 Néron–Severi lattice from the Niemeier codes** (Tom: "use the Niemeier codes to design a
rank 35 lattice", "build the χ = 4 lattice with the A₂¹² glue and see if we can find a new curve").
Conditions for an elliptic surface X → ℙ¹ with Euler characteristic χ, Mordell–Weil rank 33 and no reducible fibers:
NS = U ⊕ L(−1) with L even, rootless, of rank 33, minimal norm ≥ 2χ (heights 2χ + 2P·O); ρ ≤ 10χ forces χ ≥ 4 (no K3);
H²(X, ℤ) unimodular of signature (2χ − 1, 10χ − 1), even iff χ is even; NS primitive in H² (Nikulin 1.12.3) if the number
ℓ(A_L) of generators of the discriminant group is < 12χ − 37, the transcendental rank. Leech is the only rootless Niemeier
lattice, so it is the one block that can carry the Mordell–Weil part.
- χ = 6, built (Sage, stdout): L = Λ₂₄(3) ⊕ K₉(3), Λ₂₄ from the Golay code (det 1, min 4, 196560 minimal vectors), K₉ the
  Leech vectors on an octad plus one coordinate (rank 9, det 512, min 4). L: rank 33, even, rootless, min 12 = 2χ,
  A_L = (ℤ/3)²⁶ ⊕ (ℤ/6)⁶ ⊕ ℤ/24, ℓ = 33 < 35. So NS = U ⊕ L(−1) (rank 35) embeds primitively in II₁₁,₅₉.
- χ = 4 with the A₂¹² glue: impossible. Gluing Leech(3) adjoins v/3 (v ∈ Λ) of norm N(v)/3 minimised over v + 3Λ; the
  covering radius of Λ is √2 (Conway–Parker–Sloane), so every class mod 3 has a representative of norm ≤ 18 (= 18 exactly at
  the A₂¹² deep holes), and every Leech-only glue vector has norm ≤ 6 < 8 = 2χ. So Λ(3) is primitive in L, the glue H
  embeds in the discriminant group of its rank-9 complement P (dim H ≤ 9), and A_L ⊇ (ℤ/3)^{24 − dim H}: ℓ(A_L) ≥ 15 > 10.
  The same argument with mod-2 classes (representatives of norm ≤ 8, glue norm ≤ 4) excludes Leech(2). No χ = 4 lattice
  contains a 2- or 3-scaled Leech of corank 9.
- χ = 5, where the A₂¹² glue can work: L = Λ(3) ⊕ K₉(9) glued along a 6-dimensional H whose Leech side consists only of
  A₂¹² deep-hole classes (glue norm 6) and whose K₉ side adds ≥ 4: min 10 = 2χ, ℓ about 21 < 23. Needs a 6-dimensional
  F₃-subspace of Λ/3Λ all of whose nonzero classes are A₂¹² deep holes; not built.
- The curve: none from the lattice. For χ ≥ 3 there is no Torelli theorem that turns a lattice into a surface, and the
  count is against it: elliptic surfaces with χ form a (10χ − 2)-dimensional family and each extra Néron–Severi class costs
  up to p_g = χ − 1 conditions (χ = 6: 33 classes, up to 165 conditions on 58 parameters; χ = 5: 132 on 48). A surface over
  ℚ with this NS would have to be special (Delsarte/Fermat type, many classes from symmetry) with all 33 sections over ℚ.

**Job F (2026-12-25 night): do active holes predict high rank?** (Tom: "see if you can use th emath to predict high rank
curves", "chase this".) Criterion: a hole h is active at a fiber T = t when δ_h(t) = s1(t)² − 4s2(t) is a nonzero rational
square; then its bisection splits into rational R, R' and W_h(t) = R − R' ∈ E_t(ℚ), so rank E_t ≥ 17 + rank⟨W_h(t)⟩ modulo
the generic sections. Tools `scripts/rank33/active_holes.sage` (Legendre filter mod 14 primes, 41,583 holes, several fibers
at once, about 11 min) and `active_exact.sage` (exact δ_h(t), W_h(t), the height spectrum, the exact F₂-rank certificate in
E(𝔽_p)/2E(𝔽_p), Bober's GRH zero-sum upper bound).
- The record fibers are not hole-driven: survivors after 14 primes at #4239 (r32) 15 → 8 → 4 and at #6534 (r32) 7 → 4 → 2,
  halving each prime, i.e. no active hole. Their extra 15 points come from elsewhere.
- Small fibers have many active holes: t = 3/7: 64 survivors, 61 confirmed exactly over ℚ; t = −17/6 (r21 on the board):
  about 55; −5/13: 16; 870/737 (r24): about 17; 125/11 (r25): 10.
- t = 3/7 exactly: minimal model y² + xy = x³ − 428632833857535267759568195x + 3393762958895996008246560036789875929025
  (discriminant of 80 digits). The 17 sections and the 61 W_h(3/7) have F₂-rank exactly 17 over 400 primes (no rational
  2-torsion): rank ≥ 17, and the active holes add no rank (half-points: index, not rank). GRH zero-sum bound 19 (Δ = 1),
  17 (Δ = 1.5); the Δ = 2 value 15 contradicts the certificate and is not used. So rank E_{3/7} = 17 or 19. A first run
  read numerical rank 48 from a 60-bit height matrix: noise, caught by the spectrum and the certificate.
- So holes do not predict rank here: at small t they are active but dependent, at the record fibers they are inactive.

**Job G (2026-12-26): the predictor restarted, and the point-finder examined** (Tom: "Run the predictor", "examin the code
adn what you are doing").
- Predictor: `sieve_run.sh` restarted 2026-12-25 23:30 (order B, C, A; 12 threads; about 2.9e8 fibers/s). On a fiber the
  score is the cuspidal remainder after the Eisenstein part p + 1 is stripped from N_p (Tom's RicciBrandt reading: the
  flow's limit is the photon line): S = Σ log(N_p/p) over 211 < p. Check at p ≤ 10⁵ (Kuo–Murty r_est = ½ − Σ a_p log p /
  (p log X)): stripped sums −179 (#4239, r32), −172 (#6534, r32), −168 (r21–25), −114 (t = 3/7), −122 to −129 (random);
  the order is right, r_est(10⁵) ≈ 16 for rank 32 (slow convergence).
- `fake2descent.sage` (Elkies' points near half-lattice holes): the quartic of the double cover with polar divisor
  A + B = V is a minimal 2-covering on the minimal model (I = c4, J = 2c6, checked); built on the family model or
  integralised by d² it was 240–330 digits, minimised at d's primes and reduced it has 36–44 digits (≈ √c4).
- Why it finds nothing on #4239: the leaderboard's extra points have orthogonal parts 22–31 against the 17-section lattice
  and ĥ(R − v/2) ≈ 46–72 at the nearest half-lattice point, so their quartic points have height ≳ e²². Out of reach of
  ratpoints; fake 2-descent works at Elkies' rank-28 scale, not at rank 32. A true 2-descent sees a new point P on its
  own covering at height about ĥ(P)/4 ≈ 15; it needs the class group of the cubic 2-division field, which is conditional on
  GRH, which the tree proves (ERH, `dedekindZeta_criticalLine`). Test: PARI `ellrank` on #4239 (2 threads, 1 h).

**Job H (2026-12-26): the RicciBrandt flow as a rank selector, by level** (Tom: "what if oyu just applied ricci flow to
it", "on a fiber it will work ... it will strip off the esisnetstine", "sage build brandt matrixs", "why not just crycle up").
The tree's flow x ↦ x − dt·H x (`RicciBrandt.RicciFlow.flowStep`) with H = Σ_{p < 40} (log p / p) T_p on the Brandt module
of prime level N (Sage `BrandtModule(N).hecke_matrix(p)`): the Eisenstein eigenvalue p + 1 is the top of H's spectrum, so
the flow strips it, and from a random start it converges to the eigenform with the most negative weighted a_p, which by
BSD and the explicit formula is the largest rank signal at that level.
- N = 389 (dim 33, Hecke matrices for 12 primes in 13 s): limit a_2..a_19 = −2, −2, −3, −5, −4, −3, −6, 5 = 389a1, rank 2,
  the rank-2 curve of least conductor.
- N = 5077 (dim 423, 190 s): limit a_2..a_19 = −2, −3, −4, −4, −6, −4, −4, −7 = 5077a1, rank 3, the rank-3 curve of least
  conductor.
The Brandt module has dimension about N/12, so by level the flow reaches the small-conductor records; rank-32 conductors
are about e^414. Across the X₁₁₅₂ family the same stripped, weighted sum is computed fiber by fiber: the predictor.

**Job I (2026-12-26): the doubling, measured** (Tom: "its doubleing 16 -32 so target 64"). The two rank-32 records are
not doublings: #4239 is generic rank 17 plus a fiber gain of 15, #6782 is 16 plus 16. The mechanism that does add a
second copy of the rank is base change: along s² = q(T), rank E(ℚ(s)) = 17 + rank E^q(ℚ(T)), and a generic rank of 32 or
more over ℚ(s) would by Silverman give rank ≥ 32 on all but finitely many fibers, with every point a specialized section.
Job D bounded r_q from below (points found, max 1). This job measures r_q itself, by Rosen–Silverman (Nagao's formula, a
theorem given Tate's conjecture for the twisted surface): r_q = mean over p of −(1/p) Σ_t χ_p(q(t)) a_p(E_t), weight log p
over 223 < p ≤ X, one FFT correlation per prime (tool `scripts/rank33/twist_predict.py`, stdout only).
- Calibration: no twist predicts 16.84 at X = 2500 (rank 17); the 300 exact hole twists of job D, each with a certified
  point of height 6, predict 0.89 ± 0.06 (rank 1, rising with X: 0.85 at 1500).
- Every quadratic and linear q = c₂T² + c₁T + c₀ with |cᵢ| ≤ 30 (223,028 of them, content squarefree): mean 0.00, sd 0.06,
  maximum 0.27. Constant twists: |r| ≤ 0.6, rank 0 (a constant twist is still a K3, so it can add at most 1).
- So quadratic base change adds 1 at the 41,583 hole quadratics and 0 at every small q: 17 → 18, not 17 → 34. This is the
  Noether–Lefschetz count of job D seen in the Frobenius traces. A rank-64 fiber would need a family of generic rank about
  32, which no base change of this fibration gives at these q.
- The rank-16 fibration of #6782 (ICARM commentary; Sage, stdout): fibers one I₂ at T = −1/8 and 22 I₁, smooth at ∞,
  no torsion, so ρ = 2 + 1 + 16 = 19 and its Mordell–Weil lattice has det 1152/2 = 576 and heights ≥ 3.5: rootless, so
  neither E₈ ⊕ E₈ nor D₁₆⁺ (det 1, 480 roots). The E₈ ⊕ E₈ of a K3 is in H²(X, ℤ) = U³ ⊕ E₈(−1)², not in its sections.

**All runs stopped 2026-12-26 00:47** (Tom: "stop all the runs and lets recalibrate"). The predictor stopped in box Bm at
b = 670,000 of 10⁶: best survivor S1 = 13.52 at T = −2843563/530267 (over 211 < p ≤ 10⁴; #6534 scores 13.51 and #4239
12.51 there), not rescored to 10⁶ primes, survivors in the session scratchpad only. The two full 2-descents on #4239 (PARI
`ellrank`, Sage `simon_two_descent`) were stopped after 33 minutes with no output, so whether record-scale points can be
certified here is still open.

**The maze (2026-12-26, Tom: "as we double and increase rank we get less solutions but more options because the paths
are just few and complicated its a maze").** An expected-dimension count, not a theorem. Elliptic surfaces over ℙ¹ with
Euler characteristic χ have 10χ − 2 moduli (y² = x³ + a x + b, deg a ≤ 4χ, deg b ≤ 6χ, less PGL₂ and scaling), and the
Shioda–Tate ceiling on the rank is also 10χ − 2 (the options). Each extra section is a Néron–Severi class that must stay
of type (1,1) against p_g = χ − 1 holomorphic 2-forms, so it costs χ − 1 conditions. The expected reachable rank is then
(10χ − 2)/(χ − 1) once χ ≥ 2: χ = 1: 8 at no cost; χ = 2 (K3): 18; χ = 3: 14; χ = 4: 12.7; falling to 10. The K3 is the
peak, which is why every overall record since Elkies 2006 is a K3 fiber. Inside one surface the gluing levels raise the
genus of the parameter curve: one condition (26 for ℤ/8, 41,583 holes on X₁₁₅₂), two sharing a root give genus 0 (three
ℤ/8 families), three on four roots give genus 1 (sparse points), four need five or more roots and genus ≥ 5 (finitely
many, Faltings). The exceptions are special symmetric surfaces (Shioda's Delsarte surfaces reach rank 68 over ℂ(t)),
whose extra classes are mostly defined over cyclotomic fields, not ℚ. Past the built-in rank, Park–Poonen–Voight–Wood
predict the curves of rank ≥ r up to height H number H^{(21−r)/24}, finitely many above 21: the records are those few.

**The X₁₁₅₂ lattice in the Grassmannian (2026-12-26, Tom: "Yes, do X₁₁₅₂").** `Vendor/Whole/Dec26/GrassmannCluster/X1152.lean`:
the job-A lattice `L` (rank 17, det 1152, discriminant group `ℤ/1152`) has a rank-3 partner `T' = [[2,1,1],[1,−2,0],[1,0,−230]]`
of signature (1, 2) and discriminant form `−q_L` (Sage `genera`); `L ⊕ T'` glued along `ℤ/1152` is even unimodular of signature
(18, 2), and splitting two hyperbolic planes leaves `E₈ ⊕ E₈` (two root components), so it is the `Gr(3,14)` rung. Lean:
`x1152_embedding` (explicit primitive embedding, left inverse, complement `T'`), `x1152_in_rung`.

**What `T'` is (2026-12-26, Tom: "find out what T′ is"; Sage, stdout).** Since `det L = 1152 = |disc NS(X₁₁₅₂)|`,
`NS = U ⊕ L(−1)` (rank 19, no reducible fibres), so `T'(−1)` is the transcendental lattice of X₁₁₅₂ (signature (2, 1);
its genus has one class: indefinite, rank 3, discriminant group cyclic). By Morrison's Shioda–Inose theorem (`ρ = 19`) there is an abelian
surface `A` with `T(A) ≅ T(X₁₁₅₂)`, and then `NS(A) ≅ T'` (same genus, one class). Facts, each checked:
- 2-adic symbol `1^{−2}_{II} [128^{−1}]_3`, 3-adic `1^{2} 9^{−1}`; anisotropic primes: none, so `T'` is isotropic over ℚ
  and `A` contains an elliptic curve: `A` is isogenous to `E × E'` with `E ~ E'` non-CM.
- `T'` is not in the genus of `U ⊕ ⟨−1152⟩` (`A` is not itself a product of two curves) nor of `⟨−128⟩ ⊕ [[±2,1],[1,∓4]]`.
- Its even Clifford algebra is split (`M₂(ℚ)`), order of reduced discriminant `576 = 24²`. The ternary form `576·nrd` on
  `(O^♯)⁰` gives back `T'`'s genus for `O = ℤ[F] + 24·M₂(ℤ)` with `F = [[1,1],[1,0]]` (the Fibonacci matrix, `ℤ[F] = ℤ[φ]`),
  and for `ℤ[(1+√−19)/2] + 24·M₂(ℤ)`; not for the Eichler order of level 576 (that one gives `U ⊕ ⟨−1152⟩`, the method's
  check), nor `ℤ[ω] + 24M₂`, `ℤ[i] + 24M₂`. `ℚ(√5)` and `ℚ(√−19)` are inert at 2 and at 3, `ℚ(√−3)`, `ℚ(i)` are not: the order
  is the non-split Cartan order of level 24 (at 2: `ℤ₂[φ] + 8M₂(ℤ₂)`, at 3: `ℤ₃[φ] + 3M₂(ℤ₃)`, `ℤ_p[φ]` the unramified quadratic ring). Its unit group
  `{A ∈ GL₂(ℤ) : A ≡ a + bF mod 24}` acts on `T'` by conjugation, so `SO(T')` (= `Aut O`) contains the level-24 non-split Cartan
  group with finite index. Which finite-index subgroup is the K3 family's period group (acting trivially on `ℤ/1152`) is not
  computed.
- Explicit: in the basis `E₂₁`, `(E₁₂ − E₂₁)/24`, `(−E₁₁ − 23E₂₁ + E₂₂)/24` of `(O^♯)⁰` the form `576·det` has Gram
  `M = [[0,−24,0],[−24,2,23],[0,23,−2]]`, and `P = [[−8,5,−6],[5,−3,11],[−8,5,−7]]` (det 1) has `Pᵀ M P = T'`.
- Inside `T'`: `e₁, e₂` span the golden norm form `[[2,1],[1,−2]] = 2(a² + ab − b²)`, its complement is `⟨(2,1,−5)⟩` of norm
  `−5760 = −10·24²`, and `T' ⊃ [[2,1],[1,−2]] ⊕ ⟨−5760⟩` with index 5.
- **In Lean** (Tom: "Prove it in Lean"): `Vendor/Whole/Dec26/GrassmannCluster/FibonacciOrder.lean`. In the integer coordinates
  `dualVec α γ n = [[α/24, n − (α+γ)/24], [γ/24, −α/24]]` of the trace-zero dual (`mem_dual_iff`) the form is
  `576·det = −det(α − γF) − 24nγ` (`det_dualVec`), Gram `[[−2,1,0],[1,2,−24],[0,−24,0]]`, congruent to `T'` by
  `[[3,5,7],[−5,−8,6],[0,0,1]]` (`fib_iso`); `fib_complement` (in the rung), `fibUnit_acts` (determinant-one units act by
  isometries); 17 theorems, standard axioms.

**The K3 family's period group (2026-12-26, Tom: "compute the K3 family's period group"; Sage, stdout).**
- `SO(T') = Aut O = N(O)/ℚ^×` (Voight ch. 22; `C₀(T') ≅ O` since `O`'s norm form is `T'`). Each `O_p` lies in one maximal order,
  `M₂(ℤ_p)` (an unramified `ℤ_p[φ]` fixes one vertex of the tree), so `N(O) = ℚ^× · Γ_N` with
  `Γ_N = {g ∈ GL₂(ℤ) : g mod 8 ∈ N_ns(8), g mod 3 ∈ N_ns(3)}`, `N_ns = C_ns ⋊ ⟨σ⟩`, `σ = [[−1,−1],[2,1]]` (`σFσ⁻¹ = 1 − F`,
  `σ² = −1`): `SO(T') ≅ Γ_N/±1`.
- `O(A_T)` for `A_T = ℤ/1152`: `u² ≡ 1 mod 2304`, i.e. `u ≡ ±1 mod 128` and `±1 mod 9`, `(ℤ/2)²`.
- The character `χ : Γ_N → O(A_T)`: `g = a + bF + 24k` acts on `(O^♯)⁰` by `x ↦ g x adj g`, which is multiplication by `det g`
  on `A_T` (a polynomial identity in `a, b, k`), so `C_ns(24)` and `Γ(24)` act trivially; `σ` at 2 alone gives `(−1, +1)`, at 3
  alone `(+1, −1)`, at both `−1` (every class mod 24 checked, 48 of each with `det ≡ ±1`). Onto, as Nikulin 1.14.2 says.
- **The period group** (lattice-polarized family, Dolgachev: `Õ(T)`, the isometries trivial on `A_T`; `−1_T` acts trivially
  on the period domain, so its image in `SO(T)` is `χ = ±1`): `C_ns(24) ∪ σ·C_ns(24)`, `σ` at 2 and 3 together. `F` (det −1,
  in `O`) swaps the two half-planes, so the family's curve is `ℍ/Γ_K3`, `Γ_K3 = {g ∈ SL₂(ℤ) : g mod 24 ∈ C_ns(24) ∪ σC_ns(24)}`:
  **index 96, genus 3, 4 cusps, 16 elliptic points of order 2, none of order 3.**
- Beside it: `C_ns(24)` alone, index 192, genus 13, 8 cusps; the full normaliser (`σ` at 2 and 3 separately, all of `O(T)`:
  K3s with `NS ≅ U ⊕ L(−1)` without a fixed marking, since `O(M) → O(A_M)` is onto by Nikulin 1.14.2), index 48, **genus 1**,
  2 cusps, 12 elliptic points of order 2.
- Not computed: equations and Jacobians of these curves, and where X₁₁₅₂ sits on them.
- **In Lean** (Tom: "Prove it in Lean"): `Vendor/Whole/Dec26/GrassmannCluster/PeriodGroup.lean`, 18 theorems, standard axioms.
  `mem_star_iff` (the dual lattice is `starVec k₁ k₂ k₃`), `star_cyclic` + `w_order` (`Λ*/Λ = ℤ/1152`, generator
  `w = starVec 1 0 0`), `bil_w` (`q(w) = −5/1152`), `disc_aut` (`u² ≡ 1 mod 2304` iff `u ≡ 1, 127, 1025, 1151 mod 1152`);
  `cartan_disc` (`a + bF + 24X` acts by its determinant), `cartan_trivial`; `sigma_disc` (`σ` acts by `−1`),
  `sigmaTwo_disc` (`s₂ = [[−8,−13],[5,8]]` by 127), `sigmaThree_disc` (`s₃ = [[−13,5],[5,−2]]` by 1025), each preserving `Λ`;
  `flip_classes` (their classes mod 8 and mod 3), `cartan_sl2_card` (48 norm-one classes mod 24). The completeness of the
  four classes (`SO(T') = Aut O`) and the genus are the Sage computation above.

**The curves, and where X₁₁₅₂ sits (2026-12-26, Tom: "Find the curves"; LMFDB connector, Sage and Python, stdout).**
- **The period curve is LMFDB `24.96.3.iz.1`, named `Xns+(24)`**: our group `C_ns(24) ∪ σC_ns(24)` is `GL₂(ℤ/24)`-conjugate
  to its generators (and so is its transpose; GAP `IsConjugate` on the action on `(ℤ/24)²`); none of the seven other
  `24.96.3` groups with the same `ν₂, ν₃`, cusps matches. Canonical model, plane quartic:
  `x⁴ − 2x³y − x²y² + 2xy³ + 2x³z − 2x²yz − 2xy²z + 2y³z − x²z² + 2xyz² + 2y²z² − 2xz³ + 2yz³ = 0`; Jacobian isogenous to
  `576.2.a.b × 576.2.a.c × 576.2.a.e`, analytic rank 3; cusps one orbit of 4 over `4.4.2304.1`. Rational points with
  `|x|, |y|, |z| ≤ 60`: twelve, `(−7:1:4), (−4:4:1), (−2:0:1), (−1:0:1), (0:0:1), (0:1:0), (1:−1:0), (1:0:1), (1:1:0), (2:1:0),
  (4:1:4), (7:4:1)` (LMFDB's points table lists none of them; its count of known rational points is 1).
- **The unmarked curve is LMFDB `24.48.1.mk.1`: `y² = x³ + 8`** (576a1, CM by `ℤ[ω]`, rank 1, generator `(1, 3)`,
  2-torsion `(−2, 0)`). It is `X_ns⁺(8) ×_{X(1)} X_ns⁺(3)`: its `j`-map factors through `s = y`,
  `j = −2¹⁸ (s+2)³ (s²+4s+8)³ (s²+12s+24)³ / (s²−8)⁸` (`X_ns⁺(8)`, a line), and `j` is a cube iff `s² − 8` is a cube, the
  curve `s² = w³ + 8`.
- **Frobenius on X₁₁₅₂'s transcendental lattice** (point counts of the Weierstrass model over `𝔽_p`, at the 78 primes
  `197 ≤ p ≤ 733` where `Δ mod p` has degree 24 and is squarefree; every prime below 197 fails that test for this model):
  `t_p = #X(𝔽_p) − 1 − p² − 19p` satisfies `t_p = χ(p)(a_p² − p)` with `a_p ∈ ℤ` at every one of them, and the `𝔽_{p²}` counts
  agree (`p = 223`: `−32829`; `p = 197`: `97352`). `χ = (−32231467/·)`, `32231467 = 19·43·39451`. At every `χ = −1` prime
  `a_p ∈ {0, ±24, ±48}`: the trace of the non-Cartan coset of `N_ns(24)` is `0 mod 24`.
- **X₁₁₅₂'s point**: of the rational points `n·(1,3) + T` (`|n| ≤ 6`) of `y² = x³ + 8`, exactly one, `(46, −312)`
  (`46³ = 312² − 8`), gives a curve with `a_p² = ` X₁₁₅₂'s at all 78 primes (the others match at most 14):
  `E : j = (2⁵·3·5·31·41·47·83·293 / 23⁸)³ = (697317169440/78310985281)³`, non-CM, `j − 1728 = −2⁶3⁶7⁴11²59²67²73²3673² ·
  19·43·39451 / 23²⁴`, twist-minimal model `[0, 0, 1, 468240736152891010, −148374586624464876247316957]`, conductor
  `19²·23·43²·39451²`. So X₁₁₅₂'s twist field `ℚ(√−32231467)` is `ℚ(√(j−1728))`, E's Cartan field, and `T(X₁₁₅₂)(1) ≅
  χ ⊗ Sym²(ρ_E)` on these primes. Since NS is defined over ℚ, Galois acts on `A_T` trivially, so the sign of the flip at 2
  equals the sign at 3 (both are `det` on `T`): E's mod-8 and mod-3 Cartan characters agree, and E gives a rational point
  of `X_ns⁺(24)` over `(46, −312)`.
- **Pinned (Tom: "Pin the point").** LMFDB's `j`-map of `24.96.3.iz.1` (`modcurve_modelmaps`, two forms of degree 25,
  `j = 2¹⁵3³·N/D`; carried over in chunks and checked against LMFDB's `md5` of both strings, `0cd84cf2…` and `df88a1bd…`),
  evaluated at the twelve points: **X₁₁₅₂ is `(−7 : 1 : 4)` and `(4 : 1 : 4)`**, the only non-CM pair, `j = j(E)` exactly.
  The others: `(−2:0:1), (1:0:1)` `j = 0` (`D = −3`, over the origin of `y² = x³ + 8`); `(0:1:0), (1:1:0)` `D = −19`;
  `(−1:0:1), (0:0:1)` `D = −43`; `(1:−1:0), (2:1:0)` `D = −67`; `(−4:4:1), (7:4:1)` `D = −163`. Each pair is swapped by
  `w : (x:y:z) ↦ (y − z − x : y : z)`, which preserves the quartic and the `j`-map (both checked exactly): the deck involution
  of `X_ns⁺(24) → y² = x³ + 8`, the golden flip at one prime. The CM point `D = −11` of `y² = x³ + 8` (over `(2, −4)`,
  `j = −32768`) does not lift: 3 splits in `ℚ(√−11)`. So the six rational points of `y² = x³ + 8` that lift are the five CM
  discriminants inert at 2 and not split at 3 and X₁₁₅₂'s curve, and the period curve's twelve small points are their lifts.
- **In Lean** (Tom: "Prove it in Lean"): `Vendor/Whole/Dec26/GrassmannCluster/X1152Point.lean`, 17 theorems, standard axioms.
  `quartic_swap` (`w` preserves the quartic), `pts_on`, `pts_swap`; LMFDB's `j`-map as two 75-monomial lists (parsed from
  the md5-checked strings and checked against them at random points): `jMap_X1152` (`j = jE` at `(−7:1:4)`, `(4:1:4)`),
  `jMap_CM` (the ten CM values); `jS_cube`, `point_E`, `jS_E`, `jS_CM`, `points_CM` on `y² = x³ + 8`; `E_j` (Mathlib's
  `WeierstrassCurve.j` of E is `jE`, through `RH.Thesis.FLT167.j_eq_of_Δ_mul`), `jE_sub_1728`, `cartan_disc_factor`;
  `trace_197`, `trace_223` (kernel point counts of X₁₁₅₂'s Weierstrass model and of E: `t_p = (−32231467/p)(a_p(E)² − p)`).
  Cited: that the quartic and `jMap` are `X_ns⁺(24)` (LMFDB), and the trace identity at the other 76 primes (Sage).
