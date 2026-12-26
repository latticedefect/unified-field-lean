# torsion_record: a rank-7 elliptic curve over ℚ with torsion ℤ/8 (2026-12-26)

Tom: "doesn't have to be rank 33 just a record", "Torsion record, rank 7".

## The record (ICARM snapshot 2025-12-25 20:41; Dujella's tables z8.html, z2z6.html, generic.html, read 2026-12-26)
- ℤ/8: rank 6, five curves: Elkies 2006, Dujella–MacLeod–Peral 2013, Voznyy 2021 (two), Meghezzi 2026. No rank 7.
- ℤ/2×ℤ/6: rank 6, five curves: Elkies 2006, Dujella–Peral–Tadić 2015, Dujella–Peral 2020 (two), Firsching 2026.
- Generic rank over ℚ(t): 2 for both (Dujella–Peral 2012, MacLeod 2013, Dujella–Kazalicki–Peral 2021, and 2026 work);
  over ℚ via a positive-rank parametrizing curve: 3 for ℤ/8, 4 for ℤ/2×ℤ/6.

## What was built (tools in `scripts/torsion_record/`, stdout only)
- `family_rank.py`: Rosen–Silverman generic rank of a family y² = x(x² + Ax + B). The ℤ/8 family A = 2(r⁴ + 2r² − 1),
  B = (r² − 1)⁴ (a K3, fibers I₈ I₈ I₄ I₂ I₁ I₁): −0.06 (rank 0). Voznyy's base change r = 24t/(t² − 6): 0.85 (rank 1), so
  his rank-6 curve is 1 + 5.
- `twist_scan_z8.py` (from the rank-33 twist predictor): every quadratic base change s² = q(r) with |cᵢ| ≤ 30
  (223,028): 26 add one point (0.91 to 1.05), none adds two (Shioda–Tate caps a twist of this K3 at 2). The x₀-search of
  `z8_conditions.sage` also found r² + 1, 2r² ± 1, r² − 5, which the predictor shows are torsion growth, not rank.
- `z8_rank2.sage`: conditions sharing a rational root give a genus-0 biquadratic cover, so a rank-2 family. Among the 26
  they form a chain (25r² − 16, 15r² ∓ 17r + 4, −3r² ± 14r + 5, −4r² ± 15r + 25), giving three families up to r ↦ −r:
  c+d: r = (5u⁴ − 210u² + 605)/(u⁴ + 278u² + 121), a+b, b+c′. Predicted generic rank 1.93, 1.98, 1.96 (rank 2), equal to
  the best known. Three conditions on four common roots give a genus-1 curve, so rank 3 only at its rational points.
- The five rank-6 curves located on the conditions: Voznyy 2021a satisfies 25r² − 16, Dujella–MacLeod–Peral
  −7r² + 16, the other three none with |cᵢ| ≤ 30; none satisfies two. So every known rank-6 ℤ/8 curve is a rank-1 family
  plus a gain of 5; rank 7 on the rank-2 families needs the same gain of 5.
- `sieve_z8.py`: Mestre sieve over u = m/n. c+d, box 300: background S(p ≤ 2000) 2.58 ± 0.93, best 6.40 (z 4.1) at
  u = 136/135. `rank_fibers.gp`: PARI `ellrank` on fibers; on the c+d top fibers (discriminants about 10²⁰⁰) it did not
  finish 9 curves in 15 minutes, so certification needs a faster descent (the 2-isogeny Selmer groups) before a search.

## Rank-33 aside (Tom: "if you can find a 32 one Id be impressed")
The four best survivors of box Bm rescored to 10⁶ primes (S1c over 211 < p ≤ 10⁶; background 16.17 ± 0.91, #4239 23.62,
#6534 24.49, #5160 (rank 24) 22.75, #4594 (25) 21.42, #4647 (21) 21.34): −1580818/620263 21.77, −2843563/530267 20.96,
−1603327/352827 19.97, −1967471/303624 19.59. The best sits between the rank-21 and rank-24 curves, below both rank-32s.

**Correction (same night):** `ellrank` takes 0.1 to 0.4 s per c+d fiber; the 15 minutes were `ellminimalmodel` factoring the
200- to 300-digit discriminants. Ranks on 9 fibers: 3, 2, 2, 2, [0, 4], 3, 3, [2, 4], 3 (the top-scored 136/135, 199/184,
67/143, 115/254, 147/230 first); the score did not track rank on this sample.

**Stopped 2026-12-26** (Tom: "Stop the hunt"), on the view that a ℤ/8 rank-7 curve needs a gain of 5 over a rank-2 family
that several groups have sought since 2006, and would not bring attention to the Lean work. Not to be resumed unless Tom
asks. Everything above stands as tools: the predictor, the 26 conditions, the three rank-2 families, the sieve.
