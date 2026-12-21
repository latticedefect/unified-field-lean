# one_class_bound — 2026-12-21

Tom, 2026-12-21: "Work it out", then "File it" (what E8's one-class genus gives for bounding T_p on the degree-8 harmonic; the direction is in `intake/raw/plans_2026-12-18/turok_cm_hartnoll_mp/NOTES.md`).

## Proposal
- QUESTION: What does E8's one-class genus give for the Hecke eigenvalue on the degree-8 harmonic? For each isotropic line x of F_p^8 (p = 3, 5) the Kneser neighbour's roots are the old roots (roots r of E8 with r.x = 0 mod p) and the new roots z/p (z in E8 of norm 2p^2, z mod p in x minus 0) (RH.E8Jitterbug.neighbour_roots). S_l = sum over them of (w_0 + i w_1)^8 in doubled coordinates, the summand of RH.E8Jitterbug.jitter; lambda_p = sum_l S_l / S(E8), S(E8) = 30720. The direction note (turok_cm_hartnoll_mp/NOTES.md, 2026-12-20) reads: at rank 8 the genus is one class, so there is nowhere for an eigenvalue outside the Ramanujan range to sit.
- HYPOTHESIS: The direction note's reading: the one class alone confines lambda_p to the Ramanujan window [p^5 + p^4 + p^2 + p, p^5 + p^4 + 4p^3 + p^2 + p]. Measured as: the bound the one class gives term by term, N_p * max_l |S_l| / S(E8) (each neighbour is a copy of E8, so each term is a value of the same harmonic sum on a rotated frame), lies inside that window. Checks that must hold for the run to mean anything: (a) every neighbour has 240 roots; (b) lambda_p = p^5 + p^4 + p^2 + p + tau(p)^2/p^8 (RH.HeckeTau.jitter_eq_sym2 divided by 30720(p - 1)); (c) the old roots give exactly p^5 + p^4 + p^3 + p^2 + p + 1 and the new roots (tau(p^2) - p^8)/p^8 (RH.E8Jitterbug.old_part, jitter_eq).
- REFUTES: the term-by-term bound N_p * max_l |S_l| / S(E8) above the top of the Ramanujan window (the one class then gives only a window of width about 2 N_p, and the Ramanujan range needs cancellation between neighbours). If a check (a)-(c) fails the run is inconclusive.
- NODES: (none)

## Run
- command: `sage -python -I compute/sage/one_class_bound/one_class_bound.py`
- sage: SageMath version 10.9
- machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
- repo commit: 8268915154b5a47c7ef417c0c42956b2bffc0566 (the proposal and script were written before the run and are uncommitted at it)
- parameters: `{"primes": [3, 5], "coordinates": "doubled (y = 2v; all even or all odd; sum y = 0 mod 4)", "harmonic": "(y_0 + i y_1)^8"}`
- wall time: 23.1 s
- log: log.txt
