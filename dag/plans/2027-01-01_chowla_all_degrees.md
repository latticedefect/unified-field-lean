# 2027-01-01: two-point Chowla over 𝔽_q[t] in every degree (the twin parity input, function-field side)

Tom, 2027-01-01: "can we prove hodge or twin primes yet", then "Twin parity input".

Over ℤ the input is `RH.TwinPrime.TwinParityZ` (two-point Chowla), stated, open. Searched the tree (search_tree @twins,
Chowla/Matomäki/Radziwiłł/entropy decrement across Lean and notes): nothing over ℤ beyond the reductions
(`parity_input_chain`, `twin_forced_chain`, `twinParityZ_iff_rank_parity`). Over 𝔽_q[t] the tree had degree 2
(`chowla_quadratic`); `dag/plans/2026-12-23_missing_joins.md` §527 lists the higher degrees (Carmon–Rudnick) as not here.
What the tree has for them: Pellet (`RH.TwinPrime.pellet`), Stepanov's bound for `Σ χ(f(x))`
(`P2MW.S_WeilStepanov_weil_stepanov.solution`, built). Mathlib: resultant, discr, Schwartz–Zippel, trdeg.

Folder `Vendor/Whole/Jan01/ChowlaAll/`; paper proof `PROOF.md` (Carmon–Rudnick arXiv:1205.1599 v3 read in full).

| part | file | statement | agent |
|---|---|---|---|
| A | Reduce.lean | `monicOf_injective`, `monicOf_range`, `sum_monicOf_eq`, `twin_sum_eq` | done |
| B | Specialize.lean | `Dgen_map_eval`, `famGen_map_eval`, `Dgen_eval_point` | done |
| C | NonSquare.lean | `inner_bound` | done |
| D1 | DiscrRoots.lean | `discr_add_C_eq` | done |
| D2a | ResNonzero.lean | `resultant_ne_zero_generic` | done |
| D2b | DiscrNonzero.lean | `Dgen_zero_separable` | done |
| E | Count.lean | `Dgen_natDegree_le`, `Phi_totalDegree_le`, `bad_card_le` | done |
| — | Chowla.lean | `Phi_ne_zero`, `chowla_two_point`, `chowla_two_point_limit` | me |

After: `Vendor.lean` import line, `docs/ARCHITECTURE.md` line, `dag/STATE.md` "Now", `LIVE_PROOF.md` if a row changes,
joins record entry, `docs/record/primes-and-zeta.md` (twin section), `docs/SEARCH_VOCABULARY.md` @twins names.

**Done 2027-01-01.** The guarded queue build of `Vendor.Whole.Jan01.ChowlaAll.Chowla`: 8725 jobs, 0 errors; every theorem standard axioms. Join 817. Records written: Vendor.lean, ARCHITECTURE, STATE Now, primes-and-zeta, SEARCH_VOCABULARY. LIVE_PROOF §§1–4: no row (twin primes is not a target row).
