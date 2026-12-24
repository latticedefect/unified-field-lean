# The signed one-cycle remainder and its Wilson application

The source is `scratch/antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py` in YM-2026-11. Lines 1153–1182 concern a single cycle, both sides nonempty, and no selected crossing edges. This proof treats the third candidate `main_lp + rem_off`. The other two candidates, the minimum, the other selected edge sets and the 74-profile maximum require separate proofs.

## Source arithmetic

[GraphReadings](GraphReadings.lean) takes the four real readings total, A34, in ∪ A34, out ∪ A34 separately for each of the tags j0, j12, j1 and g. It applies the source clamps to the individual cells. The j0 tuple has first entry zero and uses 1 in its three differences regardless of the supplied A34 reading. The g tuple uses the measured A34 value and subtracts the vacuum in its first entry. For j12 and j1 there is no vacuum subtraction.

Write $q^o=q_b+q_c+q_d$ for the last three entries combined. [MainOff](MainOff.lean) uses $v_0=0$, $v_{12}=q_{12}^o$, $v_2=q_2^o$ and $v_g=q_g^o-q_0^o$ in `remOff`. The last difference remains signed up to the final clamp in `lp1c`. Independent upper estimates on both sides cannot justify subtraction. The Lean counterexample `independent_upper_bounds_fail` has exact masses $(2,1)$ and ordered upper bounds $(2,2)$.

[OffBlock](OffBlock.lean) bounds the norm of an operator between two ℓ² sums from an explicit decomposition into four main blocks and three residual blocks outside the first corner. The pointwise bounds use the seven block norms, including a joint square sum for the three residual blocks. `operator_mainOff_le` proves integrability and applies the earlier block integral theorem, monotonicity and Minkowski on the same probability space at $p=3,4$.

## What the projected graph supplies

[GraphSpectrum](GraphSpectrum.lean) takes a common spectrum of nonnegative masses for all four cells, indexed by twice-spin $k$. It recovers the clamped tuples from the raw readings and proves that subtracting the spin-zero, half and one terms from the gross energy leaves exactly the sum over $k≥3$. The off-corner clamp preserves this sum. [SpectrumInput](SpectrumInput.lean) constructs both one-cycle witnesses from the shared spectrum and two independent positive-spin decompositions. Neither tail budget needs a separate subtraction assumption.

[ProjectedSpectrum](ProjectedSpectrum.lean) constructs such readings on a real or complex Hilbert space. For the vacuum-subtracted coefficient $x_k$ let $P,Q$ be orthogonal projections retaining the in and out sides. The four masses are the squared norms of $PQx_k$, $(I-P)Qx_k$, $P(I-Q)x_k$, $(I-P)(I-Q)x_k$. Their sum is $‖x_k‖²$ unconditionally. Commutation on each coefficient identifies the four raw readings with the total, joint, in and out squared norms plus the appropriate vacuum. The centered spin-zero condition is $PQx_0=0$. Summability of the single weighted total energy implies summability in each cell. `gross_readings` identifies the constructed gross reading with all four weighted raw projection sums plus 1.

[ProjectedWilson](ProjectedWilson.lean) applies the finite periodic Wilson estimates of [WilsonMainOff](WilsonMainOff.lean) to those projection-derived readings. `wilson_le` uses the Haar decomposition for $β≥0$ and positive rank. `wilson_cubic_le` uses a quartic Haar decomposition at arbitrary $β$. `wilson_weighted_le` instead requires a decomposition of the operator scaled by $\exp(-S/p)$ at that $β$. All three need measurable operator norm, the matching pointwise operator split, and two `PositiveModes` inputs on the lattice Haar space. These contain low-spin even-moment bounds, control by the sum of three magnitudes, and a finite tail moment bounded in square by the weighted tail energy.

## Remaining identification

The projected graph is a mathematical construction. Matching it to `graph_int_G_fast` remains open. Lines 976–989 build heat-kernel weights through twice-spin 24. Lines 1359–1366 evaluate finite groups 2T and 2O and compute a separate one-loop Wilson label. They do not supply the projected Hilbert coefficients, the matching Wilson operator or its spin decomposition. In particular, the zero nonvacuum corner and every signed cell require proof on the intended measure. No exact identification of a finite-group average with SU(2) Haar, truncation error estimate, uniform volume bound or physical gap follows here.

All seven modules passed the pinned development compiler. See `ASTERISM-bridge.json` for the selected Workbench lookups and the small supplied-proof check. The enclosing packet controls independent replay and review.
