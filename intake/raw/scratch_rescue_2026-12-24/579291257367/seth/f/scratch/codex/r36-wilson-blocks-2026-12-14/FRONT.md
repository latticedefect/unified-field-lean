# Single-row obstruction for the pinned SU(2) Wilson law

Local draft, Track A. Base 4b716a3c in the November YM checkout. No repository or remote changes.

## What was proved

Take real β, lattice side n h, n ≥ 8, h ≥ 2. Let B be mask j and A its cyclic successor i, with ¬Apart i j, S = A ∪ B. At fixed exterior x write T(F) = ∫ w F dH, H the pinned product Haar probability and w the full Wilson density. The normalized expectation is E(F) = T(F)/T(1). Put c = 15/34. Use real continuous X and Y on the opposite spatial rims in that order, with Quiet B X and E(X) = 0. Quiet means invariance under gauge changes that leave all links outside the designated mask fixed. For this orientation no extra centering or quietness of Y is needed.

A strict violation 2E(XY) > c[E(X²) + E(Y²)] forces the following.

1. Refresh the band D_k of time radius k around all of B ∖ A inside S by conditional Wilson expectation, then pin the exterior. The predictor Q_k from X is centered, quiet and supported on the spatial links of a single time row j h + h + k modulo n h for k + 2 < h. The proof uses plaquette range, separation of the exclusive masks, and a gauge change removing temporal edges. See [pred_row](VCPath.lean#L65).
2. Write e_k = T(Q_k²). Nested refresh yields T(Q_k Q_l) = e_l for k ≤ l. Thus T((Q_k − Q_l)²) = e_k − e_l. The opposite rim stays outside the refreshed band, so T(Q_k Y) = T(XY). Expanding T((Q_k − cY)²) ≥ 0 gives c² T(X²) < e_k ≤ T(X²), with the upper bound by projection. See [row_cov](VCPath.lean#L35) and [row_floor](VCPath.lean#L111).
3. For a continuous pinned Haar-preserving change g fixing links outside S and all spatial links on the later row l, set w′ = w ∘ g. Define C_g(U) = (1/2)∫ ww′(U − U ∘ g)²/(w + w′) dH. With u = U, v = U ∘ g and y = V = V ∘ g the exact pointwise identity is

   (w + w′)[w(u − y)² + w′(v − y)²] = ww′(u − v)² + [w(u − y) + w′(v − y)]².

   Dropping the last square after division by w + w′ > 0 and integrating gives C_g(U) ≤ T((U − V)²). The two terms on the left integrate equally by Haar preservation. No invariance of w is assumed. In particular C_g(Q_k) ≤ e_k − e_l. See [move_le](VCWindow.lean#L94).
4. For every nondecreasing finite schedule K with K_d + 2 < h, set E_i = e_{K_i}. Summing 1 − E_{i+1}/E_i ≤ log E_i − log E_{i+1} shows that total fractional loss is strictly below −log(c²). See [row_obstruction](VCWindow.lean#L161). With h ≥ 4, consecutive rows give a single nonzero centered quiet U at some step a < h − 3 such that **all** admissible g fixing the next row satisfy C_g(U)/T(U²) < 2 log(34/15)/(h − 3). The same U obeys the small adaptive shear inequality of [shear_obstruction](VCResidual.lean#L226). The shear amplitude restriction 16|β| phase(M) ≤ 1 still depends on β.

The converse sufficient test [row_sign](VCResidual.lean#L41) uses lower bounds r_i on C_g(U)/T(U²) for every admissible nonzero row test. A move may depend on U. The schedule and gains may depend on the pin and must precede the tests. Either Σ r_i ≥ −log(c²) or ∏(1 − r_i) ≤ c² suffices. In the product case a strict violation forces 0 < E_{i+1} ≤ (1 − r_i) E_i. Multiplication gives E_d ≤ c² T(X²), a contradiction. Three intervals with r_i = 7/16 work arithmetically because (9/16)³ = 729/4096 < 225/1156. [Exact typed test](VCAudit.lean#L76).

**Evidence.** Local Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. [Manifest](front-modules.sha256) SHA-256 7ce6388c7ccc8b07326ab3e9d20881b44e6e49591bd69d2de653f015af0684c2. [Replay log](front-replay.txt) records eight module kernel replays, five typed examples and 57 axiom reports including dependencies. Only propext, Classical.choice and Quot.sound occur. [Runner](front_replay.py) uses the existing local dependency cache and the shared compute reservation. The [entry module](VCBands.lean) imports JFScale and RSDecay, keeping reused tower and placement facts in FrontBase to avoid the earlier LCScale name collision.

Public ASTERISM graph references used for research follow. The first is a tower law for nested σ-algebras m₁ ≤ m₂ ≤ m₀ with σ-finite μ trimmed to m₂ and values in a complete real normed space. ASTERISM records local verification at Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, with the same three standard axioms. The [real specialization](VCAudit.lean#L68) checks on the project pin. The Wilson proof uses direct integrals at each fixed exterior, avoiding any exceptional set of pins.

- [MeasureTheory.condExp_condExp_of_le](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean) `checked:995980f1f86b4985c17fe5a20c65c703f7ff4c81b545ea3f0d5bcc04be992492`
- [MeasureTheory.norm_condExpL2_le](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL2.lean) `checked:dc547e3b0f9aa7ef4b53e23afe062f16d6949c91b4c304f82cfbba7748264c14`
- [ProbabilityTheory.integral_condVar_add_variance_condExp](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Probability/CondVar.lean) `checked:5783eb328c859c7c2a651e22e0073cc82e8266aa0d9b120de4fce79bc6b49ad0`
- [Real.log_le_sub_one_of_pos](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:5d7675154b22995f2dfc9dee392fc9cb357658d8da10798d21538e325abd72ce`
- [Real.log_div](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:573cb608f65ef5703a6a70131079b35a1e6e969cc6c6941630200334496cb8f7`
- [Real.log_mul](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:7ec3d05bbe7ac83d76379cf8fa2e28a8c613d48ec6fbdb229c7b5e9d6085a3b4`
- [Real.log_lt_log](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean) `checked:bc6b3f4fb90cdf7a67ac98a6aa42bd2820119373a778a8ec26102fba3cce8346`
- [Finset.sum_range_sub](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean) `checked:e6e3eb9012c33537ab47dd7a9cad63c2ee7702525443aedb896bf8982acff60a`
- [Finset.prod_range_succ](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean) `checked:f32b152b1370b203b6d6ba066d34488b7e093cc59982a3ae7bee99370e0e24dc`
- [ZMod.val_natCast_of_lt](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/ZMod/Basic.lean) `checked:bd6c2b59441e5f53f3a7b4d6bbcbc17bb2d1452a048b7f7143aa1f5228cf231a`

## Which previously open hypothesis this removes

One no longer needs to assume that a bad full-rim pair can be detected on one spatial row or that a Haar change preserves Wilson weight to bound its cost. Both steps are proved on the actual pinned law, without angular truncation. [residual_of_rows](VCResidual.lean#L102) preserves the three-axis exterior test, its order of quantifiers and both orientations. This does not discharge the uniform contraction hypothesis.

## What remains unproved

No positive uniform RowGain is certified. The sufficient condition may be stronger than needed. [row_decay](VCResidual.lean#L125) bounds the iterated limsup at m by (16/25)^m times the zero-time one, volume first and then refinement, conditional on eventual RowCriterion, the stated geometry, time localization, variance bounds and bounded zero-time limsup. A nontrivial continuum limit, reconstruction, physical spectral gap and extension to every compact simple group remain open here.

## Next smallest decisive question

On a good pin, can a coordinated family of Haar-preserving changes fixing a later row move each nonconstant centered quiet row test by a fixed fraction in the weighted square above? First test the three-interval 7/16 criterion against collective slow modes in increasing volumes. Individual-link bounds alone do not establish collective loss. A counterexample to this sufficient criterion would not refute the original sign estimate.
