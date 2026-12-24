# Wilson blocks in finite periodic boxes

Local draft, 14 December 2026 Pacific. No cloud submission or repository change.

## 1. What Lean proved

All theorem names below are in R35.Block. Fix n ≥ 8, h ≥ 2, L = nh, any axis d and any real coupling β. Use the SU(2) Wilson measure on the four-dimensional periodic box, all link directions at each base point. Block i begins at ih and has 2h−1 layers modulo L. The exterior subspace Kᵢ is the closed span of the physical images of continuous observables off the block. Write Qᵢ for the orthogonal projection onto Kᵢ, Dᵢ = I − Qᵢ, A = ∑ᵢ Dᵢ.

* [wilson_vacuum](BCVacuum.lean#L79) shows that every completed centered row is orthogonal to ker A. Indeed Ay = 0 forces each Dᵢy = 0 by the energy identity. Pair y against continuous probes divided by the strictly positive Wilson weight. That pairing is invariant under refreshing the ith mask with independent Haar variables. A finite cover removes all variables while preserving the Haar integral. Apply this to the original centered probe times the weight and then take the closure. No bound uniform in volume on the inverse density is assumed.
* [separated_commute and separated_square](BCSeparated.lean#L63) hold at cyclic distances at least two. The masks are disjoint and share no action plaquette. The normalized conditional average only needs the touching plaquettes because all other factors cancel in its ratio. It preserves the other exterior, so self-adjointness and projection uniqueness give commutation. Hence ⟨Dᵢx,Dⱼx⟩ = ‖DᵢDⱼx‖². [signed_decomposition](BCExact.lean#L14) retains all ordered pairs, the diagonal, all squares and every adjacent signed residual, including the seam.
* [rim_iff_mean](BCInterface.lean#L92) proves equivalence at each c ≥ 0 between the two-block conditional mean bound [MeanTest](BCTest.lean#L24) and [RimTest](BCInterface.lean#L22). For masks S,T, each test retains the common exterior (S ∪ T)ᶜ and the links of the opposite mask outside its own that share a plaquette with its own. Both tests are orthogonal to every continuous common-exterior observable. Test the upper bound ⟨U,V⟩ ≤ c ‖U‖ ‖V‖ on that family. All inner products here are Wilson pairings.

For F supported off T, set U = Q_S F − Q_(S∪T) F and V = Q_T U. [mean_rim](BCRim.lean#L49) applies to the numerator and denominator of the conditional expectation. U and V thus have the stated supports. Conditional averaging preserves the pairing with every exterior test. Both are centered off the union and

    ‖U‖² = ⟨F,U⟩ = ⟨F,V⟩,       ‖V‖² = ⟨U,V⟩.

The test gives ‖V‖ ≤ c ‖U‖ and Cauchy–Schwarz gives ‖U‖ ≤ c ‖F‖, including zero vectors. Conversely take F = V in MeanTest. Pair U with Q_S V and subtract the union mean by centering. Cauchy–Schwarz recovers RimTest at exactly c. [The swap lemma](BCInterface.lean#L117) covers both orders. The equivalence is for this sufficient criterion only.

For each adjacent ordered pair the angle estimate gives 2⟨Dᵢx,Dⱼx⟩ ≥ −c(‖Dᵢx‖² + ‖Dⱼx‖²). Each block has at most two distinct neighbors. Summing gives ‖Ax‖² ≥ (1−2c)⟨x,Ax⟩. [neighbor_norm](BCContract.lean#L51) and [interface_stride](BCInterface.lean#L132) give the conditional centered row norm bound 1/2+c at separation 4h for c < 1/2.

**Evidence.** Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The frozen 151 upstream source and object pairs were hash checked. [24 local modules](branches_replay.txt#L138) and [three interface modules](rim-replay.txt#L12) passed Lean kernel replay. [Base audit](replay.txt#L79), [extension audit](branches_replay.txt#L203) and [interface audit](rim-replay.txt#L29) cover 29 + 63 + 15 distinct names and 6 + 6 + 3 typed examples. Only propext, Classical.choice and Quot.sound were allowed. Independent source reviewers checked the vacuum argument, separation, seam cost, conditional implication and interface equivalence. No open Lean holes in these results.

**Public evidence.** ASTERISM graph ID `source:d95254e910d8648ec8d011f2907a6538:67` is [OpenAI's projection commutation lemma](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/FreeWords/FreeWordCore.lean#L558). A bounded operator and its adjoint must preserve a subspace admitting an orthogonal projection in a complex Hilbert space. Source evidence only. [Our real proof](BCInvariant.lean#L39) uses self-adjointness of the loss maps. [Mathlib's real Cauchy–Schwarz inequality](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/InnerProductSpace/Basic.lean) for a real seminormed inner product space and x,y in it has ID `checked:a6d98e5c4903f8d5ebc510e1d24a65cb090c28ad0869b42072152a79c3a77ef6`. ASTERISM labels that entry locally checked on Lean 4.34.1 with propext, Classical.choice and Quot.sound. The project kept its own pins and used its own Mathlib.

## 2. Hypotheses removed

Both row-vacuum premises of the block comparison and every separated-pair sign premise are discharged under the finite-box conditions above. The adjacent test can use only the two indicated interfaces plus the entire common exterior, without a loss of constant.

## 3. What remains unproved

No fixed c < 1/2 has been established. For the proposed family n = v+8, h = k+2, aₖ = τ/(4h), the bound must hold for every sufficiently large cutoff index k and every v ≥ v₀(k) at that cutoff. The conclusion takes limsup in v first and then in k. The formal trajectory b(k) is arbitrary. No calibration to a nontrivial continuum theory, continuum existence, long-time spectral gap or general compact simple gauge-group result is established here.

## 4. Next decisive question

Can one choose a common c < 1/2 for the centered correlations of these two facing link sets under the Wilson law on the intended trajectory? Test observables localized on rare exterior data as well as typical ones. A violation would exclude this sufficient interface bound. It would leave the full signed estimate open, since the positive terms in BCExact might compensate.
