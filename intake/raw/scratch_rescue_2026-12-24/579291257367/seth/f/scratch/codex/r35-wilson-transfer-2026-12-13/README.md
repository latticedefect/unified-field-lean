# A local correction to the periodic Wilson two-slice operator

**Result at December 13, 2026.** On a periodic four-dimensional SU(2) lattice of side $L\ge 2$, for $0\le\beta\le 3/50$, [the endpoint theorems](SpokeEndpoint.lean) connect the [earlier triangle estimate](../asterism-r35-crossings-2026-12-13/README.md) to physical Wilson correlations. They include every spatial subgraph and all twelve mixed time-space plaquettes at the selected site.

For a site $x$, choose two times $s,t$ different from the time of $x$. Write $T$ for the operator whose matrix elements are the full normalized Wilson expectations of the product of the two spatial slice probes. In $B_x$, remove the **normalized** densities of the twelve spatial plaquettes at $x$, retaining their scalar prefactor, the original partition function and all other plaquettes. On the original slice Hilbert spaces,

$$
T-B_x=\sum_{S\subseteq E} A_{x,S},\qquad
\|T-B_x\|\le\frac1{39},\qquad
\sum_{S\subseteq E}\|A_{x,S}\|\le\frac25 D_{\rm ST}(n)\quad(n\ge6).
$$

Here $E$ is the twelve-edge spatial octahedron and the threshold is
$D_{\rm ST}(n)=\sqrt{n(n+1)/6}\,(39/500)(461/500)^{17-n/2}$.
The index $n$ counts placement data. It has no time units. In particular, the theorem **past_future** uses the physical time direction 0 and the two slices $x_0-1,x_0+1$. They coincide when $L=2$.

## How to check the claim

1. [The exact Wilson integral](WILSON.md) shows how replacing six spatial links by Haar coordinates factorizes the numerator and partition function. The simultaneous central sign flip leaves the spatial product fixed and pairs the mixed factors into a hyperbolic cosine. The bound on the second moment of the twelve traces keeps the dependence between the two time orientations.
2. [The placement proof](PLACEMENTS.md) controls every crossing selection and all 74 placement profiles. [Reassembly](PatchRecover.lean) uses a single neutral expansion with $2^{12}$ terms, including the centered empty term, which is zero. The alternative profiles have separate estimates and are never added to this expansion.
3. [The strengthened estimate](PatchMargin.lean) pays for the temporal variation within $39/100$ of the threshold. [The physical normalization](SpokeSharp.lean) costs at most $40/39$. Their product is $2/5$. This also controls continuous signed coefficients of absolute value at most one.
4. [The boundary construction](TIME.md) proves the identities on closed spans of time-slice observables. **transfer_norm** gives $\|T\|=1$ from the constant probes. **boundary_sum**, **boundary_total**, **boundary_placement** and **difference_ratio** specify exactly which part satisfies the smaller bound.

## Remaining work

This finite periodic operator represents two-slice correlations with both arcs of the time circle. Identifying a power of an open-time transfer matrix would require a separate argument. The comparison term still carries correlations. For a decay estimate the next task is to subtract the common constant component and bound the remaining comparison and corrections together as separation grows, including overlapping sites and the periodic return. Iterating a one-site difference bound alone does not do this.

The [scheduled target](../../../lean/src/YMCentre/OSGapSchedule.lean#L52) concerns connected, reflected products of arbitrary length along the continuum sequence. Neither that estimate nor control as $\beta$ grows follows from this interval. No canonical obligation has changed status.

## Reproduction

Run `bash replay.sh` from this directory inside the YM checkout with the project's pinned local Lean image. The default run rebuilds the project prerequisites. The recorded independent run checked a digest-verified cache of 161 earlier dependencies and compiled the seven additional axis dependencies and every module here from source. See [typed tests and axiom reports](TransferAudit.lean), [review](REVIEW.md), [run log](replay.txt), [script](replay.sh) and [file hashes](SHA256SUMS).

ASTERISM supported proof discovery under Lean 4.34.1. All YM verification uses the project's unchanged Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Only local project verification is evidence for this checkpoint.
