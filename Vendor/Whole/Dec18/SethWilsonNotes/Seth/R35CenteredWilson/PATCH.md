# Periodic cuts and local Wilson probes

Use the periodic four-dimensional SU(2) Wilson law on side length L, with any real β and time coordinate 0. The arguments apply to signed real observables. The two-copy identity and its normalization are in [BRIDGE.md](BRIDGE.md).

## Two arcs of the time circle

For rows s and t, let d be the representative of t − s in 0,…,L−1. The [lag](CutLag.lean) is n = min(d,L−d). A [slab](CutLayer.lean) of radius i < n contains all links based within periodic time distance i of s, including temporal links. The row observables themselves read only spatial links.

Each boundary consists of temporal plaquettes based at relative times i and L−i−1. Distinct radii have disjoint crossing faces. The [exact count](CutSlab.lean) is 6L³ per cut, including both arcs even when L = 2. Equal rows give zero cuts and an empty product. The n factors arise from exchanges within the same two configurations. No composition of n one-step row operators is assumed.

## Localized source

Let A contain at most m source links. [CutCollar.lean](CutCollar.lean) uses A itself at radius 0. At r > 0 it includes all directions at sites within periodic distance r in every coordinate from some source base. A plaquette meeting one collar is contained in every larger collar, so no plaquette crosses two of them. The [offset count](CutOffsets.lean) works even when the boxes overlap or wrap.

[CutSupport.lean](CutSupport.lean) charges at most six crossing faces per link. This gives the [bounds](CutVolume.lean)

    M(0) = 6m
    M(r) = 24m (2r+1)⁴   for r > 0
    localCap(β,m,n) = ∏_{0 ≤ r < n} tanh(2 |β| M(r)).

In [CutLocal.lean](CutLocal.lean), `collar_signed` keeps the signed two-copy identity for a source on A and a target supported outside the radius n−1 collar. For centered continuous observables, `local_centered` bounds their absolute correlation by this product times their Wilson L² norms. In `patch_row`, every source link is based at time s. The target may use the whole spatial row t. All n periodic radii are available.

## Centered transfer and the plaquette

In [CutPlaquette.lean](CutPlaquette.lean), `patch_entry` applies to any continuous row probes F and J when the source probe is supported on A. Its left side is the absolute value of the matrix entry of `centeredTransfer`, hence of Eβ[FJ] − Eβ[F] Eβ[J]. The two norms on the right are those of F − Eβ[F] and J − Eβ[J] in the same Wilson law. Neither probe needs to be supplied with zero mean.

For 0 < a < b, `probe_rowFace` identifies the slice observable with 1 − Re tr(Uₐᵦ(x))/2 on the actual configuration. `rowFace_gauge` proves gauge invariance. The four-link support gives `plaquette_entry` with m = 4. For distinct rows, `localCap_first` bounds the product by tanh(12 |β| m) < 1, hence by tanh(48 |β|) in this example.

This first-factor estimate is uniform in L for fixed m and β. It supplies no exponential rate in n, and it deteriorates when |β| m grows. It does not give a uniform bound below one on the whole centered row space through volume growth and refinement.
