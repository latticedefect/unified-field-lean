# Order-three rotations and the Wilson residual

**Finite result.** A rotation $g$ with $g^3=1$ gives an explicit trial for the [Wilson translation identity](../r35-wilson-ward-2026-12-13/README.md). The three configurations may have different weights. The formula works for every real coupling on the finite periodic four-dimensional SU(2) lattice, including the identity rotation.

## One orbit

At $U$ write $p_i=\exp(-S_\beta(g^iU))$ for $i=0,1,2$, and set

$$
P_gF(U)=\frac{\sum_{i=0}^2 p_i F(g^i U)}{p_0+p_1+p_2},\qquad
d_g(U)=2+\frac{2p_0p_1p_2}{(p_0+p_1)(p_1+p_2)(p_2+p_0)}.
$$

The [three-state identity](CubeAlgebra.lean) applied to the [actual Wilson weights](CubeOrbit.lean) gives

$$
u_g(F)=\frac{3F-K_gF}{d_g},\qquad K_g u_g(F)=F-P_gF .
$$

Here $K_g$ is the two-direction operator defined in [WardBase](../r35-wilson-ward-2026-12-13/WardBase.lean). Cyclic permutation leaves $P_gF$ invariant. The Ward pairing therefore gives $E[(F-P_gF)P_gF]=0$.

## Successive rotations

Start with $F_0=F$ and set $F_{i+1}=P_{g_i}F_i$. Each trial uses the current residual $F_i$. The [finite sweep](CubeSweep.lean) proves

$$
Z=\sum_{i=0}^{n-1} K_{g_i}u_{g_i}(F_i)=F-F_n,\qquad
2E[FZ]-E[Z^2]=\sum_{i=0}^{n-1}E[(F_i-F_{i+1})^2]=E[F^2]-E[F_n^2].
$$

Only each increment and its own next residual need to be orthogonal. Increments at different steps can interact. The equality includes the full ordered Gram cost, even for rotations sharing plaquettes or acting on the same link.

## Remaining estimate

[The sweep test](CubeTest.lean) asks for one $0\le c<1$ and, for each centered source probe $F$, a finite sequence fixing the target spatial row, with $E[F_n^2]\le c^2 E[F^2]$. The sequence may depend on $F$, never on a target test. This implies [the current test](../r35-wilson-ward-2026-12-13/WardRow.lean). At physical stride $a_k p_k\to\tau>0$, the same $c$ must work for all sufficiently fine cutoffs and then all sufficiently large volumes at each cutoff. [WardScale](../r35-wilson-ward-2026-12-13/WardScale.lean) takes the volume limit superior first.

The construction does not establish this uniform estimate, the full product-observable decay schedule, or continuum reconstruction.

## What harmonic analysis does tell us

The [native characters](../../../lean/src/YMCentre/Toy2D/HaarJunction.lean#L32) satisfy $\chi_k(U)=U_k(\operatorname{Re}\operatorname{tr}(U)/2)$, where $U_k$ is the Chebyshev polynomial of the second kind. See also [NIST DLMF 18.5.2](https://dlmf.nist.gov/18.5.E2). The following [character calculation](CubeCharacter.lean) is independent of the weighted sweep.

At half trace $-1/2$, the recurrence starts $1,-1,0$ and repeats with period three. Define the scalar

$$
b_k=\frac{1+2\chi_k/(k+1)}{3}.
$$

Then $0\le b_k\le1/2$ for $k\ge1$, with equality at $k=3$ for the upper bound. On even nonzero indices the sharp upper bound is $3/7$, attained at $k=6$. These are **scalar** statements. Identifying such a scalar with an eigenvalue of a particular averaged operator requires a separate proof.

At $\theta=\pi/2$, $\chi_{2m+1}=0$ while $\chi_{2m}=(-1)^m$. An exponential envelope for normalized harmonics does not imply a common exact decay rate at every step. Harmonic index and Euclidean separation are different variables.

A three-term average by **conjugation** fixes every function of half trace. For example, subtracting any constant from $\chi_2$ leaves different values at $0$ and $\pi/2$. The weighted **left translations** in the sweep can change half trace. Their weights are fixed by the Wilson action and need not be equal. In particular the [six-staple conditional formula](../../../lean/src/YMCentre/StrongCoupling/FourDStapleCollapse.lean#L215) concerns a link multiplied by its staple frame, with coupling $\beta r$ and $0\le r\le6$. The scalar bounds above do not estimate the full sweep.

## Verification

See the [review](REVIEW.md), [typed applications](CubeAudit.lean) and [replay record](replay.txt). From this directory check `shasum -a 256 -c SHA256SUMS` and run `bash replay.sh` in the pinned YM environment. The [script](replay.sh) defaults to a cold replay.
