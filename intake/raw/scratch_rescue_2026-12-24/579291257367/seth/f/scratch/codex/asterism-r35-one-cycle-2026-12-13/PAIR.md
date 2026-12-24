# A nonzero subtraction for two adjacent Wilson faces

Take any $L\ge2$, $\beta>0$, a site $x$ and pairwise distinct directions $\mu,\nu,\rho$ in the periodic four-dimensional lattice. The faces $A=(x,\mu,\nu)$ and $B=(x,\rho,\nu)$ share the link $(x,\nu)$. The two private links are $(x,\mu)$ and $(x,\rho)$. Write $P_i$ for the integral over a fresh Haar value of the link $(x,i)$ with the rest fixed. All energy readings below use the canonical reference product Haar law.

Let $D(V)=w_\beta(V)/Z_\beta$ be the one-group normalized density, and $D_A,D_B$ its evaluations at the two plaquette holonomies. [PairNorm.lean](PairNorm.lean) defines
$$
M=\int_{SU(2)}D(V)^2\,dH(V).
$$
The first nontrivial coefficient `aW β 1` is positive. A constant $D$ would give zero by orthogonality, so $(D-1)^2$ is a continuous nonnegative function positive somewhere. Haar is positive on nonempty open sets. Since $\int D=1$, this proves $M-1>0$.

## Raw energies and the subtraction

[PairEnergy.lean](PairEnergy.lean) marks the spin on $A$ and keeps the full density on $B$. Write $a_k=(k+1)\widehat c_k(\beta)$ and $f_k=a_k\chi_k(A)D_B$. Then $\sum_k f_k=D_A D_B$. Erasing the $\mu$ link gives $P_\mu f_k=\mathbf 1_{k=0}D_B$. Erasing the $\rho$ link gives $P_\rho f_k=a_k\chi_k(A)$. Either iterated erasure equals $\mathbf 1_{k=0}$. The total energy factors via `YMIRBasin.ConcreteLink.integral_plaquette_mul` because the $\mu$ link is absent from $B$. The shared $\nu$ link is retained.

The four columns are the integrals of the squares of $f_k,P_\mu P_\rho f_k,P_\rho f_k,P_\mu f_k$. [PairReadings.lean](PairReadings.lean) proves convergence separately in every weighted column using the same polynomial high-spin weights as the single-face calculation. Let $G=\texttt{Face.budget}(\beta,p)$, the positive-spin energy of one face. The weight at zero is one.

| Tag | Total | Both erased | $\rho$ erased | $\mu$ erased | Off-corner sum after clamping |
|---|---:|---:|---:|---:|---:|
| Spin zero | $M$ | $1$ | $1$ | $M$ | $M-1$ |
| $k=1,2$ | $M a_k^2$ | $0$ | $a_k^2$ | $0$ | $M a_k^2$ |
| Weighted, all $k$ | $M(1+G)$ | $1$ | $1+G$ | $M$ | $(M-1)+MG$ |

The weighted cells in source order are $(0,M-1,G,(M-1)G)$. At spin zero they are $(0,M-1,0,0)$. Thus `R35.Pair.signed_off` proves both strict positivity of the subtracted term and the exact signed difference
$$
q_g^{\mathrm{off}}-q_0^{\mathrm{off}}=MG.
$$
The high-spin clamp in `lp1c` comes later. Each positive-spin input to `remOff` scales by $M$.

## Observable and scope

The signed residual selects every $k>0$ on $A$ and retains all of $B$,
$$
H=D_A D_B-P_\mu(D_A D_B)=(D_A-1)D_B=\sum_{k>0}f_k.
$$
In particular this includes both the third and fourth cells. The inner norm in `R35.Pair.mixedNorm_eq` is $\sqrt{P_\rho H^2}=\sqrt M\,|D_A-1|$. The same constant multiplies the single-face `wilsonLp1c` bound in [PairApplication.lean](PairApplication.lean) for $p=3,4$.

The interacting Wilson law is the outer law in the mixed estimate. The scalar Wilson moment of $|H|^p$ keeps the second density to power $p$ and requires a separate bound. Neither comparison assumes independence under the interacting law. This pair supplies an exact cancellation for a concrete scalar product and its marked-spin decomposition. Matching the full transfer operator or Experiment 46B graph remains open.
