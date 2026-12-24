# A signed off-corner reading on the actual Wilson face

Fix $\beta>0$, $L\ge2$, any site $x$ and distinct directions $\mu,\nu$. Let $V$ be the actual plaquette holonomy. Set $D=w_\beta(V)/Z_\beta$, where $Z_\beta$ is the one-group Haar normalization. [FaceErasures.lean](FaceErasures.lean) takes $P_\rho$ to be the integral over a fresh independent Haar value of link $(x,\rho)$ with every other link held fixed. This defines the mixed component
$$
R=D-P_\mu D-P_\nu D+P_\mu P_\nu D.
$$
Replacing the base $\mu$ link gives $V=gW$ and replacing the base $\nu$ link gives $V=W'g^{-1}$. Haar translation and inversion invariance therefore give $P_\mu D=P_\nu D=1$ and $R=D-1$ exactly, before taking absolute values. The averages define the component regardless of the eventual law of the lattice configuration. The Wilson conditional law enters only at the subsequent moment comparison.

## The four readings

Let $f_k=a_k\chi_k(V)$ with $a_k=(k+1)\widehat c_k(\beta)$. The full series sums to $D$. For each $k$, both one-link averages and both iterations equal $\mathbf 1_{k=0}$. The raw readings are the integrals of the squares of $f_k,P_\mu P_\nu f_k,P_\nu f_k,P_\mu f_k$ in that order under the canonical lattice Haar law. Orthogonality gives total energy $a_k^2$. Hence every positive-spin mode lies entirely in the fourth cell.

[FaceRemOff.lean](FaceRemOff.lean) sums each of the four energy columns against `polyWeight (sGross p)`. All four sums have Lean `HasSum` proofs. Write $s=(2/3)\log(p-1)$ and
$$
B=e^{3s/2}a_1^2+e^{4s}a_2^2+
\sum_{n\ge0}(n+4)^2(n+1)(n+2)a_{n+3}^2.
$$

| Tag | Raw readings in total, joint, in, out order | Cells after subtraction and clamping |
|---|---|---|
| j0 | $(1,1,1,1)$ | $(0,0,0,0)$ |
| j12 | $(a_1^2,0,0,0)$ | $(0,0,0,a_1^2)$ |
| j1 | $(a_2^2,0,0,0)$ | $(0,0,0,a_2^2)$ |
| weighted | $(1+B,1,1,1)$ | $(0,0,0,B)$ |

Thus the signed difference `qg.off - q0.off` is $B-0$. The raw j0 is the vacuum and its residual is zero. This face instantiates the actual `GraphReadings.remOff` with the polynomial tail and has no nonzero spin-zero remainder to subtract. It gives no test of cancellation between two strictly positive off-corner masses.

## Applying the mixed component

For $p=3,4$ write $A_p=(\texttt{readings}\,\beta\,x\,\mu\,\nu\,p).\texttt{remOff}\,p$. The exact identity `R35.Face.remOff_eq` gives $A_p=\texttt{wilsonLp1c}(\beta,p)$. Then `haar_remOff` bounds the $L^p$ norm of $|R|$ by $A_p$ under lattice Haar, and `wilson_cubic_remOff` bounds the full Wilson cubic expectation by $A_4^3 Z_L(4\beta)^{1/4}/Z_L(\beta)$ with the finite lattice partition function $Z_L$.

[LocalRemOff.lean](LocalRemOff.lean) applies the local Wilson comparison from [LocalFace.lean](LocalFace.lean) to the same component. The numerator is integrable for every real $p\ge0$ by `wilson_mixed_integrable`. For $p=3,4$, `wilson_local_remOff` gives
$$
\mathbb E_{L,\beta}|R|^p\le \frac{\exp(6\beta)}{Z_{6\beta}}A_p^p
$$
with the **one-group** normalization in the denominator. This upper bound is independent of $L$ for a fixed coupling and one face.

The two erasures act on one concrete scalar function. No transfer operator, full Experiment 46B graph, finite-group identification or mass-gap conclusion is asserted. A nonzero spin-zero test needs an observable with dependence surviving spin-zero selection outside the joint corner and a common energy decomposition of that observable.
