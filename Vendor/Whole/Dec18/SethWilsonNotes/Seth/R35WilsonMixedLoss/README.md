# A sign for the mixed term in a Wilson exchange

**Scope.** Use the actual normalized four-dimensional SU(2) Wilson measure on a finite periodic lattice, any real coupling $\beta$, a continuous real observable $F$, and any set of links $A$. No support or centering condition on $F$ is needed for the mixed-term sign.

## The term that could cancel

Draw two independent configurations $U,V$ and exchange their links in $A$, giving $U',V'$. Write $P$ for the density of the original pair and $P'$ for its value after the exchange, relative to product Haar measure. Define

$$
r=\frac{P-P'}{P+P'},\qquad D=F(U)-F(U'),\qquad D'=F(V')-F(V).
$$

The sign in $D'$ is important. For $X=F(U)-F(V)$ the difference before and after the exchange is $D+D'$. The [previous projection identity](../r35-visible-wilson-2026-12-13/README.md) removes the following amount of squared energy while preserving pairings with tests left fixed by the exchange.

$$
\mathcal L_A(X)=\tfrac18 E[(1-r^2)(D+D')^2].
$$

[Splitting the square](ContrastSite.lean) and using symmetry of the two full copies gives the exact identity

$$
4\mathcal L_A(X)=E[(1-r^2)D^2]+E[(1-r)DD'].
$$

Indeed, $DD'$ is fixed under the exchange. Integrating $rDD'$ gives the same value as integrating $r^2 DD'$ by the odd-integrand identity. This step keeps the cross term even when $D$ and $D'$ have opposite signs. Throughout, $E$ denotes ordinary two-copy Wilson expectation. On functions of one configuration it denotes the Wilson marginal. In Lean, `average` includes an additional factor of one half.

## Why the second term has a sign

Fix patch values $u,v$. Use $x,y$ for the two separate exteriors. In these coordinates write $a_x=w(x,u)$, $b_x=w(x,v)$ for the **unnormalized** Wilson densities and $d_x=F(x,u)-F(x,v)$. Then $D=d_x$, $D'=d_y$. The two densities before global normalization are $a_x b_y$ and $b_x a_y$. The factor multiplying $d_xd_y$ after symmetrization is

$$
H(x,y)=\frac{2a_xa_y}{a_x/b_x+a_y/b_y}.
$$

The [Haar change of variables](ContrastFresh.lean) integrates over two fresh full configurations to supply $u,v$. It leaves unused coordinates under normalized Haar measure. [The density calculation](ContrastBalance.lean) and [the Wilson application](ContrastBridge.lean) give this kernel and divide the resulting fourfold integral by the original squared partition function. They retain both separate exteriors.

Set $q_x=a_x/b_x$, $z_x=(q_x-1)/(q_x+1)$, and $m_x=2a_x/(q_x+1)$. The [harmonic kernel proof](ContrastKernel.lean) uses $H(x,y)(1-z_xz_y)=m_xm_y$. With independent exterior Haar coordinates let

$$
R_j=\iint H(x,y)d_xd_y(z_xz_y)^j\,dx\,dy.
$$

At every order $R_j-R_{j+1}=(\int m_x d_x z_x^j\,dx)^2$. Positivity of both densities gives $|z_x|<1$. The integrable initial absolute integrand dominates the remainder, so $R_j\to0$. In particular $R_1\ge0$, so $R_0\ge(\int m_x d_x\,dx)^2$. The [sign corollary](ContrastHarmonic.lean) follows with the full remainder included. No independence of the two conditional Wilson densities is assumed.

## What a gain still requires

The [single-exchange result](ContrastPaid.lean) supplies a lower bound on the energy removed by **one** exchange. If the patch crosses at most $M$ plaquettes, the contrast cap is $c_A=\tanh(2|\beta|M)$. Hence

$$
\mathcal L_A(\Delta F)\ge \tfrac14 E[(1-r^2)D^2]\ge \tfrac14(1-c_A^2)E[D^2].
$$

For centered continuous $F,J$, with $J$ supported outside $A$, put $B_A(F)=E[(1-r^2)D^2]$. The [signed correlation test](ContrastWitness.lean) gives

$$
E[FJ]^2+\tfrac14 B_A(F) E[J^2]\le E[F^2]E[J^2].
$$

Thus a pair of unit-variance probes with $E[FJ]^2\ge1-\eta$ has $B_A(F)\le4\eta$ **simultaneously for every patch that avoids the target**. This conclusion uses the actual contrast and does not degrade with the boundary count. It is a necessary property of any such pair. The [list version](ContrastDeficit.lean) replaces $B_A(F)/4$ with the exact sequential loss. Neither inequality divides by a variance.

Conversely, `jump_visible` asks for a patch avoiding the entire target row with $B_A(F)\ge4(1-c^2)E[F^2]$ for each centered source. Such a patch could depend on the source, but it must work for all target probes. For $0\le c<1$, this implies the previous `VisibleTest` with a one-element list. Existence of those patches at a uniform $c$ is an open sufficient condition.

The theorem applies to differences of a one-copy observable, including a continuous predictor. Its use here is for a patch reading only part of the source. When $A$ contains the whole support, the [original one-cut identity](../r35-visible-wilson-2026-12-13/VisibleRepeat.lean) already gives a stronger direct estimate. The next pair function after an exchange need not have that form. [Successive losses](../r35-visible-wilson-2026-12-13/VisibleList.lean) must be computed on the updated inputs. Adding the original one-patch lower bounds is unjustified. The cap also deteriorates with $|\beta|M$.

For [the physical-stride criterion](../r35-visible-wilson-2026-12-13/VisibleScale.lean), the initial reduction together with the cumulative loss must cover a fixed positive fraction of the source variance for all centered probes, through volume growth first and then lattice refinement. This sign law supplies no such uniform fraction by itself. Its kernel argument uses positive densities and therefore does not distinguish SU(2) from the Abelian control. The [scheduled long-time decay](../../../lean/src/YMCentre/OSGapSchedule.lean#L52) remains open.

## Verification

In this directory run `shasum -a 256 -c SHA256SUMS` and `bash replay.sh` using the pinned YM checkout and image. See [review](REVIEW.md), [typed tests and axiom queries](ContrastAudit.lean), [replay script](replay.sh) and [run log](replay.txt).
