# Independent review of the shared-link pair

**PASS at finite volume with a period-independent bound at fixed positive coupling.** The two faces provide a concrete example where the spin-zero off-corner mass is strictly positive. I reviewed the seven sources as a separate Codex agent who authored none of their proofs.

## L1. Logic of the subtraction

Fix $L\ge2$, $\beta>0$, a site $x$ and pairwise distinct directions $\mu,\nu,\rho$. Let $A,B$ be the Haar-normalized Wilson densities on the oriented faces $(\mu,\nu)$ and $(\rho,\nu)$ based at $x$. Both include $(x,\nu)$. Refilling $(x,\mu)$ leaves $B$ unchanged, and refilling $(x,\rho)$ leaves $A$ unchanged. [PairNorm](PairNorm.lean) proves that $M=\int D^2\,dH>1$ for the one-group density $D(V)=\exp(\beta\,\mathrm{Re}\,\mathrm{Tr}(V)/2)/Z_{\rm face}(\beta)$, where $Z_{\rm face}$ integrates the numerator against probability Haar $H$. Its Haar mean is one and its first nontrivial character coefficient is positive, so continuity and positive Haar mass on every nonempty open set give strictly positive variance.

[PairEnergy](PairEnergy.lean) expands only $A$. Each mode retains the entire factor $B$. Write $m_k=((k+1)\widehat c_k)^2$ and $c_k=\mathbf 1_{k=0}$. The total, twice-erased, $\rho$-erased and $\mu$-erased Haar squared norms are $(Mm_k,c_k,m_k,Mc_k)$. The factorization integrates a private link using the [canonical Haar identity](../../../lean/src/YMIRBasin/ConcreteLinkBetaZero.lean#L49-L67). It makes no independence assumption about the two Gibbs faces.

[PairReadings](PairReadings.lean) proves convergence for all four columns. With $G=\mathrm{Face.budget}(\beta,p)$, the gross readings are $(M(1+G),1,1+G,M)$. The source cell clamps give

$$
q_0^o=M-1>0,\qquad q_g^o-q_0^o=MG,\qquad
q_{12}^o=Mm_1,\qquad q_2^o=Mm_2.
$$

The same $M-1$ occurs in the second cell of both tuples. This proves signed cancellation before the final clamp. $G$ retains the two low exponential weights and uses $(n+4)^2(n+1)(n+2)$ for twice-spin $n+3$. [PairScale](PairScale.lean) keeps the clamp and the cubic interpolation exponents when scaling all energies. For both $p=3,4$, the resulting $R=\mathrm{remOff}(p)$ equals $\sqrt M\,W$ with $W=\mathrm{wilsonLp1c}(\beta,p)$.

## L2. Distinct observables and costs

The scalar residual $F=AB-\mathrm{erase}_{\mu}(AB)=(A-1)B$ keeps the neighboring face. Only $A$ has its spin-zero term removed. Let $J=\sqrt{\mathrm{erase}_{\rho}(F^2)}=\sqrt M\,|A-1|$. This inner average draws a fresh Haar value independently of the exterior. Set $C=e^{6\beta}/Z_{\rm face}(6\beta)$ with the single-group normalization.

* [PairApplication](PairApplication.lean) proves $\|J\|_{L^p(H_{\rm lattice})}\le R$ and $\mathbb E_{\beta,L}J^p\le CR^p$. The latter expectation uses the full Wilson action at the same coupling.
* [PairTransfer](PairTransfer.lean) allows an exterior-dependent upper bound only when unchanged by a marked-link update. [PairScalar](PairScalar.lean) uses $W^p B^p$ for the first refill and thus retains $\mathbb E_{\beta,L}B^p$. Refilling the other private link costs a second $C$. Minkowski bounds the Haar $L^p$ norm of the uncentered density by $1+W$, yielding $\mathbb E_{\beta,L}|F|^p\le C^2 W^p(1+W)^p$. Both Gibbs numerator integrability claims are explicit.
* `R35.Pair.wilson_scalar_remOff` expresses that last bound with $W=R/\sqrt M$. Strict positivity licenses the division. Applying the mixed-norm cost $CR^p$ directly to the scalar residual would require another argument.

## L3. Controls and limits

At $\beta=0$ the density is constant and the strict subtraction disappears. Pairwise distinct directions and $L\ge2$ exclude link collisions. A nonconstant normalized density and private-link averaging can also occur in gapless control systems. SU(2) characters and the six-staple comparison supply the group-specific inputs here. The proof uses no persistence, Hessian or twist estimate. Neither bound establishes uniformity under refinement, decay of separated observables, a graph-wide operator split, the original shifted heat-kernel energies, or a mass gap. Canonical status is unchanged.

## Independent verification

I compared 115 first-party files, including all 77 Lean prerequisites and both preceding audits, with the Git blobs at `4cbd592b993c8ae5fbee242e90ca92b12445faef`. I captured the prerequisite objects from the [successful preceding run](replay-extra.txt), matched their source hashes and froze their SHA-256 manifest at `3ab9333e29440e4a183a9775bdb46de34f0d39ced8ee6b3b8f81e12ab2be62e9`.

The [independent incremental run](replay-pair.txt) on 2026-12-13 verified all 77 objects in a new offline worker. It compiled the seven new modules under Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` using the YM limits with warnings as errors. Each passed `leanchecker -v`. [PairAudit.lean](PairAudit.lean) checked twelve typed applications and all 34 new public declarations. The only transitive axioms reported were `propext`, `Classical.choice` and `Quot.sound` for every declaration. I found no admissions, custom axioms, native shortcuts or raised limits. The run exited 0, released its lease and reported idle compute.

Run `bash replay-pair.sh` from this packet for the complete cold build of all three layers. The [script](replay-pair.sh) pins the reviewed source hashes. The recorded run used `R35_CACHE` to point to the temporary verified snapshot. No project objects are distributed.
