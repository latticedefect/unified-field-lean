# A34 projected Wilson spectrum

All integrals use probability Haar on SU(2). The labels are the doubled spins $k$. The incoming and outgoing variables are $I,O$. The operator takes functions of $O$ to functions of $I$. For each $k$, write $P_{io}$ for the projection retaining those coordinates whose flags are true. In particular $P_{11}=F_k$. The four fields have the following form.

$$
 A=P_{00},\quad B=P_{01}-P_{00},\quad C=P_{10}-P_{00},\quad
 D=F_k-P_{10}-B.
$$

`TriangleBlocks`, `HaarPythagoras` and `TrianglePythagoras` prove that the raw energies in order are $a+b+c+d,a,a+c,a+b$, where the lower-case letters are the squared norms over $W,I,O$. The same three private energies sum to the squared norm of $F_k-P_{00}$. The proof centers one Haar variable at a time. It uses the actual erasures of the normalized Wilson coefficient. At $k=0$, `mass` removes the unit vacuum from $a$ alone.

## Spin zero

For $\beta>0$, the following variance determines the off-corner subtraction.

$$
 L(z)=\int D_\beta(x)K_\beta(zx^{-1})\,dx, \qquad v=\int (L(z)-1)^2\,dz .
$$

Here $D_\beta$ is the normalized Wilson density and $K_\beta$ is its correlation. `leg_character` (namespace `R35.Triangle`) gives $\int L\chi_1=\widehat c_1^2 a^W_1/Z_\beta>0$. Thus $L$ differs from one somewhere and continuity gives $v>0$. The zero-mode kernel factors as $L(I)L(O)$, independently of $W$. The erased tuple is exactly $q_0=(0,v,v,v^2)$, so the signed subtraction removes $2v+v^2>0$.

## Which gross reading converges

`TriangleCorner` computes $P_{00}=(k+1)\widehat c_k^3\chi_k(W)$. Its energy is $(k+1)^2\widehat c_k^6$. Even this corner has divergent exponential cost for every $s>0$. With $t=k(k+2)/2$, `TriangleDivergence` proves the comparison below.

$$
 e^{st/4}c^2\le e^{-st/8}+e^{st}c^6 .
$$

The first term on the right sums geometrically or faster. The left series diverges by the prior Wilson ratio theorem. All four original exponential graph readings therefore diverge, in particular at $p=3,4$. See `graph_gross_at_experiment`.

`TriangleSum` bounds the four graph energies by $C(\beta)^2 |\mathrm{wilsonMode}(\beta,k)|^2$. `readings` uses the existing `polyWeight`, identical to the original weight at $k=0,1,2$ and polynomial on every $k=n+3$. `weighted_series` proves convergence of the four separate graph sums. `cell_series` computes the four signed differences through those convergent sums. Their terms are nonnegative, so all clamps preserve the values. For every real $p$ the series for $q_g.\mathrm{off}-q_0.\mathrm{off}$ starts at $k=1$. Subtracting the low spins leaves the full $n+3$ polynomial sum, as proved by `signed_off`, `off_series`, `off_clamp` and `remOff_eq`.

## Off-mode moment bounds

For fixed $I,O$ the real field $f(W)=F_k(W,I,O)-P_{00}(W,I,O)$ reproduces against $\chi_k(W^{-1}t)$ with factor $1/(k+1)$. Cauchy–Schwarz gives `off_bound` after integrating both private variables. For $k=1,2$, `TriangleGramCS` subtracts the trivial channel from the rank-one kernel $f(x)f(y)$ and pairs the result with the dual character kernel. Writing $v_f=\int f^2$ and $d=k+1$, the centered kernel has squared norm $v_f^2(1-1/d^2)$. The pairing against the transform of $r$ is $\int r(f^2-v_f)$.

The scalar fourth-moment bound then lifts to the private Hilbert norm. With $u(W)=\int f(W)^2\,dI\,dO$, $R=\int u^2$ and scalar constant $c=(d^2+2)/3$, Cauchy–Schwarz at fixed $I,O$ bounds $\int u f^2$ by $\sqrt{Rc}\int f^2$. Integrating both private coordinates gives $R\le\sqrt{Rc}\,(\mathrm{mass}_k).\mathrm{off}$, including the zero case. The resulting constants are $2$ and $11/3$. All moment statements here concern this specific graph.
