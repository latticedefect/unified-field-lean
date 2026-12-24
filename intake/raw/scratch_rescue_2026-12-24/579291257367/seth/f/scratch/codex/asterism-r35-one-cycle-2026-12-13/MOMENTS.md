# The one-cycle estimate

[Experiment 46B](../../antigravity/r35-4d-all96-haar-halfplane-l3-kill-and-polyakov-lab-2026-12-08/exp46b_complex_stage2_1110_and_real_audit.py#L1132-L1183) calls `lp_1c` with $p=3,4$ and $s=(2/3)\log(p-1)$. [OneCycle.lean](OneCycle.lean) defines the same expression over the reals. Its theorem `R35.oneCycle_le` allows either exponent and any $s$ satisfying the supplied bounds. On a probability space, for a nonnegative measurable magnitude $a$ dominated almost everywhere by the sum of three nonnegative pieces, the result includes integrability of $a^p$ and

$$
(\int a^p)^{1/p} \le L_p + (11/3)^{\alpha_p}\sqrt{v_2}
  + \sqrt{\max(0,v_g-v_0-e^{3s/2}v_{1/2}-e^{4s}v_2)}.
$$

Here $L_2=\sqrt{v_0+v_{1/2}}$, $L_4=(v_0^2+6v_0v_{1/2}+2v_{1/2}^2)^{1/4}$ and $L_3=L_2^{1/3}L_4^{2/3}$. The exponents are $\alpha_3=1/6$ and $\alpha_4=1/4$. The parameter $v_2$ denotes the spin-one mass, since the integer index is twice the spin.

[Moment.lean](Moment.lean) takes separate raw second and fourth moment bounds for the low and spin-one pieces, with membership in $L^4$. Cauchy–Schwarz on $a$ and $a^2$ gives the cubic estimate. The proof of Minkowski for these rooted integrals recovers measurability from the powers, so no default value for a divergent integral gives the result. The `GrossTail` input has a convergent series of nonnegative masses weighted by $e^{s k(k+2)/2}$ for $k\ge3$, a bound of the squared tail norm by this energy, and a common budget covering that energy and the three lower modes. The clamp cannot justify subtraction of unrelated upper bounds. Both the first corner and the off-corner remainder can use $v_0=0$.

## Obtaining the lower moments

[LowBand.lean](LowBand.lean) treats a constant vector $z$ and a vector field $b$ in a real inner product space. A measure-preserving sign reversal for $b$ pairs the two values $z\pm b$. The parallelogram identity and Cauchy–Schwarz bound the mixed moments using $\|z\|^2\le v_0$ and the pure spin-half moments. The case with zero constant vector can use the pure estimate directly.

[SpinMatrix.lean](SpinMatrix.lean) treats $a(\omega)=\|\sum_i M_i(\omega) C_i\|$ for any finite array of vectors $C_i$ in a complex inner product space. For the script's trace convention one can flatten the matrix entries with $M_{ij}=D_{ji}$ and $C_{ij}$ unchanged. The product identity in `SpinProducts` is independent of $C$. It requires that the vector with entries $M_i\overline{M_j}$ equal a constant vector with entries $\delta_{ij}/d$ plus an expansion in real modes $\phi_k$. The constant vector and the associated coefficient vectors must form an orthonormal family. The modes have mean zero, mutually zero cross integrals and squared integral at most $1/3$.

Put $d v=\sum_i\|C_i\|^2$. The Gram matrix has squared norm at most $d^2v^2$ by Cauchy–Schwarz. Its coordinate at the constant vector is $v$. Bessel's inequality therefore leaves at most $(d^2-1)v^2$ in the other coordinates. [SpinExpansion.lean](SpinExpansion.lean) integrates the resulting real expansion of $a^2$ to obtain $\int a^2\le v$ and $\int a^4\le(1+(d^2-1)/3)v^2$. The specializations `SpinProducts.half` and `SpinProducts.one` give $2$ at $d=2$ and $11/3$ at $d=3$.

Application requires a product identity and mode orthogonality for the actual matrices and measure, the matching between coefficient energies and the joint graph masses, and the pointwise split of the intended observable. These modules do not provide those identifications or establish the numerical graph readings. The tail bound is a separate input to `oneCycle_le`.
