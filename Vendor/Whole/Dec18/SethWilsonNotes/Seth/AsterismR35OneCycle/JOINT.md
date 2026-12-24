# Two conditional finite Wilson estimates

For positive rank, nonnegative β, positive period and p equal to 3 or 4, both theorems give integrability of the numerator and

$$
\mathbb E_{\beta}\|T\|^p \le
\frac{(g.\mathrm{mainLp}(p)+g.\mathrm{remOff}(p))^p}{Z(\beta)}.
$$

* In [SpinWilson.lean](SpinWilson.lean), `ProjectedSpectrum.wilson_spin_le` uses the original exponential reading from the projected graph, assuming its full weighted total energy converges.
* In [PolyWilson.lean](PolyWilson.lean), `PolyProjected.wilson_spin_le` uses a different gross reading. Only the polynomial tail needs a summability proof. Neither result identifies the graph with a numerical table.

## What supplies the moments

[SpinSupplier.lean](SpinSupplier.lean) uses one measurable unitary matrix family on lattice Haar for both the corner and off-corner expansions. Each expansion has its own Hilbert-valued coefficient arrays. For physical masses $m_k$ indexed by twice-spin, the arrays for raw entries at dimensions 2 and 3 have squared norms $2m_1$ and $3m_2$. At $k=n+3$ the basis entries are $\sqrt{n+4}\,U_{ij}$ and the array has squared norm $m_{n+3}$. The magnitude is the norm of the vector sum of all three pieces.

`SpinCoefficients.supply` uses `SpinProducts.half` and `.one` for the two low moments. It uses `unitaryMode_tail` and `SpinWeights.of_modes` for the full tail. Absolute convergence holds at every point by `high_summable`. Measurability follows from the entries. The triangle inequality supplies domination. No separate moment or hypercontractivity assumption on either tested array is needed.

## Polynomial budget

[PolyProjected.lean](PolyProjected.lean) keeps $e^{s k(k+2)/2}$ for $k=0,1,2$ and uses $W_{n+3}=(n+4)^2(n+1)(n+2)$ above them. Its four gross entries are one plus the respective weighted sums of squared norms of the total, joint, in and out projections. An auxiliary vector $\sqrt{W_k/e^{s k(k+2)/2}}\,x_k$ lets the existing graph algebra compute exactly these changed readings. The expansion and mass identities still use the physical $x_k$. Theorems `corner_series` and `off_series` give the exact physical polynomial tails after signed subtraction. There is no conclusion that the original exponential energy converges.

## Open inputs

An application needs the projected coefficients, commutation on them, vanishing centered spin-zero corner, weighted convergence and matching coefficient masses. It needs the two low matrix product identities and orthogonality data on the intended Haar space. The matrix family alone carries no group homomorphism assertion. The operator must have measurable norm and the actual seven-block split almost everywhere against these two expansion norms and the three spin-zero bounds. Those identifications remain open for the intended Wilson graph. The finite estimate retains its partition-function factor and implies no uniform physical bound or gap.

All four modules compiled in the pinned development checker. The packet records independent verification separately.
