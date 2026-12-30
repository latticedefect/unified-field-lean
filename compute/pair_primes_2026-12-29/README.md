# Are a wave's latitudes at two primes as unlinked as two Haar links? 2026-12-29

Computed, not proved. Goes with `Vendor/Whole/Dec29/TrappedLight/PairPrimes.lean` (the yardsticks and the clock theorems).

- `tau.gp`: `NMAX=5000000 gp -q --default parisize=8000000000 tau.gp` writes `p cos θ_p` for Ramanujan's `τ(p) = 2 p^{11/2} cos θ_p`, `p < NMAX` (8 s). `τ` is the tree's (`RH.DimensionVelocity.tauQ_hecke`, the views of `E₈`'s shells). The file `tau.txt` (348,513 primes) is not kept; it is remade in seconds.
- `pairs.py tau.txt ../../scripts/data/lmfdb_maass_level1_odd.json`: pure Python. For pairs of primes chosen by a rule (neighbours, ten apart, `p, p+2`, `p, p+4`, `p, p+6`, `p, 2p+1`, a shuffled control) the means of `χ_j(θ_a) χ_k(θ_b)`, of `cos(θ_a − θ_b)` and of `(tr U_a tr U_b)⁴`; a clock detector; the same for a beam `θ_p = γ log p` at `γ = 9.5337`, and for the five rigorous LMFDB odd level-one Maass forms (primes < 100). `results.txt` is the output.

Yardsticks (proved in `yardsticks`): two independent Haar turns give `C_jk = 0`, `cos(Δθ) = (8/3π)² = 0.7205`, `(tr tr′)⁴ = 4`; one turn taken twice gives `C_jk = δ_jk`, `cos(Δθ) = 1`, `14`.

Result. `Δ`, 348,513 primes: every rule within the noise of the unlinked values (`cos(Δθ)` 0.7177 to 0.7225; `(tr tr′)⁴` 3.89 to 4.10); no clock (best `0.021` against noise `0.044`). The beam: locked on every rule (`cos(Δθ)` 0.9996 to 1.0000; for `p, 2p+1` 0.95, a fixed turn `γ log 2`); its shuffled control is not. The five table waves: 120 neighbouring pairs, primes below 100 only: `cos(Δθ) = 0.758` (locked would be 1), `C₁₁ = −0.18 ± 0.09`; too few to say more than that they are not locked.
