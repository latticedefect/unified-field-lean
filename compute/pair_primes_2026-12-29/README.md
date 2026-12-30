# Are a wave's latitudes at two primes as unlinked as two Haar links? 2026-12-29

Computed, not proved. Goes with `Vendor/Whole/Dec29/TrappedLight/PairPrimes.lean` (the yardsticks and the clock theorems).

- `tau.gp`: `NMAX=5000000 gp -q --default parisize=8000000000 tau.gp` writes `p cos θ_p` for Ramanujan's `τ(p) = 2 p^{11/2} cos θ_p`, `p < NMAX` (8 s). `τ` is the tree's (`RH.DimensionVelocity.tauQ_hecke`, the views of `E₈`'s shells). The file `tau.txt` (348,513 primes) is not kept; it is remade in seconds.
- `pairs.py tau.txt ../../scripts/data/lmfdb_maass_level1_odd.json`: pure Python. For pairs of primes chosen by a rule (neighbours, ten apart, `p, p+2`, `p, p+4`, `p, p+6`, `p, 2p+1`, a shuffled control) the means of `χ_j(θ_a) χ_k(θ_b)`, of `cos(θ_a − θ_b)` and of `(tr U_a tr U_b)⁴`; a clock detector; the same for a beam `θ_p = γ log p` at `γ = 9.5337`, and for the five rigorous LMFDB odd level-one Maass forms (primes < 100). `results.txt` is the output.

Yardsticks (proved in `yardsticks`): two independent Haar turns give `C_jk = 0`, `cos(Δθ) = (8/3π)² = 0.7205`, `(tr tr′)⁴ = 4`; one turn taken twice gives `C_jk = δ_jk`, `cos(Δθ) = 1`, `14`.

Result. `Δ`, 348,513 primes: every rule within the noise of the unlinked values (`cos(Δθ)` 0.7177 to 0.7225; `(tr tr′)⁴` 3.89 to 4.10); no clock (best `0.021` against noise `0.044`). The beam: locked on every rule (`cos(Δθ)` 0.9996 to 1.0000; for `p, 2p+1` 0.95, a fixed turn `γ log 2`); its shuffled control is not. The five table waves: 120 neighbouring pairs, primes below 100 only: `cos(Δθ) = 0.758` (locked would be 1), `C₁₁ = −0.18 ± 0.09`; too few to say more than that they are not locked.

## More table waves: the link is the infinite place's clock (join 409)

Computed, not proved; no Lean. Tom: "More table waves", "Fetch more coefficients of your table's waves from LMFDB and rerun the pairs test on them".

- `mirror_maass.py`: the 60 odd level-one Maass forms of the LMFDB's rigorous table (`maass_rigor`, symmetry 1), `r` from 9.5337 to 45.7828, `a(n)` for `n ≤ 1000`, largest error `8.1·10⁻⁶⁷`, in one query. Further LMFDB data comes through the LMFDB connector. `fetch_maass.py` (the website API) is not to be run: the site answers automated clients with a reCAPTCHA.
- `tablewaves.py <json>`: Hecke's relations on the data, then the pairs tests against a shuffled control within each form. Output on the 60: `results_tablewaves.txt`.
- `clockturn.py <json>`: the forms split at the median `r`, `C₁₁ = mean a(p)a(q)` binned by the clock turn `r log(q/p)` and by `h/p`; then `√p C₁₁` by `p` at small turn. Output: `results_clockturn.txt`.
- `taufade.py tau.txt`: the same fade for `τ`. Output: `results_taufade.txt`.

The table waves (a table wave `HeckeWave ψ s λ` is a level-one Maass eigenform with `t = Im s = r`, `a_p = λ_p/√p`: `RH.GLnWaves.isEigenform`; its archimedean shifts are `1 ± ti`: `Kind.shifts 1 1 (.maass t)`):
- Nearby primes are linked inside each wave: neighbours `C₁₁ = −0.119 ± 0.010` (shuffled `+0.012`), `p, p+2` `−0.164 ± 0.022`; 59 of 60 forms negative; across forms `+0.027`.
- The link is set by the clock at the infinite place. Against `Δ = r log(q/p)` the low-`r` and high-`r` halves agree (`χ² = 4.4` on 13 bins); against `h/p` they do not (`χ² = 26.0` on 11 bins). The curve is about `−A cos Δ`: `−0.16` at `0`, zero near `1.5–2`, positive at `2–4`, negative at `4–8`, positive at `8–12`.
- It fades like `1/√p`: at `Δ < 0.5`, `√p C₁₁ ≈ −3` to `−5` from `p = 2` to `1000`.
- `τ` (real archimedean shifts, no imaginary clock): neighbours below 3000 linked the same way (`−0.31 ± 0.10` at `300–1000`); above, `√p C₁₁` within noise of `0` to `5·10⁶`, so join 406's pooled test finds `τ` unlinked. No form's one-prime sequence carries its own clock (`0` of 60): the clock shows in pairs only.
