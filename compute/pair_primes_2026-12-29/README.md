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

## All 2,202 level-one waves of the LMFDB (through the LMFDB connector)

Tom: "we have the mcp on the machine", "its works". One `export_query` through the LMFDB connector (five connector calls in all, one download, 45.9 MB): every level-one weight-zero form of `maass_rigor` with its coefficients. The SQL is in `lmfdb_export.py`, which turns the export into `maass_odd.json` (1092 forms, `r` 9.5337 to 177.9845) and `maass_even.json` (1110 forms, `r` 13.7798 to 184.9240). Every form has `a(n)` for `n ≤ 1000` only (the LMFDB holds no more); largest rigorous error `1.5·10⁻⁶⁶`; the first 60 odd forms are those above, identical. The data files are not kept: the export and `lmfdb_export.py` remake them.

- `results_tablewaves_odd.txt`, `results_tablewaves_even.txt`; `results_clockturn_odd.txt`, `results_clockturn_even.txt`; `results_paritybias.txt` (`paritybias.py`).
- **The clock link holds on all of them.** Against the clock turn `r log(q/p)` the low-`r` and high-`r` halves agree: `χ² = 12.6` (odd), `21.2` (even) on 12 bins; against `h/p` they disagree: `322.3` and `339.5` on 11 bins. The curve is the same `−cos` for both parities: about `−0.13` at turn `0.25–0.5`, zero near `1.5–2`, `+0.04` to `+0.06` at `2–4`, `−0.01` to `−0.03` at `4–8`, positive at `8–12`.
- **The fade is `1/√p`**, the same constant for both parities: at turn `< 0.5`, `√p C₁₁ = −3.24 ± 0.42, −3.34 ± 0.32, −3.26 ± 0.21` (odd) and `−3.40 ± 0.51, −3.46 ± 0.36, −3.02 ± 0.23` (even) for `p` in `[150, 350), [350, 600), [600, 1000]`.
- Neighbours pooled: `C₁₁ = −0.031 ± 0.002` (odd), `−0.020` (even): weaker than on the first 60 because at larger `r` neighbouring primes are already past the negative stretch of the curve; 726 of the 1092 odd forms have a negative neighbour sum. No form carries its own clock one prime at a time (`0` of 1092, `0` of 1110).
- **One prime: the tilt follows the swap's sign.** Mean `a(p)` is `−0.0266 ± 0.0023` for the odd forms (swap `Λ(1 − s) = −Λ(s)`) and `+0.0292 ± 0.0023` for the even (swap `+`), Sato–Tate giving `0`; binned by `p/r` the two are mirror images in every bin, bumps included (`∓0.049` at `p/r` in `[3, 4)`). The kind of effect reported as murmurations; not checked against that literature. The two-prime link has the same sign for both parities: the swap tilts one prime, the clock links two.

## The odd waves' tilt and their forced central zero

Tom: "Test the central-zero reading", "Check whether the odd tilt matches what the forced central zero gives in the explicit formula". `centralzero.py maass_odd.json maass_even.json` (the files of `lmfdb_export.py`); output `results_centralzero.txt`.

An odd wave's swap is `Λ(w) = −Λ(2 − w)` (`HeckeWave.fe`), so `Λ` vanishes at the centre (`lambda_one`). Explicit formula: `Σ_γ h(γ) = (archimedean) − 2 Σ_n Λ(n) c(n) n^{−1/2} g(log n)`. Two predictions for the mean of `λ(p)`:
- (N) the forced zero alone: it adds `h(0) = ∫ g`, the same as `E λ(p) = −1/√p` at every `p` (odd), `0` (even).
- (K) the forced zero with the zeros around it (Katz–Sarnak `W_odd = 1 − sin 2πx/2πx + δ`, `W_even = 1 + sin 2πx/2πx`; Iwaniec–Luo–Sarnak): `E λ(p) = ∓1/(2√p)` for `p` above the conductor `C = (t/2π)²`, `0` below.

Results:
- (N) fails: `−0.075` (odd) and `0` (even) against `−0.0266 ± 0.0023` and `+0.0292 ± 0.0023`.
- (K) has the sign, the mirror (odd = −even at every `p/C`) and the start at the conductor, and is short by about two here (`C` from 2.3 to 870): mean `λ(p)` `−0.011` against `−0.027`; log-scale average of the parity part of `√p λ(p)`: `0.39 ± 0.04` on `p/C ∈ [0.1, 1)` (K: 0), `0.75 ± 0.08` on `[1, 10)`, `0.62 ± 0.33` on `[10, 100)` (K: ½).
- The tilt is not a step but peaks at `p = c² C`, i.e. `2π√p/c = t`: the parity part `(even − odd)/2` of `√p λ(p)` against `√(p/C)` is `+1.93 ± 0.12` just below 1, `+6.44 ± 0.31` just below 2 (a dip `−1.22 ± 0.28` before it), `+2.42 ± 0.62` just below 3, nothing just below 4 (`−0.87 ± 1.11`), and near 0 between. Kuznetsov's parity-split term `c` carries `K_{2it}(4π√p/c)`, which turns from oscillating to decaying at `4π√p/c = 2t` (`RH.TrappedLight.coefficient_edge` with the prime read at height `1/c`), weighted by the mean Kloosterman sum `μ(c)²/φ(c)` = 1, 1, ½, 0 for `c` = 1, 2, 3, 4. Positions and the null at 4 are the test; the heights are not computed (they need the harmonic weights `1/L(1, sym² u)`).

## Kuznetsov's prediction, peak by peak

Tom: "Kuznetsov peak heights", "Compute Kuznetsov's prediction peak by peak and compare with the measured heights". `uv run --with scipy --with numpy python -I kuznetsov.py maass_odd.json maass_even.json` (about 9 minutes); output `results_kuznetsov.txt`. No free parameter.

- **Harmonic.** Kuznetsov with opposite signs (Iwaniec–Kowalski Thm 16.3), divided by its diagonal: the parity part `(even − odd)/2` of `E λ(m)` at spectral parameter `t` is `F(m, t) = Σ_c S(1, −m; c)/c · 4 cosh(πt) K_{2it}(4π√m/c)`. For `p ≫ C` it tends to `1/(2√p)`, Katz–Sarnak's half zero. `K_{2it}` by Dunster's uniform Airy term (checked against mpmath to `1.4·10⁻³` at `t = 9.53`).
- **Natural.** The data count every wave once; Kuznetsov weights them by `1/L(1, sym² u)`. Reweighting by `L(1, sym² u) = ζ(2) Σ_n λ(n²)/n` gives `E_nat[ελ(p)] = Σ_n (1/n) E_harm[ελ(p) λ(n²)]`, `λ(p)λ(n²) = λ(pn²)` (or `λ(p^{2k+1}n′²) + λ(p^{2k−1}n′²)` when `p^k ∥ n`). The `n`-th term reads the prime at height `n/c` and puts peaks at `√y = c/n`.
- **Result.** Natural Kuznetsov against the measured parity part of `√p λ(p)` in 37 bins of `√y`: `χ² = 7.6` (harmonic alone: `151.7`). Peaks (summed over `√y ∈ [c − ¼, c + ⅛)`), measured/natural: `2.83 ± 0.20 / 2.69`, `7.75 ± 0.54 / 7.40`, `4.75 ± 1.06 / 4.83`, `−1.96 ± 1.83 / −2.19` for `c = 1, 2, 3, 4` (ratios 1.05, 1.05, 0.98, 0.90; harmonic gave 0.68, 0.90, 0.73, 0.70). Below the first peak, the sub-peaks at `√y = 1/3, 1/2, 2/3`: `+0.98 ± 0.19` measured, `+1.07` natural, `−0.09` harmonic (at `1/2`: `+0.311 ± 0.069` against `+0.324`). The `c = 1` peak at every `t` (`t ≥ 120`: `+1.40 ± 0.10` against `+1.31`). Mean of the parity part of `λ(p)`: `+0.0279` measured, `+0.0283` natural (Katz–Sarnak's step `+0.0108`). Log-scale averages on `y ∈ [0.1, 1), [1, 10), [10, 100)`: `0.387, 0.750, 0.618` measured, `0.384, 0.763, 0.580` natural. Cutting at `c ≤ 30` or `n ≤ 10` moves nothing beyond the noise.
- The `χ²` is well below the number of bins: the error bars treat the waves as independent draws, which overstates the scatter of a family average. Left out: the Eisenstein term (it oscillates like `cos(t log p)` and averages out), and the parity-common averages of `λ(n²)` in the reweighting's denominator (small: the data's parity-common mean of `λ(p)` is `0.0013 ± 0.0016`).
