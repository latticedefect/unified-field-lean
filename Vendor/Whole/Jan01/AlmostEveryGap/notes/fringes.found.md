# A1 `Fringes.lean`: found-table (2027-01-01)

Searched the whole disk (`lean_tree_search` over every folder, `lean_local_search`, `lean_leansearch`, Mathlib source) for:
the orthogonality `∫₀¹ e(kα) dα = [k = 0]`, the expansion `|Σ c_j e(γ_j v)|² = Σ_{j,k} c_j c̄_k e((γ_j − γ_k) v)`, Parseval / Bessel on
`(0, 1]`, and any earlier prime wave `Σ Λ(n) e(nα)`.

| needed | found | where | use here |
|---|---|---|---|
| Parseval on `(a, b]` | `hasSum_sq_fourierCoeffOn (hab : a < b) (hL2 : MemLp f 2 (volume.restrict (Ioc a b)))` : `HasSum (‖fourierCoeffOn hab f ·‖²) ((b−a)⁻¹ • ∫_a^b ‖f‖²)` | Mathlib `Analysis/Fourier/AddCircle.lean:459`; used in the tree at `Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean:186` (`two_mul_lintegral_half`) | `bessel`: at `a = 0, b = 1` the hypothesis is exactly `hf` |
| the coefficient as an integral | `fourierCoeffOn_eq_integral` : `fourierCoeffOn hab f n = (1/(b−a)) • ∫_a^b fourier (−n) x • f x`; `fourier_coe_apply` : `fourier n x = exp(2πi n x / T)` | Mathlib `AddCircle.lean:357, :132`; tree `Vendor/Nov12/Fourier.lean:86` (`fourierCoeffOn_shift_vendored`) | `∫₀¹ f(α) e(−hα) dα = fourierCoeffOn _ f h`: the signs match (`fourier (−h)` is `e(−hα)`) |
| polarised Parseval | `RH.DoorH3.hasSum_conj_mul_fourierCoeffOn_vendored` | `Vendor/Nov12/Fourier.lean:37` | not needed (only the diagonal) |
| Bessel from an orthonormal family | `Orthonormal.sum_inner_products_le`; tree's `bessel`/`circle_bessel` (private) | Mathlib; `Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/ST/Rankin/Atlas.lean:27,38` | not needed: finite sum ≤ Parseval's `tsum` (`Summable.sum_le_tsum`) |
| `∫ e^{cx} = (e^{cb} − e^{ca})/c` | `integral_exp_mul_complex (hc : c ≠ 0)` | Mathlib `Integrals/Basic.lean:242`; the same orthogonality is done ad hoc in the tree at `Vendor/Whole/Dec30/WaveSystem/TrackA/RemainderModes.lean:41` (`integral_mode`, `∫₀¹ e(mkx) = 0`), `Vendor/Whole/Jan01/PairWaves/Alone.lean` (`one_turn`, over `[0, 2π]`) | the helper `integral_ee_int` : `∫₀¹ ee (k α) = if k = 0 then 1 else 0`, with `Complex.exp_int_mul_two_pi_mul_I` |
| `|S|²` expanded | `RH.DeepLine.AlmostDeep.expSum_sq_eq` (`((‖Σ c_j e^{iγ_j v}‖²:ℝ):ℂ) = Σ_j Σ_k c_j c̄_k e^{i(γ_j−γ_k)v}`), by `Complex.mul_conj'`, `map_sum`, `Finset.sum_mul_sum`; also `RH.SchrodingerJoin.seen` | `Vendor/Whole/Dec31/DeepLine/AlmostDeep.lean:107`; `Vendor/Whole/Jan01/SchrodingerJoin/Interference.lean:124` | same three lemmas, in `ee` form (the import cones of those files are far heavier than `Defs`; the one-line expansion is redone for `ee`) |
| a real integral as a complex one | `intervalIntegral.integral_ofReal` | Mathlib | `energy_eq` from the `h = 0` harmonic |
| a prime wave `Σ Λ(n) e(nα)` elsewhere | none but `RH.AlmostEveryGap.primeWave` | `Vendor/Whole/Jan01/AlmostEveryGap/Defs.lean:30` | — |

Plan: `integral_ee_int` (orthogonality); `harmonic_eq_nat` for every `h : ℕ` (no `1 ≤ h` needed: `h = 0` gives `Σ Λ(n)²`);
`harmonic_eq` is it at `1 ≤ h`; `energy_eq` is it at `h = 0`, through `integral_ofReal`; `bessel` is Parseval at `(0, 1]` with the finite sum
bounded by the `tsum`.

## Outcome (2027-01-01)

`Fringes.lean` built in the queue (`Build completed successfully`, 8707 jobs). `harmonic_eq`, `bessel`, `energy_eq` as fixed, each
`[propext, Classical.choice, Quot.sound]`. Helpers in `RH.AlmostEveryGap.Fringes`: `ee_add`, `conj_ee`, `continuous_ee_mul`,
`integral_ee_int`, `sq_norm_primeWave_mul`, `harmonic_eq_nat` (every `h`, `0` included), `integral_eq_fourierCoeffOn`.
