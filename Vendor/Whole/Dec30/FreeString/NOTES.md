# The circle of tables at small coupling is a string, and its vertex operators satisfy `ContinuumCore`

Namespace `RH.GravityLaw.FreeString`. Target: `ManyPoints.ContinuumCore T` (`Dec24/GravityLaw/ManyPoints/Compactness.lean:380`), for every
wave system `T`. By `CircleBox.continuumCore_iff` it is: for every `L > 0` there are `g`, `A` with `CoreAt T L g A`.

What was known (`Dec28/CircleTime`): insertions of slope at most `C/g_n` force `g_n → 0`, and bounded slopes are refused. The insertions
below have slope `(p/g_n) · M_n` with `M_n → ∞`: they are outside both theorems.

## 0. The idea

Let `g_n → 0` as fast as we like. Then the `N = n + 1` tables sit within `O(g)` of each other at a common place `X` of the table, and in the units
`φ = (displacement)/g` they are the closed harmonic string of `N` points. The centre of mass moves slowly (its rate is `g²`), so it stands still at
fixed times, and in the vacuum it is spread over the whole table: that is `p = 0` for the string. A function `cos(p log y / g)` kicks one table by the
momentum `p` in the direction of its height: a vertex operator `:cos(pφ):`. Multiplied by `M_n = exp(p² G_n(0)/2)`, `G_n(0) ~ (1/2π) log N`, it has
a limit smeared with a test function (for `p² ≤ 1` the smeared operator on the vacuum is in `L²`). Signals of the string travel with speed one.
With momenta `p_v = 1/(v+1)` the energies `p_v²/(2L)` are infinitely many below `1/(2L)`. The fields allowed by `FreeSpectrum` have zero modes on a
finite-dimensional flat torus, so only finitely many energies below any bound, and `Interacting` holds.

The limit is ONE massless free field, whose zero mode is not compact, seen through `cos(p_v φ)`. `Interacting` holds for that reason alone; with finitely many of
these insertions it would fail. No interaction, no mass gap: what survives is light (`Light.lean`). The tables on the circle are a network (`ring`), alive in the sense of
`RH.ThesisDirac.only_light`; Wilson's term over it is `¾` of the string's restoring force, so its one massless wave is the string's wave of frequency zero, the same at every table. Every solution of
`ContinuumCore` has to lose its lattice gap (`grid_goes_massless`). The table's curvature, walls, second direction and Hecke operators are not in this limit, and the statement does not ask for them.

## 1. The string of `N` points (`Defs.lean`, `Circ.lean`)

`ν_k = 2 sin(πk/N)`, `circ N f x = (1/N) ∑_{k<N} f(ν_k) cos(2πkx/N)`, `act f c`, `quad f c c' = ∑_i c_i (act f c')_i`.
`K = act id`; `K² = act (·²)` is `u ↦ 2u_i − u_{i+1} − u_{i−1}`; `K 1 = 0`; `tr K = ∑_k ν_k`.
* `act f (act h c) = act (f h) c`; `quad` is symmetric; `∑_i (act f c)_i = f 0 · ∑ c`; `quad f c c' = ∑_k f(ν_k) · (real bilinear in the k-th
  Fourier coefficients)`, so `f ≥ 0` on `[0,2]` gives `quad f c c ≥ 0`, and `|quad f c c'| ≤ sup_k |f(ν_k)| · |c| |c'|`.
* **Flat evolution.** `h = −∑∂_j² + ∑(φ_j − φ_{j+1})²` minus its lowest value `tr K`. On `e^{ic·φ} e^{−φKφ/2}`:
  `e^{−sh}(e^{ic·φ}Ω) = exp(−quad (costF s) c c) · e^{i c(s)·φ}Ω`, `c(s) = act (dampF s) c = e^{−2sK}c`: exact, because `ċ = −2Kc`, `ḋ = −|c|²`.

## 2. The vacuum of the tables (`Upper.lean`, `Defect.lean`)

Coordinates `u = log y`. On the form domain the components are `Dx = y∂_x`, `Dy = y∂_y = ∂_u`; the measure is `dx dy/y² = e^{−u} dx du`.
`g² · (energy) = g² ∑(‖Dy_j F‖² + ‖Dx_j F‖²) + g⁻² ∑_j ⟨d(z_j, z_{j+1})²⟩`, `d` the distance of `ℍ`. `F` vanishes on the walls.

**Heights, exactly.** With `a_j = g Dy_j + g⁻¹ (Ku)_j`: `2 Re ⟨Dy_j F, (Ku)_j F⟩ = ∫ (Ku)_j ∂_{u_j}|F|² dμ = ⟨(Ku)_j⟩ − K_jj ‖F‖²` (the first term from the
density `e^{−u}`), and `∑_j (Ku)_j = 0`. So
`∑_j ‖a_j F‖² = g² ∑ ‖Dy_j F‖² + g⁻² ⟨∑ (u_j − u_{j+1})²⟩ − tr K ‖F‖²`. No error.

**Across.** For real `Y_j(z)`, smooth in `x_j`: `0 ≤ ∑ ‖(g Dx_j + g⁻¹ Y_j)F‖² = g² ∑‖Dx_j F‖² + g⁻² ⟨∑ Y_j²⟩ − ∑_j ⟨y_j ∂_{x_j} Y_j⟩`.
Take `m = max_k y_k`, `S = ∑_j (x_j − x_{j+1})²/m²`, `Y_j = (Kx)_j / (m (1 + S))`. Then
* `∑ Y_j² = S/(1+S)² ≤ ∑_j (d_j² − (u_j − u_{j+1})²)`: from the bond inequality below, for each `j` with `s_j = (x_j − x_{j+1})²/m²`, and `S/(1+S)² ≤ ∑ s_j/(1+s_j)²`.
* `y_j ∂_{x_j} Y_j = (y_j/m)[K_jj/(1+S) − 2 (Kx)_j (K²x)_j/(m²(1+S)²)]`, so `∑_j y_j ∂_{x_j}Y_j ≥ tr K − C_N (S/(1+S) + ∑_j |u_j − u_{j+1}|)`
  (`1 − y_j/m ≤ u_max − u_j`, `1/(1+S) = 1 − S/(1+S)`, `|(Kx)_j (K²x)_j|/m² ≤ C_N S`).

**Bond inequality** (checked numerically on a grid). `w = |log(y/y')|`, `d = d(z,z')`, `s = (x−x')²/max(y,y')²`. Then `cosh d ≥ cosh w + s e^w/2`
(equality with `s e^w = (x−x')²/(yy')`), and this gives `d² − w² ≥ s/(1+s)²`; applied with `min(s,1)` in place of `s` it gives `d² − w² ≥ min(s,1)/4 ≥ s/(4(1+s))`.
*Proof.* `κ = s/(1+s)² ≤ 1/4`, `κ ≤ s`, `D = √(w² + κ)`. `cosh D − cosh w ≤ (κ/2) sinh D/D` (`cosh √·` is convex, or integrate). `sinh D/D ≤ e^D/(1+D)`
(from `(1+D)/(1−D) ≥ e^{2D}` for `D < 1`, trivial otherwise). `δ = D − w` has `δ ≤ √κ ≤ 1/2`, `δ ≤ D`, `δ² ≤ κ`, so `e^δ ≤ 1 + δ + δ² ≤ (1+D)(1+κ) ≤ (1+D)(1+s)`.
So `cosh D − cosh w ≤ (κ/2) e^w (1+s) ≤ s e^w/2 ≤ cosh d − cosh w`, `D ≤ d`.

**Upper bound** (`GroundUpper`): `g² λ_0 ≤ 2 tr K + δ` for small `g`. Trial `F = χ G` on `ℍ^N`, in the chart `ξ_j = (x_j − x₀)/(g y₀)`, `η_j = (y_j − y₀)/(g y₀)` about a point
of the open table (`x₀ + i y₀ = ¼ + 2i`, as in `SpeedGround.lean`): `G = exp(−½ ξ·K_κ ξ − ½ η·K_κ η)`, `K_κ = K + κ`, `χ` a product cut-off that is 1 for `|ξ_j|, |η_j| ≤ R`
and 0 beyond `2R`, gradients `≤ C/R`. Integrating by parts, `∫|∇(χG)|² = ∫|∇χ|²G² + ∫χ²G(−ΔG)`, and pointwise on the support
`g²(−ΔG)/G + g⁻²∑d² ≤ 2 tr K_κ − |K_κξ|² − |K_κη|² + ∑(ξ_j−ξ_{j+1})² + ∑(η_j−η_{j+1})² + C(R,N) g ≤ 2 tr K + 2Nκ + C(R,N) g`,
because `K_κ² ≥ K²`. In the Lean the cut-off is in the quadratic form `q = ξ·Mξ + η·Mη`, between `A` and `2A`, at the cost `A^{N+1}e^{−A}`; with the product above it would cost `(C/R²) ∫_{outside} G²/∫_{|ξ|,|η| ≤ 1} G² ≤ C R^{2N−2} e^{−κR²}`. Order: `κ`, then `R`, then `g`. (`isCore_of_compact`, `rayleigh`.)

**Defect** (`DefectSmall`): `g²λ_0 = ∑‖a_jΩ‖² + tr K + (across) ≥ ∑‖a_jΩ‖² + 2 tr K − C_N ⟨S/(1+S) + ∑|Δu|⟩`, and `g⁻²⟨∑d²⟩ ≤ g²λ_0 ≤ 2 tr K + 1` makes the last term `O(g)`.
With `GroundUpper`, `∑‖a_jΩ‖² → 0`. `Spread` is `g⁻²⟨∑d²⟩ ≤ 2 tr K + 1` with `|u_i − u_j| ≤ ∑_k d_k`.

## 3. The kicks (`Evolve.lean`)

`F_c = e^{i ∑ c_j u_j/g}`, `ψ_c = F_c Ω`. For `b` in the form domain, from `phase_comp` (`DirQuiet.lean`), `comm_exact` or directly, and integrating `∂_{u_j}` by parts once:
`g² [⟨b, M ψ_c⟩ − (1+λ_0)⟨b, ψ_c⟩] = ⟨b, F_c (|c|² Ω − 2i ∑_j c_j g Dy_jΩ + i g (∑c_j) Ω)⟩`, and `g Dy_jΩ = a_jΩ − g⁻¹(Ku)_jΩ`, so this is
`⟨b, F_c(|c|² + 2i g⁻¹ (Kc)·u)Ω⟩ + O((2|c| √δ + g|∑c_j|) ‖b‖)`.
With `ψ_s = e^{−D(s)} F_{c(s)}Ω`, `∂_sψ_s = (−|c(s)|² − 2i g⁻¹ (Kc(s))·u) ψ_s`: the sum is small. Pair with the eigenvectors `b_m` and integrate:
`‖e^{−sh}ψ_c − ψ_s‖ ≤ ∫₀^s ‖error‖`. That is `OneStep`. (`(Kc)·u` involves only differences of heights: `L²` against `Ω` by `Spread`.)
`NearRest`: `|e^{ix} − 1| ≤ |x|` and `Spread`, with `∑c_j u_j = ∑ c_j (u_j − u_0)`.

## 4. Vacuum expectations (`Expect.lean`)

`e^{−sh}Ω = Ω`, so `⟨Ω, ψ_c⟩ = e^{−D_s(c)}⟨Ω, ψ_{c(s)}⟩ + O(δ)`. If `∑c = 0` then `c(s) → 0` and `D_s(c) → ½ quad covF c c`:
`⟨Ω, ψ_c⟩ = exp(−½ quad covF c c) + small`. If `∑c = P ≠ 0`, `D_s(c) ≥ sP²/N`, so it is small. Choose `g_n` after `n` so that all errors at size `n` are below any wanted `δ_n`.

## 5. The insertions

`h̄(z) = max` of `log Im` over the orbit of `z` under `W` (`Height.lean`): `W`-invariant, 1-Lipschitz, `= log Im z` on the tile. `θ_v = 1/(v+1)²`, `p_v = 1/(v+1)`.
`A n v = exp(½ θ_v G_N(0)) cos(p_v h̄/g_n)`, `G_N(x) = circ N covF x`. For any `c, c'`: with `M_c = exp(½ quad covF c c)`, `M_c M_c' ⟨ψ_c, ψ_c'⟩ = exp(quad covF c c')` when the momenta agree, `0` otherwise.

**Green function** (`Green.lean`). `G_N(x+1) − G_N(x) = −(1/2N) cot(π(2x+1)/2N)` for integers `x`. So for `0 ≤ x ≤ N/2`, `G_N(x) ≤ (1/π) ∑_{y=x}^{⌊N/2⌋} 1/(2y+1)` (`∑_x G_N(x) = 0` and
`G_N` is smallest at `N/2`), and `|G_N(x+1) − G_N(x)| ≤ 1/(π(2x+1))`. Hence `(1/N)∑_x e^{θG_N(x)} ≤ C` for `0 ≤ θ ≤ 1`, small over `|x| ≤ δN` uniformly in `N`.

**Smoothing.** `box m i` = average over the `2m+1` points nearest `i`. `Φ^r_v(h) = ∑_i (L/N) h(x_i) M cos(p_v ∑_j box(m)_{ij} u_j/g)`, `m = ⌊rN⌋`, `M = exp(½θ_v quad covF (box) (box))`.
`‖(Φ − Φ^r)Ω‖² ≤ ½ L² sup|h|² (1/N)∑_x |e^{θG} − 2e^{θ box G} + e^{θ box box G}| + small`: near `x = 0` use Jensen (`e^{box G} ≤ box e^{G}`), away from it the Lipschitz bound. So `→ 0` as `r → 0`, uniformly in large `n`.
`Φ^r` is a finite combination of kicks `F_{±p box}` of total weight `≤ L sup|h| M(r)`, with `N |c|² ≤ p²/(2r)`-bounded kicks.

## 6. Every word is a finite combination of kicks (`Approx.lean`)

`FinApprox x`: for every `ε` there are `Q, B, D` such that for all large `n` there is `∑_j β_j ψ_{c_j}` within `ε` of `x_n`, `∑|β_j| ≤ B`, `N|c_j|² ≤ Q`, `∑c_j ∈ (1/D)ℤ`. The vacuum; heat (`OneStep`; `|c(s)| ≤ |c|`, `∑c(s) = ∑c`);
`e^{iΦ}`: `word_le_vac` gives `‖(e^{iΦ} − e^{iΦ^r})word‖ ≤ ‖(Φ − Φ^r)Ω‖`, then the Taylor polynomial of `e^{iΦ^r}`. So every word is `FinApprox`.

## 7. The clauses

* `UniformField`: `uniformField_iff_vacuum` and `‖Φ(h)Ω‖ ≤ C sup|h|`.
* `UniformTime`: `‖(e^{−tH} − 1)ψ_c‖² ≤ C t N|c|²`, and `FinApprox`; finitely many small `n` by `lat_time_continuous`.
* `Clustering`: `⟨ψ_c, e^{−tH}ψ_c'⟩`: momentum `P ≠ 0` decays like `e^{−tP²/2L}` with `|P| ≥ 1/D`; `P = 0`: `quad` with `e^{−2sν}`, `2sν_k = tNν_k/L ≥ 4t/L`.
* `Interacting`: `y_n = ψ_{(p_v/N, …, p_v/N)}` has `e^{−tH}y = e^{−te_v}y` up to small, `e_v = p_v²/(2L)`. For a small constant `h`, `|⟨y_n, e^{iΦ_v(h)}Ω⟩| ≥ b > 0` for all large `n`, so by Cauchy–Schwarz for the positive operator `e^{−tH}`,
  `K(w, t w) − |K(w, ·)|² ≥ b² e^{−te_v}`. If the spectrum were free, `E ∈ S` with `S ∩ [0,1]` finite, so `S ∩ (0,α) = ∅` for some `α`, and the left side is `O(e^{−αt})`: false for `v` with `e_v < α`.
* `SpeedOne`: real time by `realTime_tendsto`-type convergence. `⟨ψ_{−c}, e^{iτH}ψ_c'⟩` and `⟨ψ_{−c'}, e^{−iτH}ψ_c⟩` differ by the phase `exp(−2i quad (sigF σ) c c')`, `sigF σ ν = sin(2σν)/(2ν)`, `sigF σ 0 = σ`, `σ = τN/(2L)`.
  Averaged over boxes, `quad (sigF σ) → 0` when the boxes are farther apart than `|τ|` and `→ 1/4` when they are nearer and the signal has not yet gone round the circle (`d + t + 2r < 1`, `Signal.lean`): zero commutator outside the light cone; inside it, the two-point function has imaginary part
  `e^{θ Re} sin(θ/4)`, bounded below.
