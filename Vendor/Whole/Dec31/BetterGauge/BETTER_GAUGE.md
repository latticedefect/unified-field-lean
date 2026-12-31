# Widening the window: a gauge in which every link fluctuates like `1/√β`

**Status.** Sections 1 and 2 are read off the Lean. The identity of section 3 is proved (`Frame.lean`), and so are the two sums of section 4 (`Sums.lean`), the kernels of section 6 (`Smooth.lean`, `Colour.lean`, `Centre.lean`) and section 5, the lowest wave near the flat field (`Wave.lean`, `Near.lean`, `Choice.lean`). Sections 6 and 7 are a proof on paper, not in Lean, apart from those kernels. **The proved window is still `l ≤ c β^{1/(12+δ)}`** (`RH.SwapGrowth.window_power`). What section 7 would give is `l ≤ c β^{1/(8+δ)}`.

The box is `t × a × l × l` with one unit of flux through `l × l`, `l ≤ t, a ≤ m`, `m` of the size `l (1 + log l)`. `L = 1 + log m`. `C`, `c` are numbers that do not depend on the box.

## 1. Where the twelve powers go
`laplace_abs` compares `∫ e^{−βf}` with the Gaussian of the quadratic part `q`, `|f − q| ≤ θq + B|h|⁴/θ`. With `n ≈ m⁴` directions, `B ≈ m⁴` squares and `q ≥ c|h|²`, it asks for `β ≥ n B/c²` up to logarithms.

| factor | what it is |
|---|---|
| `m⁴` | `B`, the number of faces |
| `m⁴` | `n`: the cubic term is bounded by its size, with `θ = ε/n` |
| `m⁴` | `1/c²`: in the tree gauge a link is the sum of up to `m²` faces, `c ≈ m⁻²` (`coercive2`) |

The third factor is the gauge, the second is not using that the cubic term is odd. The first is the volume.

## 2. The odd cubic term alone does not pay in the tree gauge
Computed for the linear theory in the tree gauge, `m = 2, …, 6`, one colour at a time, two of the three: the largest variance of a link is `1.6, 2.8, 4.3, 5.8, 7.3` (in units `1/β`, `q = ½⟨h, Hh⟩`), and the inverse of the least eigenvalue is `6.6, 34, 107, 258, 526`, which grows like `m⁴`. The argument of section 8
pays for the least eigenvalue, so here it ends near `m⁹`, and with bounds that are easy to prove near `m¹¹`. In the gauge below the least eigenvalue is of the size `m⁻²` and the same step gives `m⁶`. So the gauge comes first.

## 3. A frame that turns with the field (`Frame.lean`)
Let `Γ(u)` be a field of group elements with `Γ(k·u) = k Γ(u)`. Then for every weight `W` on the gauge group and every `s`

  `∫_{S<s} e^{−βS(u)} W(Γ(u)) du = (∫ W) · ∫_{S<s} e^{−βS(u)} du` (`box_frame`).

There is no determinant, and copies do not matter. The frame is Vink and Wiese's: the wave `ψ_u` of quaternions of least energy `∑ |u_μ T_μψ − ψ|²`. It turns with the field (`low_gact`), up to a sign, so `W` is taken even. `Γ(u) = ψ_u/|ψ_u|`.

The weight: `W(k) = exp(−½β ∑_x |(Δ Im k)(x)|²)` for `|k − 1| ≤ r`, and the same at `−k`. `Δ` is the wave operator of the flat twisted field on fields of imaginary quaternions. It has no zero mode, because `i` and `j` do not commute with every colour. `∫W` is a Gaussian up to the factor `1 ± C m⁴ L/β`: in the variable `Im k`
the exponent is exactly quadratic, and Haar measure has the density `(1 − |Im k|²)^{−1/2}`.

## 4. The quadratic part
Write `u = 1 + h`. To first order the lowest wave is `1 − Δ⁻¹ div h`, so `Δ Im Γ(u) = −div h` to first order, and the exponent is `β` times

  `q(h) = ½|dh|² + ½|div h|² = ½⟨h, Δh⟩`, one `Δ` for each of the four directions.

So the variance of a link is `G(0)/β`, `G = Δ⁻¹`. Computed on the boxes of the window up to `l = 16`: `G(0) ≤ 0.155`, the value of the infinite lattice, for each colour. The other linear functions that are needed are `ω = Δ⁻¹ div h`, with variance `G²(0)/β`, computed below `0.02 (1 + log l)/β`, and its differences, `O(1/β)`.
Let `N(h)` be the largest of `|h|`, `|ω|`, `|∇ω|` over the box: **`q ≥ (c/L²) N²`**, where the tree gauge has `c m⁻²|h|²`.

**Proved** for `l ≤ t, a`, with one number for every box: `|f| ≤ 2904 ∑_μ (∑_x |T_μ f − f|²)^{1/2}` (`value_dif`) and `|f| ≤ 484 (1 + log 4l²) (∑_x |Δf|²)^{1/2}` (`value_lap`), `f` an imaginary field. The second says `G²(0) ≤ C L²`, one logarithm more than the computed value; that is where the `L²` comes from.
How: the walk that takes a lazy step in each direction carries the squares of a field to its largest value with a factor `(121/(n+1))²` after `n ≤ 4l²` steps, and smooths a difference by `2/√(n+1)`; after `4l²` steps the twist has halved the field. There is no sum over waves.

## 5. The remainder stays local (**proved**)
`H` is the largest `|u_μ − 1|`, `N` a bound of `H`, `|ω|` and `|∇ω|`.
* The equation of the lowest wave: `∑_μ (2ψ − V_μψ − V_μ⁻¹ψ) = λψ`, `V_μ = u_μT_μ`, `0 ≤ λ ≤ 4H²` (`low_eq`, `low_le`). As a source for the flat operator: `Δψ = α + ∑ (β_μ − T_μβ_μ)`, `|α| ≤ 8H²|ψ| + 4H|∇ψ|`, `|β_μ| ≤ H|ψ|` (`Lap_source`, `srcA_le`, `srcB_le`).
* If `2048 m L H ≤ 1`, `L = 1 + log 1024m²`, `ψ` is within a quarter of its size of a real constant (`near_const`), and two lowest waves of one field are equal up to a sign (`low_unique`).
* If `20000 m² H ≤ 1`, the frame `Γ = ±ψ/|ψ|` has `|Γ − 1| ≤ 4N` and `ΔIm Γ(u) = −div h + E`, **`|E(x)| ≤ 177 N²`** at every site, with no power of `m` (`low_second`). The faces have the same kind of remainder (`FF_expand`).
* One measurable `Γ` serves all fields that a gauge transformation brings within `H` of `1` (`exists_frame`), and there the gauge is fixed exactly for every even weight (`near_box`).

The frame is Tom's of 25 December, "every site has own color frame but could compress a section to one color" (`RH.SharedLink.edgeCost`, `Dec25/WeakCoupling/SharedFrame.lean`): among the waves of quaternions of one total size it is the one with the least total mismatch across the links, and the frame is its direction at each site. What was missing there, a bound on the mismatch, is `near_const` and `low_second` for fields near the flat one.

Hence `|f − q| ≤ θq + C m⁴ N⁴/θ` for `N ≤ c/m²`: the hypothesis of `laplace_abs` with `B = C m⁴`, `c → c/L`, and `N` for the norm.

## 6. Far fields
Three kernels of the flat twisted box are needed, from bounded fields to bounded fields. **Proved** for imaginary fields and every box: `‖G‖ ≤ 4 l²` (`kernel_sup`), `‖G∇‖ ≤ 8 l` (`kernel_div`), `‖∇G∇‖ ≤ 8 (1 + log 16 l²)` (`kernel_two`). Computed for `t = a = 2l`, `l ≤ 12`: `0.031 m²`, `0.70 m`, `2.1 L`. The real part of the lowest wave is not twisted: for a field whose real part has mean zero
the same is **proved** with `m` in place of `l`, from bounded sources and from differences of bounded fields (`cen_mix`, `cen_grad`).

Let `f < s₁ = c/(m⁴L²)`.
1. In the tree gauge the field is within `C m √s₁ ≤ c/(mL)` of `1` (`coercive2`). There `Δ_u` is a small perturbation of `Δ`, since `‖G∇‖ · c/(mL)` is small: the lowest wave is unique up to sign and `|∇Γ| ≤ C L · c/(mL)`.
2. The weight `W` keeps `Γ(u)` near `1`: `|Δ Im Γ|₂² ≤ 2s₁`, so `|∇Im Γ| ≤ C√s₁`. Hence `|u − 1| ≤ c/m`.
3. Now `Δh = d*F + d(ΔIm Γ) + ∇·O(h²) + dE`. With `‖G∇‖ ≤ Cm` and `‖∇G∇‖ ≤ CL` the terms of second order are absorbed, and `N(h)² ≤ C L² f`.

So `f ≥ min(s₁, c R²/L²)` where `N ≥ R`. Fields with `S ≥ s₁` weigh at most `e^{−βs₁}`, against `e^{−C m⁴ L}` for the Gaussian: this asks for `β ≥ C m⁸ L³`.

## 7. The powers
| condition of `laplace_abs` | tree gauge | this gauge |
|---|---|---|
| on typical fields, `β B r₀⁴ n ≤ ε²`, `r₀² ≈ L/(βc)` | `m¹² L²` | `m⁸ L⁶` |
| on the shells, `n B ≤ c' β c²` | `m¹²` | `m⁸ L⁴` |
| far fields, `B R² ≤ c`, `βcR² ≥ C n L` | `m¹² L` | `m⁸ L⁵` |

So `β ≥ K m⁸ L⁶`, and with `m ≤ C l (1 + log l)`: **`β ≥ K l⁸ (1 + log l)¹⁴`**, `l ≤ c β^{1/(8+δ)}`.

## 8. After it
The odd cubic term. For a function `Ψ` with gradient bounded on a symmetric convex set, `∫∫ e^{β(Ψ(y) − Ψ(x))}` over two independent Gaussians is `1 + O(β |∇Ψ|²)` (Maurey and Pisier's rotation), so the factor `n` is replaced by the inverse of the least eigenvalue, `m²`: `m⁶`. To reach `m⁴` the decay of `G` has to be used as well. There the method ends: the turn of a face in a swap,
`π/l²`, is as small as the turn `1/√β` that every face makes by itself.

## What is left to put in Lean
1. The far fields (section 6).
2. `laplace_abs` with `N` in place of the norm, and the box and the window from it, as in `SharpBox.lean` and `Window.lean`.
