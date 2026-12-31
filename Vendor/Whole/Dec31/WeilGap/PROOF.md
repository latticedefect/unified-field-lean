# WeilGap: the Weil form has a gap in every finite box, and the gap closes in infinite volume

Tom, 2026-12-31: "Build the gap".

## The object

`W_x(g)`, the Weil form at level `x` on windows `g` (smooth, even, support in `|w| ≤ L`, `L = log x / 2`). Its bottom
`bottom x = inf { W_x(g) : ∫ g² = 1 }` (`RH.GroundExists.bottom`). The box is `[−L, L]`; its size is `L`.

## The three statements

1. **No state below the vacuum** (`bottom_nonneg`): `bottom x ≥ 0` for every `x > 1`.
2. **The gap closes in infinite volume** (`bottom_tendsto_zero`): `bottom x → 0` as `x → ∞`.
3. **A gap in every box** (`bottom_pos`): `bottom x > 0` for every `x > 1`.

## Paper proof

**1.** The explicit formula on windows, `RiemannHypothesis.Assembly.explicit_formula_windows_weighted`:
`W_x(g) = Σ'_ρ m_ρ Re ĝ(ρ)`, summable. With RH every zero is `½ + iγ` and its term is `m_ρ ĝ(γ)²`
(`RH.SorryFill.TowerLimitClosed.term_eq`), so every term is `≥ 0`, and one term is at most the sum:
`ĝ(γ)² ≤ W_x(g)` for every ordinate `γ` (`m_ρ ≥ 1`, `xiDivisor_pos_of_zero`). In particular `W_x(g) ≥ 0`, so
`bottom x ≥ 0`.

**2.** `bottom` does not increase with the level (`lowerAt_mono`: a lower bound at `x` is one at every `1 < y ≤ x`).
The mollified cuts of the kernel `Φ` of `ξ`, `e_X = ρ ⋆ Φ_X` with a fixed nonnegative bump `ρ`, are windows of level
`y_X = y_ρ e^{2(X+1)}` (`RH.Door1.isWindow_molCut`) with `W(e_X) = B_∞(e_X, e_X) → 0`
(`RH.Door1.weilBInf_molCut_self_tendsto_zero`; `Φ` is a null vector of the whole-line form, `kernelNull`). Their mass
stays bounded below: `Φ > 0` (`xiKernel_pos`), the cut is `≥ 0` and for `X ≥ 2` dominates the cut at `X = 1`, so
`e_X ≥ e_1 ≥ 0` and `∫ e_X² ≥ ∫ e_1² > 0`. Hence `bottom y_X ≤ W(e_X)/∫ e_X² → 0`; with 1 and monotonicity,
`bottom x → 0`.

**3.** Suppose `bottom x = 0`. A minimizing sequence of unit windows `g_j` (`exists_minimizing`) has a subsequence
converging in `L¹` to an even `θ ∈ L²` with support in `[−L, L]` and `∫ θ² = 1` (`minimizingCompact`). For every
ordinate `γ`, `ĝ_j(γ)² ≤ W_x(g_j) → 0` (by 1) and `ĝ_j(γ) → θ̂(γ)` (`abs_cosTransform_sub_le`), so `θ̂(γ) = 0`.

`F(z) = ∫ θ(w) cos(zw) dw` is entire with `|F(z)| ≤ ‖θ‖₁ e^{L|z|}`. If `F(τ₀) ≠ 0` at a real `τ₀`, Jensen's inequality
(`AnalyticOnNhd.sum_divisor_le`, radius `r` inside `2r`) bounds the zeros of `F` in the disc of radius `r` about `τ₀` by
`(2Lr + C)/log 2`, a linear bound. The ordinates in `(0, r − |τ₀|]` are zeros of `F` in that disc. If they are more than
linear in number, `F` vanishes on the reals, and an even `L²` function on `[−L, L]` whose cosine transform vanishes is
`0`, against `∫ θ² = 1`.

**The count for 3.** The count of *distinct* ordinates up to `T` is more than linear: `OrdinatesSuperlinear`. The
form `W_x` sees only the values `ĝ(γ)`, never the multiplicities, so the count with multiplicity is not enough by itself.
The tree has the distinct count: Zeta23's Theorem A (`Zeta23.thmA0`, Vendor/P2M) puts at least `(2/3 − ε) N(T, 2T)`
distinct zeros on the line, and with Riemann–von Mangoldt (`riemannVonMangoldt_zeta`, `Zeta23.Assembly.eventually_N_ge`)
that is `≥ T log(T/2π)/(12π)` (`Distinct.ordinatesSuperlinear`). In print: Selberg (1942), Levinson (1974), Conrey (1989).

Status: all three proved, no hypothesis, standard axioms (`Axioms.lean`). RH enters through `RH.riemann_hypothesis`
in 1 and 3.

## 4. The size of the gap: it closes exponentially fast in the level

Tom, 2026-12-31: "Size of the gap".

**Statement** (`Rate.bottom_le_exp`): `bottom x ≤ C x² e^{−π x/(2e⁶)}` for every `x ≥ e¹²`.

**Proof.** The kernel decays double-exponentially, `|Φ(u)| ≤ C e^{9|u|/2 − π e^{2|u|}}` (`xiKernel_abs_le_dexp`).
Beyond the cut, `|u| > X`, split `π e^{2|u|} ≥ (π/2)e^{2X} + (π/2)e^{2|u|}`: every weighted `L¹` norm of the tail
`Φ − Φ_X` is `O(e^{−(π/2)e^{2X}})` (`TailRate.xiTail_weight_le_dexp`). The mollified cut `e_X = ρ ⋆ Φ_X` has
`B_∞(e_X, e_X) = B_∞(Φ_X, ρ ⋆ e_X)` (`weilBInf_mol`), and `abs_weilBInf_xiCut_le` bounds this by the tail norms times
quantities of `ρ ⋆ e_X` that are uniform in `X`, except `y^{3/2} = O(e^{3X})` from its level (`CutRate`). So
`|W(e_X)| ≤ C e^{4X} e^{−(π/2)e^{2X}}`. The level of `e_X` is `x = e^{2X+6}` and `∫ e_X² ≥ 2m²` (`Massless`), so
`bottom x ≤ |W(e_X)|/(2m²)`, and `e^{4X} = x²e^{−12}`, `e^{2X} = x e^{−6}`.

**What it says.** The gap closes exponentially in the level `x`, which is double-exponentially in the size `L` of the box,
because what the box cuts off is the tail of the kernel of `ξ`, and that tail is `e^{−π e^{2L}}`-small.

**Numbers, outside Lean** (`compute/receipts/2026-11-12_door_ground_states`, the bottom computed on a basis): `9.0·10⁻²`
at `x = 1.5`, `1.3·10⁻³` at `2`, `5.5·10⁻⁸` at `3`, `7.6·10⁻¹³` at `4`: `log` of the bottom falls by about `10` then `11` per
unit of `x`, consistent with exponential decay in `x` and much faster than the bound's `π/(2e⁶) ≈ 0.0039`. The shape is
proved; the constant is not sharp.

**Not proved: a lower bound.** `bottom_pos` is qualitative (compactness). A rate from below would need a quantitative
form of the uniqueness step: how small a packet of the box can be at every ordinate at once.

## What it teaches

The Weil form at level `x` is a quantum system in a box of size `L = log x / 2`, and its spectrum is read at the zeros.
In every finite box it is gapped: the ordinates are too dense for a wave packet in the box to vanish at all of them.
As the box grows the gap closes, carried to zero by the kernel of `ξ`, the state that is null on the whole line. It is
the pattern of light in the tree (`FreeString.light_on_tables`): gapped in a box, massless in infinite volume. What
gaps the box is the density of the zeros, the `T log T` of the zeros on the line.
