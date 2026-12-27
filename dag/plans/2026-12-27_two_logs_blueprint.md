# The two-log bound for 2 and 3 on clock determinants: blueprint, 2026-12-27

Tom: "build the two-log bound on the clock determinants". Target, in Lean under `Vendor/Whole/Dec27/TwoLogs/`, namespace
`RH.TwoLogs`:

  **for all `b₁, b₂ ≥ 1`: `|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`, `L = max(41, ⌈log B⌉)`, `B = max(b₁, b₂)`.**

Then on a Collatz cycle (`RH.Collatz.cycle_least_logForm`) the least element is at most `m · exp(3·10⁶ max(41, ⌈log K⌉)⁴)`.
The constants are not optimised; only explicit and provable.

## 0. What the tree has (searched 12-27, all of disk)

No zero estimate, interpolation determinant or linear form in logarithms anywhere (Lean, notes, ASTERISM). Used here:
`RH.Collatz.logForm` (`Vendor/Whole/Dec27/Collatz/CycleLog.lean`), `RH.Collatz.logForm_floor` (Liouville's floor,
`CycleFloor.lean`, for the small `B`), `RH.Collatz.two_pow_ne_three_pow`. Mathlib: `Polynomial.resultant`,
`resultant_ne_zero` (coprime ⇒ ≠ 0), `exists_mul_add_mul_eq_C_resultant`, `resultant_eq_zero_iff`
(`Mathlib/RingTheory/Polynomial/Resultant/Basic.lean`); `Complex.norm_le_of_forall_mem_frontier_norm_le` (maximum modulus),
`Mathlib/Analysis/Complex/Schwarz.lean`; `Matrix.det_le`; `Mathlib/LinearAlgebra/Vandermonde.lean`.

## 1. Setting

`b₁, b₂ ≥ 1` coprime (the general case divides by the gcd: `Λ = g Λ'`, `|Λ| ≥ |Λ'|`), `Λ = b₁ log 2 − b₂ log 3 ≠ 0`.
Rows `(k, l) ∈ [0, K) × [0, L)`, `N = KL`. Grid `Σ(R, S) = {(r, s) : r < R, s < S}`. The clock matrix
`M_{(k,l),(r,s)} = (r b₂ + s b₁)^k · 2^{lr} 3^{ls}` has integer entries.

## 2. Zero lemma (algebraic)

**Statement.** Let `K, L, R, S, R', S' ≥ 1`, `R' ≤ R`, `S' ≤ S`, `R ≤ b₁`, `gcd(b₁, b₂) = 1`,
(Z1) `K + L − 1 ≤ R'S'`, (Z2) `2(K − 1)(L − 1) < (R − R' + 1)(S − S' + 1)`. If `c : [0,K) × [0,L) → ℂ` and
`Σ_{k,l} c_{kl} (r b₂ + s b₁)^k (2^r 3^s)^l = 0` for all `(r, s) ∈ Σ(R, S)`, then `c = 0`.

**Proof.** `P(X, Y) = Σ c_{kl} X^k Y^l ∈ ℂ[X, Y]`, `deg_X P ≤ K − 1`, `deg_Y P ≤ L − 1`, vanishing at
`γ_{rs} = (r b₂ + s b₁, 2^r 3^s)`. Suppose `P ≠ 0`; dividing by a power of `Y` (the points have `y ≠ 0`) assume `Y ∤ P`.
For `g = (i, j)` let `T_g P (X, Y) = P(X + i b₂ + j b₁, 2^i 3^j Y)`, a ring automorphism of `ℂ[X, Y]` keeping both degrees.
`T_g P` vanishes on `Σ(R − i, S − j)`. The x-values `r b₂ + s b₁` on `Σ(R, S)` are distinct, and every
`Δx = Δr b₂ + Δs b₁` with `(Δr, Δs) ≠ 0`, `|Δr| < R`, is nonzero (coprimality, `R ≤ b₁`).

*Invariance lemma.* If `F` is irreducible, `F ≠ c·Y`, and `F(X + Δx, uY) = λ F(X, Y)` with `Δx ≠ 0`, `u > 0`, `u ≠ 1`
or (`u = 1`, any), then contradiction. Proof: top `X`-degree `d` part: `f_{dj} u^j = λ f_{dj}`, so if `u ≠ 1` only one
`j₀`; coefficient of `X^{d−1} Y^{j₀}`: `u^{j₀} (f_{d−1,j₀} + d Δx f_{d j₀}) = λ f_{d−1,j₀}` gives `d Δx f_{dj₀} = 0`, so
`d = 0`; then `F ∈ ℂ[Y]` with `F(uY) = λF(Y)`, so `F` is a monomial, `F = c Y`. If `u = 1` (only for `g = 0`, excluded) —
not needed. [For `u ≠ 1` generally; here `u = 2^{Δr} 3^{Δs}`, `u = 1` iff `Δr = Δs = 0`.]

*Case 2: the translates `T_g P`, `g ∈ Σ(R', S')`, have a common irreducible factor `F`.* Then `T_g⁻¹ F | P` for all
`R'S'` boxes `g`; they are pairwise non-associate (else `F` is invariant under `T_{g − g'}`, contradiction), so their product
divides `P`, and `R'S' ≤ deg_X P + deg_Y P ≤ K + L − 2`, against (Z1).

*Case 1: no common factor.* Write `P = c Π Fᵢ^{eᵢ}`; for each `i` pick `gᵢ` in the box with `Fᵢ ∤ T_{gᵢ} P`. Every point of
`Σ' = Σ(R − R' + 1, S − S' + 1)` is a zero of every `T_g P`, so of some `Fᵢ` and of `T_{gᵢ}P`. For coprime `A, B` in
`ℂ[X][Y]`, the common zeros with distinct x-coordinates number at most `deg_X A · deg_Y B + deg_Y A · deg_X B`: the
resultant `Res_Y(A, B) ∈ ℂ[X]` is nonzero (`resultant_ne_zero`), equals `uA + vB` (`exists_mul_add_mul_eq_C_resultant`), so
vanishes at every such x, and has degree at most that (Sylvester determinant; rows of `A`: `deg_Y B` of them, entries of
x-degree `≤ deg_X A`; rows of `B` likewise). [If `deg_Y A = 0` the zeros' x are roots of `A`: at most `deg_X A`.] Summing over
`i`: `|Σ'| ≤ Σᵢ (deg_X Fᵢ (L − 1) + deg_Y Fᵢ (K − 1)) ≤ 2(K − 1)(L − 1)`, against (Z2).

So `P = 0`. Consequence: the `N × RS` matrix `M` has rank `N`, so some `N` columns give `det ≠ 0`.

## 3. Interpolation lemma (analytic; Laurent 1994)

**Statement.** `φ_1, …, φ_N : ℂ → ℂ` entire, `ζ_1, …, ζ_N ∈ ℂ` with `|ζ_j| ≤ r`, `0 < r ≤ ρ`, `|φ_i(z)| ≤ M_i` on
`|z| ≤ ρ`. Then `|det(φ_i(ζ_j))| ≤ (r/ρ)^{N(N−1)/2} · N! · Π M_i`.

**Proof.** `F(z) = det(φ_i(ζ_j z))` is entire. Its order at 0 is at least `N(N−1)/2`: by the Leibniz rule
`F^{(m)}(0) = Σ_{m_1+⋯+m_N = m} (m!/Π m_j!) det(φ_i^{(m_j)}(0) ζ_j^{m_j})`, and a term with `m_j = m_{j'}` (`j ≠ j'`) has two
proportional columns; `N` distinct nonnegative integers sum to at least `N(N−1)/2`. So `F = z^T G`, `T = N(N−1)/2`, `G` entire;
maximum modulus on `|z| ≤ ρ/r`: `|F(1)| = |G(1)| ≤ (r/ρ)^T max_{|z| = ρ/r} |F(z)| ≤ (r/ρ)^T N! Π M_i`. (Any equivalent route
is fine: power-series coefficients, or truncating to Taylor polynomials.)

**Use.** `φ_{kl}(z) = z^k e^{l log 2 · z}`, `M_{kl} = ρ^k 2^{lρ}`; `ζ_{(r,s)} = w_{rs} = r + s b₁/b₂ ∈ [0, W]`,
`W = R + 2S` (when `b₁ ≤ 2 b₂`).

## 4. Perturbation and arithmetic

`3^{ls} = 2^{l s b₁/b₂} e^{−lsΛ/b₂}`, so `M = diag(b₂^k) · (A ∘ E)`, `A = (w_j^k 2^{l w_j})`, `E = (e^{−l s_j Λ/b₂})`,
`|E − 1| ≤ δ := e^{LS|Λ|/b₂} − 1`.

* *Perturbation:* `|det(A ∘ E) − det A| ≤ N! Π_i max_j |A_{ij}| ((1 + δ)^N − 1)`, from the permutation expansion and
  `|Π aᵢeᵢ − Π aᵢ| ≤ Π |aᵢ| ((1 + δ)^N − 1)`.
* *Arithmetic:* a nonzero integer determinant is at least 1.

So `1 ≤ b₂^{LK(K−1)/2} (T₁ + T₂)`, `T₁ = (W/ρ)^{N(N−1)/2} N! ρ^{LK(K−1)/2} 2^{ρKL(L−1)/2}`,
`T₂ = N! W^{LK(K−1)/2} 2^{WKL(L−1)/2} ((1 + δ)^N − 1)`.

## 5. Parameters (checked numerically 12-27; the Lean proof does the inequalities)

`L ≥ max(41, log b₂)`, `K = 2000 L`, `N = KL`, `R' = S' = ⌊√(K + L)⌋ + 1`, `R = S = ⌊√(2KL)⌋ + 1 + R'`, `W = R + 2S`,
`ρ = e² W`. (An earlier draft had `K = 1000 L`; with `log b₂ = L` it fails at `L = 41`, holding only from `L ≈ 60`.)
Then (Z1), (Z2) hold; `R ≤ 71 L`, `W ≤ 213 L`, `ρ ≤ 1600 L`, `log ρ ≤ 0.35 L` for `L ≥ 41`; `R ≤ b₁` once `b₁ ≥ 71 L`.
The analytic term, per `N(N−1)/2`: `(log b₂ + log ρ)/L ≤ 1.35`, `0.693 ρ/K ≤ 0.554`, `2 log N!/(N(N−1)) ≤ 0.01`, against
`log(ρ/W) = 2`: so `b₂^{LK(K−1)/2} T₁ ≤ 1/2`. Numerically (exact parameters, `log b₂ = L`): `log T₁ / L⁴ ≤ −4·10⁵` for all
`L ≥ 41`, and `log |Λ| / L⁴ ≥ −2.6·10⁶`; so `|Λ| ≥ exp(−3·10⁶ L⁴)`.

*Small `B`* (where `R ≤ b₁` fails, `b₁ < 71 L`): `RH.Collatz.logForm_floor`, `|Λ| ≥ 1/max(2^{b₁}, 3^{b₂}) ≥ e^{−1.1 B}`, far
above the target there.

*Not small `Λ`:* if `LS|Λ|/b₂ > 1/(4N)` or `b₁ > 2 b₂` or `b₂ > b₁` the target holds directly.

## 6. Pieces in Lean (all built 12-27, standard axioms, no `sorry`)

| piece | file | theorem |
|---|---|---|
| zero lemma (§2) | `TwoLogs/ZeroLemma.lean` (agent) | `zero_lemma` |
| interpolation lemma (§3) | `TwoLogs/Interpolation.lean` (agent) | `interpolation_det_le`, `interpolation_det_le_clock` |
| perturbation, integer floor, square minor (§4) | `TwoLogs/Perturb.lean` | `det_hadamard_sub_le`, `one_le_norm_det_int`, `exists_cols_det_ne_zero` |
| clock entries | `TwoLogs/Clock.lean` | `clock_entry_eq`, `clock_factor_sub_one_le` |
| core inequality | `TwoLogs/Core.lean` | `clock_core` |
| parameters (§5) | `TwoLogs/Numbers.lean` | `box_cond`, `count_cond`, `gridR_le`, `analytic_exponent_le`, `perturb_exponent_le` |
| numbers to the bound | `TwoLogs/Assemble.lean` | `twoLog_lower_of_core` |
| elementary cases | `TwoLogs/Easy.lean` | `twoLog_liouville`, `twoLog_abs_of_le`, `twoLog_abs_of_gt`, `twoLog_abs_of_small` |
| the theorem | `TwoLogs/Bound.lean` | `twoLog_lower_main`, `twoLog_lower_coprime`, **`twoLog_lower`** |
| Collatz join | `Collatz/CycleTwoLogs.lean` | `cycle_least_twoLogs` |
