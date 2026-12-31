import Vendor.Whole.Dec24.GravityLaw.WeylLaw.Count

/-!
# Wave system, track L1 (L6a): a test space for the even sector from the walled modes

Plan: `dag/plans/2026-12-30_wave_system.md`, section "L6: Selberg's even count", step L6a. Tom: "Build it: Truncated Laplacian
on the even sector, box bracketing, minus φ's winding: infinitely many even cusp forms".

The even sector lives on the same space as the odd one, `H = L²(tile)` (`RH.BilliardBound.H`; the even cusp space
`RH.WaveSystem.cusp` and `RH.WaveSystem.EvenSector.SelbergEven` are subspaces and statements of `H`). The odd sector is the
Dirichlet billiard, the even one the Neumann billiard with the cusp open. The walled modes `sin · sin` of a square vanish on the
four sides of the square, so they are admissible test functions for either boundary condition: their Dirichlet energy is
`∫ (|f_x|² + |f_y|²) dx dy`, which is the hyperbolic energy `∫ |∇_hyp f|² dμ` (conformal invariance in two dimensions), and
Green's identity against any `C²` function holds square by square with no boundary term (`walled_parts`, `cut_parts`).

## Found table (tree hits, used by name; nothing below is proved again)

| file | name | statement | how used |
|---|---|---|---|
| `Vendor/Whole/Dec24/GravityLaw/WeylLaw/Lower.lean` | `loBoxes`, `loBoxes_pos`, `cell_sub_table` | squares of side `1/(2M)` below height `J/(2M)` with lower left corner on or outside the unit circle; their open squares lie in the table | the squares of the test space are a subfamily `inBoxes ⊆ loBoxes` |
| same | `Ix`, `md`, `mx`, `my`, `continuous_md`, `continuous_mx`, `continuous_my` | the walled mode `sin((m+1)π(x−a)/h) sin((n+1)π(y−c)/h)` of a square and its two partial derivatives | the modes |
| same | `orth_md`, `orth_mx`, `orth_my` | the modes, and their `x` and `y` derivatives, are orthogonal on their square for `dx dy`, norms `h²/4`, `((m+1)π/h)² h²/4`, `((n+1)π/h)² h²/4` | the mass and energy of a combination |
| same | `cut`, `cut_memLp`, `cut_norm` | a finite combination of modes each cut to its square; it is in `L²`; `∫_table |∑ vₐ Pₐ|² = ∑ |vₐ|² Nₐ` | the test functions, their energy (`tenergy_eq`) and the mass bound (`mass_ge`) |
| same | `cut_parts` | `∫_table (f_x Ḡ_x + f_y Ḡ_y) = −∫_table f (Ḡ_xx + Ḡ_yy)` for `f` a combination of walled modes, `G` of class `C²` | Green's identity (4), `green_test` |
| same | `quad1`, `mem_quad1`, `loCount` | the frequencies `(m+1)² + (n+1)² < ρ` | the frequencies of the test space |
| same | `lower_le_card` (its steps `hnV`, `hmass`, `hEv`, `hkey`, which are `have`s there) | the lower half of Weyl's law: walled modes with Rayleigh quotient below `Λ` against the waves | its four steps are lifted here to the named lemmas `norm_tvec_sq`, `mass_ge`, `tenergy_eq`, `tenergy_le` |
| `.../WeylLaw/Modes.lean` | `walled_parts`, `sum_orth`, `orth_two` | Green on one square; the norm of an orthogonal combination | through `cut_parts`, `cut_norm` |
| `.../WeylLaw/Upper.lean` | `side`, `side_pos`, `M_side`, `cell`, `measurableSet_cell`, `rho`, `quad0` | the grid | the grid |
| `.../WeylLaw/Parseval.lean` | `sn`, `cs`, `continuous_sn`, `abs_sn_le` | `sin(mπ(x−a)/h)`, `cos(mπ(x−a)/h)` | the modes vanish on the sides (`sn_left`, `sn_right`) |
| `.../WeylLaw/Count.lean` | `le_quad0`, `quad0_le`, `sqrt_rho`, `quarter_rho`, `le_loCount` | the lattice points of a quarter disc: at least `πρ/4 − 2(√ρ + 1)` pairs of positive integers | the count `N ≥ c T²` (`quad1_card_ge`, the per-square step of `le_loCount`) |
| `.../WeylLaw/Waves.lean` | `xy`, `continuous_xy`, `integral_tile` | `∫_tile G(x, y) dμ = ∫_table G y⁻² dx dy` | the norm in `H` |
| `.../WeylLaw/Area.lean` | the instance `IsFiniteMeasure (volume.restrict tile)` (from `area_tile`) | the tile has area `π/6` | bounded functions are in `H` |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `inner_eq` | `H = L²(tile)`; the inner product through representatives | the space and its inner product |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean` | `table`, `table_subset_upper`, `table_height`, `measurableSet_table`, `upper` | the table `0 < x < ½`, `x² + y² > 1` | the domain |
| `Vendor/Whole/Dec30/WaveSystem/EvenSector.lean` | `SelbergEven`, `even_sector` | the even sector on `H`; Selberg's existence as a named statement | the consumer: L6 replaces `SelbergEven` by a proof |
| Mathlib | `stdOrthonormalBasis`, `LinearMap.finrank_range_of_inj`, `continuous_indicator` | Gram–Schmidt in a finite-dimensional subspace; rank of an injective map; a function vanishing on the frontier, cut to the set, is continuous | orthonormalisation, the dimension, continuity |

## Why the family is orthonormalised

Modes on different squares are orthogonal in `H` (disjoint supports), and on one square modes with different `x` frequency are
orthogonal (the weight `y⁻²` depends on `y` only). Two modes on one square with the same `x` frequency and different `y`
frequencies are orthogonal for `dx dy` but **not** for `dx dy / y²`. So the walled modes are not orthogonal in `H`; they are
linearly independent there (`tvec_eq_zero`), and their span `testSpace` has an orthonormal basis (`exists_orthonormal`).
The energy bound (3) holds on the whole span, so it holds for every vector of that basis and every combination of them.

## Here

* `inBoxes M J ⊆ loBoxes M J`: the squares whose **closed** square lies in the open table (off `x = 0`, off `x = ½`, strictly
  above the circle; `cellcl_sub_table`), below height `J/(2M)` (`cellcl_height`).
* `modeSet M J Λ`: the walled modes of these squares with `(m+1)² + (n+1)² < Λ/(π²(j+1)²)`; `card_modeSet_ge`, `count_ge`:
  at least `cT M J · T²` of them at `Λ = T²` once `T ≥ T0 M J`.
* `tvec M A v ∈ H`: the class of `f = cut M (md M) A v = ∑ vₐ modeₐ`; `norm_tvec_sq`: `‖f‖² = ∫_table |f|² y⁻²`.
* (1) `continuous_cut_md`, `hasCompactSupport_cut`, `tsupport_cut_table`, `tsupport_cut_height`; `hasDerivAt_md_x`,
  `hasDerivAt_md_y`: `mx`, `my` are the partial derivatives of `md`.
* (2) `testSpace M J Λ = range tvec`, `finrank_testSpace` (its dimension is the number of modes), `exists_orthonormal`.
* (3) `tenergy_le`: `∫ (|f_x|² + |f_y|²) ≤ Λ ‖f‖²_H` for every coefficient vector.
* (4) `green_test`: `∫ (f_x Ḡ_x + f_y Ḡ_y) = −∫ f (Ḡ_xx + Ḡ_yy)` for every `C²` function `G` (from `cut_parts`).
* **`even_test_space`**: all of it at `Λ = T²`, for every grid with a square in `inBoxes`.
* **`even_test_space_below_one`**: the grid `M = 10`, `J = 20` (square `(7, 19)`, the closed square
  `[0.35, 0.4] × [0.95, 1]`): the squares lie below height `1`, so below every `a ≥ 1`.

## What it teaches

The count of test functions is the volume count of a box, `T²/(4π) · ∑ 1/(j+1)²`, and it costs nothing at the walls: the even
and the odd sector see the same walled modes. What separates them is not the test space but the continuous spectrum: in the even
sector some of the `≍ T²` test dimensions could be carried by the Eisenstein series. Track L3 bounds that share by
`∫_{−T}^{T} ‖Λ^a E(½ + it)‖² dt = O(T log T)` (φ's winding), and the difference `≍ T²` is the cusp part.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackL1

open MeasureTheory Set RH.BilliardBound RH.GravityLaw.WeylLaw

open scoped ENNReal Real ComplexConjugate

/-! ## 1. Squares whose closed square lies in the open table -/

/-- The squares of `loBoxes M J` whose closed square lies in the open table: column `1 ≤ i ≤ M − 2` (off the walls `x = 0`
and `x = ½`) and lower left corner strictly outside the unit circle. -/
def inBoxes (M J : ℕ) : Finset (ℕ × ℕ) :=
  (loBoxes M J).filter fun b => 1 ≤ b.1 ∧ b.1 + 2 ≤ M ∧ 4 * M ^ 2 < b.1 ^ 2 + b.2 ^ 2

theorem mem_inBoxes {M J : ℕ} {b : ℕ × ℕ} :
    b ∈ inBoxes M J ↔ b ∈ loBoxes M J ∧ 1 ≤ b.1 ∧ b.1 + 2 ≤ M ∧ 4 * M ^ 2 < b.1 ^ 2 + b.2 ^ 2 :=
  Finset.mem_filter

theorem inBoxes_lo {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ inBoxes M J) : b ∈ loBoxes M J := (mem_inBoxes.1 hb).1

/-- The closed square with lower left corner `(i, j)/(2M)`. -/
def cellcl (M : ℕ) (b : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Icc (b.1 * side M) (b.1 * side M + side M) ×ˢ Icc (b.2 * side M) (b.2 * side M + side M)

theorem cell_sub_cellcl (M : ℕ) (b : ℕ × ℕ) : cell M b ⊆ cellcl M b :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem isCompact_cellcl (M : ℕ) (b : ℕ × ℕ) : IsCompact (cellcl M b) := isCompact_Icc.prod isCompact_Icc

theorem isClosed_cellcl (M : ℕ) (b : ℕ × ℕ) : IsClosed (cellcl M b) := (isCompact_cellcl M b).isClosed

/-- **The closed squares of `inBoxes` lie in the open table.** -/
theorem cellcl_sub_table {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ inBoxes M J) : cellcl M b ⊆ table := by
  obtain ⟨hlo, h1, h2, h3⟩ := mem_inBoxes.1 hb
  obtain ⟨-, hb2, -⟩ := loBoxes_pos hlo
  have hM : 0 < M := by omega
  have hs := side_pos hM
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩
  simp only at hx1 hx2 hy1 hy2
  have e4 : (4 * (M : ℝ) ^ 2) * side M ^ 2 = 1 := by unfold side; field_simp; ring
  have h5 : (4 * (M : ℝ) ^ 2) < (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 := by exact_mod_cast h3
  have h6 : ((b.1 + 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast h2
  have h7 : (1 : ℝ) ≤ b.1 := by exact_mod_cast h1
  have hb2' : (0 : ℝ) < b.2 := by exact_mod_cast hb2
  push_cast at h6
  have hMs := M_side hM
  have hx0 : 0 ≤ (b.1 : ℝ) * side M := by positivity
  have hy0 : 0 < (b.2 : ℝ) * side M := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < x; nlinarith
  · show x < 1 / 2; nlinarith
  · show 0 < y; linarith
  · show 1 < x ^ 2 + y ^ 2
    have h8 : ((b.1 : ℝ) * side M) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have h9 : ((b.2 : ℝ) * side M) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy0.le hy1 2
    have h10 := mul_lt_mul_of_pos_right h5 (pow_pos hs 2)
    rw [e4] at h10
    nlinarith

/-- The closed squares of `loBoxes M J` lie below height `J/(2M)`. -/
theorem cellcl_height {M J : ℕ} {b : ℕ × ℕ} (hb : b ∈ loBoxes M J) {p : ℝ × ℝ} (hp : p ∈ cellcl M b) :
    p.2 ≤ J * side M := by
  have hJ : b.2 + 1 ≤ J := by
    simp only [loBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
    omega
  have hJ' : ((b.2 + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hJ
  push_cast at hJ'
  have hs : 0 ≤ side M := by unfold side; positivity
  have := hp.2.2
  nlinarith

/-! ## 2. The modes and their number -/

/-- **The walled modes of the test space**: the squares of `inBoxes M J` and the frequencies `(m + 1, n + 1)` with
`(m + 1)² + (n + 1)² < Λ/(π²(j + 1)²)`, the index set of `lower_le_card` on the squares of `inBoxes`. -/
def modeSet (M J : ℕ) (Λ : ℝ) : Finset Ix :=
  (inBoxes M J).biUnion fun q => (quad1 (rho Λ (q.2 + 1))).image fun r => (q, r)

theorem mem_modeSet {M J : ℕ} {Λ : ℝ} {α : Ix} :
    α ∈ modeSet M J Λ ↔ α.1 ∈ inBoxes M J ∧ α.2 ∈ quad1 (rho Λ (α.1.2 + 1)) := by
  obtain ⟨q, r⟩ := α
  simp only [modeSet, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨q', h1, r', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨q, h1, r, h2, rfl, rfl⟩

theorem modeSet_lo {M J : ℕ} {Λ : ℝ} {α : Ix} (hα : α ∈ modeSet M J Λ) : α.1 ∈ loBoxes M J :=
  inBoxes_lo (mem_modeSet.1 hα).1

theorem modeSet_spec {M J : ℕ} {Λ : ℝ} {α : Ix} (hα : α ∈ modeSet M J Λ) :
    α.1 ∈ loBoxes M J ∧ α.2 ∈ quad1 (rho Λ (α.1.2 + 1)) :=
  ⟨modeSet_lo hα, (mem_modeSet.1 hα).2⟩

theorem card_modeSet (M J : ℕ) (Λ : ℝ) :
    (modeSet M J Λ).card = ∑ b ∈ inBoxes M J, (quad1 (rho Λ (b.2 + 1))).card := by
  rw [modeSet, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).2
  · intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    exact hne (congrArg Prod.fst h).symm

/-- One square: at least `Λ/(4π(j + 1)²) − √Λ − 2` frequencies (the per-square step of `le_loCount`). -/
theorem quad1_card_ge {Λ : ℝ} (hΛ : 0 < Λ) (j : ℕ) :
    Λ / (4 * π) * (1 / ((j : ℝ) + 1) ^ 2) - (√Λ + 2) ≤ ((quad1 (rho Λ (j + 1))).card : ℝ) := by
  have hπ := Real.pi_pos
  have hρ : 0 < rho Λ (j + 1) := by unfold RH.GravityLaw.WeylLaw.rho; positivity
  have h2 := quad0_le (rho Λ (j + 1))
  have h3 := le_quad0 hρ
  rw [sqrt_rho hΛ.le] at h2
  rw [quarter_rho] at h3
  push_cast at h2 h3
  have h5 : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have h6 : 0 ≤ √Λ := Real.sqrt_nonneg _
  have h7 : 2 / π ≤ 1 := by rw [div_le_one hπ]; linarith [Real.pi_gt_three]
  have h4 : 2 * (√Λ / π * (1 / ((j : ℝ) + 1))) ≤ √Λ := by
    calc 2 * (√Λ / π * (1 / ((j : ℝ) + 1))) = √Λ * (2 / π) * (1 / ((j : ℝ) + 1)) := by ring
      _ ≤ √Λ * 1 * 1 := by gcongr
      _ = √Λ := by ring
  linarith

/-- `∑ 1/(j + 1)²` over the squares of `inBoxes`. -/
def boxSum (M J : ℕ) : ℝ := ∑ b ∈ inBoxes M J, 1 / ((b.2 : ℝ) + 1) ^ 2

theorem boxSum_pos {M J : ℕ} (hB : (inBoxes M J).Nonempty) : 0 < boxSum M J :=
  Finset.sum_pos (fun b _ => by positivity) hB

/-- **The number of modes**: at least `Λ/(4π) · ∑ 1/(j + 1)² − #squares · (√Λ + 2)`. -/
theorem card_modeSet_ge (M J : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Λ / (4 * π) * boxSum M J - (inBoxes M J).card * (√Λ + 2) ≤ (modeSet M J Λ).card := by
  rw [card_modeSet]
  push_cast
  refine le_trans ?_ (Finset.sum_le_sum fun b _ => quad1_card_ge hΛ b.2)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, boxSum]

/-- The constant `c = ∑ 1/(j + 1)² / (8π)`. -/
def cT (M J : ℕ) : ℝ := boxSum M J / (8 * π)

/-- The threshold `T₀ = 1 + 24π · #squares / ∑ 1/(j + 1)²`. -/
def T0 (M J : ℕ) : ℝ := 1 + 24 * π * (inBoxes M J).card / boxSum M J

theorem cT_pos {M J : ℕ} (hB : (inBoxes M J).Nonempty) : 0 < cT M J := by
  unfold cT; have := boxSum_pos hB; positivity

theorem one_le_T0 {M J : ℕ} (hB : (inBoxes M J).Nonempty) : 1 ≤ T0 M J := by
  unfold T0; have := boxSum_pos hB; have := Real.pi_pos; linarith [show 0 ≤ 24 * π * (inBoxes M J).card / boxSum M J by
    positivity]

/-- **At least `c T²` modes with Rayleigh quotient below `T²`**, for `T ≥ T₀`. -/
theorem count_ge {M J : ℕ} (hB : (inBoxes M J).Nonempty) {T : ℝ} (hT : T0 M J ≤ T) :
    cT M J * T ^ 2 ≤ (modeSet M J (T ^ 2)).card := by
  have hS := boxSum_pos hB
  have hπ := Real.pi_pos
  have hT1 : 1 ≤ T := (one_le_T0 hB).trans hT
  have hT0 : 0 < T := by linarith
  have h1 := card_modeSet_ge M J (Λ := T ^ 2) (by positivity)
  rw [Real.sqrt_sq hT0.le] at h1
  set S := boxSum M J with hSdef
  set n : ℝ := ((inBoxes M J).card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have h2 : 24 * π * n ≤ T * S := by
    have h3 : 24 * π * n / S ≤ T := by unfold T0 at hT; rw [← hn, ← hSdef] at hT; linarith
    rwa [div_le_iff₀ hS] at h3
  refine le_trans ?_ h1
  unfold cT
  rw [← hSdef]
  have h4 : n * (T + 2) ≤ 3 * n * T := by nlinarith
  have h5 : 3 * n * T * (8 * π) ≤ T * (T * S) := by nlinarith
  have h6 : n * (T + 2) ≤ T ^ 2 * S / (8 * π) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : T ^ 2 / (4 * π) * S = 2 * (T ^ 2 * S / (8 * π)) := by field_simp; ring
  rw [e]
  have e2 : S / (8 * π) * T ^ 2 = T ^ 2 * S / (8 * π) := by ring
  rw [e2]
  linarith

/-! ## 3. The test functions: continuity, support, derivatives -/

theorem sn_left (a h : ℝ) (m : ℕ) : sn a h m a = 0 := by simp [sn]

theorem sn_right {a h : ℝ} (hh : h ≠ 0) (m : ℕ) : sn a h m (a + h) = 0 := by
  unfold sn
  rw [show (m : ℝ) * π / h * (a + h - a) = m * π by field_simp; ring]
  exact Real.sin_nat_mul_pi m

/-- A walled mode vanishes on the sides of its square. -/
theorem md_frontier {M : ℕ} (hM : 0 < M) (α : Ix) {p : ℝ × ℝ} (hp : p ∈ frontier (cell M α.1)) : md M α p = 0 := by
  have hs := side_pos hM
  have hlt : ∀ a : ℝ, a < a + side M := fun a => by linarith
  rw [cell, frontier_prod_eq, frontier_Ioo (hlt _), frontier_Ioo (hlt _)] at hp
  unfold md
  rcases hp with ⟨-, hy⟩ | ⟨hx, -⟩
  · rcases hy with hy | hy
    · rw [show p.2 = _ from hy, sn_left, mul_zero]
    · rw [show p.2 = _ from hy, sn_right hs.ne', mul_zero]
  · rcases hx with hx | hx
    · rw [show p.1 = _ from hx, sn_left, zero_mul]
    · rw [show p.1 = _ from hx, sn_right hs.ne', zero_mul]

/-- A walled mode cut to its square is continuous on `ℝ²`. -/
theorem continuous_ind_md {M : ℕ} (hM : 0 < M) (α : Ix) : Continuous ((cell M α.1).indicator (md M α)) :=
  continuous_indicator (fun _ hp => md_frontier hM α hp) (continuous_md M α).continuousOn

/-- **(1) The test functions are continuous on `ℝ²`.** -/
theorem continuous_cut_md {M : ℕ} (hM : 0 < M) (A : Finset Ix) (v : Ix → ℂ) : Continuous (cut M (md M) A v) :=
  continuous_finsetSum _ fun α _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_ind_md hM α))

theorem cut_eq_zero {M : ℕ} {r : Ix → ℝ × ℝ → ℝ} {A : Finset Ix} (v : Ix → ℂ) {z : ℝ × ℝ}
    (hz : ∀ α ∈ A, z ∉ cell M α.1) : cut M r A v z = 0 :=
  Finset.sum_eq_zero fun α hα => by rw [indicator_of_notMem (hz α hα)]; simp

theorem support_cut (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (A : Finset Ix) (v : Ix → ℂ) :
    Function.support (cut M r A v) ⊆ ⋃ α ∈ A, cellcl M α.1 := by
  intro z hz
  by_contra h
  simp only [mem_iUnion, not_exists] at h
  exact hz (cut_eq_zero v fun α hα hz' => h α hα (cell_sub_cellcl M α.1 hz'))

/-- The test function, and its two derivatives, vanish off the closed squares. -/
theorem tsupport_cut (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (A : Finset Ix) (v : Ix → ℂ) :
    tsupport (cut M r A v) ⊆ ⋃ α ∈ A, cellcl M α.1 :=
  closure_minimal (support_cut M r A v) (isClosed_biUnion_finset fun α _ => isClosed_cellcl M α.1)

/-- **(1) Compact support.** -/
theorem hasCompactSupport_cut (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (A : Finset Ix) (v : Ix → ℂ) :
    HasCompactSupport (cut M r A v) :=
  (A.isCompact_biUnion fun α _ => isCompact_cellcl M α.1).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cut M r A v)

/-- **(1) The support lies in the open table.** -/
theorem tsupport_cut_table {M J : ℕ} (r : Ix → ℝ × ℝ → ℝ) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ inBoxes M J)
    (v : Ix → ℂ) : tsupport (cut M r A v) ⊆ table := by
  refine (tsupport_cut M r A v).trans ?_
  simp only [iUnion_subset_iff]
  exact fun α hα => cellcl_sub_table (hA α hα)

/-- **(1) The support lies below height `J/(2M)`.** -/
theorem tsupport_cut_height {M J : ℕ} (r : Ix → ℝ × ℝ → ℝ) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J)
    (v : Ix → ℂ) {p : ℝ × ℝ} (hp : p ∈ tsupport (cut M r A v)) : p.2 ≤ J * side M := by
  have h := tsupport_cut M r A v hp
  simp only [mem_iUnion] at h
  obtain ⟨α, hα, hpα⟩ := h
  exact cellcl_height (hA α hα) hpα

theorem hasDerivAt_sn (a h : ℝ) (m : ℕ) (x : ℝ) : HasDerivAt (sn a h m) (m * π / h * cs a h m x) x := by
  have h1 : HasDerivAt (fun x => (m : ℝ) * π / h * (x - a)) ((m : ℝ) * π / h * 1) x :=
    ((hasDerivAt_id x).sub_const a).const_mul _
  have h2 := h1.sin
  unfold sn cs
  convert h2 using 1
  ring

/-- `mx` is the `x` derivative of the walled mode. -/
theorem hasDerivAt_md_x (M : ℕ) (α : Ix) (x y : ℝ) : HasDerivAt (fun x => md M α (x, y)) (mx M α (x, y)) x := by
  have h := (hasDerivAt_sn (α.1.1 * side M) (side M) (α.2.1 + 1) x).mul_const
    (sn (α.1.2 * side M) (side M) (α.2.2 + 1) y)
  unfold md mx
  exact h

/-- `my` is the `y` derivative of the walled mode. -/
theorem hasDerivAt_md_y (M : ℕ) (α : Ix) (x y : ℝ) : HasDerivAt (fun y => md M α (x, y)) (my M α (x, y)) y := by
  have h := (hasDerivAt_sn (α.1.2 * side M) (side M) (α.2.2 + 1) y).const_mul
    (sn (α.1.1 * side M) (side M) (α.2.1 + 1) x)
  unfold md my
  exact h

/-! ## 4. The class in `H` -/

theorem stronglyMeasurable_cut (M : ℕ) {r : Ix → ℝ × ℝ → ℝ} (hr : ∀ α, Continuous (r α)) (A : Finset Ix)
    (v : Ix → ℂ) : StronglyMeasurable (cut M r A v) := by
  refine Finset.stronglyMeasurable_fun_sum _ fun α _ => (stronglyMeasurable_const.mul ?_)
  exact (Complex.continuous_ofReal.measurable.comp
    ((hr α).measurable.indicator (measurableSet_cell M α.1))).stronglyMeasurable

theorem norm_cut_md_le (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) (z : ℝ × ℝ) :
    ‖cut M (md M) A v z‖ ≤ ∑ α ∈ A, ‖v α‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  by_cases hz : z ∈ cell M α.1
  · rw [indicator_of_mem hz, md, abs_mul]
    exact mul_le_one₀ (abs_sn_le _ _ _ _) (abs_nonneg _) (abs_sn_le _ _ _ _)
  · rw [indicator_of_notMem hz]; simp

theorem memLp_cut_tile (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) :
    MemLp (fun z => cut M (md M) A v (xy z)) 2 ((volume : Measure UpperHalfPlane).restrict tile) :=
  MemLp.of_bound (((stronglyMeasurable_cut M (continuous_md M) A v).comp_measurable
    continuous_xy.measurable).aestronglyMeasurable) _ (ae_of_all _ fun _ => norm_cut_md_le M A v _)

/-- **The test vector**: the class in `H = L²(tile)` of `f = ∑_{α ∈ A} vₐ modeₐ`. -/
def tvec (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) : H := (memLp_cut_tile M A v).toLp _

theorem coeFn_tvec (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) :
    (tvec M A v : UpperHalfPlane → ℂ) =ᵐ[volume.restrict tile] fun z => cut M (md M) A v (xy z) :=
  (memLp_cut_tile M A v).coeFn_toLp

/-- **The norm in `H`**: `‖f‖² = ∫_table |f|² dx dy / y²` (the step `hnV` of `lower_le_card`). -/
theorem norm_tvec_sq (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) :
    ‖tvec M A v‖ ^ 2 = ∫ p in table, ‖cut M (md M) A v p‖ ^ 2 / p.2 ^ 2 := by
  set g := cut M (md M) A v with hg
  have hgm : StronglyMeasurable g := stronglyMeasurable_cut M (continuous_md M) A v
  have hV := coeFn_tvec M A v
  have h1 : inner ℂ (tvec M A v) (tvec M A v) = ((‖tvec M A v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [inner_eq _ _ hV hV, integral_tile (G := fun p => g p * conj (g p))
    ((hgm.mul (Complex.continuous_conj.comp_stronglyMeasurable hgm)).aestronglyMeasurable)] at h1
  have e : ∀ p : ℝ × ℝ, g p * conj (g p) * (((p.2 ^ 2)⁻¹ : ℝ) : ℂ) = ((‖g p‖ ^ 2 / p.2 ^ 2 : ℝ) : ℂ) := fun p => by
    rw [Complex.mul_conj']; push_cast; ring
  simp_rw [e] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1.symm

theorem tvec_add (M : ℕ) (A : Finset Ix) (v w : Ix → ℂ) : tvec M A (v + w) = tvec M A v + tvec M A w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tvec M A (v + w), coeFn_tvec M A v, coeFn_tvec M A w,
    Lp.coeFn_add (tvec M A v) (tvec M A w)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  simp only [cut, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem tvec_smul (M : ℕ) (A : Finset Ix) (c : ℂ) (v : Ix → ℂ) : tvec M A (c • v) = c • tvec M A v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tvec M A (c • v), coeFn_tvec M A v, Lp.coeFn_smul c (tvec M A v)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]
  simp only [cut, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `v ↦ tvec M A v` as a linear map. -/
def tmap (M : ℕ) (A : Finset Ix) : (Ix → ℂ) →ₗ[ℂ] H where
  toFun := tvec M A
  map_add' := tvec_add M A
  map_smul' c v := by rw [RingHom.id_apply]; exact tvec_smul M A c v

/-! ## 5. Mass and energy -/

/-- **The mass from below** (the step `hmass` of `lower_le_card`): `∑ |vₐ|² (h²/4)/((j + 1)h)² ≤ ‖f‖²_H`. -/
theorem mass_ge {M J : ℕ} (hM : 0 < M) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) :
    ∑ α ∈ A, ‖v α‖ ^ 2 * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4) ≤ ‖tvec M A v‖ ^ 2 := by
  have hs := side_pos hM
  set g := cut M (md M) A v with hg
  have hgm : StronglyMeasurable g := stronglyMeasurable_cut M (continuous_md M) A v
  let w : Ix → ℂ := fun α => v α * (((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹ : ℝ) : ℂ)
  have hw : ∑ α ∈ A, ‖v α‖ ^ 2 * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4) =
      ∑ α ∈ A, ‖w α‖ ^ 2 * (side M ^ 2 / 4) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [w]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hw, norm_tvec_sq, ← cut_norm hM (continuous_md M) (N := fun _ => side M ^ 2 / 4) (orth_md M hM) hA w]
  have hi1 : IntegrableOn (fun p => ‖cut M (md M) A w p‖ ^ 2) table := by
    have := (cut_memLp (M := M) (continuous_md M) A w).restrict table
    exact (memLp_two_iff_integrable_sq_norm this.1).1 this
  have hi2 : IntegrableOn (fun p => ‖g p‖ ^ 2) table := by
    have := (cut_memLp (M := M) (continuous_md M) A v).restrict table
    exact (memLp_two_iff_integrable_sq_norm this.1).1 this
  have hi3 : IntegrableOn (fun p : ℝ × ℝ => ‖g p‖ ^ 2 / p.2 ^ 2) table := by
    refine Integrable.mono' (hi2.const_mul (4 / 3)) ?_ ?_
    · exact ((hgm.measurable.norm.pow_const 2).div (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_table] with p hp
      have h34 := table_height hp
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg ‖g p‖]
  refine setIntegral_mono_on hi1 hi3 measurableSet_table fun p hp => ?_
  have hp2 : 0 < p.2 := table_subset_upper hp
  by_cases hex : ∃ α ∈ A, p ∈ cell M α.1
  · obtain ⟨β, hβ, hpβ⟩ := hex
    have e : cut M (md M) A w p = g p * (((((β.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹ : ℝ) : ℂ) := by
      simp only [hg, cut, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = β.1
      · simp only [w, h]; ring
      · rw [indicator_of_notMem (cell_disj hM (Ne.symm h) hpβ)]; simp
    have hY0 : 0 < ((β.1.2 + 1 : ℕ) : ℝ) * side M := by positivity
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv,
      inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hp2.le ?_ 2)
    have := hpβ.2.2
    push_cast; linarith
  · push Not at hex
    have e : cut M (md M) A w p = 0 := Finset.sum_eq_zero fun α hα => by
      rw [indicator_of_notMem (hex α hα)]; simp
    rw [e]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- The Dirichlet energy `∫_table (|f_x|² + |f_y|²) dx dy` of the test function, with `f_x = cut M (mx M) A v`,
`f_y = cut M (my M) A v`; it is the hyperbolic energy `∫ |∇_hyp f|² dμ`. -/
def tenergy (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) : ℝ :=
  (∫ z in table, ‖cut M (mx M) A v z‖ ^ 2) + ∫ z in table, ‖cut M (my M) A v z‖ ^ 2

/-- **The energy** (the step `hEv` of `lower_le_card`). -/
theorem tenergy_eq {M J : ℕ} (hM : 0 < M) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) (v : Ix → ℂ) :
    tenergy M A v = ∑ α ∈ A, ‖v α‖ ^ 2 * ((((α.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α.2.2 + 1 : ℕ) : ℝ) ^ 2) *
      (π / side M) ^ 2 * (side M ^ 2 / 4)) := by
  rw [tenergy, cut_norm hM (continuous_mx M) (N := fun α => (((α.2.1 + 1 : ℕ) : ℝ) * π / side M) ^ 2 * (side M ^ 2 / 4))
    (orth_mx M hM) hA v, cut_norm hM (continuous_my M) (N := fun α => (((α.2.2 + 1 : ℕ) : ℝ) * π / side M) ^ 2 *
      (side M ^ 2 / 4)) (orth_my M hM) hA v, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- **(3) The energy bound on the span** (the steps `hkey`, `hlt2` of `lower_le_card`, with `≤`): for modes with
`(m + 1)² + (n + 1)² < Λ/(π²(j + 1)²)`, `∫ (|f_x|² + |f_y|²) ≤ Λ ‖f‖²_H` for every coefficient vector. -/
theorem tenergy_le {M J : ℕ} (hM : 0 < M) {A : Finset Ix} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J ∧ α.2 ∈ quad1 (rho Λ (α.1.2 + 1))) (v : Ix → ℂ) :
    tenergy M A v ≤ Λ * ‖tvec M A v‖ ^ 2 := by
  have hs := side_pos hM
  have hA' : ∀ α ∈ A, α.1 ∈ loBoxes M J := fun α hα => (hA α hα).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_ge hM hA' v) hΛ)
  rw [tenergy_eq hM hA' v, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα => ?_
  have hkey : (((α.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α.2.2 + 1 : ℕ) : ℝ) ^ 2) * (π / side M) ^ 2 ≤
      Λ * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 := by
    have h1 := mem_quad1.1 (hA α hα).2
    have hπ := Real.pi_pos
    calc _ ≤ rho Λ (α.1.2 + 1) * (π / side M) ^ 2 := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = _ := by
        have : (0 : ℝ) < ((α.1.2 + 1 : ℕ) : ℝ) := by positivity
        unfold RH.GravityLaw.WeylLaw.rho; field_simp
  calc ‖v α‖ ^ 2 * ((((α.2.1 + 1 : ℕ) : ℝ) ^ 2 + ((α.2.2 + 1 : ℕ) : ℝ) ^ 2) * (π / side M) ^ 2 * (side M ^ 2 / 4))
      ≤ ‖v α‖ ^ 2 * (Λ * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4)) := by gcongr
    _ = Λ * (‖v α‖ ^ 2 * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4)) := by ring

/-- **The walled modes are linearly independent in `H`.** -/
theorem tvec_eq_zero {M J : ℕ} (hM : 0 < M) {A : Finset Ix} (hA : ∀ α ∈ A, α.1 ∈ loBoxes M J) {v : Ix → ℂ}
    (h : tvec M A v = 0) : ∀ α ∈ A, v α = 0 := by
  have hs := side_pos hM
  have h1 := mass_ge hM hA v
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  have hnn : ∀ α ∈ A, 0 ≤ ‖v α‖ ^ 2 * ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4) :=
    fun α _ => by positivity
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h1 (Finset.sum_nonneg hnn))
  intro α hα
  have h3 := h2 α hα
  have hpos : 0 < ((((α.1.2 + 1 : ℕ) : ℝ) * side M)⁻¹) ^ 2 * (side M ^ 2 / 4) := by positivity
  rw [mul_assoc] at h3
  have h4 : ‖v α‖ ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_right hpos.ne'
  simpa using h4

/-! ## 6. The test space and an orthonormal basis of it -/

/-- Extension by zero from the modes of `A` to all indices. -/
def extA (A : Finset Ix) : (A → ℂ) →ₗ[ℂ] (Ix → ℂ) where
  toFun u α := if h : α ∈ A then u ⟨α, h⟩ else 0
  map_add' u w := by funext α; by_cases h : α ∈ A <;> simp [h]
  map_smul' c u := by funext α; by_cases h : α ∈ A <;> simp [h]

theorem cut_extA (M : ℕ) (r : Ix → ℝ × ℝ → ℝ) (A : Finset Ix) (v : Ix → ℂ) :
    cut M r A (extA A fun α => v α) = cut M r A v := by
  funext z
  refine Finset.sum_congr rfl fun α hα => ?_
  simp [extA, hα]

theorem tvec_extA (M : ℕ) (A : Finset Ix) (v : Ix → ℂ) : tvec M A (extA A fun α => v α) = tvec M A v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tvec M A (extA A fun α => v α), coeFn_tvec M A v] with z h1 h2
  rw [h1, h2, cut_extA]

/-- **The test space**: the span in `H` of the walled modes of `modeSet M J Λ`. -/
def testSpace (M J : ℕ) (Λ : ℝ) : Submodule ℂ H := LinearMap.range (tmap M (modeSet M J Λ))

theorem mem_testSpace {M J : ℕ} {Λ : ℝ} {x : H} : x ∈ testSpace M J Λ ↔ ∃ v : Ix → ℂ, tvec M (modeSet M J Λ) v = x :=
  LinearMap.mem_range

theorem tvec_mem_testSpace (M J : ℕ) (Λ : ℝ) (v : Ix → ℂ) : tvec M (modeSet M J Λ) v ∈ testSpace M J Λ :=
  mem_testSpace.2 ⟨v, rfl⟩

theorem testSpace_eq (M J : ℕ) (Λ : ℝ) :
    testSpace M J Λ = LinearMap.range (tmap M (modeSet M J Λ) ∘ₗ extA (modeSet M J Λ)) := by
  refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
  rintro x ⟨v, rfl⟩
  exact ⟨fun α => v α, tvec_extA M _ v⟩

theorem injective_tmap_extA {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) :
    Function.Injective (tmap M (modeSet M J Λ) ∘ₗ extA (modeSet M J Λ)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  funext ⟨α, hα⟩
  have h := tvec_eq_zero hM (fun β hβ => modeSet_lo hβ) hu α hα
  simpa [extA, hα] using h

theorem finiteDimensional_testSpace (M J : ℕ) (Λ : ℝ) : FiniteDimensional ℂ (testSpace M J Λ) := by
  rw [testSpace_eq]; infer_instance

/-- **The dimension of the test space is the number of modes.** -/
theorem finrank_testSpace {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) :
    Module.finrank ℂ (testSpace M J Λ) = (modeSet M J Λ).card := by
  rw [testSpace_eq, LinearMap.finrank_range_of_inj (injective_tmap_extA hM J Λ), Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- **(2) An orthonormal basis of the test space**, indexed by `Fin N`, `N` the number of modes. -/
theorem exists_orthonormal {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) :
    ∃ e : Fin (modeSet M J Λ).card → H, Orthonormal ℂ e ∧ Submodule.span ℂ (Set.range e) = testSpace M J Λ := by
  have := finiteDimensional_testSpace M J Λ
  let b := (stdOrthonormalBasis ℂ (testSpace M J Λ)).reindex (finCongr (finrank_testSpace hM J Λ))
  refine ⟨fun k => (b k : H), b.orthonormal.comp_linearIsometry (testSpace M J Λ).subtypeₗᵢ, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨k, rfl⟩; exact (b k).2
  · have h := b.sum_repr ⟨x, hx⟩
    have h2 : x = ∑ k, (b.repr ⟨x, hx⟩ k) • (b k : H) := by
      have := congrArg (Subtype.val) h
      simpa using this.symm
    rw [h2]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ## 7. Green's identity against `C²` functions -/

/-- **(4) Green's identity for the test functions** (`cut_parts` on `modeSet`): for every `C²` function `G` on the upper half
plane, `∫_table (f_x Ḡ_x + f_y Ḡ_y) = −∫_table f (Ḡ_xx + Ḡ_yy)`. -/
theorem green_test {M : ℕ} (hM : 0 < M) (J : ℕ) (Λ : ℝ) (v : Ix → ℂ) {G : ℂ → ℂ} (hG : ContDiffOn ℝ 2 G upper) :
    ∫ z in table, (cut M (mx M) (modeSet M J Λ) v z * conj (px G z) +
      cut M (my M) (modeSet M J Λ) v z * conj (py G z)) =
    -∫ z in table, cut M (md M) (modeSet M J Λ) v z * conj (pxx G z + pyy G z) :=
  cut_parts hM (fun _ hα => modeSet_lo hα) v hG

/-! ## 8. The test space at `Λ = T²` -/

/-- **The test space of the even sector.** For a grid `M ≥ 1`, `J` with a square in `inBoxes M J`, and every
`T ≥ T0 M J`, the walled modes of `modeSet M J (T²)` give:
* at least `cT M J · T²` of them (`cT M J > 0`);
* their span `testSpace M J (T²)` in `H` has that dimension and an orthonormal basis `e`;
* every vector of the span is `tvec v` for a coefficient vector `v`, and its Dirichlet energy is at most `T² ‖·‖²`;
* each test function is continuous on `ℝ²`, compactly supported in the open table below height `J/(2M)`, in `L²`, and satisfies
  Green's identity against every `C²` function. -/
theorem even_test_space {M J : ℕ} (hM : 0 < M) (hB : (inBoxes M J).Nonempty) :
    0 < cT M J ∧ ∀ T : ℝ, T0 M J ≤ T →
      cT M J * T ^ 2 ≤ (modeSet M J (T ^ 2)).card ∧
      Module.finrank ℂ (testSpace M J (T ^ 2)) = (modeSet M J (T ^ 2)).card ∧
      (∃ e : Fin (modeSet M J (T ^ 2)).card → H, Orthonormal ℂ e ∧
        Submodule.span ℂ (Set.range e) = testSpace M J (T ^ 2)) ∧
      (∀ x ∈ testSpace M J (T ^ 2), ∃ v : Ix → ℂ, tvec M (modeSet M J (T ^ 2)) v = x) ∧
      (∀ v : Ix → ℂ, tenergy M (modeSet M J (T ^ 2)) v ≤ T ^ 2 * ‖tvec M (modeSet M J (T ^ 2)) v‖ ^ 2) ∧
      (∀ v : Ix → ℂ, Continuous (cut M (md M) (modeSet M J (T ^ 2)) v) ∧
        HasCompactSupport (cut M (md M) (modeSet M J (T ^ 2)) v) ∧
        tsupport (cut M (md M) (modeSet M J (T ^ 2)) v) ⊆ table ∧
        (∀ p ∈ tsupport (cut M (md M) (modeSet M J (T ^ 2)) v), p.2 ≤ J * side M)) ∧
      (∀ (v : Ix → ℂ) {G : ℂ → ℂ}, ContDiffOn ℝ 2 G upper →
        ∫ z in table, (cut M (mx M) (modeSet M J (T ^ 2)) v z * conj (px G z) +
          cut M (my M) (modeSet M J (T ^ 2)) v z * conj (py G z)) =
        -∫ z in table, cut M (md M) (modeSet M J (T ^ 2)) v z * conj (pxx G z + pyy G z)) := by
  refine ⟨cT_pos hB, fun T hT => ⟨count_ge hB hT, finrank_testSpace hM J _, exists_orthonormal hM J _,
    fun x hx => mem_testSpace.1 hx, fun v => tenergy_le hM (sq_nonneg T) (fun α hα => modeSet_spec hα) v,
    fun v => ⟨continuous_cut_md hM _ v, hasCompactSupport_cut M _ _ v,
      tsupport_cut_table _ (fun α hα => (mem_modeSet.1 hα).1) v,
      fun p hp => tsupport_cut_height _ (fun α hα => modeSet_lo hα) v hp⟩,
    fun v _ hG => green_test hM J _ v hG⟩⟩

/-! ## 9. Below height one -/

theorem mem_inBoxes_ten : ((7, 19) : ℕ × ℕ) ∈ inBoxes 10 20 := by
  rw [mem_inBoxes]
  simp only [loBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  norm_num

theorem height_ten : ((20 : ℕ) : ℝ) * side 10 = 1 := by unfold side; norm_num

/-- **The test space below height one** (grid `M = 10`, `J = 20`, which has the square `(7, 19)`, the closed square
`[0.35, 0.4] × [0.95, 1]`): there are `c > 0` and `T₀` such that for every `T ≥ T₀` there is an orthonormal family
`e₁, …, e_N` in `H`, `N ≥ c T²`, every combination of which is the class of a combination `f` of walled modes, continuous on
`ℝ²`, compactly supported in the open table below height `1`, with `∫ (|f_x|² + |f_y|²) ≤ T² ‖f‖²_H` and Green's identity
against every `C²` function. -/
theorem even_test_space_below_one :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ (N : ℕ) (e : Fin N → H), c * T ^ 2 ≤ N ∧ Orthonormal ℂ e ∧
        ∀ x ∈ Submodule.span ℂ (Set.range e), ∃ v : Ix → ℂ,
          tvec 10 (modeSet 10 20 (T ^ 2)) v = x ∧
          tenergy 10 (modeSet 10 20 (T ^ 2)) v ≤ T ^ 2 * ‖x‖ ^ 2 ∧
          Continuous (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v) ∧
          HasCompactSupport (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v) ∧
          tsupport (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v) ⊆ table ∧
          (∀ p ∈ tsupport (cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v), p.2 ≤ 1) ∧
          ∀ {G : ℂ → ℂ}, ContDiffOn ℝ 2 G upper →
            ∫ z in table, (cut 10 (mx 10) (modeSet 10 20 (T ^ 2)) v z * conj (px G z) +
              cut 10 (my 10) (modeSet 10 20 (T ^ 2)) v z * conj (py G z)) =
            -∫ z in table, cut 10 (md 10) (modeSet 10 20 (T ^ 2)) v z * conj (pxx G z + pyy G z) := by
  have hB : (inBoxes 10 20).Nonempty := ⟨_, mem_inBoxes_ten⟩
  obtain ⟨hc, h⟩ := even_test_space (by norm_num : 0 < 10) hB
  refine ⟨cT 10 20, hc, T0 10 20, fun T hT => ?_⟩
  obtain ⟨hN, -, ⟨e, he, hspan⟩, hrep, hen, hsupp, hgreen⟩ := h T hT
  refine ⟨_, e, hN, he, fun x hx => ?_⟩
  rw [hspan] at hx
  obtain ⟨v, rfl⟩ := hrep x hx
  obtain ⟨h1, h2, h3, h4⟩ := hsupp v
  refine ⟨v, rfl, hen v, h1, h2, h3, fun p hp => ?_, fun hG => hgreen v hG⟩
  have := h4 p hp
  rwa [height_ten] at this

end RH.WaveSystem.TrackL1
