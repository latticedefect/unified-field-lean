import Vendor.Whole.Dec29.DefectJoin.ChainCone

/-!
# One angle bookkeeping: Popa–Zagier's corners at the polygon's own points, and the lens defect

**What the tree had**, used by name: Popa–Zagier's weights `triW`, `plusW`, `minusW`, `chiMinus12` (`12 · angle/2π` of the half
domain `F⁻`: `3` at `i`, `2` at `ρ`), the coordinates `fCoord`, `gCoord` and their move rules (`fCoord_mulS`, …); the lens
bookkeeping `Tri.sum_count`, `total_power`, `total_power_eq_excess` (`LadderGap.excess n`, the excess of the triangle
`(2, 3, n)`); the chain of a triangulation and its cusps (`TreeChain.lean`).

For a node `ν = (a b; c d)` of the chain, two points of Popa–Zagier's plane are its own:

* `centre ν = (−(ac + ad + bd), c² + cd + d²)`, the centre of its Farey triangle (where `Mγ` has the form `d(X² + XY + Y²)` for
  `γ = νS`, the `ρ`-point). **`centre_weights`**: there `κ⁺(ν) = 12` splits as `wt(ν) = 6` (an edge) and the three `ρ`-corners
  `wt(νS) = κ⁺(νT) = κ⁺(νT') = 2`: `1/2 + 1/6 + 1/6 + 1/6 = 1`, and `κ⁻(νS) = 6 = 2 + 2 + 2`.
* `edgeMid ν = (−(ac + bd), c² + d²)`, the midpoint of its base edge (the form `c(X² + Y²)`, the `i`-point).
  **`edge_weights`**: there `κ⁺(ν) = 6 = wt(ν) + wt(νS) = 3 + 3`, the children's cones are `0`, and `κ⁻(νS) = 3`:
  `1/4 + 1/4 = 1/2`.

* **`chain_centres`**: for every triangulation on the root `U`, at the centre of each of its triangles the three Popa–Zagier
  triangles `Δ(νS)`, `Δ(νT)`, `Δ(νT')` have their `ρ`-corner of weight `2`, and their cusps are the three vertices of that
  triangle, vertices of the polygon.
* **`lens_defect_pz`**: `2 Σ_j (2 − count_j) = 4n − Σ_ν (wt(νS) + κ⁺(νT) + κ⁺(νT'))(centre ν)`: the lens defect of the
  amplituhedron's bench is `2` per corner less the Popa–Zagier `ρ`-weight its triangles put at their own centres.
  **`excess_eq_centres`**: the excess of the triangle `(2, 3, n)` in the same terms.
* **`excess_tendsto_pz`**: `excess n → 2π (3/12 + 2/12 + 0) − π = −π/6`, the excess of Popa–Zagier's triangle `F⁻`, with its angles
  read off `chiMinus12` (`3` at `i`, `2` at `ρ`, nothing at the cusp). **`lens_average_tendsto`**: along any sequence of
  triangulations of growing polygons, the average lens defect `π/(6n) Σ_j (2 − count_j)` tends to it.

**What it teaches.** The amplituhedron's lens defect and Popa–Zagier's angle weights are one count. Inside the polygon the
corners close (`centre_weights`, `edge_weights`, and `chain_closes`); what is left over sits at the polygon's corners, `2` per
corner against `3` cusps per triangle, `6 − n` in all, the excess of `(2, 3, n)`. As `n → ∞` the triangle `(2, 3, n)` becomes
Popa–Zagier's `(2, 3, ∞)` and the average defect becomes its excess `−π/6`: minus the area of the half domain that the class
number relation counts with.

**Triviality check.** `centre_weights` and `edge_weights` are finite case checks on the weights after the determinant fixes
`f = −d` and `g = c + d` (resp. `g = c`); they are `cone_step` and `cone_plus` at two named points, not new identities.
`lens_defect_pz` combines `sum_count` with them and `length_nodes`; `excess_tendsto_pz` is a limit. What is joined is that the
same weights appear on both sides, at the points of the chain.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectJoin

open RH.DeuringCount RH.PositiveGeometry Filter Topology

/-! ## 1. The two points of a node -/

/-- The centre of the Farey triangle of `ν` in Popa–Zagier's plane: `(−(ac + ad + bd), c² + cd + d²)`. -/
def centre (ν : Quad) : ℤ × ℤ :=
  (-(ν.1 * ν.2.2.1 + ν.1 * ν.2.2.2 + ν.2.1 * ν.2.2.2), ν.2.2.1 ^ 2 + ν.2.2.1 * ν.2.2.2 + ν.2.2.2 ^ 2)

/-- The midpoint of the base edge `(ν0, ν∞)` in Popa–Zagier's plane: `(−(ac + bd), c² + d²)`. -/
def edgeMid (ν : Quad) : ℤ × ℤ := (-(ν.1 * ν.2.2.1 + ν.2.1 * ν.2.2.2), ν.2.2.1 ^ 2 + ν.2.2.2 ^ 2)

theorem f_centre (ν : Quad) (h : detQ ν = 1) : fCoord (centre ν).1 (centre ν).2 ν = -ν.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := ν
  simp only [fCoord, centre, detQ] at h ⊢
  linear_combination (-d) * h

theorem g_centre (ν : Quad) (h : detQ ν = 1) : gCoord (centre ν).1 (centre ν).2 ν = ν.2.2.1 + ν.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := ν
  simp only [gCoord, centre, detQ] at h ⊢
  linear_combination (c + d) * h

theorem f_edgeMid (ν : Quad) (h : detQ ν = 1) : fCoord (edgeMid ν).1 (edgeMid ν).2 ν = -ν.2.2.2 := by
  obtain ⟨a, b, c, d⟩ := ν
  simp only [fCoord, edgeMid, detQ] at h ⊢
  linear_combination (-d) * h

theorem g_edgeMid (ν : Quad) (h : detQ ν = 1) : gCoord (edgeMid ν).1 (edgeMid ν).2 ν = ν.2.2.1 := by
  obtain ⟨a, b, c, d⟩ := ν
  simp only [gCoord, edgeMid, detQ] at h ⊢
  linear_combination c * h

/-- **At the centre of a node's triangle**: `κ⁺(ν) = 12` is the edge of `Δ(ν)` (`6`) and the three `ρ`-corners of `Δ(νS)`,
`Δ(νT)`, `Δ(νT')` (`2` each): `1/2 + 1/6 + 1/6 + 1/6 = 1`; and `κ⁻(νS) = 6 = 2 + 2 + 2`. -/
theorem centre_weights (ν : Quad) (h : detQ ν = 1) (hc : 1 ≤ ν.2.2.1) (hd : 1 ≤ ν.2.2.2) :
    wt (centre ν).1 (centre ν).2 ν = 6 ∧ wt (centre ν).1 (centre ν).2 (mulS ν) = 2 ∧
      kPlus (centre ν).1 (centre ν).2 (mulT ν) = 2 ∧ kPlus (centre ν).1 (centre ν).2 (mulT' ν) = 2 ∧
      kMinus (centre ν).1 (centre ν).2 (mulS ν) = 6 ∧ kPlus (centre ν).1 (centre ν).2 ν = 12 := by
  have hf := f_centre ν h
  have hg := g_centre ν h
  simp only [wt, kPlus, kMinus, fCoord_mulS, gCoord_mulS, fCoord_mulT, gCoord_mulT, fCoord_mulT', gCoord_mulT', hf, hg]
  simp only [mulS, mulT, mulT']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold triW) <;> (try unfold plusW) <;> (try unfold minusW) <;>
    (try unfold chiMinus12) <;> split_ifs <;> omega

/-- **At the midpoint of a node's base edge**: `κ⁺(ν) = 6 = wt(ν) + wt(νS) = 3 + 3` (`1/4 + 1/4 = 1/2`), the children's cones
are `0` there, and `κ⁻(νS) = 3`. -/
theorem edge_weights (ν : Quad) (h : detQ ν = 1) (hc : 1 ≤ ν.2.2.1) (hd : 1 ≤ ν.2.2.2) :
    wt (edgeMid ν).1 (edgeMid ν).2 ν = 3 ∧ wt (edgeMid ν).1 (edgeMid ν).2 (mulS ν) = 3 ∧
      kPlus (edgeMid ν).1 (edgeMid ν).2 (mulT ν) = 0 ∧ kPlus (edgeMid ν).1 (edgeMid ν).2 (mulT' ν) = 0 ∧
      kMinus (edgeMid ν).1 (edgeMid ν).2 (mulS ν) = 3 ∧ kPlus (edgeMid ν).1 (edgeMid ν).2 ν = 6 := by
  have hf := f_edgeMid ν h
  have hg := g_edgeMid ν h
  simp only [wt, kPlus, kMinus, fCoord_mulS, gCoord_mulS, fCoord_mulT, gCoord_mulT, fCoord_mulT', gCoord_mulT', hf, hg]
  simp only [mulS, mulT, mulT']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold triW) <;> (try unfold plusW) <;> (try unfold minusW) <;>
    (try unfold chiMinus12) <;> split_ifs <;> omega

/-! ## 2. On the chain of a triangulation -/

/-- The columns of the root `U = (0 −1; 1 1)`. -/
def uU : ℤ × ℤ := (0, 1)
/-- The second column of `U`. -/
def wU : ℤ × ℤ := (-1, 1)

theorem rootU_eq : rootU = quadOf uU wU := rfl

theorem dt_uU_wU : dt uU wU = 1 := by decide

/-- The `ρ`-weight a node puts at the centre of its triangle: `wt(νS) + κ⁺(νT) + κ⁺(νT')`. -/
def rhoWt (ν : Quad) : ℕ :=
  wt (centre ν).1 (centre ν).2 (mulS ν) + kPlus (centre ν).1 (centre ν).2 (mulT ν) + kPlus (centre ν).1 (centre ν).2 (mulT' ν)

/-- **At the centre of every triangle of every triangulation on `U`**, Popa–Zagier's three triangles `Δ(νS)`, `Δ(νT)`, `Δ(νT')`
have their `ρ`-corner (weight `2`), `Δ(ν)` passes with an edge (`6`), and the cusps of the three are the three vertices of the
triangle, all vertices of the polygon. -/
theorem chain_centres (T : Tri) {ν : Quad} (hν : ν ∈ nodes T rootU) :
    wt (centre ν).1 (centre ν).2 (mulS ν) = 2 ∧ kPlus (centre ν).1 (centre ν).2 (mulT ν) = 2 ∧
      kPlus (centre ν).1 (centre ν).2 (mulT' ν) = 2 ∧ wt (centre ν).1 (centre ν).2 ν = 6 ∧
      ∀ x ∈ [cuspOf (mulT ν), cuspOf (mulT' ν), cuspOf (mulS ν)], ∃ j ≤ T.sides, x = T.vec uU wU j := by
  have hT := inTP_of_mem_nodes T rootU inTP_rootU ν hν
  obtain ⟨h1, h2, h3, h4, -, -⟩ := centre_weights ν hT.1 hT.2.1 hT.2.2.1
  refine ⟨h2, h3, h4, h1, fun x hx => ?_⟩
  rw [← cusps_eq_pz] at hx
  exact mem_cusps T uU wU (by rw [← rootU_eq]; exact hν) hx

theorem rhoWt_of_mem (T : Tri) {ν : Quad} (hν : ν ∈ nodes T rootU) : rhoWt ν = 6 := by
  obtain ⟨h2, h3, h4, -, -⟩ := chain_centres T hν
  rw [rhoWt, h2, h3, h4]

theorem sum_rhoWt (T : Tri) : ((nodes T rootU).map fun ν => (rhoWt ν : ℤ)).sum = 6 * ((T.sides : ℤ) - 1) := by
  rw [List.map_congr_left fun ν hν => (show (rhoWt ν : ℤ) = 6 by rw [rhoWt_of_mem T hν]; rfl), List.map_const',
    List.sum_replicate, nsmul_eq_mul]
  have := length_nodes T rootU
  have e : ((nodes T rootU).length : ℤ) = T.sides - 1 := by omega
  rw [e]; ring

/-- **The lens defect is `2` per corner less the Popa–Zagier `ρ`-weight at the centres**:
`2 Σ_j (2 − count_j) = 4n − Σ_ν (wt(νS) + κ⁺(νT) + κ⁺(νT'))(centre ν)`, `n = T.sides + 1` vertices. -/
theorem lens_defect_pz (T : Tri) :
    2 * ∑ j ∈ Finset.range (T.sides + 1), (2 - (T.count j : ℤ)) =
      4 * ((T.sides : ℤ) + 1) - ((nodes T rootU).map fun ν => (rhoWt ν : ℤ)).sum := by
  rw [sum_rhoWt, Finset.sum_sub_distrib, T.sum_count, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The excess of `(2, 3, n)` in Popa–Zagier's weights**: `excess n = π/(6n) · (2n − ½ Σ_ν ρ-weight at the centres)`. -/
theorem excess_eq_centres (T : Tri) :
    LadderGap.excess (T.sides + 1) = Real.pi / (6 * ((T.sides + 1 : ℕ) : ℝ)) *
      (2 * ((T.sides + 1 : ℕ) : ℝ) - (((nodes T rootU).map fun ν => (rhoWt ν : ℤ)).sum : ℝ) / 2) := by
  rw [total_power_eq_excess]
  congr 1
  have h' : (2 : ℝ) * ∑ j ∈ Finset.range (T.sides + 1), (2 - (T.count j : ℝ)) =
      4 * ((T.sides : ℝ) + 1) - (((nodes T rootU).map fun ν => (rhoWt ν : ℤ)).sum : ℝ) := by
    exact_mod_cast lens_defect_pz T
  generalize (((nodes T rootU).map fun ν => (rhoWt ν : ℤ)).sum : ℝ) = S at h' ⊢
  push_cast
  linarith

/-! ## 3. As `n → ∞`: Popa–Zagier's triangle -/

theorem chiMinus12_i : chiMinus12 1 0 1 = 3 := by decide
theorem chiMinus12_rho : chiMinus12 1 1 1 = 2 := by decide

/-- **The excess of `(2, 3, n)` tends to that of Popa–Zagier's triangle `F⁻`**, whose angles are `2π · chiMinus12 / 12`: `π/2`
at `i`, `π/3` at `ρ`, `0` at the cusp. The limit is `−π/6`. -/
theorem excess_tendsto_pz : Tendsto (fun n : ℕ => LadderGap.excess n) atTop
    (𝓝 (2 * Real.pi * (chiMinus12 1 0 1 : ℝ) / 12 + 2 * Real.pi * (chiMinus12 1 1 1 : ℝ) / 12 + 0 - Real.pi)) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat.sub_const (1 / 6 : ℝ)).const_mul Real.pi
  have e : Real.pi * (0 - 1 / 6) =
      2 * Real.pi * (chiMinus12 1 0 1 : ℝ) / 12 + 2 * Real.pi * (chiMinus12 1 1 1 : ℝ) / 12 + 0 - Real.pi := by
    rw [chiMinus12_i, chiMinus12_rho]; push_cast; ring
  rw [← e]
  refine h.congr fun n => ?_
  simp only [LadderGap.excess]

/-- **The average lens defect of growing polygons tends to the excess of Popa–Zagier's triangle**: for any sequence of
triangulations `F N` of the `(N + 2)`-gon, `π/(6n) Σ_j (2 − count_j) → −π/6`. -/
theorem lens_average_tendsto (F : ℕ → Tri) (hF : ∀ N, (F N).sides = N + 1) :
    Tendsto (fun N => Real.pi / (6 * (((F N).sides + 1 : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range ((F N).sides + 1), (2 - ((F N).count j : ℝ))) atTop
      (𝓝 (2 * Real.pi * (chiMinus12 1 0 1 : ℝ) / 12 + 2 * Real.pi * (chiMinus12 1 1 1 : ℝ) / 12 + 0 - Real.pi)) := by
  have h : Tendsto (fun N : ℕ => N + 2) atTop atTop := tendsto_add_atTop_nat 2
  refine (excess_tendsto_pz.comp h).congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← total_power_eq_excess, hF]

end RH.DefectJoin
