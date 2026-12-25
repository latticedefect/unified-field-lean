import Vendor.Whole.Dec24.GravityLaw.WallCrossing

/-!
# The distance up to relabelling

The lattice of `ManyPoints/` keeps every point in the closed table and couples neighbours by their distance there. Here that distance is the
distance up to an independent relabelling of each point, it is compared with the distance of the unfolded points, and the hole is shown to
have neighbouring points for which the two differ, after every time. `W` is the reflection group of the table (`BilliardBound/ReflectionGroup.lean`).

* **The walls.** `wallW`: the swaps `reflW`, `halfW`, `unitW`; `wallSide`: the functions `Re z`, `1/2 − Re z`, `|z|² − 1`, positive inside the table
  (`mem_tile_iff`, `mem_closure_iff_side`). `cosh_dist_swap`: `cosh d(z, s w) − cosh d(z, w)` is a positive multiple of `side(z) side(w)`.
  **`dist_swap_lt_iff`**, **`straddle`**, **`dist_conj_swap_lt_iff`**: a swap, or a conjugate `h s h⁻¹`, brings `w` nearer to `z` exactly when its mirror lies strictly
  between them.
* **The orbit distance.** `orbDist z w = ⨅ g : W, d(z, g w)`. `orbDist_attained`, **`orbDist_smul_smul`** (relabelling each point by itself changes
  nothing), `orbDist_comm`, `orbDist_triangle`, `orbDist_le_dist`, `orbDist_eq_zero_iff`.
* **Folding.** **`dist_le_dist_smul`**: for `z`, `w` in the closed table and every `g`, `d(z, w) ≤ d(z, g w)`; **`orbDist_eq_dist`**: there the orbit distance is the
  distance. `fold_unique`: a shape has one image in the closed table.
* **The kink.** **`dist_fold`**: the distance of the folded points is the orbit distance, at most the true one. **`orbDist_eq_dist_iff`**: it is the true one
  exactly when one relabelling brings both points into the closed table; **`orbDist_lt_iff`**: it is smaller exactly when a mirror lies strictly between
  them. `dist_fold_lt`, `orbDist_lt_of_copies`: the case of a wall of the copy of `z`, and of two different copies.
  **`coupling_fold`**, `orbCoupling_le`, **`orbCoupling_eq_iff`**, `orbCoupling_eq_iff_copies`, `orbCoupling_lt_iff`: the same for the coupling of a configuration folded point by point.
* **Common and separate relabellings.** **`coupling_smul`**: one `g` for all the points keeps the coupling. **`coupling_symmetry_iff`**: among the relabellings
  `z_i ↦ g_i z_i` only those with all `g_i` equal keep it for every configuration; `coupling_one_point_iff`: one point alone may be moved by `g = 1` only.
  **`orbCoupling_smul`**: the coupling of the folded configuration is kept by all the separate relabellings. So the common relabellings are the
  symmetries of the coupling of the unfolded points, not of the coupling in the table, which sees no relabelling at all.
* **The hole.** **`countable_wall_slice`**: at every time the shape of a rotating hole is on a wall for countably many `Z` only.
  **`neighbours_in_different_copies`**, **`rung_neighbours_in_different_copies`**: for `Ω₊` irrational, so for the hole of a prime, after every time and as near to any `Z₀`
  as one likes there are two points whose shapes at that time lie inside two different copies, and the distance of their folded images is strictly
  smaller than the distance of the shapes.

What is not here: a lattice whose motion follows a solution across the walls. The coupling of the unfolded points has the common relabellings as symmetries,
but no state space or Hamiltonian is built on it here, and nothing is said of the limit of the motion. The conjugates of the three swaps are not shown to be all the
elements of `W` that fix a geodesic. In the theorems on the hole the times are not all late times, the two points depend on the time, and there is no
lower bound for the difference of the two distances.

On the proof path: it says what the coupling in the table measures of an unfolded solution, and that for the hole it is less than the true distance on
some pairs of near points, after every time.
-/

set_option autoImplicit false

-- As in `KerrInterior.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RelabelDistance

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints
open RH.GravityLaw.HoleLimit (reflW reflW_smul)
open RH.GravityLaw.WallCrossing (halfW unitW halfW_smul unitW_smul closedTile closure_tile exists_smul_mem_closure copy_unique)
open RH.GravityLaw.KerrInterior RH.GravityLaw.HoleTable
open RH.GravityLaw.Gowdy (pt pt_zero pt_one)
open RH.KerrComplexTime (omp)
open scoped Topology

/-! ## 1. The three walls and the straddle inequality -/

/-- The swaps in the three walls `Re z = 0`, `Re z = 1/2`, `|z| = 1` of the table. -/
def wallW : Fin 3 → W := ![reflW, halfW, unitW]

/-- The side of a wall: `Re z`, `1/2 − Re z`, `|z|² − 1`, zero on the wall and positive on the side of the table. -/
def wallSide : Fin 3 → ℍ → ℝ := ![fun z => z.re, fun z => 1 / 2 - z.re, fun z => Complex.normSq z - 1]

/-- The table is the set of the points strictly on the inner side of the three walls. -/
theorem mem_tile_iff (z : ℍ) : z ∈ tile ↔ ∀ i, 0 < wallSide i z := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  show (0 < z.re ∧ z.re < 1 / 2 ∧ 1 < Complex.normSq z) ↔ (0 < z.re ∧ 0 < 1 / 2 - z.re ∧ 0 < Complex.normSq z - 1)
  rw [sub_pos, sub_pos]

/-- The closed table is the set of the points on the inner side of the three walls or on them. -/
theorem mem_closure_iff_side (z : ℍ) : z ∈ closure tile ↔ ∀ i, 0 ≤ wallSide i z := by
  rw [closure_tile, Fin.forall_fin_succ, Fin.forall_fin_two]
  show (0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z) ↔ (0 ≤ z.re ∧ 0 ≤ 1 / 2 - z.re ∧ 0 ≤ Complex.normSq z - 1)
  rw [sub_nonneg, sub_nonneg]

/-- **What a swap does to the distance**: `cosh d(z, s w) = cosh d(z, w) + c · side(z) side(w)/(Im z Im w)`, `c = 2, 2, 1/2`. -/
theorem cosh_dist_swap (i : Fin 3) (z w : ℍ) : Real.cosh (dist z (wallW i • w)) =
    Real.cosh (dist z w) + (![2, 2, 1 / 2] : Fin 3 → ℝ) i * (wallSide i z * wallSide i w) / (z.im * w.im) := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [cosh_dist', cosh_dist']
  fin_cases i
  · show ((z.re - (reflW • w).re) ^ 2 + z.im ^ 2 + (reflW • w).im ^ 2) / (2 * z.im * (reflW • w).im) =
      _ + 2 * (z.re * w.re) / (z.im * w.im)
    rw [reflW_smul, J_re, J_im]
    field_simp
    ring
  · show ((z.re - (halfW • w).re) ^ 2 + z.im ^ 2 + (halfW • w).im ^ 2) / (2 * z.im * (halfW • w).im) =
      _ + 2 * ((1 / 2 - z.re) * (1 / 2 - w.re)) / (z.im * w.im)
    rw [halfW_smul, BianchiNine.halfRefl_re, BianchiNine.halfRefl_im]
    field_simp
    ring
  · show ((z.re - (unitW • w).re) ^ 2 + z.im ^ 2 + (unitW • w).im ^ 2) / (2 * z.im * (unitW • w).im) =
      _ + 1 / 2 * ((Complex.normSq z - 1) * (Complex.normSq w - 1)) / (z.im * w.im)
    rw [unitW_smul, BianchiNine.unitRefl_re, BianchiNine.unitRefl_im, HoleTable.normSq_eq, HoleTable.normSq_eq]
    have hn : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
    field_simp
    ring

/-- **The straddle inequality, with its converse**: the swap of a wall brings `w` nearer to `z` exactly when `z` and `w` are strictly on
opposite sides of the wall. -/
theorem dist_swap_lt_iff (i : Fin 3) (z w : ℍ) : dist z (wallW i • w) < dist z w ↔ wallSide i z * wallSide i w < 0 := by
  have hp : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have hc : 0 < (![2, 2, 1 / 2] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
  have h : dist z (wallW i • w) < dist z w ↔ Real.cosh (dist z (wallW i • w)) < Real.cosh (dist z w) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  rw [h, cosh_dist_swap, add_lt_iff_neg_left, div_lt_iff₀ hp, zero_mul]
  exact ⟨fun h => (pos_iff_neg_of_mul_neg h).1 hc, fun h => mul_neg_of_pos_of_neg hc h⟩

/-- **The straddle inequality for each of the three walls**, in coordinates. -/
theorem straddle (z w : ℍ) :
    (z.re * w.re < 0 → dist z (reflW • w) < dist z w) ∧
    ((z.re - 1 / 2) * (w.re - 1 / 2) < 0 → dist z (halfW • w) < dist z w) ∧
    ((Complex.normSq z - 1) * (Complex.normSq w - 1) < 0 → dist z (unitW • w) < dist z w) :=
  ⟨(dist_swap_lt_iff 0 z w).2, fun h => (dist_swap_lt_iff 1 z w).2 (by
    show (1 / 2 - z.re) * (1 / 2 - w.re) < 0
    linarith), (dist_swap_lt_iff 2 z w).2⟩

/-- **The same for the mirror of every conjugate `h s h⁻¹`**, the wall of the copy `h(tile)`: its sides are those of `s` moved by `h`. -/
theorem dist_conj_swap_lt_iff (i : Fin 3) (h : W) (z w : ℍ) : dist z ((h * wallW i * h⁻¹) • w) < dist z w ↔
    wallSide i (h⁻¹ • z) * wallSide i (h⁻¹ • w) < 0 := by
  rw [← dist_swap_lt_iff, dist_smul, ← dist_smul h⁻¹ z ((h * wallW i * h⁻¹) • w), ← mul_smul, ← mul_smul]
  simp only [mul_assoc, inv_mul_cancel_left]

/-! ## 2. The orbit distance -/

/-- **The distance up to an independent relabelling of each point**: the distance of the orbits of `z` and `w` under `W`. -/
def orbDist (z w : ℍ) : ℝ := ⨅ g : W, dist z (g • w)

theorem orbDist_le (z w : ℍ) (g : W) : orbDist z w ≤ dist z (g • w) :=
  ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩ g

/-- In every non-empty set of elements of `W` one brings `w` nearest to `z`. -/
theorem exists_nearest (z w : ℍ) {S : Set W} (hS : S.Nonempty) : ∃ g ∈ S, ∀ h ∈ S, dist z (g • w) ≤ dist z (h • w) := by
  obtain ⟨g₀, h₀⟩ := hS
  have hf : (S ∩ {g : W | ∃ x ∈ ({w} : Set ℍ), g • x ∈ Metric.closedBall z (dist z (g₀ • w))}).Finite :=
    (finite_meet isCompact_singleton (isCompact_closedBall _ _)).subset inter_subset_right
  have hm : g₀ ∈ S ∩ {g : W | ∃ x ∈ ({w} : Set ℍ), g • x ∈ Metric.closedBall z (dist z (g₀ • w))} :=
    ⟨h₀, w, rfl, by rw [Metric.mem_closedBall, dist_comm]⟩
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image _ (fun g : W => dist z (g • w)) hf ⟨g₀, hm⟩
  refine ⟨g, hg.1, fun h hh => ?_⟩
  rcases le_total (dist z (h • w)) (dist z (g₀ • w)) with h1 | h1
  · exact hmin h ⟨hh, w, rfl, by rw [Metric.mem_closedBall, dist_comm]; exact h1⟩
  · exact (hmin g₀ hm).trans h1

/-- **The infimum is attained.** -/
theorem orbDist_attained (z w : ℍ) : ∃ g : W, orbDist z w = dist z (g • w) := by
  obtain ⟨g, -, hg⟩ := exists_nearest z w (S := univ) ⟨1, trivial⟩
  exact ⟨g, le_antisymm (orbDist_le z w g) (le_ciInf fun h => hg h trivial)⟩

theorem orbDist_nonneg (z w : ℍ) : 0 ≤ orbDist z w := by
  obtain ⟨g, hg⟩ := orbDist_attained z w
  rw [hg]; exact dist_nonneg

theorem orbDist_le_dist (z w : ℍ) : orbDist z w ≤ dist z w := by simpa using orbDist_le z w 1

/-- **Relabelling each point by itself does not change the orbit distance.** -/
theorem orbDist_smul_smul (g h : W) (z w : ℍ) : orbDist (g • z) (h • w) = orbDist z w := by
  have key : ∀ (g h : W) (z w : ℍ), orbDist (g • z) (h • w) ≤ orbDist z w := fun g h z w => by
    obtain ⟨k, hk⟩ := orbDist_attained z w
    refine (orbDist_le _ _ (g * k * h⁻¹)).trans_eq ?_
    rw [hk, ← mul_smul, inv_mul_cancel_right, mul_smul, dist_smul]
  refine le_antisymm (key g h z w) ?_
  simpa using key g⁻¹ h⁻¹ (g • z) (h • w)

theorem orbDist_comm (z w : ℍ) : orbDist z w = orbDist w z := by
  have key : ∀ z w : ℍ, orbDist z w ≤ orbDist w z := fun z w => by
    obtain ⟨k, hk⟩ := orbDist_attained w z
    refine (orbDist_le _ _ k⁻¹).trans_eq ?_
    rw [hk, ← dist_smul k z, smul_inv_smul, dist_comm]
  exact le_antisymm (key z w) (key w z)

theorem orbDist_triangle (x y z : ℍ) : orbDist x z ≤ orbDist x y + orbDist y z := by
  obtain ⟨g, hg⟩ := orbDist_attained x y
  obtain ⟨h, hh⟩ := orbDist_attained y z
  refine (orbDist_le _ _ (g * h)).trans ?_
  rw [hg, hh, ← dist_smul g y, mul_smul]
  exact dist_triangle _ _ _

/-- **The orbit distance vanishes exactly on the pairs that a relabelling carries into each other.** -/
theorem orbDist_eq_zero_iff (z w : ℍ) : orbDist z w = 0 ↔ ∃ g : W, g • w = z := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := orbDist_attained z w
    exact ⟨g, (dist_eq_zero.1 (hg.symm.trans h)).symm⟩
  · rintro ⟨g, rfl⟩
    exact le_antisymm ((orbDist_le _ _ g).trans_eq (dist_self _)) (orbDist_nonneg _ _)

/-! ## 3. Folding does not increase distances -/

/-- The relabelling that brings `w` nearest to a point inside the table brings it into the closed table. -/
theorem nearest_mem_closure {z w : ℍ} (hz : z ∈ tile) {g : W} (hg : ∀ h : W, dist z (g • w) ≤ dist z (h • w)) :
    g • w ∈ closure tile := by
  rw [mem_closure_iff_side]
  intro i
  by_contra hn
  have h1 := (dist_swap_lt_iff i z (g • w)).2 (mul_neg_of_pos_of_neg ((mem_tile_iff z).1 hz i) (not_le.1 hn))
  rw [← mul_smul] at h1
  exact absurd (hg _) (not_le.2 h1)

/-- **Folding does not increase distances**: for two points of the closed table no relabelling of one of them brings it nearer to the other. -/
theorem dist_le_dist_smul {z w : ℍ} (hz : z ∈ closure tile) (hw : w ∈ closure tile) (g : W) : dist z w ≤ dist z (g • w) := by
  have hc : IsClosed {p : ℍ × ℍ | dist p.1 p.2 ≤ dist p.1 (g • p.2)} :=
    isClosed_le (continuous_fst.dist continuous_snd) (continuous_fst.dist (continuous_snd.const_smul g))
  have hs : tile ×ˢ tile ⊆ {p : ℍ × ℍ | dist p.1 p.2 ≤ dist p.1 (g • p.2)} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨h, -, hh⟩ := exists_nearest x y (S := univ) ⟨1, trivial⟩
    have h1 : h = 1 := copy_unique (g := 1) (by rwa [one_smul]) (nearest_mem_closure hx fun k => hh k trivial)
    have h2 := hh g trivial
    rwa [h1, one_smul] at h2
  exact closure_minimal hs hc (by rw [closure_prod_eq]; exact ⟨hz, hw⟩ : (z, w) ∈ closure (tile ×ˢ tile))

/-- **On the closed table the orbit distance is the distance.** -/
theorem orbDist_eq_dist {z w : ℍ} (hz : z ∈ closure tile) (hw : w ∈ closure tile) : orbDist z w = dist z w :=
  le_antisymm (orbDist_le_dist z w) (le_ciInf (dist_le_dist_smul hz hw))

/-- **A shape has one image in the closed table**: a relabelling that keeps a point in the closed table fixes it. -/
theorem fold_unique {z : ℍ} {g : W} (hz : z ∈ closure tile) (hg : g • z ∈ closure tile) : g • z = z :=
  dist_le_zero.1 ((dist_le_dist_smul hg hz g).trans_eq (dist_self _))

/-! ## 4. The kink -/

/-- **The distance of the folded points is the orbit distance**, so it is at most the true distance. -/
theorem dist_fold {z w : ℍ} {g h : W} (hg : g • z ∈ closure tile) (hh : h • w ∈ closure tile) :
    dist (g • z) (h • w) = orbDist z w ∧ dist (g • z) (h • w) ≤ dist z w := by
  have h1 : dist (g • z) (h • w) = orbDist z w := by rw [← orbDist_eq_dist hg hh, orbDist_smul_smul]
  exact ⟨h1, h1.trans_le (orbDist_le_dist z w)⟩

/-- A mirror of `W` strictly between `z` and `w` makes the orbit distance smaller than the distance. -/
theorem orbDist_lt_of_straddle {z w : ℍ} (i : Fin 3) (g : W) (h : wallSide i (g • z) * wallSide i (g • w) < 0) :
    orbDist z w < dist z w :=
  (orbDist_le z w _).trans_lt ((dist_conj_swap_lt_iff i g⁻¹ z w).2 (by rwa [inv_inv]))

/-- If no mirror of `W` lies strictly between `z` and `w`, one relabelling brings both into the closed table. -/
theorem common_copy {z w : ℍ} (h : ∀ (i : Fin 3) (g : W), 0 ≤ wallSide i (g • z) * wallSide i (g • w)) :
    ∃ g : W, g • z ∈ closure tile ∧ g • w ∈ closure tile := by
  obtain ⟨g, hg⟩ := exists_smul_mem_closure z
  obtain ⟨c, hc⟩ := exists_tile_point
  obtain ⟨t, ht, hmin⟩ := exists_nearest c (g • w) (S := {t : W | t • g • z = g • z}) ⟨1, one_smul _ _⟩
  have htz : t • g • z = g • z := ht
  refine ⟨t * g, by rwa [mul_smul, htz], ?_⟩
  rw [mul_smul, mem_closure_iff_side]
  intro i
  by_contra hn
  rw [not_le] at hn
  rcases ((mem_closure_iff_side _).1 hg i).eq_or_lt with h0 | h0
  · -- the wall passes through the first point: its swap would bring the second nearer to `c`
    have hfix : wallW i • g • z = g • z := by
      have e := cosh_dist_swap i (g • z) (g • z)
      rw [← h0, mul_zero, mul_zero, zero_div, add_zero, dist_self, Real.cosh_zero] at e
      by_contra hne
      exact (Real.one_lt_cosh.2 (dist_ne_zero.2 (Ne.symm hne))).ne' e
    have h1 := (dist_swap_lt_iff i c (t • g • w)).2 (mul_neg_of_pos_of_neg ((mem_tile_iff c).1 hc i) hn)
    rw [← mul_smul] at h1
    exact absurd (hmin (wallW i * t) (by show (wallW i * t) • g • z = g • z; rw [mul_smul, htz, hfix])) (not_le.2 h1)
  · have h1 := h i (t * g)
    rw [mul_smul, mul_smul, htz] at h1
    exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg h0 hn))

/-- **When there is no kink**: the orbit distance of `z` and `w` is their distance exactly when one relabelling brings both into the
closed table. -/
theorem orbDist_eq_dist_iff (z w : ℍ) :
    orbDist z w = dist z w ↔ ∃ g : W, g • z ∈ closure tile ∧ g • w ∈ closure tile := by
  constructor
  · intro h
    refine common_copy fun i g => ?_
    by_contra hn
    exact (orbDist_lt_of_straddle i g (not_le.1 hn)).ne h
  · rintro ⟨g, hz, hw⟩
    rw [← orbDist_smul_smul g g, orbDist_eq_dist hz hw, dist_smul]

/-- **The kink, exactly**: the orbit distance is strictly smaller than the distance if and only if a mirror of `W`, a wall of a copy
`g⁻¹(tile)`, lies strictly between the two points. -/
theorem orbDist_lt_iff (z w : ℍ) :
    orbDist z w < dist z w ↔ ∃ (i : Fin 3) (g : W), wallSide i (g • z) * wallSide i (g • w) < 0 := by
  refine ⟨fun h => ?_, fun ⟨i, g, h⟩ => orbDist_lt_of_straddle i g h⟩
  by_contra hn
  push Not at hn
  exact h.ne ((orbDist_eq_dist_iff z w).2 (common_copy hn))

/-- **The kink**: with `g z` and `h w` in the closed table, a wall of the copy `g⁻¹(tile)` strictly between `z` and `w` makes the distance
of the folded points strictly smaller than the true one. -/
theorem dist_fold_lt {z w : ℍ} {g h : W} (hg : g • z ∈ closure tile) (hh : h • w ∈ closure tile) (i : Fin 3)
    (hs : wallSide i (g • z) * wallSide i (g • w) < 0) : dist (g • z) (h • w) < dist z w :=
  (dist_fold hg hh).1.trans_lt (orbDist_lt_of_straddle i g hs)

/-- Two points inside two different copies of the table have a wall strictly between them. -/
theorem orbDist_lt_of_copies {z w : ℍ} {g h : W} (hg : g • z ∈ tile) (hh : h • w ∈ tile) (hne : g ≠ h) : orbDist z w < dist z w := by
  refine lt_of_le_of_ne (orbDist_le_dist z w) fun e => hne ?_
  obtain ⟨k, h1, h2⟩ := (orbDist_eq_dist_iff z w).1 e
  rw [← copy_unique hg h1, ← copy_unique hh h2]

section configuration

variable {N : ℕ}

/-- **The coupling up to an independent relabelling of each point.** -/
def orbCoupling (z : Fin N → ℍ) : ℝ := ∑ i, orbDist (z i) (z (finRotate N i)) ^ 2

/-- **The table coupling of a configuration folded point by point** is the orbit coupling of the configuration. -/
theorem coupling_fold {z : Fin N → ℍ} {g : Fin N → W} (hg : ∀ i, g i • z i ∈ closure tile) :
    coupling (fun i => g i • z i) = orbCoupling z :=
  Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dist_fold (hg i) (hg (finRotate N i))).1

theorem orbCoupling_le (z : Fin N → ℍ) : orbCoupling z ≤ coupling z :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (orbDist_nonneg _ _) (orbDist_le_dist _ _) 2

/-- **Equality of the couplings is equality on every link.** -/
theorem orbCoupling_eq_iff (z : Fin N → ℍ) :
    orbCoupling z = coupling z ↔ ∀ i, orbDist (z i) (z (finRotate N i)) = dist (z i) (z (finRotate N i)) := by
  unfold orbCoupling coupling gap
  rw [Finset.sum_eq_sum_iff_of_le fun _ _ => pow_le_pow_left₀ (orbDist_nonneg _ _) (orbDist_le_dist _ _) 2]
  exact ⟨fun h i => (pow_left_inj₀ (orbDist_nonneg _ _) dist_nonneg two_ne_zero).1 (h i (Finset.mem_univ i)),
    fun h i _ => congrArg (· ^ 2) (h i)⟩

/-- Folding point by point keeps the coupling exactly when the two ends of every link share a closed copy of the table. -/
theorem orbCoupling_eq_iff_copies (z : Fin N → ℍ) : orbCoupling z = coupling z ↔
    ∀ i, ∃ g : W, g • z i ∈ closure tile ∧ g • z (finRotate N i) ∈ closure tile := by
  rw [orbCoupling_eq_iff]
  exact forall_congr' fun i => orbDist_eq_dist_iff _ _

/-- **The table coupling is strictly smaller exactly when some link has a mirror of `W` strictly between its two ends.** -/
theorem orbCoupling_lt_iff (z : Fin N → ℍ) : orbCoupling z < coupling z ↔
    ∃ (j : Fin N) (i : Fin 3) (g : W), wallSide i (g • z j) * wallSide i (g • z (finRotate N j)) < 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (orbCoupling_le z), Ne, orbCoupling_eq_iff, not_forall]
  refine exists_congr fun j => ?_
  rw [← orbDist_lt_iff, lt_iff_le_and_ne, and_iff_right (orbDist_le_dist _ _)]

/-! ## 5. Common against separate relabelling -/

/-- **The orbit coupling does not see separate relabellings.** -/
theorem orbCoupling_smul (g : Fin N → W) (z : Fin N → ℍ) : orbCoupling (fun i => g i • z i) = orbCoupling z :=
  Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (orbDist_smul_smul _ _ _ _)

/-- **A common relabelling keeps the coupling.** -/
theorem coupling_smul (g : W) (z : Fin N → ℍ) : coupling (fun i => g • z i) = coupling z :=
  Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (dist_smul g _ _)

/-- **Among the separate relabellings the common ones are the only symmetries of the coupling.** -/
theorem coupling_symmetry_iff (g : Fin N → W) :
    (∀ z : Fin N → ℍ, coupling (fun i => g i • z i) = coupling z) ↔ ∃ h : W, ∀ i, g i = h := by
  constructor
  · intro H
    have key : ∀ i, g i = g (finRotate N i) := fun i => by
      refine Subtype.ext (Equiv.ext fun w => ?_)
      have h1 := H fun _ => w
      have h0 : coupling (fun _ : Fin N => w) = 0 := by simp [coupling, gap]
      rw [h0] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)
      exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
    cases N with
    | zero => exact ⟨1, fun i => i.elim0⟩
    | succ n =>
      refine ⟨g 0, fun i => ?_⟩
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← ih, key i.castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
  · rintro ⟨h, hh⟩ z
    simp only [hh]
    exact coupling_smul h z

/-- **Relabelling one point alone is not a symmetry**, for two points or more and every `g ≠ 1`. `ManyPoints.coupling_moved` is one instance. -/
theorem coupling_one_point_iff (hN : 2 ≤ N) (i : Fin N) (g : W) :
    (∀ z : Fin N → ℍ, coupling (Function.update z i (g • z i)) = coupling z) ↔ g = 1 := by
  classical
  constructor
  · intro H
    obtain ⟨h, hh⟩ := (coupling_symmetry_iff (Function.update (fun _ : Fin N => (1 : W)) i g)).1 fun z => by
      rw [← H z]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    obtain ⟨j, hj⟩ := exists_ne i
    have h1 := hh i
    have h2 := hh j
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hj] at h2
    rw [h1, ← h2]
  · rintro rfl z
    rw [one_smul, Function.update_eq_self]

/-- **Common against separate**: a common relabelling keeps the coupling, one point alone changes it (`coupling_moved`), and the coupling
of the configuration folded point by point sees neither. -/
theorem common_against_separate :
    (∀ (g : W) (z : Fin 2 → ℍ), coupling (fun i => g • z i) = coupling z) ∧
    (∃ (g : W) (z : Fin 2 → ℍ), coupling (Function.update z 0 (g • z 0)) ≠ coupling z) ∧
    ∀ (g : Fin 2 → W) (z : Fin 2 → ℍ), orbCoupling (fun i => g i • z i) = orbCoupling z :=
  ⟨coupling_smul, coupling_moved, orbCoupling_smul⟩

end configuration

/-! ## 6. The hole -/

section hole

variable {M a k Z₀ : ℝ}

open Polynomial in
/-- On a slice `(k² − (r − M)²)(1 − c²) = E` of constant time the equation of a wall holds for finitely many `r` only. -/
theorem finite_wall_radius (hM : M ≠ 0) (ha : a ≠ 0) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {α β γ E : ℝ} (hE : E ≠ 0)
    (hd : β ^ 2 - 4 * α * γ ≠ 0) :
    {r : ℝ | ∃ c, (k ^ 2 - (r - M) ^ 2) * (1 - c ^ 2) = E ∧ wallPoly M a α β γ c r = 0}.Finite := by
  let p : ℝ[X] := C (α + γ * E) * X ^ 4 + C (-(4 * M * α)) * X ^ 3 + C (α * (4 * M ^ 2 + 2 * a ^ 2) + 2 * γ * E * a ^ 2) * X ^ 2 +
    C (-(4 * M * a ^ 2 * α) - 2 * M * a * β * E) * X + C (α * (a ^ 2 * E + a ^ 4) + γ * E * (a ^ 4 + a ^ 2 * E))
  have hp : p ≠ 0 := by
    intro h
    have h4 : p.coeff 4 = α + γ * E := by simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h3 : p.coeff 3 = -(4 * M * α) := by simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h1 : p.coeff 1 = -(4 * M * a ^ 2 * α) - 2 * M * a * β * E := by
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [h, coeff_zero] at h4 h3 h1
    have hα : α = 0 := by
      have : α * (4 * M) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    have hγ : γ = 0 := by
      rw [hα, zero_add] at h4
      exact (mul_eq_zero.1 h4.symm).resolve_right hE
    have hβ : β = 0 := by
      rw [hα] at h1
      have : β * (2 * M * a * E) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    exact hd (by rw [hα, hβ]; ring)
  refine (p.roots.toFinset.finite_toSet).subset ?_
  rintro r ⟨c, hc, hr⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  have hD : k ^ 2 - (r - M) ^ 2 = 2 * M * r - r ^ 2 - a ^ 2 := by rw [hkM]; ring
  rw [hD] at hc
  have e : p.eval r = (2 * M * r - r ^ 2 - a ^ 2) * wallPoly M a α β γ c r := by
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, wallPoly]
    rw [← hc]
    ring
  rw [e, hr, mul_zero]

/-- **At every time the shape of a rotating hole is on a wall for countably many `Z` only**: no slice of constant time lies on the walls. -/
theorem countable_wall_slice (ha : a ≠ 0) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (t : ℝ) :
    {Z : ℝ | pt t Z ∈ badSet M a k}.Countable := by
  let R : {n : ℤ × ℤ × ℤ // n.2.1 ^ 2 - 4 * n.1 * n.2.2 = 4} → Set ℝ := fun n =>
    {r : ℝ | ∃ c, (k ^ 2 - (r - M) ^ 2) * (1 - c ^ 2) = Real.exp (-t) ^ 2 ∧ wallPoly M a n.1.1 n.1.2.1 n.1.2.2 c r = 0}
  have hR : ∀ n, (R n).Finite := fun n => finite_wall_radius hM.ne' ha hkM (by positivity) (by
    have h : ((n.1.2.1 : ℝ)) ^ 2 - 4 * n.1.1 * n.1.2.2 = 4 := by exact_mod_cast n.2
    rw [h]; norm_num)
  let f : ℝ → ℝ := fun r => √((r - M) ^ 2 * (1 - Real.exp (-t) ^ 2 / (k ^ 2 - (r - M) ^ 2)))
  have hc : (⋃ n, ⋃ r ∈ R n, ({f r, -f r} : Set ℝ)).Countable :=
    countable_iUnion fun n => (hR n).countable.biUnion fun r _ => (Set.toFinite _).countable
  refine hc.mono fun Z hZ => ?_
  obtain ⟨hw, hn⟩ := hZ
  obtain ⟨α, β, γ, hd, hf⟩ := form_of_noCopy hn
  obtain ⟨-, -, hsu, -, hst, hR0, hZ0⟩ := trig hk hw
  set r := rK M k (pt t Z) with hr
  set c := cK k (pt t Z) with hcdef
  have e1 : k ^ 2 - (r - M) ^ 2 = (k * Real.sin (uK k (pt t Z))) ^ 2 := by
    rw [hr]
    unfold rK
    linear_combination -k ^ 2 * Real.sin_sq_add_cos_sq (uK k (pt t Z))
  have e2 : (k ^ 2 - (r - M) ^ 2) * (1 - c ^ 2) = Real.exp (-t) ^ 2 := by
    rw [e1, hcdef, hV, ← mul_pow, ← hR0, pt_zero]
  have e3 : Z = (r - M) * c := by
    rw [pt_one] at hZ0
    rw [hZ0, hr, hcdef]
    unfold rK cK
    ring
  have hD : 0 < k ^ 2 - (r - M) ^ 2 := by rw [e1]; positivity
  have hmem : r ∈ R ⟨(α, β, γ), hd⟩ := by
    refine ⟨c, e2, ?_⟩
    have hF := (gff_pos a hM hk hw).ne'
    rw [holeShape_normSq a hM hk hkM hw, holeShape_re, kerrQ] at hf
    show wallPoly M a α β γ c r = 0
    rw [wallPoly_eq _ _ _ _ _ _ _ (sig_pos a hM hk hw).ne']
    have : (α : ℝ) * gtt M a r c + β * gtf M a r c + γ * gff M a r c = 0 := by
      field_simp at hf
      linarith
    rw [this, zero_mul]
  refine mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨r, hmem, ?_⟩⟩
  have e4 : f r = |Z| := by
    show √((r - M) ^ 2 * (1 - Real.exp (-t) ^ 2 / (k ^ 2 - (r - M) ^ 2))) = |Z|
    rw [← e2, mul_div_cancel_left₀ _ hD.ne', ← Real.sqrt_sq_eq_abs, e3]
    congr 1
    ring
  rw [e4]
  rcases abs_choice Z with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg]; rfl)

theorem continuous_pt (Z : ℝ) : Continuous fun t : ℝ => pt t Z := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_const

/-- **Neighbouring points of a rotating hole with `Ω₊` irrational fall into different copies of the table, after every time and as near to
each other and to `Z₀` as one likes.** For every `T` and `δ > 0` there are a time `t > T` and points `Z₁ ≠ Z₂` within `δ` of `Z₀` whose shapes at
the time `t` lie inside two different copies; the distance of their folded images is the orbit distance and is strictly smaller than the
distance of the shapes. -/
theorem neighbours_in_different_copies (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k)
    (hirr : Irrational (omp M a)) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (t Z₁ Z₂ : ℝ) (g₁ g₂ : W), T < t ∧ Z₁ ≠ Z₂ ∧
      |Z₁ - Z₀| < δ ∧ |Z₂ - Z₀| < δ ∧ pt t Z₁ ∈ wedge k ∧ pt t Z₂ ∈ wedge k ∧ g₁ ≠ g₂ ∧
      g₁ • holeShape M a k (pt t Z₁) ∈ tile ∧ g₂ • holeShape M a k (pt t Z₂) ∈ tile ∧
      dist (g₁ • holeShape M a k (pt t Z₁)) (g₂ • holeShape M a k (pt t Z₂)) =
        orbDist (holeShape M a k (pt t Z₁)) (holeShape M a k (pt t Z₂)) ∧
      orbDist (holeShape M a k (pt t Z₁)) (holeShape M a k (pt t Z₂)) <
        dist (holeShape M a k (pt t Z₁)) (holeShape M a k (pt t Z₂)) := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hirr ⟨0, by simp [omp]⟩
  set η := min δ ((k - |Z₀|) / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  have hη1 : η ≤ (k - |Z₀|) / 2 := min_le_right _ _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((Real.tendsto_exp_neg_atTop_nhds_zero).eventually
    (gt_mem_nhds (show (0 : ℝ) < (k - |Z₀|) / 2 by linarith)))
  have hw : ∀ t, max T T₁ < t → ∀ Z, |Z - Z₀| < η → pt t Z ∈ wedge k := fun t ht Z hZη => by
    have h1 := hT₁ t ((le_max_right _ _).trans ht.le)
    have h2 := abs_lt.1 hZη
    have h3 := abs_le.1 (le_refl |Z₀|)
    constructor
    · rw [pt_zero, pt_one]; linarith [h2.1, h3.1]
    · rw [pt_zero, pt_one]; linarith [h2.2, h3.2]
  by_contra hcon
  -- otherwise at each time all the points near `Z₀` inside a copy are inside the same copy
  have H : ∀ t, max T T₁ < t → ∀ Z₁ Z₂, |Z₁ - Z₀| < η → |Z₂ - Z₀| < η → ∀ g₁ g₂ : W, g₁ • holeShape M a k (pt t Z₁) ∈ tile →
      g₂ • holeShape M a k (pt t Z₂) ∈ tile → g₁ = g₂ := by
    intro t ht Z₁ Z₂ h1 h2 g₁ g₂ hg₁ hg₂
    by_contra hne
    refine hcon ⟨t, Z₁, Z₂, g₁, g₂, (le_max_left _ _).trans_lt ht, ?_, h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _),
      hw t ht _ h1, hw t ht _ h2, hne, hg₁, hg₂, (dist_fold (subset_closure hg₁) (subset_closure hg₂)).1,
      orbDist_lt_of_copies hg₁ hg₂ hne⟩
    rintro rfl
    exact hne (copy_unique hg₂ (subset_closure hg₁))
  have hdense : ∀ {C : Set ℝ}, C.Countable → ∃ Z, |Z - Z₀| < η ∧ Z ∉ C := fun {C} hC => by
    obtain ⟨Z, hZ1, hZ2⟩ := (hC.dense_compl ℝ).exists_mem_open Metric.isOpen_ball ⟨Z₀, Metric.mem_ball_self hη0⟩
    exact ⟨Z, by rwa [Metric.mem_ball, Real.dist_eq] at hZ2, hZ1⟩
  have hgood : ∀ t, max T T₁ < t → ∀ Z, |Z - Z₀| < η → pt t Z ∉ badSet M a k → ∃ g : W, g • holeShape M a k (pt t Z) ∈ tile := by
    intro t ht Z hZη hb
    by_contra h
    push Not at h
    exact hb ⟨hw t ht Z hZη, h⟩
  let G : W → ℝ → Prop := fun g t => ∃ Z, |Z - Z₀| < η ∧ g • holeShape M a k (pt t Z) ∈ tile
  have hG1 : ∀ t, max T T₁ < t → ∃ g, G g t := fun t ht => by
    obtain ⟨Z, h1, h2⟩ := hdense (countable_wall_slice ha hM hk hkM t)
    obtain ⟨g, hg⟩ := hgood t ht Z h1 h2
    exact ⟨g, Z, h1, hg⟩
  have hG2 : ∀ t, max T T₁ < t → ∀ g g', G g t → G g' t → g = g' := by
    rintro t ht g g' ⟨Z, h1, h2⟩ ⟨Z', h1', h2'⟩
    exact H t ht Z Z' h1 h1' g g' h2 h2'
  have hG3 : ∀ t, max T T₁ < t → ∀ g, G g t → ∀ᶠ s in 𝓝 t, G g s := by
    rintro t ht g ⟨Z, h1, h2⟩
    filter_upwards [(continuous_pt Z).continuousAt.preimage_mem_nhds
      ((isOpen_copy a hM hk g).mem_nhds ⟨hw t ht Z h1, h2⟩)] with s hs
    exact ⟨Z, h1, hs.2⟩
  obtain ⟨g, hg⟩ := hG1 (max T T₁ + 1) (by linarith)
  have key : ∀ t ∈ Ioi (max T T₁), G g t := by
    intro t ht
    have h := isPreconnected_Ioi.induction₂ (s := Ioi (max T T₁)) (fun x y => ∀ g : W, G g x → G g y) (fun x hx => ?_)
      (fun x y z _ _ _ hxy hyz g hg => hyz g (hxy g hg)) (fun x y hx hy hxy g hg => ?_)
      (show max T T₁ + 1 ∈ Ioi (max T T₁) by simp) ht
    · exact h g hg
    · obtain ⟨g₀, h₀⟩ := hG1 x hx
      filter_upwards [nhdsWithin_le_nhds (hG3 x hx g₀ h₀)] with y hy g hg
      rwa [hG2 x hx g g₀ hg h₀]
    · obtain ⟨g₀, h₀⟩ := hG1 x hx
      rwa [hG2 y hy g g₀ hg (hxy g₀ h₀)]
  -- one `Z` that is on no wall at the times `max T T₁ + 1 + n`
  obtain ⟨Z, h1, h2⟩ := hdense (countable_iUnion fun n : ℕ => countable_wall_slice ha hM hk hkM (max T T₁ + 1 + n))
  have hn : ∀ n : ℕ, g • holeShape M a k (pt (max T T₁ + 1 + n) Z) ∈ tile := fun n => by
    have ht : max T T₁ < max T T₁ + 1 + n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    obtain ⟨g', hg'⟩ := hgood _ ht Z h1 fun hb => h2 (mem_iUnion.2 ⟨n, hb⟩)
    rwa [hG2 _ ht g g' (key _ ht) ⟨Z, h1, hg'⟩]
  have hZk : |Z| < k := by
    have h3 := abs_sub_abs_le_abs_sub Z Z₀
    linarith
  have hlim : Tendsto (fun n : ℕ => max T T₁ + 1 + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨n, h⟩ := (hlim.eventually (leaves_every_copy hM hk hkM hZk hirr g)).exists
  exact h (hn n)

/-- **The hole of a prime**: `M = (p + 1)/4`, `a = √p/2`, `k = (p − 1)/4`, and `|Z₀| < k`. After every time, as near to `Z₀` as one likes, two of
its points have shapes inside two different copies of the table, whose folded images are strictly nearer to each other than the shapes. -/
theorem rung_neighbours_in_different_copies {p : ℕ} (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t Z₁ Z₂ : ℝ) (g₁ g₂ : W), T < t ∧ Z₁ ≠ Z₂ ∧ |Z₁ - Z₀| < δ ∧ |Z₂ - Z₀| < δ ∧
      pt t Z₁ ∈ wedge (((p : ℝ) - 1) / 4) ∧ pt t Z₂ ∈ wedge (((p : ℝ) - 1) / 4) ∧ g₁ ≠ g₂ ∧
      g₁ • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₁) ∈ tile ∧
      g₂ • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₂) ∈ tile ∧
      dist (g₁ • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₁))
          (g₂ • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₂)) =
        orbDist (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₁))
          (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₂)) ∧
      orbDist (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₁))
          (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₂)) <
        dist (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₁))
          (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₂)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact neighbours_in_different_copies (by positivity) (by linarith) (rung_k h1).1 hZ (rung_omp_irrational hp) T hδ

end hole

end RH.GravityLaw.RelabelDistance
