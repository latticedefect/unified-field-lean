import Vendor.Whole.Dec29.DefectJoin.TreeChain

/-!
# Popa–Zagier's tiling on one triangulation: the defect sits on the polygon's sides

**What the tree had**, used by name: Popa–Zagier's cone identity `cone_step` (`κ⁺(γ) = wt(γ) + wt(γS) + κ⁺(γT) + κ⁺(γT')`),
`le_of_kPlus_ne_zero` (a cone `C(γ)` that contains `(x, y)` has `c, d ≤ y`), `kPlus_rootU` (the root cone is the strip
`0 ≤ x ≤ y − 1`, weight `12` inside and `6` on its two edges), `pzCoset` (`N12 p r = 12`), `sum_N12`,
`hurwitz12_eq_two_mul_hurMinus12`, `khPrime`; and the chain of a triangulation (`TreeChain.lean`).

* **`chain_cone`**: for every triangulation `T` hung below a node `γ` of `T⁺` and every point `(x, y)`,
  `κ⁺(γ) = Σ_{triangles ν of T} (wt(ν) + wt(νS)) + Σ_{sides s of T} κ⁺(s)`. Popa–Zagier's identity summed along the polygon:
  the cone of the top is filled by the polygon's triangles and the cones standing on its sides.
* **`chain_closes`**: inside the strip (`0 < x < y − 1`) the triangles and the side cones carry exactly the full weight `12`.
  Every interior point closes; what the triangles of the polygon lack at a point is carried by the cones on its sides.
* **`chain_cover`**: if every side of `T` is *deep* at `y` (its bottom row has an entry `> y`), the side cones vanish at height
  `y` and the polygon's triangles alone carry `κ⁺(γ)`.
* `deepTri`, **`deepTri_deep`**, **`exists_deep`**: a deep triangulation exists for every height.
* **`chain_coset`**: for every prime `p ≥ 5`, `r < p` and every triangulation deep at `p`,
  `N12 p r = Σ_{ν ∈ T} (wt(ν) + wt(νS))(r, p) + 6[r = 0] + 6[r = p − 1]` (and so `= 12`).
* **`chain_hurwitz`**: `Σ_{t² < 4p} 12 H(4p − t²)` is twice the sum over the `p` points `(r, p)` of the Popa–Zagier weights of
  the triangles of one finite polygon, with the strip's two edge terms. The Kronecker–Hurwitz class number relation is the angle
  count of one deep triangulation of the amplituhedron.

**What it teaches.** `sum_TP_wt` is the limit of polygons: at height `p` a finite triangulation already holds the whole weight,
and which one does not matter, as long as its sides are past `p`. The weight a shallow polygon misses is exactly the weight of
the cones on its sides: the defect lives on the boundary, as the lens defect `6 − n` of `total_power` lives on the corners.

**Triviality check.** `chain_cone` is `cone_step` telescoped along a tree that is not `T⁺`'s box (any shape of polygon), with the
sides kept as remainders; `chain_cover` needs `le_of_kPlus_ne_zero` and the positivity of every side (`inTP_of_mem_sideQuads`).
`chain_coset` and `chain_hurwitz` use `pzCoset`; what is new is that the sum runs over one polygon's triangles.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectJoin

open RH.DeuringCount RH.PositiveGeometry RH.LefschetzTau RH.WeilES

/-- The Popa–Zagier weight of the triangles of `T` below `γ` at `(x, y)`: `Σ_ν (wt(ν) + wt(νS))`. -/
def chainWt (x y : ℤ) (T : Tri) (γ : Quad) : ℕ := ((nodes T γ).map fun ν => wt x y ν + wt x y (mulS ν)).sum

/-- The weight of the cones standing on the sides of `T` at `(x, y)`. -/
def sideWt (x y : ℤ) (T : Tri) (γ : Quad) : ℕ := ((sideQuads T γ).map (kPlus x y)).sum

/-- **Popa–Zagier's cone identity summed along a triangulation**: the cone of the top node is the polygon's triangles and the
cones on its sides. -/
theorem chain_cone (x y : ℤ) : ∀ (T : Tri) (γ : Quad), (∀ ν ∈ nodes T γ, 1 ≤ ν.2.2.1 ∧ 1 ≤ ν.2.2.2) →
    kPlus x y γ = chainWt x y T γ + sideWt x y T γ
  | .side, γ, _ => by simp [chainWt, sideWt, nodes, sideQuads]
  | .tri l r, γ, h => by
    have hγ := h γ (by simp [nodes])
    have hl := chain_cone x y l (mulT γ) fun ν hν => h ν (by simp [nodes, hν])
    have hr := chain_cone x y r (mulT' γ) fun ν hν => h ν (by simp [nodes, hν])
    rw [cone_step x y γ hγ.1 hγ.2, hl, hr]
    simp only [chainWt, sideWt, nodes, sideQuads, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    ring

/-- The same below any node of `T⁺`. -/
theorem chain_cone_TP (x y : ℤ) (T : Tri) {γ : Quad} (hγ : inTP γ) :
    kPlus x y γ = chainWt x y T γ + sideWt x y T γ :=
  chain_cone x y T γ fun ν hν => ⟨(inTP_of_mem_nodes T γ hγ ν hν).2.1, (inTP_of_mem_nodes T γ hγ ν hν).2.2.1⟩

/-- **Every point inside the strip closes**: below the root `U`, the polygon's triangles and the cones on its sides carry the
full weight `12` at every `(x, y)` with `0 < x < y − 1`. -/
theorem chain_closes (T : Tri) {x y : ℤ} (hx0 : 0 < x) (hx1 : x < y - 1) :
    chainWt x y T rootU + sideWt x y T rootU = 12 := by
  rw [← chain_cone_TP x y T inTP_rootU]
  have h := kPlus_rootU x y (by omega) hx0.le hx1.le
  rw [if_neg (by omega), if_neg (by omega)] at h
  omega

/-- A side whose bottom row has an entry above `y`. -/
def Deep (y : ℤ) (s : Quad) : Prop := y < s.2.2.1 ∨ y < s.2.2.2

/-- **A polygon whose sides are deep at `y` carries the whole cone at height `y` with its triangles alone.** -/
theorem chain_cover (x y : ℤ) (T : Tri) {γ : Quad} (hγ : inTP γ) (hT : ∀ s ∈ sideQuads T γ, Deep y s) :
    kPlus x y γ = chainWt x y T γ := by
  rw [chain_cone_TP x y T hγ]
  have : sideWt x y T γ = 0 := by
    unfold sideWt
    refine List.sum_eq_zero fun k hk => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
    by_contra hne
    have hb := le_of_kPlus_ne_zero x y (inTP_of_mem_sideQuads T γ hγ s hs) hne
    rcases hT s hs with h | h <;> omega
  rw [this, add_zero]

/-- Refine every side until its bottom row has an entry above `y` (with `k` steps of fuel). -/
def deepTri (y : ℤ) : ℕ → Quad → Tri
  | 0, _ => .side
  | k + 1, γ => if y < γ.2.2.1 ∨ y < γ.2.2.2 then .side else .tri (deepTri y k (mulT γ)) (deepTri y k (mulT' γ))

/-- **With enough fuel every side of `deepTri` is deep.** -/
theorem deepTri_deep (y : ℤ) : ∀ (k : ℕ) (γ : Quad), 1 ≤ γ.2.2.1 → 1 ≤ γ.2.2.2 → 2 * y < γ.2.2.1 + γ.2.2.2 + k →
    ∀ s ∈ sideQuads (deepTri y k γ) γ, Deep y s
  | 0, γ, _, _, h, s, hs => by
    simp only [deepTri, sideQuads, List.mem_singleton] at hs
    subst hs
    unfold Deep
    push_cast at h
    omega
  | k + 1, γ, hc, hd, h, s, hs => by
    simp only [deepTri] at hs
    split_ifs at hs with hγ
    · simp only [sideQuads, List.mem_singleton] at hs
      subst hs
      exact hγ
    · rw [sideQuads, List.mem_append] at hs
      rcases hs with hs | hs
      · refine deepTri_deep y k (mulT γ) hc ?_ ?_ s hs
        · show 1 ≤ γ.2.2.1 + γ.2.2.2; omega
        · show 2 * y < γ.2.2.1 + (γ.2.2.1 + γ.2.2.2) + k; push_cast at h; omega
      · refine deepTri_deep y k (mulT' γ) ?_ hd ?_ s hs
        · show 1 ≤ γ.2.2.1 + γ.2.2.2; omega
        · show 2 * y < γ.2.2.1 + γ.2.2.2 + γ.2.2.2 + k; push_cast at h; omega

/-- **Deep triangulations exist at every height**, hung below the root `U`. -/
theorem exists_deep (y : ℤ) : ∃ T : Tri, ∀ s ∈ sideQuads T rootU, Deep y s := by
  refine ⟨deepTri y (2 * y).toNat rootU, deepTri_deep y _ rootU (by simp [rootU]) (by simp [rootU]) ?_⟩
  simp only [rootU]
  omega

/-- **One deep triangulation holds the whole coset weight**: for every prime `p ≥ 5`, `r < p` and every triangulation whose
sides are deep at `p`, `N12 p r` is the weight of its triangles at `(r, p)` plus the strip's two edge terms. -/
theorem chain_coset {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {r : ℕ} (hr : r < p) (T : Tri)
    (hT : ∀ s ∈ sideQuads T rootU, Deep p s) :
    N12 p r = chainWt r p T rootU + (if r = 0 then 6 else 0) + (if r = p - 1 then 6 else 0) := by
  rw [pzCoset hp h5 r hr, ← chain_cover (r : ℤ) p T inTP_rootU hT]
  have h := kPlus_rootU (r : ℤ) p (by omega) (by positivity) (by omega)
  have c0 : ((r : ℤ) = 0) ↔ r = 0 := by omega
  have c1 : ((r : ℤ) = p - 1) ↔ r = p - 1 := by omega
  simp only [c0, c1] at h
  omega

/-- And so the triangles of any deep polygon carry `12` at `(r, p)`, less `6` on each edge of the strip. -/
theorem chain_coset_twelve {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {r : ℕ} (hr : r < p) (T : Tri)
    (hT : ∀ s ∈ sideQuads T rootU, Deep p s) :
    chainWt r p T rootU + (if r = 0 then 6 else 0) + (if r = p - 1 then 6 else 0) = 12 := by
  rw [← chain_coset hp h5 hr T hT, pzCoset hp h5 r hr]

/-- **The Kronecker–Hurwitz sum is the angle count of one deep polygon**: `Σ_{t² < 4p} 12 H(4p − t²)` is twice the sum over
`r < p` of the Popa–Zagier weights of the polygon's triangles at `(r, p)`, with the strip's edge terms. -/
theorem chain_hurwitz {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (T : Tri) (hT : ∀ s ∈ sideQuads T rootU, Deep p s) :
    ((hasseRange p).map fun t => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat).sum =
      2 * ∑ r ∈ Finset.range p, (chainWt r p T rootU + (if r = 0 then 6 else 0) + (if r = p - 1 then 6 else 0)) := by
  have e : (fun t : ℤ => RH.Gross23.hurwitz12 (4 * p - t ^ 2).toNat) = fun t => 2 * hurMinus12 (4 * p - t ^ 2).toNat :=
    funext fun t => hurwitz12_eq_two_mul_hurMinus12 _
  rw [e, List.sum_map_mul_left, ← sum_N12 hp h5]
  congr 1
  exact Finset.sum_congr rfl fun r hr => chain_coset hp h5 (Finset.mem_range.1 hr) T hT

end RH.DefectJoin
