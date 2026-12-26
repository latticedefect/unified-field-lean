import Vendor.Whole.Dec26.JitterbugPhase.ThreeCopies

/-!
# The edge of light on the glued cells, and that the glue does not fix the strength

Tom, 2026-12-26: "works out one copy's strength on our cells' lattice"; "we don't have a pure cubic lattice what are you doing"; "aren't we glued"; "isnt the glue the flux".

**Does the glue fix the strength of light? No.** The glue says which charges and fluxes go together, and that does not change when every price is multiplied by one number. Only one thing here fixes a number: to ask that a unit of glue, a charge, has the same price as a unit of
flux. Then the area of light's torus is `π` (`RH.RunningElectron.balance`) and `α = 1/(2N)` for `N` plaquettes (`balance_alpha`): for one plaquette `α = 1/2`, so `1/α = 2` for one copy and `12` for six. The measured hypercharge at Planck's scale is `55.5`. So that is not what nature does.

**Proved.**
* **`edge_rule`**: magnetic loops that go on in `w` ways at each step and pay the price `c` for it have a finite sum exactly when `log w < c`. `breaks_is_edge`: the break at `α = 1/3` on the level-167 graph is the same rule.
* `corners_count`: 32 triangles for each point of `D₄`, the cells' lattice in four dimensions. **`triangles_even`**: they see every direction of a field alike, and give `1/e² = 2β`.
* `oneCopy_eq`: with the price `2π²βv` of a step one copy has `1/α = 4 log w/(πv)` at the edge.
* **`glued_split`**: with the cells glued at rest every magnetic charge of the three copies splits into two others in four ways. At the octahedron, where the copies do not mix, none does.

**Computed, not proved** (outside Lean), for one copy on `D₄`: `v = 0.3633`, `w = 15`.
* Without the glue: `1/α = 9.49`, six copies `56.9`.
* With the glue, letting a charge split round the smallest loop: `1/α = 10.7`, six copies `64`.

The first is near the measured `55.5`, the second is not, and the glued one is ours. The splitting is not a small correction (its weight is `0.41`), so neither number is under control, and the nearness of the first is no evidence. The rule itself was one to nine parts in a hundred low on three lattices where
the edge is known. The strength seen from far away at the edge is not known on this lattice.

What is not here: a value for `α`, or a reason for one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real Finset

/-! ## Ways against price -/

/-- **The edge**: loops that can go on in `w` ways at each step and pay the price `c` for it have a finite sum exactly when the price is more than the logarithm of the ways. -/
theorem edge_rule {w : ℝ} (hw : 0 < w) (c : ℝ) : (Summable fun n : ℕ => w ^ n * exp (-c * n)) ↔ log w < c := by
  have e : (fun n : ℕ => w ^ n * exp (-c * n)) = fun n : ℕ => (w * exp (-c)) ^ n := by
    funext n; rw [mul_pow, ← exp_nat_mul]; congr 2; ring
  rw [e, summable_geometric_iff_norm_lt_one, norm_of_nonneg (by positivity)]
  constructor
  · intro h
    have h1 := log_lt_log (by positivity) h
    rw [log_mul hw.ne' (exp_pos _).ne', log_exp, log_one] at h1; linarith
  · intro h
    have h1 := exp_lt_exp.2 h
    rw [exp_log hw] at h1
    calc w * exp (-c) < exp c * exp (-c) := mul_lt_mul_of_pos_right h1 (exp_pos _)
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- The break of the walks at `α = 1/3` (`breaks`) is the same rule: three ways, and `α` the price's weight. -/
theorem breaks_is_edge {α : ℝ} (hα : 0 < α) : (Summable fun n : ℕ => (3 : ℝ) ^ n * exp (-(-log α) * n)) ↔ α < 1 / 3 := by
  rw [edge_rule three_pos]
  constructor
  · intro h
    have h1 := exp_lt_exp.2 (show log α < -log 3 by linarith)
    rwa [exp_log hα, exp_neg, exp_log three_pos, ← one_div] at h1
  · intro h
    have h1 := log_lt_log hα h
    rw [one_div, log_inv] at h1; linarith

/-! ## The triangles of the lattice `D₄` -/

/-- The 24 nearest points of `D₄`, the lattice of the cells in four dimensions. -/
def near : List (Fin 4 → ℤ) :=
  [![1, 1, 0, 0], ![1, -1, 0, 0], ![-1, 1, 0, 0], ![-1, -1, 0, 0], ![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1],
   ![0, 1, 1, 0], ![0, 1, -1, 0], ![0, -1, 1, 0], ![0, -1, -1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, -1, 0, 1], ![0, -1, 0, -1], ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1]]

/-- The six planes of four dimensions. -/
def plane : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The part of the corner `a, b` in the plane `i`, twice the triangle's. -/
def part (i : Fin 6) (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ℤ := p.1 (plane i).1 * p.2 (plane i).2 - p.1 (plane i).2 * p.2 (plane i).1

/-- The corners of the triangles at a point: two nearest points that are nearest to each other. -/
def corners : List ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := (near.product near).filter fun p => p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * p.2 3 = 1

/-- There are 192 corners with their order, so `192/6 = 32` triangles for each point: each has three corners and two orders. -/
theorem corners_count : corners.length = 192 ∧ 192 / 6 = 32 := by decide +kernel

theorem corners_even : ∀ i j : Fin 6, (corners.map fun p => part i p * part j p).sum = if i = j then 96 else 0 := by decide +kernel

/-- **The triangles of `D₄` see every direction of a field alike**: the sum of the squared fluxes through the triangles of one point is four times the squared field, for every field. A cubic lattice has once the squared field for a volume of one, here it is a volume of two, so the strength of light is
`1/e² = 2β` and not `β`. -/
theorem triangles_even (F : Fin 6 → ℝ) : (corners.map fun p => (1 / 2 * ∑ i, F i * (part i p : ℝ)) ^ 2).sum / 6 = 4 * ∑ i, F i ^ 2 := by
  have key : ∀ L : List ((Fin 4 → ℤ) × (Fin 4 → ℤ)), (L.map fun p => (1 / 2 * ∑ i, F i * (part i p : ℝ)) ^ 2).sum = 1 / 4 * ∑ i, ∑ j, F i * F j * (((L.map fun p => part i p * part j p).sum : ℤ) : ℝ) := fun L => by
    induction L with
    | nil => simp
    | cons p L ih =>
      have e : (1 / 2 * ∑ i, F i * (part i p : ℝ)) ^ 2 = 1 / 4 * ∑ i, ∑ j, F i * F j * ((part i p * part j p : ℤ) : ℝ) := by
        rw [mul_pow, sq (∑ i, F i * (part i p : ℝ)), Finset.sum_mul_sum]
        congr 1
        · norm_num
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [List.map_cons, List.sum_cons, ih, e, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.map_cons, List.sum_cons]; push_cast; ring
  rw [key]
  have h : ∀ i, ∑ j, F i * F j * (((corners.map fun p => part i p * part j p).sum : ℤ) : ℝ) = 96 * F i ^ 2 := fun i => by
    rw [Finset.sum_eq_single i]
    · rw [corners_even, if_pos rfl]; push_cast; ring
    · intro j _ hj; rw [corners_even, if_neg (Ne.symm hj)]; simp
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum]; ring

/-! ## The glue -/

/-- The magnetic charges of three copies of light with the cells at rest: the twelve contacts. -/
def restCharges : List (Fin 3 → ℤ) := [![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

/-- And at the octahedron, where the copies do not mix: the six directions. -/
def octaCharges : List (Fin 3 → ℤ) := [![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- **Glued at rest every charge splits into two others in four ways**; at the octahedron none splits. -/
theorem glued_split : (∀ m ∈ restCharges, ((restCharges.product restCharges).filter fun p => p.1 + p.2 = m).length = 4) ∧
    ∀ m ∈ octaCharges, ((octaCharges.product octaCharges).filter fun p => p.1 + p.2 = m).length = 0 := by decide +kernel

/-! ## One copy -/

/-- `1/α` of one copy at the edge: `4π · 2β` with the price `2π²βv` of one step of a magnetic loop equal to the logarithm of its ways. -/
def oneCopy (w v : ℝ) : ℝ := 4 * log w / (π * v)

theorem oneCopy_eq {w v : ℝ} (hv : 0 < v) (β : ℝ) (h : 2 * π ^ 2 * β * v = log w) : 4 * π * (2 * β) = oneCopy w v := by
  have := pi_pos.ne'
  rw [oneCopy, ← h]; field_simp

end RH.JitterbugPhase
