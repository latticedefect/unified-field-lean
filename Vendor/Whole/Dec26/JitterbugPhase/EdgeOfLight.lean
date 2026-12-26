import Vendor.Whole.Dec26.JitterbugPhase.ThreeCopies

/-!
# The edge of light on the lattice of the cells

Tom, 2026-12-26: "Push and chase": "works out one copy's strength on our cells' lattice".

Light on a lattice stops being light where its magnetic loops can no longer be held off: a loop that goes on in `w` ways at each step and pays the price `c` for it. The lattice of the jitterbug's cells in four dimensions is `D₄`, the type of `Gr(3, 6)`.

**Proved.**
* **`edge_rule`**: the sum over loops is finite exactly when `log w < c`. `breaks_is_edge`: the break at `α = 1/3` on the level-167 graph is the same rule with three ways.
* `corners_count`: 32 triangles for each point of `D₄`. **`triangles_even`**: they see every direction of a field alike, and give `1/e² = 2β` where the cubic lattice gives `β`.
* `oneCopy_eq`: so with the price `2π²βv` of a step, `v` the step's own energy, one copy has `1/α = 4 log w/(πv)` at the edge.

**Computed, not proved** (outside Lean). `v` is the mean of the inverse of the lattice's own operator on closed magnetic loops, and `w` the ways to go on without turning back. On the cubic lattice this is the estimate of Banks, Myerson and Kogut (1977).

| lattice | `v` | `w` | edge `β` | known |
|---|---|---|---|---|
| cubic, three dimensions, spins | `0.2527` | `5` | `0.323` | `0.333` |
| face-centred, three dimensions, spins | `0.3836` | `√21` | `0.201` | about `0.220` |
| cubic, four dimensions, light | `0.1549` | `7` | `0.636` | about `0.63` to `0.64` |
| **`D₄`, light** | `0.3633` | `15` | `0.378` | not known |

The last is `1/α = 9.49` for one copy. Six copies (`hard_six`) are `56.9`; the measured hypercharge, run to Planck's scale with the known particles, is `55.5`, which asks for `9.25`.

**Why this is not yet a derivation.**
* The rule was low by one to nine parts in a hundred on the lattices where the edge is known, so six copies are `57` to `62`.
* It is the strength put in at the edge. What is seen from far away is weaker or stronger by the loops that are there: on the cubic lattice published simulations have `α` between `0.15` and `0.20` at the edge where `0.12` is put in. The same shift here would give `35` to `47`, and the agreement would be gone.
* The unit of charge is chosen: the positron's hypercharge, as in hep-ph/9607278. The quark's would change it by `36`.
* The weak charge's `49.5`, the other half of `α`, is the measured one.
* With `14` ways in place of `15` the number would be `9.25`. There is no reason for `14`.

What is not here: the strength seen from far away on `D₄`; the edge itself as a theorem; the weak charge.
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

/-! ## One copy -/

/-- `1/α` of one copy at the edge: `4π · 2β` with the price `2π²βv` of one step of a magnetic loop equal to the logarithm of its ways. -/
def oneCopy (w v : ℝ) : ℝ := 4 * log w / (π * v)

theorem oneCopy_eq {w v : ℝ} (hv : 0 < v) (β : ℝ) (h : 2 * π ^ 2 * β * v = log w) : 4 * π * (2 * β) = oneCopy w v := by
  have := pi_pos.ne'
  rw [oneCopy, ← h]; field_simp

end RH.JitterbugPhase
