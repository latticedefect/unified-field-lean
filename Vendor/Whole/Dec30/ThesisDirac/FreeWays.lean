import Vendor.Whole.Dec30.ThesisDirac.WayPhases

/-!
# The curvature of a way: what the 24 ways measure that no moving of the cells can change

Tom, 2026-12-30: "Free the coordinates / I look for the freedom of coordinates on the ways that Einstein's equation needs". Twenty-seventh file of the folder. `WaysField.lean` ends on it: no positive cost bends light enough. Einstein's own is not positive, and it is the one that the freedom of coordinates leaves, which the action on the ways has not.

**Where it was.** Tom's `gr_derivation.md` (chapter 11, part IV) lists as open "the rank-2 metric tensor g_μν(x) with diffeomorphism covariance", and "the nonlinear Einstein tensor". Chapter 4 reports, from Turok's slides, the Ward identity of the coordinates as what restricts a Lagrangian. In Lean the tree has the freedom for weak fields in smooth space (`RH.GravityLaw.Linearised`, `linRicci_symGrad`). New here: the same on the lattice, exactly.

* **`moved`**: what moving the cells does to the ways, to first order. If the site `x` goes to `x + ξ x`, the square of the length of the way `v` changes by `2 v·(ξ(x+v) − ξ(x))`. The rest of the true change, `|ξ(x+v) − ξ(x)|²`, is left out.
* **`wayCurv`**: the curvature of a way. Each way makes a triangle with 16 ways, 8 at either end, and stands opposite to 12 in a tetrahedron of ways (`way_counts`: the 8 at one end, and the 12, each met twice). Take the way twice, less half of the 16, plus half of the 12.
* **`wayCurv_blind`**, **`wayCurv_free`**: no `moved ξ` changes it, however rough `ξ` is.
* **`wayCurv_kept`**: Bianchi's identity, exactly on the lattice. For any numbers on the ways, the same for a way and its reverse, the curvatures of the 24 ways of a site, each along its way, add up to nothing.
* **`weights_of_metric`**: the weights of the ways for a metric `1 + h`, if they are to make the volume times the inverse coframe: up to a number of the site the logarithm of a weight is `−¾` of the change of the square of the length. A longer way weighs less.

**What it teaches.** The ways are the edges of a lattice of triangles and tetrahedra, and what their lengths say beyond where the cells are is a curvature. It is made of the way itself and of what it shares a triangle or a tetrahedron with, the same rule seen from either side (`rule_symm`), and so what no move can change and what adds up to nothing at every site are one fact read twice. The freedom belongs to this curvature. The spread of `NearSites.lean` has it not: it sees a move of the cells.

**Triviality check.** `wayCurv_blind` is a balance at each of ten sites, `wayCurv_kept` the same rule read the other way. That there is such a rule, with one ring of neighbours and three small numbers, is the content; it is decided over the 24 ways. For simplicial lattices the like is known: Regge's action to second order is blind to moving the vertices and tends to Einstein's (Regge 1961; Roček and Williams 1981). On this lattice the rule is Regge's (computed, exact to the last digit): cut each 16-cell of the lattice along one diagonal into eight simplices, and the second order of `Σ area × deficit` in the squares of the lengths is `−¼` of this rule, whatever diagonals are taken, and the diagonals drop out. An earlier version of this header said that it is not Regge's; that was wrong. The same operator, by numbers, is in R. Kulkarni's preprints on Regge's calculus on this lattice (2026, not reviewed).
**Put in:** that the numbers on the ways are read as lengths, and Regge's rule for them: larger rules that are blind as well exist (computed, `WaysRicci.lean`).

What is not here: the same for large curvature, where lengths do not add up linearly.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Moving the cells -/

/-- **What moving the cells does to the ways**: if every site `x` is moved by `ξ x`, the square of the length of the way `v` from `x` changes, to first order and up to the factor 2, by `v·(ξ(x+v) − ξ(x))`. -/
def moved (ξ : (Fin 4 → ℤ) → Fin 4 → ℝ) (x v : Fin 4 → ℤ) : ℝ := ∑ μ, (v μ : ℝ) * (ξ (x + v) μ - ξ x μ)

/-- `v·w` for two ways. Two ways are side by side, their ends joined by a way, if it is 1. -/
def gram (v w : Fin 4 → ℤ) : ℤ := ∑ i, v i * w i

/-- Four times the weight of the way `w` from the same site in the curvature of the way `v`: 8 for itself, `−2` for the 8 side by side. -/
def spoke (v w : Fin 4 → ℤ) : ℤ := (if w = v then 8 else 0) - (if gram v w = 1 then 2 else 0)

/-- Four times the weight of the way from `x + p` to `x + q`: 1 if both are side by side with `v` (each such way is met twice), `−2` if it ends at `x + v`. -/
def rim (v : Fin 4 → ℤ) (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) : ℤ := (if gram v p.1 = 1 ∧ gram v p.2 = 1 then 1 else 0) - (if p.2 = v then 2 else 0)

/-- **The curvature of a way.** Twice the way itself, less half of the 16 ways that make a triangle with it, plus half of the 12 ways that stand opposite to it in a tetrahedron of ways. -/
def wayCurv (ψ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (x v : Fin 4 → ℤ) : ℝ := (∑ w ∈ ways, (spoke v w : ℝ) * ψ x w + ∑ p ∈ corners, (rim v p : ℝ) * ψ (x + p.1) (p.2 - p.1)) / 4

theorem way_counts : (∀ v ∈ ways, (ways.filter fun w => gram v w = 1).card = 8) ∧ ∀ v ∈ ways, (corners.filter fun p => gram v p.1 = 1 ∧ gram v p.2 = 1).card = 24 := by
  constructor <;> decide +kernel

theorem corners_ways : ∀ p ∈ corners, p.1 ∈ ways ∧ p.2 ∈ ways := fun p hp => by
  have := (Finset.mem_filter.1 hp).1; exact Finset.mem_product.1 this

/-- **Weight and length.** For a metric `1 + h` the volume times the inverse coframe changes by `½ tr h − ½ h`. The weights that do it are `e^{−v·H·v}` with `H = ¾ (h − ½ tr h)`: up to a number of the site the logarithm of the weight of a way is `−¾` of the change of the square of its length. -/
theorem weights_of_metric {h : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ μ ν, h μ ν = h ν μ) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => coframe (fun v => Real.exp (-(t * quad ((3 / 4 : ℝ) • (h - ((∑ α, h α α) / 2) • 1)) v))) μ ν) ((if μ = ν then (∑ α, h α α) / 2 else 0) - h μ ν / 2) 0 ∧ ∀ v ∈ ways, quad ((3 / 4 : ℝ) • (h - ((∑ α, h α α) / 2) • 1)) v = 3 / 4 * (quad h v - ∑ α, h α α) := by
  constructor
  · refine (coframe_slope ((3 / 4 : ℝ) • (h - ((∑ α, h α α) / 2) • 1)) μ ν).congr_deriv ?_
    have t : ∑ α, ((3 / 4 : ℝ) • (h - ((∑ α, h α α) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ))) α α = -(3 / 4) * ∑ α, h α α := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [t]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hs ν μ, eq_comm (a := ν) (b := μ)]
    split_ifs <;> ring
  · intro v hv
    have e : quad ((3 / 4 : ℝ) • (h - ((∑ α, h α α) / 2) • 1)) v = 3 / 4 * (quad h v - quad (((∑ α, h α α) / 2) • 1) v) := by
      simp only [quad, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e, quad_smul_one _ v hv]; ring

/-! ## Blind to the moving of the cells -/

theorem spoke_even : ∀ v ∈ ways, ∀ μ, ∑ w ∈ ways, spoke v w * w μ = 0 := by decide +kernel

theorem rim_even : ∀ v ∈ ways, ∀ w ∈ ways, ∀ μ, spoke v w * w μ + (∑ p ∈ corners with p.2 = w, rim v p * (p.2 - p.1) μ - ∑ p ∈ corners with p.1 = w, rim v p * (p.2 - p.1) μ) = 0 := by decide +kernel

/-- **No moving of the cells changes the curvature of a way**, to first order in the move. -/
theorem wayCurv_blind (ξ : (Fin 4 → ℤ) → Fin 4 → ℝ) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : wayCurv (moved ξ) x v = 0 := by
  have a : ∑ w ∈ ways, (spoke v w : ℝ) * moved ξ x w = ∑ μ, (∑ w ∈ ways, ((spoke v w * w μ : ℤ) : ℝ) * ξ (x + w) μ - ((∑ w ∈ ways, spoke v w * w μ : ℤ) : ℝ) * ξ x μ) := by
    simp only [moved, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
    push_cast; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
  have b : ∑ p ∈ corners, (rim v p : ℝ) * moved ξ (x + p.1) (p.2 - p.1) = ∑ μ, (∑ p ∈ corners, ((rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + p.2) μ - ∑ p ∈ corners, ((rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + p.1) μ) := by
    simp only [moved, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [show x + p.1 + (p.2 - p.1) = x + p.2 by abel]; push_cast; ring
  have f2 : ∀ μ, ∑ p ∈ corners, ((rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + p.2) μ = ∑ w ∈ ways, ((∑ p ∈ corners with p.2 = w, rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + w) μ := fun μ => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.2) (fun p hp => (corners_ways p hp).2)]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have f1 : ∀ μ, ∑ p ∈ corners, ((rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + p.1) μ = ∑ w ∈ ways, ((∑ p ∈ corners with p.1 = w, rim v p * (p.2 - p.1) μ : ℤ) : ℝ) * ξ (x + w) μ := fun μ => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1) (fun p hp => (corners_ways p hp).1)]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  rw [wayCurv, a, b, ← Finset.sum_add_distrib, div_eq_zero_iff]; left
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [f1, f2, spoke_even v hv μ, Int.cast_zero, zero_mul, sub_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w hw => ?_
  have := rim_even v hv w hw μ
  have r : ((spoke v w * w μ : ℤ) : ℝ) + (((∑ p ∈ corners with p.2 = w, rim v p * (p.2 - p.1) μ : ℤ) : ℝ) - ((∑ p ∈ corners with p.1 = w, rim v p * (p.2 - p.1) μ : ℤ) : ℝ)) = 0 := by exact_mod_cast this
  linear_combination ξ (x + w) μ * r

theorem wayCurv_add (ψ φ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (x v : Fin 4 → ℤ) : wayCurv (fun x v => ψ x v + φ x v) x v = wayCurv ψ x v + wayCurv φ x v := by
  simp only [wayCurv, mul_add, Finset.sum_add_distrib]; ring

/-- So a field on the ways and the same field after the cells were moved have the same curvatures. -/
theorem wayCurv_free (ψ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (ξ : (Fin 4 → ℤ) → Fin 4 → ℝ) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : wayCurv (fun x v => ψ x v + moved ξ x v) x v = wayCurv ψ x v := by
  rw [wayCurv_add, wayCurv_blind ξ x hv, add_zero]

/-! ## Bianchi's identity on the lattice -/

theorem spoke_turned : ∀ w ∈ ways, ∀ μ, ∑ v ∈ ways, v μ * spoke v w = 0 := by decide +kernel

theorem rim_turned : ∀ p ∈ corners, ∀ μ, ∑ v ∈ ways, v μ * (rim v p + rim v p.swap) = 0 := by decide +kernel

/-- **Bianchi's identity, exactly on the lattice.** For any numbers on the ways, the same for a way and its reverse, the curvatures of the 24 ways of a site, each along its way, add up to nothing. -/
theorem wayCurv_kept {ψ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (x : Fin 4 → ℤ) (μ : Fin 4) : ∑ v ∈ ways, (v μ : ℝ) * wayCurv ψ x v = 0 := by
  set φ : (Fin 4 → ℤ) × (Fin 4 → ℤ) → ℝ := fun p => ψ (x + p.1) (p.2 - p.1) with hφ
  have sw : ∀ p, φ p.swap = φ p := fun p => by
    have := hψ (x + p.1) (p.2 - p.1)
    rw [show x + p.1 + (p.2 - p.1) = x + p.2 by abel, neg_sub] at this; exact this
  have e : ∑ v ∈ ways, (v μ : ℝ) * wayCurv ψ x v = (∑ w ∈ ways, ((∑ v ∈ ways, v μ * spoke v w : ℤ) : ℝ) * ψ x w + ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p : ℤ) : ℝ) * φ p) / 4 := by
    simp only [wayCurv, mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
  have z : ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p : ℤ) : ℝ) * φ p = 0 := by
    have m : ∀ p ∈ corners, p.swap ∈ corners := by decide +kernel
    have s : ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p : ℤ) : ℝ) * φ p = ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p.swap : ℤ) : ℝ) * φ p :=
      Finset.sum_nbij' Prod.swap Prod.swap m m (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _) fun p _ => by rw [Prod.swap_swap, sw]
    have t : ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p : ℤ) : ℝ) * φ p + ∑ p ∈ corners, ((∑ v ∈ ways, v μ * rim v p.swap : ℤ) : ℝ) * φ p = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun p hp => ?_
      have := rim_turned p hp μ
      rw [Finset.sum_congr rfl fun v _ => mul_add (v μ) _ _, Finset.sum_add_distrib] at this
      rw [← add_mul]
      have r : ((∑ v ∈ ways, v μ * rim v p : ℤ) : ℝ) + ((∑ v ∈ ways, v μ * rim v p.swap : ℤ) : ℝ) = 0 := by exact_mod_cast this
      rw [r, zero_mul]
    linarith
  rw [e, z, Finset.sum_eq_zero fun w hw => by rw [spoke_turned w hw μ, Int.cast_zero, zero_mul]]; simp

end RH.ThesisDirac
