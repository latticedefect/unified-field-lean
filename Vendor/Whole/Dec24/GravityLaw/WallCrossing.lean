import Vendor.Whole.Dec24.GravityLaw.HoleLimit
import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.GravityLaw.GowdyArea
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Walls

/-!
# The path crosses the walls

The clause `ClassicalLimitOn` of `HoleLimit.lean` asks that all the shapes of a region lie in one copy `g⁻¹(tile)` of the table, and
`HoleTable.lean` proves that the path of the hole of a prime leaves every copy. Here a wall crossing is a relabelling of the two cycles of the torus, the
clause is stated without the hypothesis on the table, and what it says of the hole is proved from it.

* `cycleChart A`: the chart `(τ, θ, σ, δ) ↦ (τ, θ, aσ + bδ, cσ + dδ)` of an integer matrix `A = (a, b; c, d)` of determinant `±1`; `cycleChart_lattice`: it is a
  map of the torus. `relP B`, `relQ B`: the relabelled fields. **`gowdyPt_rel`**: their shape is `rho B` of the shape.
  **`pullback_cycleChart`**: the pullback of `gowdy P Q λ` through `cycleChart A` is `gowdy (relP B P Q) (relQ B P Q) λ` with
  `B = flip A = (d, b; c, a)` and the same `λ`. **`flip_catZ`**: this `B` is not `A`, nor its inverse, nor its inverse transpose.
  **`rel_isVacuum_iff`**, **`rel_equations_iff`**: the vacuum equations, the field equations and the equations for `λ` pass to the relabelled fields.
* The generators: `shear_generator` (`σ ↦ σ + mδ` is `Q ↦ Q + m`), `sign_generator` (`δ ↦ −δ` is `Q ↦ −Q`), **`swap_generator`**, `rho_swapZ` (the exchange of
  the cycles is `z ↦ 1/z̄`, with its formulas for `P` and `Q`). `S_generator`, `swap_ne_S`: `z ↦ −1/z` is the exchange with one change of sign, not the exchange.
* **`closure_tile`**, **`exists_smul_mem_closure`**: the closed table is `0 ≤ Re z ≤ ½`, `|z| ≥ 1`, and every shape folds into it.
  `copy_unique`, **`noCopy_iff_frontier`**: the shapes in no open copy are those on a wall of a copy.
* The swaps `reflW`, `halfW`, `unitW`: `chi_swaps`, the sign is `−1`; `swaps_fix`, each fixes exactly the points of its line or circle; `swaps_generate`.
  `on_wall_of_fixed`: a point of the closed table that a `g ≠ 1` fixes is on a wall. **`noCopy_iff_swap`**: a shape is on a wall exactly when an element of
  sign `−1` fixes it.
* **`ClassicalLimitWalls L f Q`**: `ClassicalLimitOn` without the hypothesis on the table. It is a proposition about the quantum theory, not a theorem.
  `ClassicalLimitWalls.classicalLimitOn`: it contains `ClassicalLimitOn`. **`integral_rel`**, **`followsOn_rel_iff`**, **`table_rel_iff`**: the right-hand side of the limit
  does not see a relabelling, and the hypothesis with `g` is the hypothesis with `1` for the relabelled solution. **`classicalLimitOn_iff_one`**: so
  `ClassicalLimitOn` is its case `g = 1`.
* What crossing adds. `same_copy_of_common_time`: two pieces of a region that share the time of the cut lie in the same copy, so a cut between different
  copies leaves that time out. **`crossing_on_wall`**: at that time the shape is on a wall. **`ClassicalLimitOn.cut`**: without walls there are states `x`
  up to any time before the crossing and states `y` from any time after it. **`ClassicalLimitWalls.cross`**: with walls one family `x` serves all the times.
  **`exists_crossing`**: there are such solutions, on every circle.
* **`ClassicalLimitWalls.kerr`**, `kerr_inner`, `kerr_cover`: the clause for the hole on every region of the wedge, for the inner wedge and for the covers.
  **`ClassicalLimitWalls.kerr_later`**, `kerr_inner_later`, `kerr_cover_later`: up to every later time. `ClassicalLimitWalls.schwarzschild`: for `a = 0`, where
  `ClassicalLimitOn` says nothing.
* **`crosses_for_ever`**, **`rung_crosses_for_ever`**: the hole of a prime meets a wall after every time. **`ClassicalLimitWalls.rung`**: the clause with walls follows it
  there, on regions where no `g` meets the hypothesis of `ClassicalLimitOn`.

What is not here: a proof of `ClassicalLimitWalls`, or of it from `ClassicalLimitOn`. `Root/Wave.lean` ("Why one copy of the table") gives a reason why the
lattice of that file may not satisfy it: when a wall lies between two neighbouring points of the circle the folded solution has a kink, and the coupling by
the distance in the table pulls it straight. Nothing here decides that; the clause is not one of the clauses of `Root/Theory.lean`. In `kerr_later` the states
depend on `τ₁`: one family of states for all `τ₁` at once, or for the horizon `τ = ∞`, is not given. The order in which the hole meets the walls, and which copies it
visits, are not given.

On the proof path: it states what the quantum theory has to satisfy for the hole to be followed towards its horizon, and proves that the hole asks for it.
-/

set_option autoImplicit false

-- As in `KerrInterior.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.WallCrossing

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open RH.GravityLaw.Gowdy (pt base gowdy LambdaEquations FieldEquations gowdy_isVacuum_iff pt_zero pt_one pt_eta continuous_base)
open RH.GravityLaw.Root.GowdyField (cone)
open RH.GravityLaw.KerrInterior RH.GravityLaw.KerrMirror RH.GravityLaw.HoleLimit
open RH.GravityLaw.HoleTable (holeShape noCopy)
open RH.GravityLaw.HoleLattice (zoom coverP coverQ contDiff_zoom)
open RH.GravityLaw.BianchiNine (zeroRefl halfRefl unitRefl)
open RH.KerrComplexTime (omp)
open scoped Topology InnerProductSpace Matrix

/-! ## 1. A relabelling of the two cycles of the torus -/

/-- **The matrix on the shape** of the chart `(σ, δ) ↦ (aσ + bδ, cσ + dδ)`: `(d, b; c, a)`, the transpose of `(a, b; c, d)` conjugated by
the exchange of the two coordinates. -/
def flip (A : GL (Fin 2) ℤ) : GL (Fin 2) ℤ where
  val := !![A.val 1 1, A.val 0 1; A.val 1 0, A.val 0 0]
  inv := !![A.inv 1 1, A.inv 0 1; A.inv 1 0, A.inv 0 0]
  val_inv := by
    have h := A.inv_val
    have e : ∀ i j, (A.inv * A.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 1 1; simp at this; linarith
    · have := e 0 1; simp at this; linarith
    · have := e 1 0; simp at this; linarith
    · have := e 0 0; simp at this; linarith
  inv_val := by
    have h := A.val_inv
    have e : ∀ i j, (A.val * A.inv) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by rw [h]
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 1 1; simp at this; linarith
    · have := e 0 1; simp at this; linarith
    · have := e 1 0; simp at this; linarith
    · have := e 0 0; simp at this; linarith

theorem flip_val (A : GL (Fin 2) ℤ) : (flip A).val = !![A.val 1 1, A.val 0 1; A.val 1 0, A.val 0 0] := rfl

theorem flip_flip (A : GL (Fin 2) ℤ) : flip (flip A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- It reverses products, as pulling back along charts does. -/
theorem flip_mul (A B : GL (Fin 2) ℤ) : flip (A * B) = flip B * flip A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip_val, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_flip (A : GL (Fin 2) ℤ) : (flip A).val.det = A.val.det := by
  rw [flip_val, Matrix.det_fin_two_of, Matrix.det_fin_two]
  ring

/-- **The linear change of the coordinates of the torus** `(τ, θ, σ, δ) ↦ (τ, θ, aσ + bδ, cσ + dδ)`. -/
def cycleChart (A : GL (Fin 2) ℤ) (p : Coord 4) : Coord 4 :=
  ![p 0, p 1, A.val 0 0 * p 2 + A.val 0 1 * p 3, A.val 1 0 * p 2 + A.val 1 1 * p 3]

theorem base_cycleChart (A : GL (Fin 2) ℤ) (p : Coord 4) : base (cycleChart A p) = base p := rfl

theorem cycleChart_one (p : Coord 4) : cycleChart 1 p = p := by
  ext i
  fin_cases i <;> simp [cycleChart]

theorem cycleChart_mul (A B : GL (Fin 2) ℤ) (p : Coord 4) : cycleChart (A * B) p = cycleChart A (cycleChart B p) := by
  ext i
  fin_cases i <;> simp [cycleChart, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **It is a map of the torus**: it carries the lattice of integer translations of `(σ, δ)` to itself. -/
theorem cycleChart_lattice (A : GL (Fin 2) ℤ) (p : Coord 4) (m n : ℤ) : cycleChart A (p + ![0, 0, (m : ℝ), (n : ℝ)]) =
    cycleChart A p + ![0, 0, ((A.val 0 0 * m + A.val 0 1 * n : ℤ) : ℝ), ((A.val 1 0 * m + A.val 1 1 * n : ℤ) : ℝ)] := by
  ext i
  fin_cases i <;> simp [cycleChart] <;> ring

theorem jacobian_cycleChart (A : GL (Fin 2) ℤ) (p : Coord 4) : jacobian (cycleChart A) p =
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, (A.val 0 0 : ℝ), (A.val 0 1 : ℝ); 0, 0, (A.val 1 0 : ℝ), (A.val 1 1 : ℝ)] := by
  have key : ∀ (a b : ℝ) (i : Fin 4), coordPartial i (fun q : Coord 4 => a * q 2 + b * q 3) p =
      (![0, 0, a, b] : Fin 4 → ℝ) i := fun a b i => by
    rw [Calculus.coordPartial_add ((differentiableAt_apply 2 p).const_mul a) ((differentiableAt_apply 3 p).const_mul b),
      Calculus.coordPartial_const_mul, Calculus.coordPartial_const_mul, Calculus.coordPartial_coord, Calculus.coordPartial_coord]
    fin_cases i <;> simp
  ext j i
  fin_cases j
  · refine (Calculus.coordPartial_coord i 0 p).trans ?_; fin_cases i <;> simp
  · refine (Calculus.coordPartial_coord i 1 p).trans ?_; fin_cases i <;> simp
  · refine (key _ _ i).trans ?_; fin_cases i <;> simp
  · refine (key _ _ i).trans ?_; fin_cases i <;> simp

/-- The determinant of its Jacobian is that of the matrix, `1` or `−1`. -/
theorem det_jacobian_cycleChart (A : GL (Fin 2) ℤ) (p : Coord 4) : (jacobian (cycleChart A) p).det = (A.val.det : ℤ) := by
  rw [jacobian_cycleChart, Matrix.det_succ_row_zero, Matrix.det_fin_two (A.val)]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three]
  simp [Matrix.submatrix, Fin.succAbove]

theorem real_det_sq (A : GL (Fin 2) ℤ) : ((A.val 0 0 : ℝ) * A.val 1 1 - A.val 0 1 * A.val 1 0) ^ 2 = 1 := by
  have h : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 ∨ A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = -1 := by
    rw [← Matrix.det_fin_two]
    exact det_cases A
  rcases h with h | h
  · have h' : (A.val 0 0 : ℝ) * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by exact_mod_cast h
    rw [h']; norm_num
  · have h' : (A.val 0 0 : ℝ) * A.val 1 1 - A.val 0 1 * A.val 1 0 = -1 := by exact_mod_cast h
    rw [h']; norm_num

section fields

variable {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)}

/-- `|cz + d|²` at the shape `z = Q + i e^(−P)`, for the matrix `B = (a, b; c, d)`. -/
def relN (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  ((B.val 1 0 : ℝ) * Q r + B.val 1 1) ^ 2 + ((B.val 1 0 : ℝ) * Real.exp (-P r)) ^ 2

/-- **The relabelled field `P`**: `P + log |cz + d|²`. -/
def relP (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := P r + Real.log (relN B P Q r)

/-- **The relabelled field `Q`**: `((aQ + b)(cQ + d) + ac e^(−2P))/|cz + d|²`. -/
def relQ (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  (((B.val 0 0 : ℝ) * Q r + B.val 0 1) * ((B.val 1 0 : ℝ) * Q r + B.val 1 1) +
    (B.val 0 0 : ℝ) * B.val 1 0 * Real.exp (-P r) ^ 2) / relN B P Q r

theorem relN_pos (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) : 0 < relN B P Q r := by
  have hd := real_det_sq B
  have hy := Real.exp_pos (-P r)
  unfold relN
  rcases eq_or_ne (B.val 1 0 : ℝ) 0 with hc | hc
  · rw [hc] at hd ⊢
    have : (B.val 1 1 : ℝ) ≠ 0 := by rintro h; rw [h] at hd; norm_num at hd
    have := sq_pos_of_ne_zero this
    simpa using this
  · positivity

theorem exp_relP (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    Real.exp (relP B P Q r) = Real.exp (P r) * relN B P Q r := by
  rw [relP, Real.exp_add, Real.exp_log (relN_pos B P Q r)]

theorem exp_neg_relP (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    Real.exp (-relP B P Q r) = Real.exp (-P r) / relN B P Q r := by
  rw [Real.exp_neg, exp_relP, mul_inv, ← Real.exp_neg]
  rfl

/-- **The shape of the relabelled fields is the image of the shape under `B`**, for `B` of either sign. -/
theorem gowdyPt_rel (B : GL (Fin 2) ℤ) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    gowdyPt (relP B P Q) (relQ B P Q) r = rho B (gowdyPt P Q r) := by
  have hn : Complex.normSq (denom (toR B) (gowdyPt P Q r)) = relN B P Q r := by
    rw [Complex.normSq_apply]
    simp [denom, relN, toR, gowdyPt, -Complex.ofReal_exp]
    ring
  have hd : |(toR B).det.val| = 1 := by
    have h : (toR B).det.val = (B.val 0 0 : ℝ) * B.val 1 1 - B.val 0 1 * B.val 1 0 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      simp [toR]
    rw [h, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, real_det_sq, one_pow]
  rw [rho_apply]
  apply UpperHalfPlane.ext_re_im
  · rw [re_smul, Complex.div_re, hn, ← add_div]
    show relQ B P Q r = _
    unfold relQ
    congr 1
    simp [num, denom, toR, gowdyPt, -Complex.ofReal_exp]
    ring
  · rw [im_smul_eq_div_normSq, hn, hd, one_mul]
    exact exp_neg_relP B P Q r

/-- **A wall crossing is a relabelling of the torus.** The pullback of the Gowdy metric of `(P, Q, λ)` through the chart
`(τ, θ, σ, δ) ↦ (τ, θ, aσ + bδ, cσ + dδ)`, `A = (a, b; c, d)`, is the Gowdy metric with the same `λ` whose shape is `flip A` applied to the shape. -/
theorem pullback_cycleChart (A : GL (Fin 2) ℤ) (P Q lam : Coord 2 → ℝ) :
    pullback (cycleChart A) (gowdy P Q lam) = gowdy (relP (flip A) P Q) (relQ (flip A) P Q) lam := by
  funext p
  have hN := relN_pos (flip A) P Q (base p)
  have hd := real_det_sq A
  have h1 := exp_relP (flip A) P Q (base p)
  have h2 := exp_neg_relP (flip A) P Q (base p)
  have hE : Real.exp (P (base p)) * Real.exp (-P (base p)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have eN : relN (flip A) P Q (base p) = ((A.val 1 0 : ℝ) * Q (base p) + A.val 0 0) ^ 2 +
    ((A.val 1 0 : ℝ) * Real.exp (-P (base p))) ^ 2 := rfl
  have eQ : relQ (flip A) P Q (base p) * relN (flip A) P Q (base p) =
      ((A.val 1 1 : ℝ) * Q (base p) + A.val 0 1) * ((A.val 1 0 : ℝ) * Q (base p) + A.val 0 0) +
        (A.val 1 1 : ℝ) * A.val 1 0 * Real.exp (-P (base p)) ^ 2 := div_mul_cancel₀ _ hN.ne'
  have e0 : cycleChart A p 0 = p 0 := rfl
  show (jacobian (cycleChart A) p)ᵀ * gowdy P Q lam (cycleChart A p) * jacobian (cycleChart A) p = _
  rw [jacobian_cycleChart]
  simp only [gowdy, base_cycleChart, e0, h1, h2]
  generalize relQ (flip A) P Q (base p) = q at *
  generalize relN (flip A) P Q (base p) = N at *
  generalize Real.exp (P (base p)) = E at *
  generalize Real.exp (-P (base p)) = y at *
  generalize Q (base p) = x at *
  generalize (A.val 0 0 : ℝ) = a at *
  generalize (A.val 0 1 : ℝ) = b at *
  generalize (A.val 1 0 : ℝ) = c at *
  generalize (A.val 1 1 : ℝ) = d at *
  have t2 : E * N = a ^ 2 * E + 2 * a * c * (E * x) + c ^ 2 * (E * x ^ 2 + y) := by
    rw [eN]; linear_combination (c ^ 2 * y) * hE
  have t3 : E * N * q = a * b * E + (a * d + b * c) * (E * x) + c * d * (E * x ^ 2 + y) := by
    linear_combination E * eQ + (c * d * y) * hE
  have t4 : E * N * q ^ 2 + y / N = b ^ 2 * E + 2 * b * d * (E * x) + d ^ 2 * (E * x ^ 2 + y) := by
    have hy : y / N * N = y := div_mul_cancel₀ _ hN.ne'
    refine mul_right_cancel₀ hN.ne' ?_
    have k : (q * N) ^ 2 + y ^ 2 = N * ((d * x + b) ^ 2 + d ^ 2 * y ^ 2) := by
      rw [eQ, eN]; linear_combination -y ^ 2 * hd
    linear_combination E * k + hy - y * hE + N * d ^ 2 * y * hE
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination -Real.exp (-p 0) * t2
  · linear_combination -Real.exp (-p 0) * t3
  · linear_combination -Real.exp (-p 0) * t3
  · linear_combination -Real.exp (-p 0) * t4

/-- **The chart is a change of coordinates** of the space-time over `V`: smooth, with Jacobian determinant `±1`. -/
theorem cycleChart_isLocalChange (A : GL (Fin 2) ℤ) (hV : IsOpen V) :
    Covariance.IsLocalChange (cycleChart A) (base ⁻¹' V) (base ⁻¹' V) where
  isOpen_source := hV.preimage continuous_base
  isOpen_target := hV.preimage continuous_base
  mapsTo _ hp := hp
  smooth p _ := by
    have h : ∀ i : Fin 4, ContDiffAt ℝ 3 (fun q : Coord 4 => q i) p := fun i => contDiffAt_apply (𝕜 := ℝ) (E := ℝ) i p
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact h 0
    · exact h 1
    · exact (contDiffAt_const.mul (h 2)).add (contDiffAt_const.mul (h 3))
    · exact (contDiffAt_const.mul (h 2)).add (contDiffAt_const.mul (h 3))
  det_ne p _ := by
    rw [det_jacobian_cycleChart]
    rcases det_cases A with h | h <;> rw [h] <;> norm_num

/-- It carries the space-time over `V` onto itself. -/
theorem cycleChart_image (A : GL (Fin 2) ℤ) (V : Set (Coord 2)) : cycleChart A '' (base ⁻¹' V) = base ⁻¹' V := by
  refine Subset.antisymm (image_subset_iff.2 fun _ hp => hp) fun p hp => ⟨cycleChart A⁻¹ p, hp, ?_⟩
  rw [← cycleChart_mul, mul_inv_cancel, cycleChart_one]

theorem contDiffAt_relN (B : GL (Fin 2) ℤ) {r : Coord 2} {m : WithTop ℕ∞} (hP : ContDiffAt ℝ m P r) (hQ : ContDiffAt ℝ m Q r) :
    ContDiffAt ℝ m (relN B P Q) r :=
  (((contDiffAt_const.mul hQ).add contDiffAt_const).pow 2).add ((contDiffAt_const.mul hP.neg.exp).pow 2)

theorem contDiffAt_relP (B : GL (Fin 2) ℤ) {r : Coord 2} {m : WithTop ℕ∞} (hP : ContDiffAt ℝ m P r) (hQ : ContDiffAt ℝ m Q r) :
    ContDiffAt ℝ m (relP B P Q) r := hP.add ((contDiffAt_relN B hP hQ).log (relN_pos B P Q r).ne')

theorem contDiffAt_relQ (B : GL (Fin 2) ℤ) {r : Coord 2} {m : WithTop ℕ∞} (hP : ContDiffAt ℝ m P r) (hQ : ContDiffAt ℝ m Q r) :
    ContDiffAt ℝ m (relQ B P Q) r :=
  ((((contDiffAt_const.mul hQ).add contDiffAt_const).mul ((contDiffAt_const.mul hQ).add contDiffAt_const)).add
    (contDiffAt_const.mul (hP.neg.exp.pow 2))).div (contDiffAt_relN B hP hQ) (relN_pos B P Q r).ne'

/-- **The relabelled metric is vacuum exactly when the metric is.** -/
theorem rel_isVacuum_iff (B : GL (Fin 2) ℤ) (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r)
    (hl : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsVacuum (gowdy (relP B P Q) (relQ B P Q) lam) (base ⁻¹' V) ↔ IsVacuum (gowdy P Q lam) (base ⁻¹' V) := by
  have h := pullback_cycleChart (flip B) P Q lam
  rw [flip_flip] at h
  rw [← h, Covariance.isVacuum_pullback_iff (cycleChart_isLocalChange (flip B) hV) (GowdyArea.gowdy_isMetricOn hP hQ hl),
    cycleChart_image]

/-- **The field equations and the equations for `λ` pass to the relabelled fields, with the same `λ`.** -/
theorem rel_equations_iff (B : GL (Fin 2) ℤ) (hV : IsOpen V) (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r)
    (hl : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    FieldEquations (relP B P Q) (relQ B P Q) V ∧ LambdaEquations (relP B P Q) (relQ B P Q) lam V ↔
      FieldEquations P Q V ∧ LambdaEquations P Q lam V := by
  rw [← gowdy_isVacuum_iff hV hP hQ hl, ← rel_isVacuum_iff B hV hP hQ hl]
  exact (gowdy_isVacuum_iff hV (fun r hr => contDiffAt_relP B (hP r hr) (hQ r hr))
    (fun r hr => contDiffAt_relQ B (hP r hr) (hQ r hr)) hl).symm

/-! ### The three generators -/

/-- The shear `(1, m; 0, 1)`. -/
def shearZ (m : ℤ) : GL (Fin 2) ℤ := ⟨!![1, m; 0, 1], !![1, -m; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
  by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The exchange `(0, 1; 1, 0)`. -/
def swapZ : GL (Fin 2) ℤ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- The change of sign of the second cycle, `(1, 0; 0, −1)`. -/
def signZ : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

theorem flip_shearZ (m : ℤ) : flip (shearZ m) = shearZ m := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem flip_swapZ : flip swapZ = swapZ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem flip_signZ : flip signZ = JZ := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **`σ ↦ σ + mδ` is `Q ↦ Q + m`.** -/
theorem shear_generator (m : ℤ) (P Q lam : Coord 2 → ℝ) : (∀ p, cycleChart (shearZ m) p = ![p 0, p 1, p 2 + m * p 3, p 3]) ∧
    pullback (cycleChart (shearZ m)) (gowdy P Q lam) = gowdy P (fun r => Q r + m) lam := by
  refine ⟨fun p => ?_, ?_⟩
  · ext i; fin_cases i <;> simp [cycleChart, shearZ]
  · rw [pullback_cycleChart, flip_shearZ]
    congr 1 <;> funext r <;> simp [relP, relQ, relN, shearZ]

/-- **`δ ↦ −δ` is `Q ↦ −Q`**, the swap in the wall `Re z = 0`. -/
theorem sign_generator (P Q lam : Coord 2 → ℝ) : (∀ p, cycleChart signZ p = ![p 0, p 1, p 2, -p 3]) ∧
    pullback (cycleChart signZ) (gowdy P Q lam) = gowdy P (fun r => -Q r) lam := by
  refine ⟨fun p => ?_, ?_⟩
  · ext i; fin_cases i <;> simp [cycleChart, signZ]
  · rw [pullback_cycleChart, flip_signZ]
    congr 1 <;> funext r <;> simp [relP, relQ, relN, JZ]

/-- **The exchange of the two cycles, `(σ, δ) ↦ (δ, σ)`**, is `P ↦ P + log(Q² + e^(−2P))`, `Q ↦ Q/(Q² + e^(−2P))`, that is `z ↦ 1/z̄`, the swap
in the wall `|z| = 1`. -/
theorem swap_generator (P Q lam : Coord 2 → ℝ) : (∀ p, cycleChart swapZ p = ![p 0, p 1, p 3, p 2]) ∧
    pullback (cycleChart swapZ) (gowdy P Q lam) = gowdy (fun r => P r + Real.log (Q r ^ 2 + Real.exp (-P r) ^ 2))
      (fun r => Q r / (Q r ^ 2 + Real.exp (-P r) ^ 2)) lam := by
  refine ⟨fun p => ?_, ?_⟩
  · ext i; fin_cases i <;> simp [cycleChart, swapZ]
  · rw [pullback_cycleChart, flip_swapZ]
    congr 1 <;> funext r <;> simp [relP, relQ, relN, swapZ]

theorem rho_swapZ : rho swapZ = unitRefl := by
  have e : swapZ = -(BianchiNine.glZ ModularGroup.S * JZ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapZ, JZ]
  rw [e, rho_neg]
  rfl

/-- **`z ↦ −1/z` is the exchange with a change of sign**, `(σ, δ) ↦ (−δ, σ)`, not the exchange. -/
theorem S_generator (z : ℍ) : flip (BianchiNine.glZ ModularGroup.S) = BianchiNine.glZ ModularGroup.S ∧
    BianchiNine.glZ ModularGroup.S = JZ * swapZ ∧ rho (BianchiNine.glZ ModularGroup.S) z = ModularGroup.S • z ∧
    (∀ p, cycleChart (BianchiNine.glZ ModularGroup.S) p = ![p 0, p 1, -p 3, p 2]) := by
  refine ⟨?_, ?_, BianchiNine.rho_glZ _ z, fun p => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [flip_val]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [swapZ, JZ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [cycleChart]

/-- The point `1 + i`. -/
def onePlusI : ℍ := ⟨⟨1, 1⟩, one_pos⟩

/-- **The exchange is not `z ↦ −1/z`**: at `z = 1 + i` it gives real part `1/2`, and `−1/z` has real part `−1/2`. -/
theorem swap_ne_S : (rho swapZ onePlusI).re = 1 / 2 ∧ (ModularGroup.S • onePlusI).re = -(1 / 2) := by
  constructor
  · rw [rho_swapZ, BianchiNine.unitRefl_re]
    norm_num [onePlusI]
  · rw [modular_S_smul]
    show ((-(onePlusI : ℂ))⁻¹).re = _
    rw [Complex.inv_re, Complex.normSq_apply]
    norm_num [onePlusI]

/-- The matrix `(2, 1; 1, 1)`. -/
def catZ : GL (Fin 2) ℤ := ⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩

/-- **The matrix on the shape is not the matrix of the chart, nor its inverse, nor its inverse transpose**: for the chart `(2, 1; 1, 1)` the map
of the shape is that of `(1, 1; 1, 2)`, different from the maps of the other three. -/
theorem flip_catZ : rho (flip catZ) ≠ rho catZ ∧ rho (flip catZ) ≠ rho catZ⁻¹ ∧
    ∀ B : GL (Fin 2) ℤ, B.val = (catZ⁻¹).valᵀ → rho (flip catZ) ≠ rho B := by
  have key : ∀ B : GL (Fin 2) ℤ, (B.val 0 0 ≠ 1 ∨ B.val 0 1 ≠ 1) → (B.val 0 0 ≠ -1 ∨ B.val 0 1 ≠ -1) →
      rho (flip catZ) ≠ rho B := by
    intro B h1 h2 h
    have h3 : rho ((flip catZ)⁻¹ * B) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    rcases rho_eq_one h3 with e | e
    · have e' : B = flip catZ := (inv_mul_eq_one.1 e).symm
      rw [e'] at h1
      simp [flip_val, catZ] at h1
    · have e' : B = -flip catZ := by
        rw [inv_mul_eq_iff_eq_mul] at e
        rw [e, mul_neg, mul_one]
      rw [e'] at h2
      simp [flip_val, catZ] at h2
  have hi : (catZ⁻¹).val = !![1, -1; -1, 2] := rfl
  refine ⟨key _ (by simp [catZ]) (by simp [catZ]), key _ ?_ ?_, fun B hB => key _ ?_ ?_⟩
  · rw [hi]; simp
  · rw [hi]; simp
  · rw [hB, hi]; simp
  · rw [hB, hi]; simp

end fields

/-! ## 2. Every shape folds into the closed table -/

/-- The table with its walls, by inequalities. -/
def closedTile : Set ℍ := {z | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq z}

/-- **The closure of the table is given by the three inequalities.** -/
theorem closure_tile : closure tile = closedTile := by
  apply Subset.antisymm
  · refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
    have h1 : IsClosed {z : ℍ | 0 ≤ z.re} := isClosed_le continuous_const continuous_re
    have h2 : IsClosed {z : ℍ | z.re ≤ 1 / 2} := isClosed_le continuous_re continuous_const
    have h3 : IsClosed {z : ℍ | 1 ≤ Complex.normSq z} :=
      isClosed_le continuous_const (Complex.continuous_normSq.comp continuous_coe)
    exact h1.inter (h2.inter h3)
  · rintro z ⟨h1, h2, h3⟩
    rw [isEmbedding_coe.closure_eq_preimage_closure_image]
    have hy := z.im_pos
    have hc : Continuous fun t : ℝ => ((z.re + t * (1 / 4 - z.re) : ℝ) : ℂ) + ((z.im + t : ℝ) : ℂ) * Complex.I := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : ((z.re + 0 * (1 / 4 - z.re) : ℝ) : ℂ) + ((z.im + 0 : ℝ) : ℂ) * Complex.I = z := by
      rw [zero_mul, add_zero, add_zero]
      exact Complex.re_add_im z
    rw [e] at h0
    refine mem_closure_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    rw [HoleTable.normSq_eq] at h3
    refine ⟨⟨⟨z.re + t * (1 / 4 - z.re), z.im + t⟩, by show 0 < z.im + t; linarith⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · show 0 < z.re + t * (1 / 4 - z.re)
      nlinarith
    · show z.re + t * (1 / 4 - z.re) < 1 / 2
      nlinarith
    · rw [HoleTable.normSq_eq]
      show 1 < (z.re + t * (1 / 4 - z.re)) ^ 2 + (z.im + t) ^ 2
      have hy2 : 1 / 2 < z.im := by nlinarith
      nlinarith [mul_pos ht0 hy, mul_nonneg ht0.le h1, mul_nonneg (mul_nonneg ht0.le h1) (sub_nonneg.2 h2),
        sq_nonneg (t * (1 / 4 - z.re)), sq_nonneg t]
    · exact Complex.ext (by simp) (by simp)

theorem frontier_tile : frontier tile = {z | z ∈ closedTile ∧ (z.re = 0 ∨ z.re = 1 / 2 ∨ Complex.normSq z = 1)} := by
  rw [isOpen_tile.frontier_eq, closure_tile]
  ext z
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    by_contra hc
    push Not at hc
    exact hn ⟨lt_of_le_of_ne h.1 (Ne.symm hc.1), lt_of_le_of_ne h.2.1 hc.2.1, lt_of_le_of_ne h.2.2 (Ne.symm hc.2.2)⟩
  · rintro ⟨h, hw⟩
    refine ⟨h, fun ht => ?_⟩
    rcases hw with e | e | e
    · exact ht.1.ne' e
    · exact ht.2.1.ne e
    · exact ht.2.2.ne' e

/-- **Every shape folds into the closed table.** -/
theorem exists_smul_mem_closure (z : ℍ) : ∃ g : W, g • z ∈ closure tile := by
  rw [closure_tile]
  obtain ⟨s, h1, h2⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨g, -, hg⟩ := exists_W_SL s
  rw [abs_le] at h2
  rcases le_total 0 (s • z).re with h | h
  · exact ⟨g, by rw [hg]; exact ⟨h, h2.2, h1⟩⟩
  · obtain ⟨j, -, hj⟩ := exists_W_J
    refine ⟨j * g, ?_⟩
    rw [mul_smul, hg, hj]
    exact ⟨by rw [J_re]; linarith, by rw [J_re]; linarith [h2.1], by rw [J_normSq]; exact h1⟩

/-- **A point inside one copy of the table is in the closure of no other.** -/
theorem copy_unique {g h : W} {z : ℍ} (hg : g • z ∈ tile) (hh : h • z ∈ closure tile) : h = g := by
  have ho : IsOpen {w : ℍ | (g * h⁻¹) • w ∈ tile} := isOpen_tile.preimage (continuous_const_smul (g * h⁻¹))
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff.1 hh _ ho (by
    show (g * h⁻¹) • h • z ∈ tile
    rwa [← mul_smul, inv_mul_cancel_right])
  exact (mul_inv_eq_one.1 (eq_one_of_mem_tile hwt hw)).symm

/-- **The points in no open copy of the table are the points on a wall of a copy.** -/
theorem noCopy_iff_frontier (z : ℍ) : z ∈ noCopy ↔ ∃ g : W, g • z ∈ frontier tile := by
  rw [isOpen_tile.frontier_eq]
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := exists_smul_mem_closure z
    exact ⟨g, hg, hz g⟩
  · rintro ⟨g, hg, hn⟩ h hh
    rw [copy_unique hh hg] at hn
    exact hn hh

/-! ## 3. The swaps -/

/-- The swap in the wall `Re z = 1/2`, `z ↦ 1 − z̄`. The swap in `Re z = 0` is `reflW`, `z ↦ −z̄`. -/
def halfW : W := ⟨halfRefl, _, rfl⟩

/-- The swap in the wall `|z| = 1`, `z ↦ 1/z̄`. -/
def unitW : W := ⟨unitRefl, _, rfl⟩

/-- **The swaps have the sign `−1`.** -/
theorem chi_swaps : chi reflW = -1 ∧ chi halfW = -1 ∧ chi unitW = -1 := by
  have hJ : JZ.val.det = -1 := by
    rw [show JZ.val = !![-1, 0; 0, 1] from rfl, Matrix.det_fin_two_of]
    norm_num
  have h : ∀ s : Matrix.SpecialLinearGroup (Fin 2) ℤ, (BianchiNine.glZ s * JZ).val.det = -1 := fun s => by
    rw [Units.val_mul, Matrix.det_mul, hJ]
    have : (BianchiNine.glZ s).val.det = 1 := s.2
    rw [this, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [chi_eq (A := JZ) rfl, hJ]; norm_num
  · rw [chi_eq (A := BianchiNine.glZ ModularGroup.T * JZ) rfl, h]; norm_num
  · rw [chi_eq (A := BianchiNine.glZ ModularGroup.S * JZ) rfl, h]; norm_num

theorem halfW_smul (z : ℍ) : halfW • z = halfRefl z := rfl
theorem unitW_smul (z : ℍ) : unitW • z = unitRefl z := rfl

/-- **Each swap fixes its wall, point by point, and no other point.** -/
theorem swaps_fix (z : ℍ) : (reflW • z = z ↔ z.re = 0) ∧ (halfW • z = z ↔ z.re = 1 / 2) ∧
    (unitW • z = z ↔ Complex.normSq z = 1) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg UpperHalfPlane.re h
    rw [reflW_smul, J_re] at this
    linarith
  · rw [reflW_smul]
    exact UpperHalfPlane.ext_re_im (by rw [J_re, h, neg_zero]) (J_im z)
  · have := congrArg UpperHalfPlane.re h
    rw [halfW_smul, BianchiNine.halfRefl_re] at this
    linarith
  · rw [halfW_smul]
    exact UpperHalfPlane.ext_re_im (by rw [BianchiNine.halfRefl_re, h]; norm_num) (BianchiNine.halfRefl_im z)
  · have := congrArg UpperHalfPlane.im h
    have hy := z.im_pos
    have hn : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
    rw [unitW_smul, BianchiNine.unitRefl_im, div_eq_iff hn.ne'] at this
    rw [HoleTable.normSq_eq]
    exact (mul_left_cancel₀ hy.ne' (by rw [mul_one]; exact this)).symm
  · rw [HoleTable.normSq_eq] at h
    rw [unitW_smul]
    exact UpperHalfPlane.ext_re_im (by rw [BianchiNine.unitRefl_re, h, div_one]) (by rw [BianchiNine.unitRefl_im, h, div_one])

/-- Each swap done twice is the identity. -/
theorem swaps_sq : reflW * reflW = 1 ∧ halfW * halfW = 1 ∧ unitW * unitW = 1 := by
  have h : ∀ A : GL (Fin 2) ℤ, A * A = 1 → rho A * rho A = 1 := fun A hA => by rw [← map_mul, hA, map_one]
  exact ⟨Subtype.ext (h _ JZ_sq), Subtype.ext (h _ (Units.ext (by decide))), Subtype.ext (h _ (Units.ext (by decide)))⟩

/-- **The three swaps generate the group of the table**, from `BianchiNine.closure_eq_W`. -/
theorem swaps_generate : Subgroup.closure {zeroRefl, halfRefl, unitRefl} = W := by
  have h0 : zeroRefl ∈ Subgroup.closure {zeroRefl, halfRefl, unitRefl} := Subgroup.subset_closure (by simp)
  have h1 : halfRefl ∈ Subgroup.closure {zeroRefl, halfRefl, unitRefl} := Subgroup.subset_closure (by simp)
  have h2 : unitRefl ∈ Subgroup.closure {zeroRefl, halfRefl, unitRefl} := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · rw [← BianchiNine.closure_eq_W, Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | rfl | rfl)
    · fin_cases i
      · exact h0
      · exact mul_mem (mul_mem h1 h0) h1
      · exact mul_mem (mul_mem h2 (mul_mem (mul_mem h1 h0) h1)) h2
    · exact h1
    · exact h2

/-- **A point of the closed table that some `g ≠ 1` fixes lies on a wall.** -/
theorem on_wall_of_fixed {g : W} {z : ℍ} (hz : z ∈ closure tile) (hg : g ≠ 1) (hf : g • z = z) :
    z ∈ frontier tile ∧ (z.re = 0 ∨ z.re = 1 / 2 ∨ Complex.normSq z = 1) := by
  have h : z ∈ frontier tile := by
    rw [isOpen_tile.frontier_eq]
    exact ⟨hz, fun ht => hg (eq_one_of_mem_tile ht (by rw [hf]; exact ht))⟩
  refine ⟨h, ?_⟩
  rw [frontier_tile] at h
  exact h.2

/-- **A shape is on a wall exactly when a swap fixes it**: an element of `W` of sign `−1`. -/
theorem noCopy_iff_swap (z : ℍ) : z ∈ noCopy ↔ ∃ g : W, chi g = -1 ∧ g • z = z := by
  constructor
  · intro hz
    obtain ⟨g, hg⟩ := (noCopy_iff_frontier z).1 hz
    rw [frontier_tile] at hg
    obtain ⟨s, hs, hf⟩ : ∃ s : W, chi s = -1 ∧ s • g • z = g • z := by
      obtain ⟨f0, f1, f2⟩ := swaps_fix (g • z)
      rcases hg.2 with e | e | e
      · exact ⟨_, chi_swaps.1, f0.2 e⟩
      · exact ⟨_, chi_swaps.2.1, f1.2 e⟩
      · exact ⟨_, chi_swaps.2.2, f2.2 e⟩
    refine ⟨g⁻¹ * s * g, ?_, by rw [mul_smul, mul_smul, hf, inv_smul_smul]⟩
    have h1 : chi g⁻¹ * chi g = 1 := by rw [← chi_mul, inv_mul_cancel, chi_one]
    rw [chi_mul, chi_mul, hs]
    linear_combination -h1
  · rintro ⟨g, hg, hf⟩ h hh
    have e : h * g * h⁻¹ = 1 := eq_one_of_mem_tile hh (by rwa [← mul_smul, inv_mul_cancel_right, mul_smul, hf])
    have e1 : g = 1 := mul_eq_left.1 (mul_inv_eq_one.1 e)
    rw [e1, chi_one] at hg
    norm_num at hg

/-! ## 4. The clause with walls -/

variable {τ₀ τ₁ x₀ x₁ L : ℝ} {f : ℕ → Obs} {Q : ℝ → GowdyField L} {P P' lam : Coord 2 → ℝ} {V : Set (Coord 2)}

/-- **The classical limit across the walls**: `ClassicalLimitOn` without its hypothesis on the table. For every vacuum Gowdy metric over an
open set `V`, all times `τ₀ ≤ τ₁` and every interval whose region lies in `V` and has a base shorter than the circle, there is one family
of unit states that follows the solution on the interval during all of `[τ₀, τ₁]`, whatever walls its shape meets there. This is a
proposition about the family `Q`; it is not proved here. -/
def ClassicalLimitWalls (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) : Prop :=
  ∀ (P P' lam : Coord 2 → ℝ) (V : Set (Coord 2)) (τ₀ τ₁ x₀ x₁ : ℝ), IsOpen V →
    (∀ r ∈ V, ContDiffAt ℝ 3 P r) → (∀ r ∈ V, ContDiffAt ℝ 3 P' r) → (∀ r ∈ V, ContDiffAt ℝ 2 lam r) →
    IsVacuum (gowdy P P' lam) (base ⁻¹' V) → τ₀ ≤ τ₁ → x₀ < x₁ → x₁ - x₀ + 2 * cone τ₁ τ₀ < L →
    coneRegion τ₀ τ₁ x₀ x₁ ⊆ V →
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-- The hypotheses that the two clauses share. -/
structure SolvesOver (L : ℝ) (P P' lam : Coord 2 → ℝ) (V : Set (Coord 2)) (τ₀ τ₁ x₀ x₁ : ℝ) : Prop where
  isOpen : IsOpen V
  smP : ∀ r ∈ V, ContDiffAt ℝ 3 P r
  smP' : ∀ r ∈ V, ContDiffAt ℝ 3 P' r
  smL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r
  vacuum : IsVacuum (gowdy P P' lam) (base ⁻¹' V)
  times : τ₀ ≤ τ₁
  interval : x₀ < x₁
  base_lt : x₁ - x₀ + 2 * cone τ₁ τ₀ < L
  region : coneRegion τ₀ τ₁ x₀ x₁ ⊆ V

/-- **The clause with walls says**: every solution over a region is followed. -/
theorem classicalLimitWalls_iff : ClassicalLimitWalls L f Q ↔ ∀ P P' lam V τ₀ τ₁ x₀ x₁,
    SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁ → FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ :=
  ⟨fun H P P' lam V τ₀ τ₁ x₀ x₁ S => H P P' lam V τ₀ τ₁ x₀ x₁ S.1 S.2 S.3 S.4 S.5 S.6 S.7 S.8 S.9,
    fun H P P' lam V τ₀ τ₁ x₀ x₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 => H P P' lam V τ₀ τ₁ x₀ x₁ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- **The clause of `HoleLimit.lean` says**: every solution over a region whose shapes lie in one copy is followed. -/
theorem classicalLimitOn_iff : ClassicalLimitOn L f Q ↔ ∀ P P' lam V τ₀ τ₁ x₀ x₁, SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁ →
    ∀ g : W, (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt P P' r ∈ tile) → FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ :=
  ⟨fun H P P' lam V τ₀ τ₁ x₀ x₁ S => H P P' lam V τ₀ τ₁ x₀ x₁ S.1 S.2 S.3 S.4 S.5 S.6 S.7 S.8 S.9,
    fun H P P' lam V τ₀ τ₁ x₀ x₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 => H P P' lam V τ₀ τ₁ x₀ x₁ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- **The clause with walls contains the clause without.** -/
theorem ClassicalLimitWalls.classicalLimitOn (H : ClassicalLimitWalls L f Q) : ClassicalLimitOn L f Q :=
  classicalLimitOn_iff.2 fun P P' lam V τ₀ τ₁ x₀ x₁ S _ _ => classicalLimitWalls_iff.1 H P P' lam V τ₀ τ₁ x₀ x₁ S

/-- An observable does not see a relabelling of the torus. -/
theorem obs_rel (F : Obs) (B : GL (Fin 2) ℤ) (P P' : Coord 2 → ℝ) (r : Coord 2) :
    F.1 (gowdyPt (relP B P P') (relQ B P P') r) = F.1 (gowdyPt P P' r) := by
  rw [gowdyPt_rel]
  exact F.2 ⟨rho B, B, rfl⟩ _

/-- **The right-hand side of the limit is unchanged by a relabelling.** -/
theorem integral_rel (F : Obs) (h : ℝ → ℝ) (B : GL (Fin 2) ℤ) (P P' : Coord 2 → ℝ) (τ x₀ x₁ : ℝ) :
    ∫ θ in x₀..x₁, h θ * F.1 (gowdyPt (relP B P P') (relQ B P P') (pt τ θ)) =
      ∫ θ in x₀..x₁, h θ * F.1 (gowdyPt P P' (pt τ θ)) := by
  simp only [obs_rel]

/-- **States follow a solution exactly when they follow the relabelled one.** -/
theorem followsOn_rel_iff (B : GL (Fin 2) ℤ) :
    FollowsOn L f Q (relP B P P') (relQ B P P') τ₀ τ₁ x₀ x₁ ↔ FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ := by
  unfold FollowsOn
  simp only [integral_rel]

/-- The relabelled solution meets the same hypotheses, with the same `λ`, on the same region. -/
theorem SolvesOver.rel (S : SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁) (B : GL (Fin 2) ℤ) :
    SolvesOver L (relP B P P') (relQ B P P') lam V τ₀ τ₁ x₀ x₁ where
  isOpen := S.isOpen
  smP r hr := contDiffAt_relP B (S.smP r hr) (S.smP' r hr)
  smP' r hr := contDiffAt_relQ B (S.smP r hr) (S.smP' r hr)
  smL := S.smL
  vacuum := (rel_isVacuum_iff B S.isOpen (fun r hr => (S.smP r hr).of_le (by norm_num))
    (fun r hr => (S.smP' r hr).of_le (by norm_num)) S.smL).2 S.vacuum
  times := S.times
  interval := S.interval
  base_lt := S.base_lt
  region := S.region

/-- **The hypothesis with `g` is the hypothesis with `1` for the relabelled solution**, and the two conclusions are equivalent. -/
theorem table_rel_iff (B : GL (Fin 2) ℤ) (g : W) (hB : rho B = g) :
    ((∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, g • gowdyPt P P' r ∈ tile) ↔
      ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, (1 : W) • gowdyPt (relP B P P') (relQ B P P') r ∈ tile) ∧
    (FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ ↔ FollowsOn L f Q (relP B P P') (relQ B P P') τ₀ τ₁ x₀ x₁) := by
  refine ⟨forall₂_congr fun r _ => ?_, (followsOn_rel_iff B).symm⟩
  rw [one_smul, gowdyPt_rel, hB]
  rfl

/-- **`ClassicalLimitOn` is its case `g = 1`**: the clause for the solutions whose shapes lie in the table itself. -/
theorem classicalLimitOn_iff_one : ClassicalLimitOn L f Q ↔ ∀ P P' lam V τ₀ τ₁ x₀ x₁, SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁ →
    (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, gowdyPt P P' r ∈ tile) → FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ := by
  rw [classicalLimitOn_iff]
  constructor
  · intro H P P' lam V τ₀ τ₁ x₀ x₁ S h
    exact H P P' lam V τ₀ τ₁ x₀ x₁ S 1 fun r hr => by rw [one_smul]; exact h r hr
  · intro H P P' lam V τ₀ τ₁ x₀ x₁ S g hg
    obtain ⟨B, hB⟩ := g.2
    obtain ⟨h1, h2⟩ := table_rel_iff (L := L) (f := f) (Q := Q) (P := P) (P' := P') (τ₀ := τ₀) (τ₁ := τ₁) (x₀ := x₀) (x₁ := x₁) B g hB
    refine h2.2 (H _ _ lam V τ₀ τ₁ x₀ x₁ (S.rel B) fun r hr => ?_)
    have := h1.1 hg r hr
    rwa [one_smul] at this

/-! ## 5. What crossing adds -/

/-- **The family `x` of unit states follows `(P, P')`** on the interval during `[τ₀, τ₁]`: `FollowsOn` for a given `x`. -/
def FollowsBy (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) (P P' : Coord 2 → ℝ) (x : ∀ ħ, (Q ħ).H 0) (τ₀ τ₁ x₀ x₁ : ℝ) : Prop :=
  (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), VanishesOff h x₀ x₁ →
    Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Complex.exp (((∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

theorem followsOn_iff : FollowsOn L f Q P P' τ₀ τ₁ x₀ x₁ ↔ ∃ x, FollowsBy L f Q P P' x τ₀ τ₁ x₀ x₁ := Iff.rfl

/-- States that follow on an interval follow on every smaller one, at every shorter span of times. -/
theorem FollowsBy.mono {x : ∀ ħ, (Q ħ).H 0} (H : FollowsBy L f Q P P' x τ₀ τ₁ x₀ x₁) {σ₀ σ₁ y₀ y₁ : ℝ} (h0 : τ₀ ≤ σ₀)
    (h1 : σ₁ ≤ τ₁) (hx0 : x₀ ≤ y₀) (hx1 : y₁ ≤ x₁) (hy : y₀ ≤ y₁) (hL : x₁ - x₀ ≤ L) : FollowsBy L f Q P P' x σ₀ σ₁ y₀ y₁ := by
  refine ⟨H.1, fun τ hτ v h hh => ?_⟩
  have hh' : VanishesOff h x₀ x₁ := fun θ hθ => hh θ ⟨hx1.trans hθ.1, by linarith [hθ.2]⟩
  have e : ∫ θ in x₀..x₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) = ∫ θ in y₀..y₁, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hy]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc hx0 hx1) fun θ hθ => ?_
    have h2 : h.1 θ = 0 := by
      rcases le_or_gt θ y₀ with a | a
      · rw [← h.2.2 θ]
        exact hh _ ⟨by linarith [hθ.1.1], by linarith⟩
      · have b : y₁ < θ := by
          by_contra hn
          exact hθ.2 ⟨a, not_lt.1 hn⟩
        exact hh θ ⟨b.le, by linarith [hθ.1.2]⟩
    show h.1 θ * _ = 0
    rw [h2, zero_mul]
  rw [← e]
  exact H.2 τ ⟨h0.trans hτ.1, hτ.2.trans h1⟩ v h hh'

/-- **The earlier part of the region** is the region of the wider interval that the light cones reach at the time of the cut. -/
theorem coneRegion_early {σ : ℝ} (hσ : σ ≤ τ₁) : coneRegion τ₀ σ (x₀ - cone τ₁ σ) (x₁ + cone τ₁ σ) =
    {r | r ∈ coneRegion τ₀ τ₁ x₀ x₁ ∧ r 0 ≤ σ} := by
  ext r
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    rw [cone_of_le hσ, cone_of_le b] at c d
    refine ⟨⟨⟨a, b.trans hσ⟩, ?_, ?_⟩, b⟩ <;> rw [cone_of_le (b.trans hσ)] <;> linarith
  · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩
    rw [cone_of_le b] at c d
    refine ⟨⟨a, e⟩, ?_, ?_⟩ <;> rw [cone_of_le hσ, cone_of_le e] <;> linarith

/-- **The later part of the region** is the region of the same interval from the time of the cut on. -/
theorem coneRegion_later {σ : ℝ} (hσ : τ₀ ≤ σ) : coneRegion σ τ₁ x₀ x₁ = {r | r ∈ coneRegion τ₀ τ₁ x₀ x₁ ∧ σ ≤ r 0} := by
  ext r
  exact ⟨fun h => ⟨⟨⟨hσ.trans h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩

theorem SolvesOver.early (S : SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁) {σ : ℝ} (h0 : τ₀ ≤ σ) (h1 : σ ≤ τ₁) :
    SolvesOver L P P' lam V τ₀ σ (x₀ - cone τ₁ σ) (x₁ + cone τ₁ σ) where
  isOpen := S.isOpen
  smP := S.smP
  smP' := S.smP'
  smL := S.smL
  vacuum := S.vacuum
  times := h0
  interval := by linarith [S.interval, cone_nonneg τ₁ σ]
  base_lt := by
    have := S.base_lt
    rw [cone_of_le S.times] at this
    rw [cone_of_le h1, cone_of_le h0]
    linarith
  region := by
    rw [coneRegion_early h1]
    exact fun r hr => S.region hr.1

theorem SolvesOver.later (S : SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁) {σ : ℝ} (h0 : τ₀ ≤ σ) (h1 : σ ≤ τ₁) :
    SolvesOver L P P' lam V σ τ₁ x₀ x₁ where
  isOpen := S.isOpen
  smP := S.smP
  smP' := S.smP'
  smL := S.smL
  vacuum := S.vacuum
  times := h1
  interval := S.interval
  base_lt := by
    have := S.base_lt
    have h2 := Real.exp_le_exp.2 (neg_le_neg h0)
    rw [cone_of_le S.times] at this
    rw [cone_of_le h1]
    linarith
  region := by
    rw [coneRegion_later h0]
    exact fun r hr => S.region hr.1

/-- **Two pieces with a common time lie in the same copy.** If the closed earlier and the closed later piece of a region, cut at `τc`, lie in the
copies of `g₁` and `g₂`, then `g₁ = g₂`: the shapes at the time `τc` are in both, and the copies are disjoint. A cut between two different
copies has to leave out the time of the crossing. -/
theorem same_copy_of_common_time {τc : ℝ} (h0 : τ₀ ≤ τc) (h1 : τc ≤ τ₁) (hx : x₀ ≤ x₁) {g₁ g₂ : W}
    (early : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, r 0 ≤ τc → g₁ • gowdyPt P P' r ∈ tile)
    (later : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, τc ≤ r 0 → g₂ • gowdyPt P P' r ∈ tile) : g₁ = g₂ := by
  have hm : pt τc x₀ ∈ coneRegion τ₀ τ₁ x₀ x₁ := interval_mem ⟨h0, h1⟩ ⟨le_rfl, hx⟩
  exact copy_unique (later _ hm le_rfl) (subset_closure (early _ hm le_rfl))

/-- **At the crossing the shape is on a wall**: if before `τc` the shapes lie in one copy and after `τc` in another, the shape at `τc` over every
point of the interval is in no copy. -/
theorem crossing_on_wall {τc θ : ℝ} (h0 : τ₀ < τc) (h1 : τc < τ₁) (hθ : θ ∈ Icc x₀ x₁) {g₁ g₂ : W} (hg : g₁ ≠ g₂)
    (hP : ContinuousAt P (pt τc θ)) (hP' : ContinuousAt P' (pt τc θ))
    (before : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, r 0 < τc → g₁ • gowdyPt P P' r ∈ tile)
    (after : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, τc < r 0 → g₂ • gowdyPt P P' r ∈ tile) : gowdyPt P P' (pt τc θ) ∈ noCopy := by
  have hpt : ContinuousAt (fun t : ℝ => pt t θ) τc := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact continuousAt_id
    · exact continuousAt_const
  have hc : ∀ g : W, ContinuousAt (fun t : ℝ => g • gowdyPt P P' (pt t θ)) τc := fun g =>
    (ContinuousAt.comp (f := fun t : ℝ => pt t θ) (g := gowdyPt P P') (continuousAt_gowdyPt hP hP') hpt).const_smul g
  have c1 : g₁ • gowdyPt P P' (pt τc θ) ∈ closure tile := by
    refine mem_closure_of_tendsto ((hc g₁).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τc))) ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with t ht
    exact before _ (interval_mem ⟨ht.1.le, (ht.2.trans h1).le⟩ hθ) ht.2
  have c2 : g₂ • gowdyPt P P' (pt τc θ) ∈ closure tile := by
    refine mem_closure_of_tendsto ((hc g₂).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi τc))) ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    exact after _ (interval_mem ⟨(h0.trans ht.1).le, ht.2.le⟩ hθ) ht.1
  exact fun g h => hg ((copy_unique h c1).trans (copy_unique h c2).symm)

/-- **Without walls: two families of states, and none at the crossing.** From `ClassicalLimitOn`, for a solution whose shapes lie in the copy of
`g₁` before the time `τc` and in the copy of `g₂` after it: for every `τa < τc < τb` there are states `x` that follow it during `[τ₀, τa]` and states
`y` that follow it during `[τb, τ₁]`. Nothing relates `x` and `y`, and nothing is said of `τc`. -/
theorem _root_.RH.GravityLaw.HoleLimit.ClassicalLimitOn.cut (H : ClassicalLimitOn L f Q) (S : SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁)
    {τc : ℝ} {g₁ g₂ : W} (before : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, r 0 < τc → g₁ • gowdyPt P P' r ∈ tile)
    (after : ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, τc < r 0 → g₂ • gowdyPt P P' r ∈ tile) :
    ∀ τa ∈ Ico τ₀ τc, ∀ τb ∈ Ioc τc τ₁, ∃ x y : ∀ ħ, (Q ħ).H 0,
      FollowsBy L f Q P P' x τ₀ τa x₀ x₁ ∧ FollowsBy L f Q P P' y τb τ₁ x₀ x₁ := by
  intro τa ha τb hb
  have a1 : τa ≤ τ₁ := (ha.2.trans hb.1).le.trans hb.2
  have b0 : τ₀ ≤ τb := ha.1.trans (ha.2.trans hb.1).le
  have hc := cone_nonneg τ₁ τa
  have Sa := S.early ha.1 a1
  obtain ⟨x, hx⟩ := classicalLimitOn_iff.1 H _ _ _ _ _ _ _ _ Sa g₁ fun r hr => by
    rw [coneRegion_early a1] at hr
    exact before r hr.1 (hr.2.trans_lt ha.2)
  obtain ⟨y, hy⟩ := classicalLimitOn_iff.1 H _ _ _ _ _ _ _ _ (S.later b0 hb.2) g₂ fun r hr => by
    rw [coneRegion_later b0] at hr
    exact after r hr.1 (hb.1.trans_le hr.2)
  have hx' : FollowsBy L f Q P P' x τ₀ τa (x₀ - cone τ₁ τa) (x₁ + cone τ₁ τa) := hx
  exact ⟨x, y, hx'.mono le_rfl le_rfl (by linarith) (by linarith) S.interval.le
    (by linarith [Sa.base_lt, cone_nonneg τa τ₀]), hy⟩

/-- **With walls: one family of states for all the times.** From `ClassicalLimitWalls`, for the same solution, with no hypothesis on the copies: the
same `x` follows it during `[τ₀, τ₁]`, so before the crossing, at it and after it. -/
theorem ClassicalLimitWalls.cross (H : ClassicalLimitWalls L f Q) (S : SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁) :
    ∃ x : ∀ ħ, (Q ħ).H 0, FollowsBy L f Q P P' x τ₀ τ₁ x₀ x₁ ∧ ∀ τc ∈ Icc τ₀ τ₁,
      FollowsBy L f Q P P' x τ₀ τc x₀ x₁ ∧ FollowsBy L f Q P P' x τc τ₁ x₀ x₁ := by
  obtain ⟨x, hx⟩ := classicalLimitWalls_iff.1 H _ _ _ _ _ _ _ _ S
  have hx' : FollowsBy L f Q P P' x τ₀ τ₁ x₀ x₁ := hx
  have hL : x₁ - x₀ ≤ L := by linarith [S.base_lt, cone_nonneg τ₁ τ₀]
  exact ⟨x, hx', fun τc hc => ⟨hx'.mono le_rfl hc.2 le_rfl le_rfl S.interval.le hL,
    hx'.mono hc.1 le_rfl le_rfl le_rfl S.interval.le hL⟩⟩

/-- **There are solutions that cross a wall**, on every circle: `P = τ + log(13/12)`, `Q = 5/13`. Its shape is in the table before `τ = 0`, at the
point `(5 + 12i)/13` of the unit circle at `τ = 0`, and in the copy of the swap `unitW` after it. -/
theorem exists_crossing (hL : 0 < L) : ∃ (P P' lam : Coord 2 → ℝ) (V : Set (Coord 2)) (τ₀ τc τ₁ x₀ x₁ : ℝ) (g₁ g₂ : W),
    SolvesOver L P P' lam V τ₀ τ₁ x₀ x₁ ∧ τ₀ < τc ∧ τc < τ₁ ∧ g₁ ≠ g₂ ∧
      (∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, r 0 < τc → g₁ • gowdyPt P P' r ∈ tile) ∧
      ∀ r ∈ coneRegion τ₀ τ₁ x₀ x₁, τc < r 0 → g₂ • gowdyPt P P' r ∈ tile := by
  obtain ⟨ε, h0, h1, h2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ε ≤ L / 8 :=
    ⟨min (1 / 8) (L / 8), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have him : ∀ r : Coord 2, (gowdyPt (tiltP 1 0 (Real.log (13 / 12))) (fun _ => 5 / 13) r).im = 12 / 13 * Real.exp (-r 0) := fun r => by
    show Real.exp (-(1 * r 0 + 0 * r 1 + Real.log (13 / 12))) = _
    rw [show -(1 * r 0 + 0 * r 1 + Real.log (13 / 12)) = -Real.log (13 / 12) + -r 0 by ring, Real.exp_add, Real.exp_neg (Real.log _),
      Real.exp_log (by norm_num)]
    norm_num
  have hre : ∀ r : Coord 2, (gowdyPt (tiltP 1 0 (Real.log (13 / 12))) (fun _ => 5 / 13) r).re = 5 / 13 := fun r => rfl
  refine ⟨tiltP 1 0 (Real.log (13 / 12)), fun _ => 5 / 13, tiltL 1 0, univ, -ε, 0, ε, 0, ε, 1, unitW,
    ⟨isOpen_univ, fun _ _ => (contDiff_tiltP _ _ _).contDiffAt, fun _ _ => contDiffAt_const,
      fun _ _ => (contDiff_tiltL _ _).contDiffAt, tilt_isVacuum _ _ _ _, by linarith, h0, ?_, subset_univ _⟩,
    by linarith, h0, fun h => ?_, fun r _ hr => ?_, fun r hm hr => ?_⟩
  · rw [cone_of_le (by linarith), neg_neg]
    have e1 : Real.exp ε ≤ 1 + 2 * ε := by
      have h3 := Real.add_one_le_exp (-ε)
      have h4 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h5 := Real.exp_pos ε
      nlinarith
    have e2 := Real.add_one_le_exp (-ε)
    linarith
  · have := chi_swaps.2.2
    rw [← h, chi_one] at this
    norm_num at this
  · rw [one_smul]
    have h3 : 1 < Real.exp (-r 0) := Real.one_lt_exp_iff.2 (by linarith)
    refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_⟩
    rw [HoleTable.normSq_eq, hre, him]
    nlinarith
  · have h3 : Real.exp (-r 0) < 1 := by simpa using hr
    have h4 := Real.exp_pos (-r 0)
    have h5 : 3 / 4 ≤ Real.exp (-r 0) ^ 2 := by
      have h6 := Real.add_one_le_exp (-2 * r 0)
      rw [Gowdy.exp_neg_two] at h6
      linarith [hm.1.2]
    have hn : 0 < (5 / 13 : ℝ) ^ 2 + (12 / 13 * Real.exp (-r 0)) ^ 2 := by positivity
    have e1 := BianchiNine.unitRefl_re (gowdyPt (tiltP 1 0 (Real.log (13 / 12))) (fun _ => 5 / 13) r)
    have e2 := BianchiNine.unitRefl_im (gowdyPt (tiltP 1 0 (Real.log (13 / 12))) (fun _ => 5 / 13) r)
    rw [hre, him] at e1 e2
    rw [unitW_smul]
    refine ⟨by rw [e1]; positivity, by rw [e1, div_lt_iff₀ hn]; nlinarith, ?_⟩
    have key : ∀ N x y : ℝ, 0 < N → N = x ^ 2 + y ^ 2 → N < 1 → 1 < (x / N) ^ 2 + (y / N) ^ 2 := by
      intro N x y h6 h7 h8
      have h9 : (x / N) ^ 2 + (y / N) ^ 2 = 1 / N := by
        rw [div_pow, div_pow, ← add_div, ← h7]
        field_simp
      rw [h9]
      exact one_lt_one_div h6 h8
    rw [HoleTable.normSq_eq, e1, e2]
    exact key _ _ _ hn rfl (by nlinarith)

/-! ## 6. The hole all the way to the horizon -/

section hole

variable {M a k Z₀ : ℝ}

/-- **The clause with walls speaks of the hole on every region of the wedge**, `a = 0` included, with no hypothesis on the table. -/
theorem ClassicalLimitWalls.kerr (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k) :
    FollowsOn L f Q (kerrP M a k) (kerrQ M a k) τ₀ τ₁ x₀ x₁ :=
  H _ _ (kerrLam M a k) (wedge k) τ₀ τ₁ x₀ x₁ (isOpen_wedge k) (fun _ hr => contDiffAt_kerrP a hM hk hr)
    (fun _ hr => contDiffAt_kerrQ a hM hk hr) (fun _ hr => contDiffAt_kerrLam a hM hk hr) (kerr_interior_isVacuum hM hk hkM)
    hτ hx hL hR

/-- **The same for the inner wedge.** -/
theorem ClassicalLimitWalls.kerr_inner (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L) (hR : coneRegion τ₀ τ₁ x₀ x₁ ⊆ wedge k) :
    FollowsOn L f Q (kerrPin M a k) (kerrQin M a k) τ₀ τ₁ x₀ x₁ :=
  H _ _ (kerrLamIn M a k) (wedge k) τ₀ τ₁ x₀ x₁ (isOpen_wedge k) (fun _ hr => contDiffAt_kerrPin hM hk hkM hr)
    (fun _ hr => contDiffAt_kerrQin hM hk hkM hr) (fun _ hr => contDiffAt_kerrLamIn hM hk hkM hr) (kerr_inner_isVacuum hM hk hkM)
    hτ hx hL hR

/-- **The same for every cover of the hole.** -/
theorem ClassicalLimitWalls.kerr_cover (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (α β c : ℝ) (hτ : τ₀ ≤ τ₁) (hx : x₀ < x₁) (hL : x₁ - x₀ + 2 * cone τ₁ τ₀ < L)
    (hR : coneRegion (τ₀ + c) (τ₁ + c) (Real.exp (-c) * x₀) (Real.exp (-c) * x₁) ⊆ wedge k) :
    FollowsOn L f Q (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) τ₀ τ₁ x₀ x₁ :=
  H _ _ (fun r => kerrLam M a k (zoom c r)) (zoom c ⁻¹' wedge k) τ₀ τ₁ x₀ x₁
    ((isOpen_wedge k).preimage (contDiff_zoom c (m := 0)).continuous)
    (fun _ hr => contDiffAt_coverP α (contDiffAt_kerrP a hM hk hr))
    (fun _ hr => contDiffAt_coverQ α β (contDiffAt_kerrQ a hM hk hr))
    (fun _ hr => contDiffAt_zoom_comp (contDiffAt_kerrLam a hM hk hr))
    (cover_isVacuum (isOpen_wedge k) (fun _ hr => contDiffAt_kerrP a hM hk hr) (fun _ hr => contDiffAt_kerrQ a hM hk hr)
      (fun _ hr => contDiffAt_kerrLam a hM hk hr) (kerr_interior_isVacuum hM hk hkM) α β c)
    hτ hx hL fun _ hr => hR (mem_coneRegion_zoom.1 hr)

/-- The base of the region at `Z₀` is shorter than `k − |Z₀|`, for every later time. -/
theorem later_base_lt (hZ : |Z₀| < k) (hL : k - |Z₀| ≤ L) (hτ : -Real.log ((k - |Z₀|) / 4) ≤ τ₁) :
    Z₀ + (k - |Z₀|) / 4 - (Z₀ - (k - |Z₀|) / 4) + 2 * cone τ₁ (-Real.log ((k - |Z₀|) / 4)) < L := by
  rw [cone_of_le hτ, neg_neg, Real.exp_log (by linarith)]
  linarith [Real.exp_pos (-τ₁)]

/-- **The limit follows the hole for all later times.** For `|Z₀| < k`, `δ = (k − |Z₀|)/4` and a circle of length at least `k − |Z₀|`: for every
`τ₁ ≥ −log δ` there are states that follow the hole on `[Z₀ − δ, Z₀ + δ]` from the time `−log δ` to the time `τ₁`. The horizon is `τ₁ = ∞`. -/
theorem ClassicalLimitWalls.kerr_later (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2)
    (hZ : |Z₀| < k) (hL : k - |Z₀| ≤ L) : ∀ τ₁, -Real.log ((k - |Z₀|) / 4) ≤ τ₁ →
      FollowsOn L f Q (kerrP M a k) (kerrQ M a k) (-Real.log ((k - |Z₀|) / 4)) τ₁ (Z₀ - (k - |Z₀|) / 4) (Z₀ + (k - |Z₀|) / 4) :=
  fun τ₁ hτ => H.kerr hM hk hkM hτ (by linarith) (later_base_lt hZ hL hτ) ((coneRegion_subset_wedge hZ).2 τ₁ hτ)

/-- **For all later times in the inner wedge.** -/
theorem ClassicalLimitWalls.kerr_inner_later (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k)
    (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (hL : k - |Z₀| ≤ L) : ∀ τ₁, -Real.log ((k - |Z₀|) / 4) ≤ τ₁ →
      FollowsOn L f Q (kerrPin M a k) (kerrQin M a k) (-Real.log ((k - |Z₀|) / 4)) τ₁ (Z₀ - (k - |Z₀|) / 4) (Z₀ + (k - |Z₀|) / 4) :=
  fun τ₁ hτ => H.kerr_inner hM hk hkM hτ (by linarith) (later_base_lt hZ hL hτ) ((coneRegion_subset_wedge hZ).2 τ₁ hτ)

/-- **For all later times on every cover**, over the point `e^c Z₀`, on a circle of length at least `e^c (k − |Z₀|)`. -/
theorem ClassicalLimitWalls.kerr_cover_later (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hk : 0 < k)
    (hkM : k ^ 2 = M ^ 2 - a ^ 2) (α β c : ℝ) (hZ : |Z₀| < k) (hL : Real.exp c * (k - |Z₀|) ≤ L) :
    ∀ τ₁, -Real.log ((k - |Z₀|) / 4) - c ≤ τ₁ →
      FollowsOn L f Q (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) (-Real.log ((k - |Z₀|) / 4) - c) τ₁
        (Real.exp c * (Z₀ - (k - |Z₀|) / 4)) (Real.exp c * (Z₀ + (k - |Z₀|) / 4)) := by
  intro τ₁ hτ
  have hc := Real.exp_pos c
  have hδ : 0 < (k - |Z₀|) / 4 := by linarith
  have e : ∀ x : ℝ, Real.exp (-c) * (Real.exp c * x) = x := fun x => by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine H.kerr_cover hM hk hkM α β c hτ (mul_lt_mul_of_pos_left (by linarith) hc) ?_ ?_
  · rw [cone_of_le hτ, show -(-Real.log ((k - |Z₀|) / 4) - c) = c + Real.log ((k - |Z₀|) / 4) by ring, Real.exp_add, Real.exp_log hδ]
    linarith [Real.exp_pos (-τ₁)]
  · rw [e, e, sub_add_cancel]
    exact (coneRegion_subset_wedge hZ).2 (τ₁ + c) (by linarith)

/-- **The hole without rotation**: its shape is on a wall at every point, no `g` meets the hypothesis of `ClassicalLimitOn`, and the clause with walls
follows it for all later times. -/
theorem ClassicalLimitWalls.schwarzschild (H : ClassicalLimitWalls L f Q) (hM : 0 < M) (hZ : |Z₀| < M) (hL : M - |Z₀| ≤ L) :
    (∀ q, holeShape M 0 M q ∈ noCopy) ∧ ∀ τ₁, -Real.log ((M - |Z₀|) / 4) ≤ τ₁ →
      FollowsOn L f Q (kerrP M 0 M) (kerrQ M 0 M) (-Real.log ((M - |Z₀|) / 4)) τ₁ (Z₀ - (M - |Z₀|) / 4) (Z₀ + (M - |Z₀|) / 4) :=
  ⟨fun q g => schwarzschild_not_in_table M M q g, H.kerr_later hM hM (by ring) hZ hL⟩

/-! ## 7. The hole of a prime crosses walls for ever -/

/-- **A path that leaves every copy for good meets a wall after every time.** -/
theorem meets_wall_of_leaves {z : ℝ → ℍ} {T : ℝ} (hc : ∀ t, T < t → ContinuousAt z t)
    (hl : ∀ g : W, ∀ᶠ t in atTop, g • z t ∉ tile) : ∃ t, T < t ∧ z t ∈ noCopy := by
  by_contra hn
  have h1 : ∀ t, T < t → ∃ g : W, g • z t ∈ tile := fun t ht => by
    by_contra h
    push Not at h
    exact hn ⟨t, ht, h⟩
  obtain ⟨g, hg⟩ := h1 (T + 1) (by linarith)
  have key : ∀ t ∈ Ioi T, g • z t ∈ tile := by
    intro t ht
    have h := isPreconnected_Ioi.induction₂ (s := Ioi T) (fun a b => ∀ g : W, g • z a ∈ tile → g • z b ∈ tile) (fun a ha => ?_)
      (fun a b c _ _ _ hab hbc g hg => hbc g (hab g hg)) (fun a b ha hb hab g hg => ?_) (show T + 1 ∈ Ioi T by simp) ht
    · exact h g hg
    · obtain ⟨g₀, h₀⟩ := h1 a ha
      have h2 := ((hc a ha).const_smul g₀).preimage_mem_nhds (isOpen_tile.mem_nhds h₀)
      filter_upwards [nhdsWithin_le_nhds h2] with b hb g hg
      rw [copy_unique h₀ (subset_closure hg)]
      exact hb
    · obtain ⟨g₀, h₀⟩ := h1 a ha
      rw [copy_unique (hab g₀ h₀) (subset_closure hg)]
      exact h₀
  obtain ⟨t, h2, h3⟩ := ((hl g).and (eventually_gt_atTop T)).exists
  exact h2 (key t h3)

/-- **A hole with `Ω₊` irrational crosses walls for ever.** -/
theorem crosses_for_ever (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (hirr : Irrational (omp M a)) :
    ∀ T : ℝ, ∃ t, T < t ∧ pt t Z₀ ∈ wedge k ∧ holeShape M a k (pt t Z₀) ∈ noCopy := by
  intro T
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (HoleTable.eventually_wedge_path hZ)
  have hpt : ∀ t, ContinuousAt (fun t : ℝ => pt t Z₀) t := fun t => by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact continuousAt_id
    · exact continuousAt_const
  obtain ⟨t, h1, h2⟩ := meets_wall_of_leaves (z := fun t => holeShape M a k (pt t Z₀)) (T := max T T')
    (fun t ht => ContinuousAt.comp (f := fun t : ℝ => pt t Z₀) (g := holeShape M a k)
      (HoleTable.continuousAt_holeShape a hM hk (hT' t ((le_max_right _ _).trans ht.le))) (hpt t))
    (HoleTable.leaves_every_copy hM hk hkM hZ hirr)
  exact ⟨t, (le_max_left _ _).trans_lt h1, hT' t ((le_max_right _ _).trans h1.le), h2⟩

/-- **The hole of a prime crosses walls for ever**: for the rung of `p` and `|Z₀| < (p − 1)/4` there is after every time a time at which the shape is
on a wall. -/
theorem rung_crosses_for_ever {p : ℕ} (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) : ∀ T : ℝ, ∃ t, T < t ∧
    holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀) ∈ noCopy := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  intro T
  obtain ⟨t, ht, -, h⟩ := crosses_for_ever (by positivity) (by linarith) (HoleTable.rung_k h1).1 hZ (HoleTable.rung_omp_irrational hp) T
  exact ⟨t, ht, h⟩

/-- **What the clause with walls says of the hole of a prime.** On `[Z₀ − δ, Z₀ + δ]`, `δ = (k − |Z₀|)/4`, `k = (p − 1)/4`: after every time `T` there is a time
`τ₁` such that the shape at `(τ₁, Z₀)` is on a wall, no `g` meets the hypothesis of `ClassicalLimitOn` on the region up to `τ₁`, and there are states
that follow the hole up to `τ₁`. -/
theorem ClassicalLimitWalls.rung (H : ClassicalLimitWalls L f Q) {p : ℕ} (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4)
    (hL : ((p : ℝ) - 1) / 4 - |Z₀| ≤ L) (T : ℝ) : ∃ τ₁, T < τ₁ ∧
      holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt τ₁ Z₀) ∈ noCopy ∧
      (¬∃ g : W, ∀ r ∈ coneRegion (-Real.log ((((p : ℝ) - 1) / 4 - |Z₀|) / 4)) τ₁ (Z₀ - (((p : ℝ) - 1) / 4 - |Z₀|) / 4)
        (Z₀ + (((p : ℝ) - 1) / 4 - |Z₀|) / 4), g • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) r ∈ tile) ∧
      FollowsOn L f Q (kerrP (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4)) (kerrQ (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4))
        (-Real.log ((((p : ℝ) - 1) / 4 - |Z₀|) / 4)) τ₁ (Z₀ - (((p : ℝ) - 1) / 4 - |Z₀|) / 4)
        (Z₀ + (((p : ℝ) - 1) / 4 - |Z₀|) / 4) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨t, ht, h⟩ := rung_crosses_for_ever hp hZ (max T (-Real.log ((((p : ℝ) - 1) / 4 - |Z₀|) / 4)))
  have h2 := (le_max_right _ _).trans ht.le
  refine ⟨t, (le_max_left _ _).trans_lt ht, h, ?_, H.kerr_later (by positivity) (by linarith) (HoleTable.rung_k h1).1 hZ hL t h2⟩
  rintro ⟨g, hg⟩
  exact h g (hg _ (interval_mem ⟨h2, le_rfl⟩ ⟨by linarith, by linarith⟩))

end hole

end RH.GravityLaw.WallCrossing
