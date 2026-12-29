import Vendor.Whole.Dec29.FractalFabric.Settle

/-!
# Two crossed units of flux: the clog costs at least 2 on every block

Tom, 2026-12-29: "Cross two glugs / Put units in two crossed sheets, where they can't drain, and find what the clog costs".

One unit through the planes `0, 1` and one through the planes `2, 3` of `(ℤ/L)⁴`. The tree has that the twisted action of `SU(2)` is then at least some `δ > 0` on each block (`RH.TwinObjects.hard_floor`), with a `δ` that is not known and may fall with `L`. Here it is a number, and it does not fall.

* `far`: the distance of two elements of `SU(2)` on the three-sphere. `1 − c0` of a face is half the square of the distance from its sign.
* **`sheet_le`**: the two lines round a sheet commute, up to the sign of the sheet, to within the sum of the distances of its faces.
* **`point_le`**: so for every field, any signs and any `L`, the four lines through a site are a field on one single site, and in the mean over the sites it costs at most what the field costs. A block never makes a clog cheaper than a point does.
* **`unit_two`**: on one site two crossed units cost at least `2`: four elements of `SU(2)`, two pairs that anticommute, and every element of one pair commuting with the other pair, cannot be. **`clog_floor`**: at least `2` on every block.

`ClogCost.lean` has the other side: at most `π²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Clog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.GlugRest

/-! ## Distance on the three-sphere -/

/-- The distance of two elements. -/
def far (X Y : SUN 2) : ℝ := √(2 - 2 * c0 (X * Y⁻¹))

/-- An element as a point of four-space. -/
def pt (X : SUN 2) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![c0 X, c1 X, c2 X, c3 X]

lemma c0_div (X Y : SUN 2) : c0 (X * Y⁻¹) = c0 X * c0 Y + c1 X * c1 Y + c2 X * c2 Y + c3 X * c3 Y := by
  rw [c0_mul, c0_inv, c1_inv, c2_inv, c3_inv]; ring

lemma far_dist (X Y : SUN 2) : far X Y = dist (pt X) (pt Y) := by
  have h1 := sum_sq X
  have h2 := sum_sq Y
  rw [EuclideanSpace.dist_eq]
  unfold far pt
  congr 1
  simp only [Fin.sum_univ_four, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [c0_div]
  linear_combination -h1 - h2

lemma far_tri (X Y Z : SUN 2) : far X Z ≤ far X Y + far Y Z := by rw [far_dist, far_dist, far_dist]; exact dist_triangle _ _ _
lemma far_self (X : SUN 2) : far X X = 0 := by rw [far_dist, dist_self]
lemma far_nonneg (X Y : SUN 2) : 0 ≤ far X Y := sqrt_nonneg _

lemma far_left (G X Y : SUN 2) : far (G * X) (G * Y) = far X Y := by
  unfold far
  rw [show G * X * (G * Y)⁻¹ = G * (X * Y⁻¹ * G⁻¹) by group, half_comm, show X * Y⁻¹ * G⁻¹ * G = X * Y⁻¹ by group]

lemma far_right (G X Y : SUN 2) : far (X * G) (Y * G) = far X Y := by unfold far; rw [show X * G * (Y * G)⁻¹ = X * Y⁻¹ by group]

lemma c0_le (X : SUN 2) : c0 X ≤ 1 := by nlinarith [sum_sq X, sq_nonneg (c1 X), sq_nonneg (c2 X), sq_nonneg (c3 X), sq_nonneg (c0 X - 1)]

lemma far_sq (X Y : SUN 2) : far X Y ^ 2 = 2 - 2 * c0 (X * Y⁻¹) := sq_sqrt (by linarith [c0_le (X * Y⁻¹)])

/-! ## A sheet -/

variable {L : ℕ}

/-- How far a face is from its sign. -/
def off (U : LatticeConfig 2 L) (b : LatticeSite L → ZMod 2) (μ ν : Fin 4) (x : LatticeSite L) : ℝ := far (plaquetteHolonomy U x μ ν) (cs (b x))

/-- Moving one link of direction `ν` across a line of direction `μ`. -/
theorem line_link_le (U : LatticeConfig 2 L) (b : LatticeSite L → ZMod 2) (μ ν : Fin 4) (k : ℕ) (x : LatticeSite L) :
    far (line U μ k x * U (steps μ k x) ν) (cs (∑ i ∈ range k, b (steps μ i x)) * (U x ν * line U μ k (latticeShift x ν))) ≤ ∑ i ∈ range k, off U b μ ν (steps μ i x) := by
  induction k generalizing x with
  | zero => simp [line, steps, cs_zero, far_self]
  | succ k ih =>
    set M := line U μ k (latticeShift (latticeShift x μ) ν) with hM
    set s := ∑ i ∈ range k, b (steps μ i (latticeShift x μ)) with hs
    have e1 : line U μ (k + 1) x * U (steps μ (k + 1) x) ν = U x μ * (line U μ k (latticeShift x μ) * U (steps μ k (latticeShift x μ)) ν) := by rw [steps_succ, line, mul_assoc]
    have e2 : cs (∑ i ∈ range (k + 1), b (steps μ i x)) * (U x ν * line U μ (k + 1) (latticeShift x ν)) = cs s * (cs (b x) * (U x ν * U (latticeShift x ν) μ)) * M := by
      rw [sum_range_succ', cs_add, line, latticeShift_comm x ν μ]
      simp only [steps_succ, mul_assoc]; rfl
    have e3 : U x μ * (cs s * (U (latticeShift x μ) ν * M)) = cs s * (U x μ * U (latticeShift x μ) ν) * M := by
      rw [← mul_assoc, ← cs_comm]; simp only [mul_assoc]
    rw [e1, e2, sum_range_succ']
    refine (far_tri _ (U x μ * (cs s * (U (latticeShift x μ) ν * M))) _).trans (add_le_add ?_ ?_)
    · rw [far_left]; exact ih (latticeShift x μ)
    · rw [e3, far_right, far_left, ← far_right (U x ν * U (latticeShift x ν) μ)⁻¹, mul_inv_cancel_right]
      refine le_of_eq ?_
      show far _ _ = far (plaquetteHolonomy U x μ ν) (cs (b x))
      unfold plaquetteHolonomy
      rw [mul_inv_rev]; simp only [mul_assoc]

/-- Moving a closed line of direction `μ` along a line of direction `ν`. -/
theorem line_line_le {U : LatticeConfig 2 L} {S : LatticeSite L → ZMod 2} {ε : LatticeSite L → ℝ} {μ ν : Fin 4}
    (hS : ∀ x, far (line U μ L x * U x ν) (cs (S x) * (U x ν * line U μ L (latticeShift x ν))) ≤ ε x) (j : ℕ) (x : LatticeSite L) :
    far (line U μ L x * line U ν j x) (cs (∑ i ∈ range j, S (steps ν i x)) * (line U ν j x * line U μ L (steps ν j x))) ≤ ∑ i ∈ range j, ε (steps ν i x) := by
  induction j generalizing x with
  | zero => simp [line, steps, cs_zero, far_self]
  | succ j ih =>
    set y := latticeShift x ν with hy
    set s := ∑ i ∈ range j, S (steps ν i y) with hs
    have e1 : line U μ L x * line U ν (j + 1) x = line U μ L x * U x ν * line U ν j y := by rw [line, mul_assoc]
    have e2 : cs (∑ i ∈ range (j + 1), S (steps ν i x)) * (line U ν (j + 1) x * line U μ L (steps ν (j + 1) x)) =
        cs (S x) * U x ν * (cs s * (line U ν j y * line U μ L (steps ν j y))) := by
      rw [sum_range_succ', cs_add, cs_comm _ (cs _), line, steps_succ]
      simp only [steps_succ, mul_assoc]
      rw [← mul_assoc (U x ν) (cs s), ← cs_comm]; simp only [mul_assoc]; rfl
    have e3 : cs (S x) * (U x ν * line U μ L y) * line U ν j y = cs (S x) * U x ν * (line U μ L y * line U ν j y) := by simp only [mul_assoc]
    rw [e1, e2, sum_range_succ', add_comm]
    refine (far_tri _ (cs (S x) * (U x ν * line U μ L y) * line U ν j y) _).trans (add_le_add ?_ ?_)
    · rw [far_right]; exact hS x
    · rw [e3, far_left]; exact ih y

/-- **The lines round a sheet commute, up to its sign, to within the sum of the distances of its faces.** -/
theorem sheet_le (U : LatticeConfig 2 L) (b : LatticeSite L → ZMod 2) (μ ν : Fin 4) (x : LatticeSite L) :
    far (line U μ L x * line U ν L x) (cs (sheetSum b μ ν x) * (line U ν L x * line U μ L x)) ≤ ∑ j ∈ range L, ∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x)) := by
  have h1 : ∀ x, far (line U μ L x * U x ν) (cs (∑ i ∈ range L, b (steps μ i x)) * (U x ν * line U μ L (latticeShift x ν))) ≤ ∑ i ∈ range L, off U b μ ν (steps μ i x) := fun x => by
    have := line_link_le U b μ ν L x
    rwa [steps_period] at this
  have h2 := line_line_le h1 L x
  rwa [steps_period] at h2

theorem sheet_sq (U : LatticeConfig 2 L) (b : LatticeSite L → ZMod 2) (μ ν : Fin 4) (x : LatticeSite L) :
    far (line U μ L x * line U ν L x) (cs (sheetSum b μ ν x) * (line U ν L x * line U μ L x)) ^ 2 ≤ (L : ℝ) ^ 2 * ∑ j ∈ range L, ∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x)) ^ 2 := by
  calc _ ≤ (∑ j ∈ range L, ∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x))) ^ 2 := pow_le_pow_left₀ (far_nonneg _ _) (sheet_le U b μ ν x) 2
    _ ≤ L * ∑ j ∈ range L, (∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x))) ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := range L) (f := fun j => ∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x)))
    _ ≤ L * ∑ j ∈ range L, (L * ∑ i ∈ range L, off U b μ ν (steps μ i (steps ν j x)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        simpa using sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i => off U b μ ν (steps μ i (steps ν j x)))
    _ = _ := by rw [← mul_sum]; ring

/-! ## From a block to a point -/

/-- What one face costs, against its sign. -/
def cost (s : ZMod 2) (P : SUN 2) : ℝ := 1 - (-1 : ℝ) ^ s.val * (rtr P / 2)

lemma cost_far (s : ZMod 2) (P : SUN 2) : cost s P = far P (cs s) ^ 2 / 2 := by
  have h : c0 (P * (cs s)⁻¹) = (-1 : ℝ) ^ s.val * (rtr P / 2) := by rw [cs_inv, ← cs_comm, ← rtr_c0, rtr_cs_mul, mul_div_assoc]
  rw [far_sq, h]; unfold cost; ring

/-- The cost of a field on one single site. -/
def unitCost (n : Tw) (A : Fin 4 → SUN 2) : ℝ := ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (n (plane μ ν)) (A μ * A ν * (A μ)⁻¹ * (A ν)⁻¹)

lemma unit_far (s : ZMod 2) (A B : SUN 2) : cost s (A * B * A⁻¹ * B⁻¹) = far (A * B) (cs s * (B * A)) ^ 2 / 2 := by
  rw [cost_far, ← far_right (B * A)]
  congr 3; group

variable [NeZero L]

lemma sum_circle {M : Type*} [AddCommMonoid M] (f : ZMod L → M) (a : ZMod L) : ∑ i ∈ range L, f (a + (i : ZMod L)) = ∑ z, f z := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) f]
  refine sum_nbij' (fun i => (i : ZMod L)) (fun z => z.val) (fun _ _ => mem_univ _) (fun z _ => mem_range.2 (ZMod.val_lt z)) (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z) fun i _ => rfl

/-- Every sheet of a plane has the sign of the plane. -/
theorem sheet_sign (n : Tw) {μ ν : Fin 4} (h : μ ≠ ν) (x : LatticeSite L) : sheetSum (fun y => twBit n y μ ν) μ ν x = n (plane μ ν) := by
  have e : ∀ i j : ℕ, twBit n (steps μ i (steps ν j x)) μ ν = if x μ + (i : ZMod L) = 0 ∧ x ν + (j : ZMod L) = 0 then n (plane μ ν) else 0 := fun i j => by
    have h1 : steps μ i (steps ν j x) μ = x μ + (i : ZMod L) := by simp [steps_eq, h]
    have h2 : steps μ i (steps ν j x) ν = x ν + (j : ZMod L) := by simp [steps_eq, h.symm]
    rw [twBit, h1, h2]
  unfold sheetSum
  simp only [e]
  have h1 : ∀ j : ℕ, ∑ i ∈ range L, (if x μ + (i : ZMod L) = 0 ∧ x ν + (j : ZMod L) = 0 then n (plane μ ν) else 0) = if x ν + (j : ZMod L) = 0 then n (plane μ ν) else 0 := fun j => by
    rw [sum_circle (fun z : ZMod L => if z = 0 ∧ x ν + (j : ZMod L) = 0 then n (plane μ ν) else 0) (x μ)]
    by_cases hj : x ν + (j : ZMod L) = 0 <;> simp [hj]
  simp only [h1]
  rw [sum_circle (fun z : ZMod L => if z = 0 then n (plane μ ν) else 0) (x ν)]; simp

lemma sum_steps (f : LatticeSite L → ℝ) (μ ν : Fin 4) (i j : ℕ) : ∑ x, f (steps μ i (steps ν j x)) = ∑ x, f x := by
  have e : ∀ x : LatticeSite L, steps μ i (steps ν j x) = x + (Pi.single ν (j : ZMod L) + Pi.single μ (i : ZMod L)) := fun x => by rw [steps_eq, steps_eq, add_assoc]
  simp only [e]
  exact Equiv.sum_comp (Equiv.addRight _) f

/-- **A block never makes it cheaper than a point**: in the mean over the sites the four lines through a site cost, as a field on one site, at most what the field costs. -/
theorem point_le (n : Tw) (U : LatticeConfig 2 L) : ∑ x : LatticeSite L, unitCost n (fun μ => line U μ L x) ≤ (L : ℝ) ^ 4 * twistedAction n U := by
  have h1 : ∀ (x : LatticeSite L) (μ ν : Fin 4), μ < ν → cost (n (plane μ ν)) (line U μ L x * line U ν L x * (line U μ L x)⁻¹ * (line U ν L x)⁻¹) ≤
      (L : ℝ) ^ 2 * ∑ j ∈ range L, ∑ i ∈ range L, cost (twBit n (steps μ i (steps ν j x)) μ ν) (plaquetteHolonomy U (steps μ i (steps ν j x)) μ ν) := fun x μ ν h => by
    have := sheet_sq U (fun y => twBit n y μ ν) μ ν x
    rw [sheet_sign n h.ne x] at this
    rw [unit_far]
    simp only [cost_far, ← sum_div]
    unfold off at this
    linarith
  have h2 : ∀ μ ν : Fin 4, ∑ x : LatticeSite L, ((L : ℝ) ^ 2 * ∑ j ∈ range L, ∑ i ∈ range L, cost (twBit n (steps μ i (steps ν j x)) μ ν) (plaquetteHolonomy U (steps μ i (steps ν j x)) μ ν)) =
      (L : ℝ) ^ 4 * ∑ x : LatticeSite L, cost (twBit n x μ ν) (plaquetteHolonomy U x μ ν) := fun μ ν => by
    rw [← mul_sum, sum_comm]
    have : ∀ j ∈ range L, ∑ x : LatticeSite L, ∑ i ∈ range L, cost (twBit n (steps μ i (steps ν j x)) μ ν) (plaquetteHolonomy U (steps μ i (steps ν j x)) μ ν) = L * ∑ x : LatticeSite L, cost (twBit n x μ ν) (plaquetteHolonomy U x μ ν) := fun j _ => by
      rw [sum_comm, sum_congr rfl fun i _ => sum_steps (fun y => cost (twBit n y μ ν) (plaquetteHolonomy U y μ ν)) μ ν i j]; simp
    rw [sum_congr rfl this]; simp; ring
  calc ∑ x : LatticeSite L, unitCost n (fun μ => line U μ L x)
      ≤ ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), ((L : ℝ) ^ 2 * ∑ j ∈ range L, ∑ i ∈ range L, cost (twBit n (steps μ i (steps ν j x)) μ ν) (plaquetteHolonomy U (steps μ i (steps ν j x)) μ ν)) :=
        sum_le_sum fun x _ => sum_le_sum fun μ _ => sum_le_sum fun ν hν => h1 x μ ν (mem_filter.1 hν).2
    _ = (L : ℝ) ^ 4 * ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), ∑ x : LatticeSite L, cost (twBit n x μ ν) (plaquetteHolonomy U x μ ν) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun μ _ => ?_
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun ν _ => h2 μ ν
    _ = (L : ℝ) ^ 4 * twistedAction n U := by
        congr 1
        rw [show twistedAction n U = ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν => μ < ν), cost (twBit n x μ ν) (plaquetteHolonomy U x μ ν) from rfl, sum_comm]
        exact sum_congr rfl fun μ _ => sum_comm

/-- So a floor on one site is a floor on every block. -/
theorem floor_of_point {n : Tw} {δ : ℝ} (h : ∀ A, δ ≤ unitCost n A) (U : LatticeConfig 2 L) : δ ≤ twistedAction n U := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 4 := by have := NeZero.pos L; positivity
  have h1 := point_le n U
  have h2 : (L : ℝ) ^ 4 * δ ≤ ∑ x : LatticeSite L, unitCost n (fun μ => line U μ L x) := by
    have := card_nsmul_le_sum univ (fun x : LatticeSite L => unitCost n (fun μ => line U μ L x)) δ fun x _ => h _
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  exact le_of_mul_le_mul_left (h2.trans h1) hL

/-! ## Two crossed units on one site -/

/-- One unit through the planes `0, 1` and one through the planes `2, 3`. -/
def crossed : Tw := fun p => if p = 0 ∨ p = 5 then 1 else 0

/-- They cannot both drain: the tree's form of 't Hooft is odd. -/
theorem crossed_hard : YMCentre.Twist.q crossed = 1 := by decide

/-- The square of the area that the axes of two elements span. -/
def span (A B : SUN 2) : ℝ := (c2 A * c3 B - c3 A * c2 B) ^ 2 + (c3 A * c1 B - c1 A * c3 B) ^ 2 + (c1 A * c2 B - c2 A * c1 B) ^ 2

/-- The square of the axis. -/
def len (A : SUN 2) : ℝ := c1 A ^ 2 + c2 A ^ 2 + c3 A ^ 2

lemma comm_span (A B : SUN 2) : c0 (A * B * A⁻¹ * B⁻¹) = 1 - 2 * span A B := by
  rw [show A * B * A⁻¹ * B⁻¹ = A * B * (B * A)⁻¹ by group, c0_div]
  have h1 := sum_sq (A * B)
  have h2 := sum_sq (B * A)
  have e0 : c0 (A * B) - c0 (B * A) = 0 := by rw [c0_mul, c0_mul]; ring
  have e1 : c1 (A * B) - c1 (B * A) = -2 * (c2 A * c3 B - c3 A * c2 B) := by rw [c1_mul, c1_mul]; ring
  have e2 : c2 (A * B) - c2 (B * A) = -2 * (c3 A * c1 B - c1 A * c3 B) := by rw [c2_mul, c2_mul]; ring
  have e3 : c3 (A * B) - c3 (B * A) = -2 * (c1 A * c2 B - c2 A * c1 B) := by rw [c3_mul, c3_mul]; ring
  unfold span
  have s0 : (c0 (A * B) - c0 (B * A)) ^ 2 = 0 ^ 2 := by rw [e0]
  have s1 : (c1 (A * B) - c1 (B * A)) ^ 2 = (-2 * (c2 A * c3 B - c3 A * c2 B)) ^ 2 := by rw [e1]
  have s2 : (c2 (A * B) - c2 (B * A)) ^ 2 = (-2 * (c3 A * c1 B - c1 A * c3 B)) ^ 2 := by rw [e2]
  have s3 : (c3 (A * B) - c3 (B * A)) ^ 2 = (-2 * (c1 A * c2 B - c2 A * c1 B)) ^ 2 := by rw [e3]
  linear_combination (1 / 2) * h1 + (1 / 2) * h2 - (1 / 2) * s0 - (1 / 2) * s1 - (1 / 2) * s2 - (1 / 2) * s3

lemma cost_comm (s : ZMod 2) (A B : SUN 2) : cost s (A * B * A⁻¹ * B⁻¹) = if s = 0 then 2 * span A B else 2 - 2 * span A B := by
  unfold cost
  rw [rtr_c0, comm_span]
  rcases zmod2_cases s with h | h <;> rw [h]
  · rw [ZMod.val_zero]; norm_num
  · rw [val_one_two, if_neg (by decide)]; ring

/-- Three vectors: `(s, t, n)` their squares, `(c, u, v)` their products. -/
lemma three {s t c u v n : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hD : 0 ≤ s * t - c ^ 2) (h1 : 0 ≤ s * n - u ^ 2) (h2 : 0 ≤ t * n - v ^ 2)
    (hG : 0 ≤ n * (s * t - c ^ 2) - (t * u ^ 2 - 2 * c * u * v + s * v ^ 2)) : (s * t - c ^ 2) * n ≤ (s + t) * ((s * n - u ^ 2) + (t * n - v ^ 2)) := by
  set p := t * u - c * v with hp
  set r := s * v - c * u with hr
  have hF : 0 ≤ t * p ^ 2 - 2 * c * p * r + s * r ^ 2 := by
    rcases ht.eq_or_lt with h | h
    · have hc : c = 0 := by rw [← h] at hD; nlinarith [sq_nonneg c]
      rw [← h, hc]; nlinarith [mul_nonneg hs (sq_nonneg r)]
    · have : 0 ≤ t * (t * p ^ 2 - 2 * c * p * r + s * r ^ 2) := by
        have e : t * (t * p ^ 2 - 2 * c * p * r + s * r ^ 2) = (t * p - c * r) ^ 2 + (s * t - c ^ 2) * r ^ 2 := by ring
        rw [e]; positivity
      exact nonneg_of_mul_nonneg_right this h
  rcases hD.eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  · have key : (s * t - c ^ 2) * ((s + t) * ((s * n - u ^ 2) + (t * n - v ^ 2)) - (s * t - c ^ 2) * n) =
        (s ^ 2 + s * t + t ^ 2 + c ^ 2) * (n * (s * t - c ^ 2) - (t * u ^ 2 - 2 * c * u * v + s * v ^ 2)) + (t * p ^ 2 - 2 * c * p * r + s * r ^ 2) := by rw [hp, hr]; ring
    have h3 : 0 ≤ (s * t - c ^ 2) * ((s + t) * ((s * n - u ^ 2) + (t * n - v ^ 2)) - (s * t - c ^ 2) * n) := by rw [key]; positivity
    linarith [nonneg_of_mul_nonneg_right h3 h]

lemma len_le (A : SUN 2) : 0 ≤ len A ∧ len A ≤ 1 := by
  have := sum_sq A
  unfold len
  constructor
  · positivity
  · nlinarith [sq_nonneg (c0 A)]

/-- A pair that spans keeps a third from commuting with both. -/
lemma third (A B C : SUN 2) : span A B * len C ≤ 2 * (span A C + span B C) := by
  have ha := len_le A
  have hb := len_le B
  have dot : ∀ X Y : SUN 2, span X Y = len X * len Y - (c1 X * c1 Y + c2 X * c2 Y + c3 X * c3 Y) ^ 2 := fun X Y => by unfold span len; ring
  have pos : ∀ X Y : SUN 2, 0 ≤ span X Y := fun X Y => by unfold span; positivity
  have h := three (s := len A) (t := len B) (c := c1 A * c1 B + c2 A * c2 B + c3 A * c3 B) (u := c1 A * c1 C + c2 A * c2 C + c3 A * c3 C) (v := c1 B * c1 C + c2 B * c2 C + c3 B * c3 C) (n := len C)
    ha.1 hb.1 (by rw [← dot]; exact pos _ _) (by rw [← dot]; exact pos _ _) (by rw [← dot]; exact pos _ _) (by
      have e : len C * (len A * len B - (c1 A * c1 B + c2 A * c2 B + c3 A * c3 B) ^ 2) - (len B * (c1 A * c1 C + c2 A * c2 C + c3 A * c3 C) ^ 2 - 2 * (c1 A * c1 B + c2 A * c2 B + c3 A * c3 B) * (c1 A * c1 C + c2 A * c2 C + c3 A * c3 C) * (c1 B * c1 C + c2 B * c2 C + c3 B * c3 C) + len A * (c1 B * c1 C + c2 B * c2 C + c3 B * c3 C) ^ 2) =
          (c1 A * (c2 B * c3 C - c3 B * c2 C) - c2 A * (c1 B * c3 C - c3 B * c1 C) + c3 A * (c1 B * c2 C - c2 B * c1 C)) ^ 2 := by unfold len; ring
      rw [e]; positivity)
  rw [← dot, ← dot, ← dot] at h
  refine h.trans (mul_le_mul_of_nonneg_right (by linarith [ha.2, hb.2]) (add_nonneg (pos _ _) (pos _ _)))

/-- **Two crossed units on one site cost at least `2`.** -/
theorem unit_two (A : Fin 4 → SUN 2) : 2 ≤ unitCost crossed A := by
  have e : unitCost crossed A = (2 - 2 * span (A 0) (A 1)) + 2 * span (A 0) (A 2) + 2 * span (A 0) (A 3) + 2 * span (A 1) (A 2) + 2 * span (A 1) (A 3) + (2 - 2 * span (A 2) (A 3)) := by
    unfold unitCost
    simp only [cost_comm]
    have f0 : univ.filter (fun ν : Fin 4 => 0 < ν) = {1, 2, 3} := by decide
    have f1 : univ.filter (fun ν : Fin 4 => 1 < ν) = {2, 3} := by decide
    have f2 : univ.filter (fun ν : Fin 4 => 2 < ν) = {3} := by decide
    have f3 : univ.filter (fun ν : Fin 4 => 3 < ν) = ∅ := by decide
    have c01 : crossed (plane 0 1) = 1 := by decide
    have c02 : crossed (plane 0 2) = 0 := by decide
    have c03 : crossed (plane 0 3) = 0 := by decide
    have c12 : crossed (plane 1 2) = 0 := by decide
    have c13 : crossed (plane 1 3) = 0 := by decide
    have c23 : crossed (plane 2 3) = 1 := by decide
    rw [Fin.sum_univ_four, f0, f1, f2, f3]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton, sum_singleton, sum_empty, c01, c02, c03, c12, c13, c23]
    simp; ring
  have dot : ∀ X Y : SUN 2, span X Y ≤ len X * len Y := fun X Y => by
    have : span X Y = len X * len Y - (c1 X * c1 Y + c2 X * c2 Y + c3 X * c3 Y) ^ 2 := by unfold span len; ring
    rw [this]; linarith [sq_nonneg (c1 X * c1 Y + c2 X * c2 Y + c3 X * c3 Y)]
  have pos : ∀ X Y : SUN 2, 0 ≤ span X Y := fun X Y => by unfold span; positivity
  have one : ∀ X Y : SUN 2, span X Y ≤ 1 := fun X Y => (dot X Y).trans (mul_le_one₀ (len_le X).2 (len_le Y).1 (len_le Y).2)
  have t2 := third (A 0) (A 1) (A 2)
  have t3 := third (A 0) (A 1) (A 3)
  have hP := pos (A 0) (A 1)
  have hq : span (A 2) (A 3) ≤ (len (A 2) + len (A 3)) / 2 := by
    refine (dot _ _).trans ?_
    nlinarith [(len_le (A 2)).1, (len_le (A 2)).2, (len_le (A 3)).1, (len_le (A 3)).2, sq_nonneg (len (A 2) - len (A 3))]
  have h1 := mul_le_mul_of_nonneg_left hq hP
  have h2 := mul_nonneg (sub_nonneg.2 (one (A 0) (A 1))) (sub_nonneg.2 (one (A 2) (A 3)))
  rw [e]
  nlinarith

/-- **The clog costs at least `2` on every block**, whatever its side. -/
theorem clog_floor (U : LatticeConfig 2 L) : 2 ≤ twistedAction crossed U := floor_of_point unit_two U

end RH.Clog

end

#print axioms RH.Clog.sheet_le
#print axioms RH.Clog.point_le
#print axioms RH.Clog.unit_two
#print axioms RH.Clog.clog_floor
